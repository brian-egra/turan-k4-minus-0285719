#!/usr/bin/env python3
"""
Self-contained, zero-float, from-scratch verifier for exact rational upper bounds
on the Turan density pi(K_4^{(3)-}) and an n = 7 structural stability bound.

No precomputed model tables, flag product tables, or cut tables are trusted:
  1. Compiles all 4 C++17 tools from src/ into a clean temporary directory
     (honoring CXX and CXXFLAGS environment variables, e.g. CXXFLAGS=-DNDEBUG).
  2. Enumerates all 8,157 unlabeled K_4^{(3)-}-free 7-vertex 3-graphs and builds
     all 14 ordinary flag product tensors, all 24 1-labeled 5-vertex Deg-Stat
     tables, and all 4 2nd-order weighted-blowup (Var2) PSD cones from scratch.
  3. Runs audit_models_and_tables (independent brute-force S_7 canonicalization
     of all 8,157 models, exhaustive 128,744-extension completeness check, and
     exact partition-of-unity sum identities on every table).
  4. Recomputes every explicit IndSub7 cut (M[h], E[h]) directly from its
     combinatorial bitmask name and raw 7-vertex graphs via compute_cuts_from_names.
  5. Verifies the entire zero-circularity exact-rational chain in pure Python
     arbitrary-precision int/Fraction (explicit runtime checks only; immune to
     PYTHONOPTIMIZE=1 and CXXFLAGS=-DNDEBUG):
       - ind2_oneshot (zero input bound, zero Var2, zero Deg-Stat)
       - step3 (rho_hi = 142889/500000 > U(ind2_oneshot))
       - step4 (rho_hi = 142863/500000 > U(step3))
       - step5 (rho_hi = 7143/25000    > U(step4))
           => pi(K_4^{(3)-}) <= 250003517147207803897 / 875000000000000000000
       - Mdir_w0_n7 (rho_hi = 28571831/10^8 > U(step5))
           => M_direct <= 10718422350908888759389 / 1470000000000000000000000000

Usage:
  python3 verify_from_scratch.py [nthreads]
  python3 verify_from_scratch.py --negative-controls [nthreads]
"""
import argparse
import itertools
import math
import os
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SRC_DIR = os.path.join(HERE, "src")
WIT_DIR = os.path.join(HERE, "witnesses")

EXPECTED_BOUNDS = {
    "ind2_oneshot": Fraction(360049284528491165, 1259995709041511544),
    "step3": Fraction(700028211768172339957803, 2450000000000000000000000),
    "step4": Fraction(630010695600100355829233, 2205000000000000000000000),
    "step5": Fraction(250003517147207803897, 875000000000000000000),
    "Mdir_w0_n7": Fraction(10718422350908888759389, 1470000000000000000000000000),
}


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def run_cmd(cmd, cwd=None, quiet=False):
    if not quiet:
        print(f"[RUN] {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.stdout and not quiet:
        print(res.stdout.rstrip(), flush=True)
    if res.returncode != 0:
        if res.stderr and not quiet:
            print(res.stderr.rstrip(), file=sys.stderr, flush=True)
        raise RuntimeError(f"Command failed (rc={res.returncode}): {' '.join(cmd)}\n{res.stderr.strip()}")
    return res


def compile_tools(work_dir, quiet=False):
    cxx = os.environ.get("CXX", "g++")
    cxxflags = shlex.split(os.environ.get("CXXFLAGS", ""))
    bins = {}
    for nm in ["build_k4m_n7", "build_k4m_n7_var2", "audit_models_and_tables", "compute_cuts_from_names"]:
        src = os.path.join(SRC_DIR, f"{nm}.cpp")
        exe = os.path.join(work_dir, nm)
        cmd = [cxx, "-O3", "-std=c++17", "-pthread", *cxxflags, src, "-o", exe]
        run_cmd(cmd, quiet=quiet)
        bins[nm] = exe
    return bins


def load_tables(work_dir):
    with open(os.path.join(work_dir, "k4m_n7_data.bin"), "rb") as f:
        buf = f.read()
    off = 0

    def ri32(b):
        nonlocal off
        require(off + 4 <= len(b), "Unexpected EOF reading int32")
        v = struct.unpack_from("<i", b, off)[0]
        off += 4
        return v

    N7 = ri32(buf)
    require(N7 == 8157, f"Expected N7 == 8157, got {N7}")
    models7 = np.frombuffer(buf, dtype="<u8", count=N7, offset=off).copy()
    off += 8 * N7
    edge7 = np.frombuffer(buf, dtype="<i4", count=N7, offset=off).copy()
    off += 4 * N7
    pFF7 = np.frombuffer(buf, dtype="<f8", count=N7, offset=off).copy()
    off += 8 * N7

    NF15 = ri32(buf)
    require(NF15 == 24, f"Expected NF15 == 24, got {NF15}")
    off += 8 * NF15
    degF5 = np.frombuffer(buf, dtype="<i4", count=NF15 * N7, offset=off).reshape(NF15, N7).copy()
    off += 4 * NF15 * N7
    flatF5 = np.frombuffer(buf, dtype="<i4", count=NF15 * N7, offset=off).reshape(NF15, N7).copy()
    off += 4 * NF15 * N7

    NT = ri32(buf)
    require(NT == 14, f"Expected NT == 14, got {NT}")
    ord_t = []
    for _ in range(NT):
        _s = ri32(buf)
        _k = ri32(buf)
        denom = ri32(buf)
        off += 8
        nf = ri32(buf)
        off += 8 * nf
        na = ri32(buf)
        off += 4 * na * nf
        nnz = ri32(buf)
        ent = np.frombuffer(buf, dtype="<i4", count=nnz * 4, offset=off).reshape(nnz, 4).copy()
        off += 16 * nnz
        ord_t.append({"nf": nf, "denom": denom, "ent": ent})
    require(off == len(buf), f"Trailing bytes in k4m_n7_data.bin: {len(buf) - off}")

    with open(os.path.join(work_dir, "k4m_n7_var2.bin"), "rb") as f:
        vbuf = f.read()
    off = 0
    NV = ri32(vbuf)
    require(NV == 4, f"Expected NV == 4, got {NV}")
    vcones = []
    for _ in range(NV):
        nf = ri32(vbuf)
        denom = ri32(vbuf)
        na = ri32(vbuf)
        off += 4 * na * nf
        nM = ri32(vbuf)
        eM = np.frombuffer(vbuf, dtype="<i4", count=nM * 4, offset=off).reshape(nM, 4).copy()
        off += 16 * nM
        nC = ri32(vbuf)
        eC = np.frombuffer(vbuf, dtype="<i4", count=nC * 4, offset=off).reshape(nC, 4).copy()
        off += 16 * nC
        vcones.append({"nf": nf, "denom": denom, "eM": eM, "eC": eC})
    require(off == len(vbuf), f"Trailing bytes in k4m_n7_var2.bin: {len(vbuf) - off}")

    return N7, models7, edge7, pFF7, degF5, flatF5, ord_t, vcones


def build_M_direct_obj_int(models7, edge7):
    tidx7 = {}
    idx = 0
    for c in range(2, 7):
        for a in range(c):
            for b in range(a + 1, c):
                tidx7[(a, b, c)] = idx
                idx += 1
    tidx6 = {}
    idx = 0
    for c in range(2, 6):
        for a in range(c):
            for b in range(a + 1, c):
                tidx6[(a, b, c)] = idx
                idx += 1
    H6_edges = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5),
        (1, 2, 4), (2, 3, 5), (1, 3, 4), (2, 4, 5), (1, 3, 5),
    ]
    H6m, F9m = set(), set()
    for perm in itertools.permutations(range(6)):
        m = 0
        for a, b, c in H6_edges:
            m |= 1 << tidx6[tuple(sorted((perm[a], perm[b], perm[c])))]
        H6m.add(m)
        for a, b, c in H6_edges:
            F9m.add(m ^ (1 << tidx6[tuple(sorted((perm[a], perm[b], perm[c])))]))
    sub6 = [
        [
            (tidx6[(i, j, k)], tidx7[tuple(sorted((vs[i], vs[j], vs[k])))])
            for i in range(6) for j in range(i + 1, 6) for k in range(j + 1, 6)
        ]
        for d in range(7) for vs in [[v for v in range(7) if v != d]]
    ]
    num = []
    for h in range(len(models7)):
        H = int(models7[h])
        ec = int(edge7[h])
        hc = 0
        f9c = 0
        for d in range(7):
            m6 = 0
            for b6, b7 in sub6[d]:
                if (H >> b7) & 1:
                    m6 |= 1 << b6
            if m6 in H6m:
                hc += 1
            elif m6 in F9m:
                f9c += 1
        bc = hc if ec < 15 else 0
        b1314 = hc if ec in (13, 14) else 0
        num.append(15 * bc + 24 * b1314 + 4 * f9c)
    return num, 756


def compute_cuts_fresh(cut_bin_exe, work_dir, ind_names, nthreads, quiet=False):
    names_txt = os.path.join(work_dir, "cut_names.txt")
    cuts_bin = os.path.join(work_dir, "cuts_fresh.bin")
    with open(names_txt, "w") as f:
        for nm in ind_names:
            f.write(f"{nm}\n")
    run_cmd([cut_bin_exe, os.path.join(work_dir, "k4m_n7_data.bin"), names_txt, cuts_bin, str(nthreads)], quiet=quiet)
    with open(cuts_bin, "rb") as f:
        buf = f.read()
    off = 0
    K = struct.unpack_from("<i", buf, off)[0]
    off += 4
    require(K == len(ind_names), f"Cut count mismatch: got {K}, expected {len(ind_names)}")
    cuts = []
    for k in range(K):
        sl = struct.unpack_from("<i", buf, off)[0]
        off += 4
        nm = buf[off:off + sl].decode()
        off += sl
        require(nm == ind_names[k], f"Cut name mismatch at index {k}: {nm} != {ind_names[k]}")
        den = struct.unpack_from("<i", buf, off)[0]
        off += 4
        M = np.frombuffer(buf, dtype="<i4", count=8157, offset=off).copy()
        off += 4 * 8157
        E = np.frombuffer(buf, dtype="<i4", count=8157, offset=off).copy()
        off += 4 * 8157
        cuts.append((nm, den, M, E))
    require(off == len(buf), f"Trailing bytes in cuts_fresh.bin: {len(buf) - off}")
    return cuts


def require_int_array(arr, label):
    require(np.issubdtype(arr.dtype, np.integer), f"Non-integer dtype {arr.dtype} for {label}")


def verify_exact_witness(
    wit_path,
    cut_bin_exe,
    work_dir,
    tables,
    prev_bound,
    nthreads,
    expected_name=None,
    expected_obj_kind=None,
    quiet=False,
):
    t0 = time.time()
    N7, models7, edge7, pFF7, degF5, flatF5, ord_t, vcones = tables
    with np.load(wit_path, allow_pickle=False) as d:
        name = str(d["name"])
        obj_kind = str(d["obj_kind"])
        if expected_name is not None:
            require(name == expected_name, f"Witness name mismatch: got {name!r}, expected {expected_name!r}")
        if expected_obj_kind is not None:
            require(
                obj_kind == expected_obj_kind,
                f"Objective kind mismatch on {name}: got {obj_kind!r}, expected {expected_obj_kind!r}",
            )
        require_int_array(d["S"], "S")
        require_int_array(d["rho_hi_num"], "rho_hi_num")
        require_int_array(d["rho_hi_den"], "rho_hi_den")
        require_int_array(d["zlo5"], "zlo5")
        require_int_array(d["zhi5"], "zhi5")
        require_int_array(d["w_ind"], "w_ind")
        require_int_array(d["ind_denoms"], "ind_denoms")

        S = int(d["S"])
        require(S > 0, f"Scale S must be positive, got {S}")
        S2 = S * S
        rhn = int(d["rho_hi_num"])
        rhd = int(d["rho_hi_den"])
        require(rhd > 0 and rhn >= 0, f"Invalid rho_hi = {rhn}/{rhd}")

        nt = int(d["NT"])
        nv = int(d["NV"])
        nf15 = int(d["NF15"])
        nind = int(d["Nind"])
        require(nt == len(ord_t), f"Unexpected NT={nt} (expected {len(ord_t)})")
        require(nv in (0, len(vcones)), f"Unexpected NV={nv}")
        require(nf15 in (0, 24), f"Unexpected NF15={nf15}")

        zlo5 = [int(x) for x in d["zlo5"].tolist()]
        zhi5 = [int(x) for x in d["zhi5"].tolist()]
        w_ind = [int(x) for x in d["w_ind"].tolist()]
        if "lam_e" in d:
            require_int_array(d["lam_e"], "lam_e")
            lam_e = int(d["lam_e"])
        else:
            lam_e = 0
        ind_names = [str(x) for x in d["ind_names"].tolist()]
        ind_denoms = [int(x) for x in d["ind_denoms"].tolist()]

        require(len(ind_names) == nind and len(ind_denoms) == nind and len(w_ind) == nind,
                f"Cut array length mismatch on {name}")
        if nf15 > 0:
            require(len(zlo5) == nf15 and len(zhi5) == nf15, f"Deg-Stat array length mismatch on {name}")
        else:
            require(all(x == 0 for x in zlo5) and all(x == 0 for x in zhi5),
                    f"Nonzero Deg-Stat multipliers with NF15=0 on {name}")

        # Strict nonnegativity of all dual multipliers
        require(all(x >= 0 for x in zlo5), f"Negative zlo5 multiplier in {name}")
        require(all(x >= 0 for x in zhi5), f"Negative zhi5 multiplier in {name}")
        require(all(x >= 0 for x in w_ind), f"Negative w_ind multiplier in {name}")
        require(lam_e >= 0, f"Negative lam_e multiplier in {name}")

        # Strict zero-circularity handoff check
        is_oneshot = (rhn == 0)
        if not is_oneshot:
            rho_hi = Fraction(rhn, rhd)
            require(
                prev_bound is not None and prev_bound < rho_hi,
                f"Circularity error on {name}: prev_bound={prev_bound} >= rho_hi={rho_hi}",
            )
        else:
            require(
                nv == 0 and nf15 == 0 and lam_e == 0,
                f"One-shot witness {name} must use zero Var2, zero Deg-Stat, and zero lam_e",
            )

        # Build exact integer PSD Gram matrices Q_int = L @ L.T in arbitrary-precision Python int
        Q_int_blocks = []
        for b in range(nt + nv):
            L_raw = d[f"L_{b}"]
            require_int_array(L_raw, f"L_{b}")
            require(L_raw.ndim == 2, f"L_{b} must be 2D, got shape {L_raw.shape}")
            expected_nf = ord_t[b]["nf"] if b < nt else vcones[b - nt]["nf"]
            require(
                L_raw.shape[0] == expected_nf,
                f"Block {b} row count mismatch: {L_raw.shape[0]} != {expected_nf}",
            )
            L = L_raw.astype(object)
            Q_int_blocks.append(L @ L.T)

    # Recompute ALL explicit IndSub7 cuts directly from raw 7-vertex graphs
    cuts = compute_cuts_fresh(cut_bin_exe, work_dir, ind_names, nthreads, quiet=quiet)
    for k, (_nm, den, _M, _E) in enumerate(cuts):
        require(den == ind_denoms[k], f"Cut denominator mismatch on {ind_names[k]}: {den} != {ind_denoms[k]}")

    # Objective integer numerator & denominator
    if obj_kind == "edge":
        obj_num = [int(x) for x in edge7.tolist()]
        obj_den = 35
    elif obj_kind == "M_direct":
        obj_num, obj_den = build_M_direct_obj_int(models7, edge7)
    else:
        raise RuntimeError(f"Unknown obj_kind: {obj_kind}")

    D = math.lcm(35, 105, 735, 5040, obj_den)
    for t in ord_t[:nt]:
        D = math.lcm(D, int(t["denom"]))
    for v in vcones[:nv]:
        D = math.lcm(D, int(v["denom"]))
    for _, den, _, _ in cuts:
        D = math.lcm(D, int(den))

    # Build exact A_int[h] (constant term / (D * S2)) and B_int[h] (rho_hi coeff / (D * S2)) in Python int
    A_int = [obj_num[h] * (D // obj_den) * S2 for h in range(N7)]
    B_int = [0] * N7

    # (a) 14 Ordinary PSD blocks
    for ti in range(nt):
        t = ord_t[ti]
        mult = D // int(t["denom"])
        Q_int = Q_int_blocks[ti]
        ent = t["ent"]
        for h, i, j, cnt in zip(ent[:, 0].tolist(), ent[:, 1].tolist(), ent[:, 2].tolist(), ent[:, 3].tolist()):
            qv = int(Q_int[i, j])
            A_int[h] += (qv if i == j else 2 * qv) * cnt * mult

    # (b) 4 Var2 PSD cones: rho_hi * M - C
    for vi in range(nv):
        v = vcones[vi]
        mult = D // int(v["denom"])
        Q_int = Q_int_blocks[nt + vi]
        eM, eC = v["eM"], v["eC"]
        for h, i, j, cnt in zip(eM[:, 0].tolist(), eM[:, 1].tolist(), eM[:, 2].tolist(), eM[:, 3].tolist()):
            qv = int(Q_int[i, j])
            B_int[h] += (qv if i == j else 2 * qv) * cnt * mult
        for h, i, j, cnt in zip(eC[:, 0].tolist(), eC[:, 1].tolist(), eC[:, 2].tolist(), eC[:, 3].tolist()):
            qv = int(Q_int[i, j])
            A_int[h] -= (qv if i == j else 2 * qv) * cnt * mult

    # (c) 1-labeled 5-vertex Deg-Stat
    if nf15 > 0:
        m105 = D // 105
        m735 = 2 * (D // 735)
        for f in range(nf15):
            zlo, zhi = zlo5[f], zhi5[f]
            if zlo == 0 and zhi == 0:
                continue
            dfr = degF5[f].tolist()
            ffr = flatF5[f].tolist()
            for h in range(N7):
                if zlo:
                    A_int[h] += zlo * (dfr[h] * m105 - ffr[h] * m735)
                if zhi:
                    A_int[h] -= zhi * dfr[h] * m105
                    B_int[h] += zhi * ffr[h] * m105

    # (d) Explicit IndSub7 cuts: w_ind[k] * (rho_hi * M - E) / den
    for k, (_nm, den, M, E) in enumerate(cuts):
        wk = w_ind[k]
        if wk == 0:
            continue
        md = D // den
        Mr = M.tolist()
        Er = E.tolist()
        for h in range(N7):
            if Mr[h]:
                B_int[h] += wk * Mr[h] * md
            if Er[h]:
                A_int[h] -= wk * Er[h] * md

    # (e) Optional lam_e * (e(h)/35 - 2/7)
    if lam_e > 0:
        m35 = D // 35
        m7 = 2 * (D // 7)
        for h in range(N7):
            A_int[h] += lam_e * (int(edge7[h]) * m35 - m7)

    DS2 = D * S2
    if is_oneshot:
        max_B_int = max(B_int)
        require(max_B_int < DS2, f"One-shot failed: max B(h) = {max_B_int / DS2} >= 1")
        best_f = Fraction(-1, 1)
        best_h = -1
        for h in range(N7):
            f = Fraction(A_int[h], DS2 - B_int[h])
            if f > best_f:
                best_f = f
                best_h = h
        # Auxiliary Frankl-Furedi H_6^infty litmus check (not part of upper-bound proof)
        ff_A = sum(pFF7[h] * (A_int[h] / DS2) for h in range(N7))
        ff_B = sum(pFF7[h] * (B_int[h] / DS2) for h in range(N7))
        ff_lit = ff_A / (1.0 - ff_B)
        require(ff_lit >= 2.0 / 7.0 - 1e-11, f"FF(2/7) litmus failed on {name}: {ff_lit}")
        if not quiet:
            print(f"[VERIFIED ONE-SHOT {name}] ({time.time() - t0:.1f}s) max_B={max_B_int / DS2:.6f} < 1, argmax_h={best_h}")
            print(f"  EXACT RATIONAL BOUND = {best_f.numerator} / {best_f.denominator}")
            print(f"  DECIMAL              = {float(best_f):.12f} (FF litmus={ff_lit:.12f} >= 2/7 PASS)")
        return best_f
    else:
        p_hi, q_hi = rho_hi.numerator, rho_hi.denominator
        DENOM_TOT = q_hi * DS2
        lhs_int = [q_hi * A_int[h] + p_hi * B_int[h] for h in range(N7)]
        max_h = max(range(N7), key=lambda h: lhs_int[h])
        bound_f = Fraction(lhs_int[max_h], DENOM_TOT)
        ff_lhs = sum(pFF7[h] * (lhs_int[h] / DENOM_TOT) for h in range(N7))
        ff_obj = sum(pFF7[h] * (obj_num[h] / obj_den) for h in range(N7))
        require(ff_lhs >= ff_obj - 1e-11, f"FF(2/7) litmus failed on {name}: {ff_lhs} < {ff_obj}")
        if not quiet:
            print(f"[VERIFIED {name}] ({time.time() - t0:.1f}s) input rho_hi={rho_hi}, argmax_h={max_h}")
            print(f"  EXACT RATIONAL BOUND = {bound_f.numerator} / {bound_f.denominator}")
            print(f"  DECIMAL              = {float(bound_f):.12f} (FF litmus={ff_lhs:.12f} >= {ff_obj:.12f} PASS)")
        return bound_f


def run_single_check_mode(args):
    """Internal helper invoked by negative-control subprocesses to verify exact non-zero exit."""
    tables = load_tables(args.reuse_work_dir)
    cut_exe = os.path.join(args.reuse_work_dir, "compute_cuts_from_names")
    prev_bound = None
    if args.prev_bound:
        p_s, q_s = args.prev_bound.split("/")
        prev_bound = Fraction(int(p_s), int(q_s))
    got = verify_exact_witness(
        args.single_witness,
        cut_exe,
        args.reuse_work_dir,
        tables,
        prev_bound,
        args.nthreads,
        expected_name=args.expected_name,
        expected_obj_kind=args.expected_obj_kind,
        quiet=True,
    )
    print(f"SINGLE_OK {got.numerator}/{got.denominator}")


def save_tampered_npz(src_path, dst_path, mutate_fn):
    with np.load(src_path, allow_pickle=False) as d:
        data = {k: d[k].copy() for k in d.files}
    mutate_fn(data)
    np.savez_compressed(dst_path, **data)


def run_negative_controls(nthreads):
    """Compile and build tables once, then run 7 pure-soundness negative controls as child processes."""
    T0 = time.time()
    work_dir = tempfile.mkdtemp(prefix="k4m_negctrl_")
    try:
        print(f"=== RUNNING 7 NEGATIVE-CONTROL SELF-TESTS IN {work_dir} (threads={nthreads}) ===", flush=True)
        bins = compile_tools(work_dir, quiet=True)
        run_cmd([bins["build_k4m_n7"], work_dir, str(nthreads)], quiet=True)
        run_cmd([bins["build_k4m_n7_var2"], work_dir, str(nthreads)], quiet=True)

        step5_src = os.path.join(WIT_DIR, "step5_int.npz")
        u_s4 = EXPECTED_BOUNDS["step4"]
        prev_str = f"{u_s4.numerator}/{u_s4.denominator}"

        witness_cases = []

        # NC-1: Negative dual multiplier w_ind[0] = -1 (soundness violation)
        nc1 = os.path.join(work_dir, "nc1_neg_mult.npz")
        save_tampered_npz(step5_src, nc1, lambda d: d["w_ind"].__setitem__(0, -1))
        witness_cases.append(("NC-1 (negative dual multiplier w_ind[0]=-1)", nc1, prev_str, "step5", "edge"))

        # NC-2: Objective-kind swap (obj_kind='M_direct' placed in step5 'edge' slot)
        nc2 = os.path.join(work_dir, "nc2_obj_swap.npz")
        save_tampered_npz(step5_src, nc2, lambda d: d.__setitem__("obj_kind", np.array("M_direct")))
        witness_cases.append(("NC-2 (objective-kind swap M_direct in edge slot)", nc2, prev_str, "step5", "edge"))

        # NC-3: Circular rho_hi handoff (285718/1000000 < U(step4))
        nc3 = os.path.join(work_dir, "nc3_circular_rho.npz")
        def mut_rho(d):
            d["rho_hi_num"] = np.array(285718, dtype=np.int64)
            d["rho_hi_den"] = np.array(1000000, dtype=np.int64)
        save_tampered_npz(step5_src, nc3, mut_rho)
        witness_cases.append(("NC-3 (circular rho_hi handoff 285718/1000000 < U_step4)", nc3, prev_str, "step5", "edge"))

        # NC-4: Tampered cut name with out-of-range combinatorial bitmask
        nc4 = os.path.join(work_dir, "nc4_bad_cut_name.npz")
        def mut_cut_name(d):
            names = [str(x) for x in d["ind_names"].tolist()]
            names[0] = "exp_t4_m3_s99999999999"
            d["ind_names"] = np.array(names)
        save_tampered_npz(step5_src, nc4, mut_cut_name)
        witness_cases.append(("NC-4 (tampered cut name out-of-range bitmask)", nc4, prev_str, "step5", "edge"))

        # NC-5: Tampered cut denominator entry (ind_denoms[0] = 5041 != 5040)
        nc5 = os.path.join(work_dir, "nc5_bad_cut_denom.npz")
        save_tampered_npz(step5_src, nc5, lambda d: d["ind_denoms"].__setitem__(0, 5041))
        witness_cases.append(("NC-5 (tampered cut denominator entry 5041 != 5040)", nc5, prev_str, "step5", "edge"))

        # NC-6: Floating-point PSD Gram factor (L_0 cast to float64)
        nc6 = os.path.join(work_dir, "nc6_float_gram.npz")
        save_tampered_npz(step5_src, nc6, lambda d: d.__setitem__("L_0", d["L_0"].astype(np.float64)))
        witness_cases.append(("NC-6 (floating-point PSD factor L_0 float64)", nc6, prev_str, "step5", "edge"))

        passed = 0
        total = len(witness_cases) + 1
        for label, path, pstr, exp_nm, exp_obj in witness_cases:
            cmd = [
                sys.executable,
                os.path.abspath(__file__),
                "--single-witness", path,
                "--reuse-work-dir", work_dir,
                "--prev-bound", pstr,
                "--expected-name", exp_nm,
                "--expected-obj-kind", exp_obj,
                "--nthreads", str(nthreads),
            ]
            res = subprocess.run(cmd, capture_output=True, text=True)
            reason = (res.stderr.strip().splitlines()[-1] if res.stderr.strip() else res.stdout.strip())
            require(res.returncode != 0, f"Negative control {label} unexpectedly succeeded!")
            print(f"  [PASS REJECTED rc={res.returncode}] {label} -> {reason}", flush=True)
            passed += 1

        # NC-7: Tampered model table (corrupt model 0 in k4m_n7_data.bin -> inject K_4^{(3)-} & edge mismatch)
        nc7_dir = os.path.join(work_dir, "nc7_corrupt_table")
        os.makedirs(nc7_dir, exist_ok=True)
        shutil.copy2(os.path.join(work_dir, "k4m_n7_var2.bin"), os.path.join(nc7_dir, "k4m_n7_var2.bin"))
        with open(os.path.join(work_dir, "k4m_n7_data.bin"), "rb") as f:
            raw_tbl = bytearray(f.read())
        # Model 0 (empty 7-graph) sits at byte offset 4..11; set first 3 triples forming K_4^{(3)-} (bits 0,1,2 -> mask 7)
        struct.pack_into("<Q", raw_tbl, 4, 7)
        with open(os.path.join(nc7_dir, "k4m_n7_data.bin"), "wb") as f:
            f.write(raw_tbl)
        res7 = subprocess.run([bins["audit_models_and_tables"], nc7_dir, str(nthreads)], capture_output=True, text=True)
        reason7 = (res7.stderr.strip().splitlines()[-1] if res7.stderr.strip() else res7.stdout.strip())
        label7 = "NC-7 (corrupted k4m_n7_data.bin model injecting K4^-)"
        require(res7.returncode != 0, f"Negative control {label7} unexpectedly succeeded!")
        print(f"  [PASS REJECTED rc={res7.returncode}] {label7} -> {reason7}", flush=True)
        passed += 1

        print(f"=== ALL {passed}/{total} NEGATIVE CONTROLS REJECTED WITH NON-ZERO EXIT ({time.time() - T0:.1f}s) ===")
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


def run_full_replay(nthreads):
    T0 = time.time()
    work_dir = tempfile.mkdtemp(prefix="k4m_verify_")
    try:
        print(
            f"=== FROM-SCRATCH ZERO-FLOAT VERIFICATION IN {work_dir} "
            f"(threads={nthreads}, PYTHONOPTIMIZE={os.environ.get('PYTHONOPTIMIZE', '0')}, "
            f"CXXFLAGS={os.environ.get('CXXFLAGS', '')!r}) ===",
            flush=True,
        )
        # 1. Compile all 4 C++17 tools from raw source
        bins = compile_tools(work_dir)
        # 2. Regenerate all 8,157 models + 14 ord + 24 Deg-Stat + 4 Var2 tables from scratch
        run_cmd([bins["build_k4m_n7"], work_dir, str(nthreads)])
        run_cmd([bins["build_k4m_n7_var2"], work_dir, str(nthreads)])
        # 3. Run independent brute-force S_7 canonicalization, completeness, and table identity audit
        run_cmd([bins["audit_models_and_tables"], work_dir, str(nthreads)])
        # 4. Load freshly-generated tables
        tables = load_tables(work_dir)
        # 5. Replay entire zero-circularity chain in pure Python exact int/Fraction
        u_ind2 = verify_exact_witness(
            os.path.join(WIT_DIR, "ind2_oneshot_int.npz"),
            bins["compute_cuts_from_names"], work_dir, tables, None, nthreads,
            expected_name="ind2_oneshot", expected_obj_kind="edge",
        )
        u_s3 = verify_exact_witness(
            os.path.join(WIT_DIR, "step3_int.npz"),
            bins["compute_cuts_from_names"], work_dir, tables, u_ind2, nthreads,
            expected_name="step3", expected_obj_kind="edge",
        )
        u_s4 = verify_exact_witness(
            os.path.join(WIT_DIR, "step4_int.npz"),
            bins["compute_cuts_from_names"], work_dir, tables, u_s3, nthreads,
            expected_name="step4", expected_obj_kind="edge",
        )
        u_s5 = verify_exact_witness(
            os.path.join(WIT_DIR, "step5_int.npz"),
            bins["compute_cuts_from_names"], work_dir, tables, u_s4, nthreads,
            expected_name="step5", expected_obj_kind="edge",
        )
        u_mdir = verify_exact_witness(
            os.path.join(WIT_DIR, "Mdir_w0_n7_int.npz"),
            bins["compute_cuts_from_names"], work_dir, tables, u_s5, nthreads,
            expected_name="Mdir_w0_n7", expected_obj_kind="M_direct",
        )

        # Exact rational checks against all 5 certified theorems
        require(u_ind2 == EXPECTED_BOUNDS["ind2_oneshot"], f"ind2_oneshot mismatch: {u_ind2}")
        require(u_s3 == EXPECTED_BOUNDS["step3"], f"step3 mismatch: {u_s3}")
        require(u_s4 == EXPECTED_BOUNDS["step4"], f"step4 mismatch: {u_s4}")
        require(u_s5 == EXPECTED_BOUNDS["step5"], f"step5 mismatch: {u_s5}")
        require(u_mdir == EXPECTED_BOUNDS["Mdir_w0_n7"], f"Mdir_w0_n7 mismatch: {u_mdir}")

        # Exact comparisons against Lidicky-Volec (Oct 2026) 0.286504 = 286504 / 1000000
        lv_2026 = Fraction(286504, 1000000)
        two_sevenths = Fraction(2, 7)
        require(u_ind2 < lv_2026, "ind2_oneshot did not beat 0.286504")
        require(u_s5 < Fraction(28571831, 100000000), "step5 did not clear 28571831/10^8")

        gap_lv = lv_2026 - two_sevenths
        gap_ind2 = u_ind2 - two_sevenths
        gap_s5 = u_s5 - two_sevenths
        pct_closed = 100.0 * float((gap_lv - gap_s5) / gap_lv)

        print("\n" + "=" * 84)
        print(f"ALL 5 FROM-SCRATCH ZERO-FLOAT CERTIFICATES VERIFIED IN {time.time() - T0:.1f}s")
        print(
            f"  One-Shot (ind2_oneshot): {u_ind2.numerator}/{u_ind2.denominator} = {float(u_ind2):.12f} "
            f"({float(gap_lv / gap_ind2):.1f}x closer to 2/7 than 0.286504)"
        )
        print(
            f"  Step 5 Bound:            {u_s5.numerator}/{u_s5.denominator} = {float(u_s5):.12f} "
            f"({pct_closed:.2f}% / {float(gap_lv / gap_s5):.1f}x of remaining gap closed)"
        )
        print(
            f"  n=7 M_direct Bound:      {u_mdir.numerator}/{u_mdir.denominator} = {float(u_mdir):.12e}"
        )
        print("=" * 84)
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


def main():
    parser = argparse.ArgumentParser(description="Zero-float from-scratch verifier for pi(K_4^{(3)-}).")
    parser.add_argument("nthreads_pos", nargs="?", type=int, default=None, help="Number of worker threads")
    parser.add_argument("--nthreads", type=int, default=None, help="Number of worker threads")
    parser.add_argument("--negative-controls", action="store_true", help="Run 7 soundness negative-control tests")
    parser.add_argument("--single-witness", type=str, default=None, help=argparse.SUPPRESS)
    parser.add_argument("--reuse-work-dir", type=str, default=None, help=argparse.SUPPRESS)
    parser.add_argument("--prev-bound", type=str, default=None, help=argparse.SUPPRESS)
    parser.add_argument("--expected-name", type=str, default=None, help=argparse.SUPPRESS)
    parser.add_argument("--expected-obj-kind", type=str, default=None, help=argparse.SUPPRESS)
    args = parser.parse_args()

    nthreads = args.nthreads if args.nthreads is not None else (args.nthreads_pos if args.nthreads_pos is not None else 8)
    args.nthreads = max(1, nthreads)

    if args.single_witness:
        run_single_check_mode(args)
    elif args.negative_controls:
        run_negative_controls(args.nthreads)
    else:
        run_full_replay(args.nthreads)


if __name__ == "__main__":
    main()
