# Exact-Rational Flag-Algebra Upper Bound: $\pi(K_4^{(3)-}) \le 0.285718305312$

**Author:** Brian Daley (Egra, `brian@egra.ai`)

This self-contained package reproduces and verifies from scratch—from raw C++17 source with **zero trusted precomputed tables** and **zero floating-point arithmetic in the proof**—the sharpest known exact-rational upper bound on the Turán density $\pi(K_4^{(3)-})$ using only $n = 7$ vertices ($8{,}157$ models):

$$\frac{2}{7} = 0.285714285714\ldots \;\le\; \pi(K_4^{(3)-}) \;\le\; \frac{250003517147207803897}{875000000000000000000} = 0.285718305311\ldots < 0.285718305312.$$

Relative to the standing October 2026 bound $\pi(K_4^{(3)-}) \le 0.286504$ of Lidický and Volec (*Solving Large SDPs from Flag Algebra Problems*, `arXiv:2610.33850`, using all $9{,}895{,}719$ admissible $8$-vertex models), this $7$-vertex exact-rational chain closes **99.49% (`196.5×`)** of the remaining gap to Frankl and Füredi's lower bound $2/7$.

> **Important Scope Note:** This package establishes the sharpest known exact-rational upper bound on $\pi(K_4^{(3)-})$ (`0.285718305311... < 0.285718305312`). It does **not** resolve the conjecture $\pi(K_4^{(3)-}) = 2/7$, which remains open.

---

## Literature Context and Verified Bounds

Building on Razborov's differential method for flag algebras and the recent exact $7$-vertex differential-method framework of Jeong, Park, Im, Lee, and Yang (`arXiv:2609.27495`, September 2026) for $K_4^{(3)}$, we augment the $n = 7$ flag algebra ($8{,}157$ models) with second-order weighted-blowup PSD cones (`Var2`) and explicit induced-subgraph / degree-weighted blowup cuts (`IndSub7`).

| Result / Certificate | Order $n$ (Models) | Upper Bound on $\pi(K_4^{(3)-})$ | Gap to $2/7$ | Gap Ratio vs. $0.286504$ |
| :--- | :---: | :--- | :---: | :---: |
| Frankl–Füredi (1984) lower bound | $H_6^\infty$ | $\ge 2/7 = 0.285714285714\ldots$ | — | — |
| Razborov (2010) | $n = 6$ ($106$) | $0.2978$ | $1.209 \times 10^{-2}$ | $0.07\times$ |
| Baber–Talbot (2011) | $n = 7$ ($8{,}157$) | $0.2871$ | $1.386 \times 10^{-3}$ | $0.57\times$ |
| Falgas-Ravry–Vaughan (2013) | $n = 7$ ($8{,}157$) | $0.286889$ | $1.175 \times 10^{-3}$ | $0.67\times$ |
| Lidický–Volec (Oct 2026, `arXiv:2610.33850`) | $n = 8$ ($9{,}895{,}719$) | $0.286504$ | $7.897 \times 10^{-4}$ | $1.0\times$ |
| **This work: `ind2_oneshot`** (elementary one-shot; zero input bound, zero `Var2`, zero `Deg-Stat`) | $n = 7$ ($8{,}157$) | $\frac{360049284528491165}{1259995709041511544} = 0.285754373562\ldots$ | $4.009 \times 10^{-5}$ | **`19.7×`** |
| **This work: `step3`** ($\rho_{\mathrm{hi}} = 142889/500000$) | $n = 7$ ($8{,}157$) | $\frac{700028211768172339957803}{2450000000000000000000000} = 0.285725800721\ldots$ | $1.152 \times 10^{-5}$ | `68.6×` |
| **This work: `step4`** ($\rho_{\mathrm{hi}} = 142863/500000$) | $n = 7$ ($8{,}157$) | $\frac{630010695600100355829233}{2205000000000000000000000} = 0.285719136326\ldots$ | $4.851 \times 10^{-6}$ | `162.8×` |
| **This work: `step5`** ($\rho_{\mathrm{hi}} = 7143/25000$) | $n = 7$ ($8{,}157$) | $\frac{250003517147207803897}{875000000000000000000} = 0.285718305311\ldots$ | $4.020 \times 10^{-6}$ | **`196.5×` (`99.49%`)** |

### Bonus $n = 7$ Structural Stability Bound (`Mdir_w0_n7`)

Feeding the certified `step5` upper bound $\rho_{\mathrm{hi}} = 28571831/10^8 > U_{\mathrm{step5}}$ into the same $n = 7$ verifier certifies, for every limit $\phi$ of finite extremal $K_4^{(3)-}$-free $3$-graphs:

$$M_{\mathrm{direct}}(\phi) \;:=\; \frac{5}{36} B(\phi) + \frac{2}{9} B_{13,14}(\phi) + \frac{1}{27} p_\phi(F_9) \;\le\; \frac{10718422350908888759389}{1470000000000000000000000000} = 7.291443\ldots \times 10^{-6} < 7.291444 \times 10^{-6}.$$

Here $B(\phi)$ (resp. $B_{13,14}(\phi)$) denotes the density of $7$-vertex models having $< 15$ edges (resp. $13$ or $14$ edges) weighted by the fraction of vertex deletions isomorphic to $H_6$, and $F_9$ is the unique $9$-edge $6$-graph obtained by deleting one edge from $H_6$.

---

## Quick Start: One-Command From-Scratch Verification

Requirements: a C++17 compiler (`g++` or `clang++` with `-pthread`) and Python 3 with `numpy`.

```bash
# Full zero-float from-scratch verification (~26s on 12 cores),
# explicitly tested under BOTH -DNDEBUG and PYTHONOPTIMIZE=1:
CXXFLAGS="-DNDEBUG" PYTHONOPTIMIZE=1 python3 verify_from_scratch.py 12

# Run all 7 soundness and input-validation negative-control self-tests (must all fail with non-zero exit):
CXXFLAGS="-DNDEBUG" PYTHONOPTIMIZE=1 python3 verify_from_scratch.py --negative-controls 12

# Verify SHA-256 integrity of every file in this repository:
shasum -a 256 -c SHA256SUMS.txt
```

---

## Repository Structure

```text
.
├── README.md                           # This guide
├── LICENSE                             # MIT License
├── verify_from_scratch.py              # Zero-float from-scratch verifier + 7 soundness/input-validation controls
├── src/
│   ├── build_k4m_n7.cpp                # Enumerates all 8,157 models, 14 ord types, 24 Deg-Stat tables
│   ├── build_k4m_n7_var2.cpp           # Builds all 4 2nd-order weighted-blowup (Var2) PSD cones
│   ├── audit_models_and_tables.cpp     # Independent brute-force S_7 audit + exhaustive completeness check
│   └── compute_cuts_from_names.cpp     # Recomputes every IndSub7 cut (M, E) directly from its bitmask name
├── witnesses/
│   ├── ind2_oneshot_int.npz            # Elementary one-shot witness (zero input bound, zero Var2/Deg-Stat)
│   ├── step3_int.npz                   # Monotone chain Step 3 exact integer witness
│   ├── step4_int.npz                   # Monotone chain Step 4 exact integer witness
│   ├── step5_int.npz                   # Monotone chain Step 5 exact integer witness (0.285718305311...)
│   └── Mdir_w0_n7_int.npz              # Bonus n = 7 M_direct stability exact integer witness
├── lean/
│   └── TuranK4Minus2026.lean           # Auxiliary exact-rational & algebraic chain lemmas (Lean 4.35.0)
├── paper/
│   ├── main.tex                        # Complete LaTeX paper
│   └── main.pdf                        # Compiled PDF
└── SHA256SUMS.txt                      # SHA-256 checksums for all repository files
```

---

## What `verify_from_scratch.py` Independently Verifies

1. **Zero `assert`-only checks:** Every check in C++ and Python uses explicit runtime error handling (`require_or_die` / `raise RuntimeError`), so verification cannot be silently stripped by `-DNDEBUG` or `PYTHONOPTIMIZE=1`.
2. **Fresh compilation and generation from raw source:** Compiles all four C++17 tools in `src/` into a clean temporary directory (honoring `CXX` and `CXXFLAGS`), enumerates all $8{,}157$ unlabeled $K_4^{(3)-}$-free $7$-vertex $3$-graphs, and computes all $14$ ordinary flag-algebra product tensors, all $24$ $1$-labeled $5$-vertex `Deg-Stat` tables, and all $4$ `Var2` cones from scratch.
3. **Independent brute-force model and table audit (`audit_models_and_tables.cpp`):**
   - Canonicalizes all $8{,}157$ models by brute-force $S_7$ permutation search ($8{,}157$ distinct, $0$ duplicates), verifies $K_4^{(3)-}$-freeness on every $4$-subset and exact edge counts.
   - Induces all $106$ $6$-vertex models, enumerates all $128{,}744$ valid $1$-vertex extensions to $n = 7$, and verifies by brute-force $S_7$ canonicalization that `missing = 0`.
   - Verifies exact partition-of-unity and edge-count sum identities on `Deg-Stat`, all $14$ ordinary flag types ($s \in \{1, 3, 5\}$), and all $4$ `Var2` cones across all $8{,}157$ models.
4. **Fresh explicit-name cut computation (`compute_cuts_from_names.cpp`):** Strictly parses every cut name (`t1_ext1_deg`, `t1_ext1_1mdeg`, `t3_m<tm>_s<mask>`, `t4_m<tm>_s<mask>`) and recomputes exact integer `(M[h], E[h])` vectors directly from raw $7$-vertex graphs.
5. **100% pure-Python exact arbitrary-precision arithmetic:** Explicitly pins each witness slot's `name` and `obj_kind` (`"edge"` for `ind2_oneshot`, `step3`, `step4`, `step5`; `"M_direct"` for `Mdir_w0_n7`), checks integer dtypes, Gram block dimensions, multiplier nonnegativity, and strict zero-circularity handoffs $U_{k-1} < \rho_{\mathrm{hi}}^{(k)}$, forms $Q_b = L_b L_b^T$ in Python arbitrary-precision `int` (positive semidefinite by construction—zero floating-point eigenvalue checks), and evaluates exact `Fraction` upper bounds across all $8{,}157$ models. (An auxiliary Frankl–Füredi $H_6^\infty$ expectation check is also run as an independent lower-bound sanity litmus test and does not enter the upper-bound proof.)
6. **7 Soundness and Input-Validation Negative Controls (`--negative-controls`):** Each test injects a soundness or input-validation tamper (without relying on expected-value mismatch) and verifies non-zero rejection (`rc = 1`):
   - `NC-1`: Negative dual multiplier (`w_ind[0] = -1`) — rejected (`rc = 1`).
   - `NC-2`: Objective-kind swap (`obj_kind = "M_direct"` substituted into the `step5` `"edge"` slot) — rejected (`rc = 1`).
   - `NC-3`: Circular `rho_hi` handoff (`285718/1000000 < U(step4)`) — rejected (`rc = 1`).
   - `NC-4`: Tampered cut name with out-of-range bitmask — rejected (`rc = 1`).
   - `NC-5`: Tampered cut denominator entry (`5041 != 5040`) — rejected (`rc = 1`).
   - `NC-6`: Floating-point PSD Gram factor (`L_0` cast to `float64`) — rejected (`rc = 1`).
   - `NC-7`: Corrupted `k4m_n7_data.bin` injecting a $K_4^{(3)-}$ edge bit into model 0 — rejected by `audit_models_and_tables` (`rc = 1`).

---

## Auxiliary Lean 4 Companion (`lean/TuranK4Minus2026.lean`)

`lean/TuranK4Minus2026.lean` contains **21 auxiliary exact-rational, algebraic, and combinatorial lemmas** verified in standalone core Lean 4.35.0 with zero `sorry`, zero `native_decide`, zero custom axioms, and no external Mathlib dependency:

- Combinatorics of $H_6$ (`T1`–`T7`): symmetry, $60$ ordered edges, $K_4^{(3)-}$-freeness, uniform pair codegree $2$, recursive density $2/7$, strict negative-definiteness of the scaled $H_6^\infty$ codegree quadratic form (computed directly from `H6_pair_codeg`) on the mean-zero hyperplane (`T6`), and part-5 identification by `t4_m3_s32768` (`T7`).
- Universal preservation and averaging (`T8`–`T10`): universal preservation of $K_4^{(3)-}$-freeness under arbitrary vertex-cloning blowups (`T8`) and induced subhypergraphs (`T9`), plus the algebraic averaging step (`T10`) converting degree spread $d_{\max} - d_{\min} \le n - 2$ into mean-degree deviation $|n d(v) - \sum d| \le n(n - 2)$ (the cloning swap itself is proved in Proposition 3.2 of `paper/main.tex`, not inside Lean).
- Algebraic soundness (`T11`–`T16`): `Var2` centering/monotonicity (`T11`), `IndSub` monotonicity (`T12`), integer SOS nonnegativity (`T13`), one-shot ratio bounding (`T14`), order-transitivity composition of monotone rational handoffs (`T15`), and stability certificate bounding (`T16`).
- Exact cleared-denominator rational handoff and gap-reduction inequalities (`T17`–`T21`) for all five verified certificates against Lidický–Volec (`0.286504`).

**Honest scope statement:** Lean 4 verifies these auxiliary combinatorial, algebraic, and rational-arithmetic lemmas only. The full $8{,}157$-model flag-algebra enumeration, multiplication tables, cut evaluations, and pointwise certificate checks are verified from scratch by `verify_from_scratch.py` and `src/`, not inside Lean.
