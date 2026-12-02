#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace std;

static void require_or_die(bool cond, const string& msg) {
    if (!cond) {
        cerr << "FATAL [audit_models_and_tables]: " << msg << "\n";
        exit(1);
    }
}

template <typename Func>
static void parallel_for(size_t count, int nthreads, size_t chunk, Func&& fn) {
    if (nthreads <= 1 || count <= chunk) {
        for (size_t i = 0; i < count; ++i) fn(i, 0);
        return;
    }
    int nt = min<int>(nthreads, (int)count);
    atomic<size_t> next_idx{0};
    vector<thread> workers;
    workers.reserve(nt);
    for (int tid = 0; tid < nt; ++tid) {
        workers.emplace_back([&, tid]() {
            while (true) {
                size_t start = next_idx.fetch_add(chunk, memory_order_relaxed);
                if (start >= count) break;
                size_t end = min(count, start + chunk);
                for (size_t i = start; i < end; ++i) fn(i, tid);
            }
        });
    }
    for (auto& w : workers) w.join();
}

// Independent auditor for k4m_n7_data.bin and k4m_n7_var2.bin:
// 1. Brute-force S_7 canonicalization of all 8,157 models -> zero duplicates, all K_4^{(3)-}-free, exact edge counts.
// 2. Exhaustive completeness: induce all 106 6-vertex models, enumerate all valid 1-vertex extensions (128,744),
//    and check via brute-force S_7 canonicalization that missing == 0.
// 3. Exact row-sum identity checks on Deg-Stat, all 14 ordinary types (s = 1, 3, 5), and all 4 Var2 cones.

static int tidx[8][8][8];

static uint64_t canon_bf(uint64_t mask, int n) {
    int edges[35][3], ne = 0;
    for (int c = 2; c < n; c++)
        for (int a = 0; a < c; a++)
            for (int b = a + 1; b < c; b++) {
                int id = tidx[a][b][c];
                if ((mask >> id) & 1ULL) {
                    edges[ne][0] = a; edges[ne][1] = b; edges[ne][2] = c; ne++;
                }
            }
    int p[8]; for (int i = 0; i < n; i++) p[i] = i;
    uint64_t best = UINT64_MAX;
    do {
        uint64_t m = 0;
        for (int e = 0; e < ne; e++)
            m |= (1ULL << tidx[p[edges[e][0]]][p[edges[e][1]]][p[edges[e][2]]]);
        if (m < best) best = m;
    } while (next_permutation(p, p + n));
    return best;
}

int main(int argc, char** argv) {
    string work_dir = (argc >= 2) ? string(argv[1]) : ".";
    int nthreads = (argc >= 3) ? max(1, atoi(argv[2])) : 4;

    int idx = 0;
    for (int c = 2; c < 7; c++)
        for (int a = 0; a < c; a++)
            for (int b = a + 1; b < c; b++) {
                tidx[a][b][c] = tidx[a][c][b] =
                tidx[b][a][c] = tidx[b][c][a] =
                tidx[c][a][b] = tidx[c][b][a] = idx++;
            }
    require_or_die(idx == 35, "Expected 35 triples on 7 vertices");

    ifstream in(work_dir + "/k4m_n7_data.bin", ios::binary);
    require_or_die(in.good(), "Failed to open k4m_n7_data.bin");
    int32_t N7 = 0;
    in.read((char*)&N7, 4);
    require_or_die(in.good() && N7 == 8157, "Expected N7 == 8157");
    vector<uint64_t> models7(N7); in.read((char*)models7.data(), 8LL * N7);
    vector<int32_t> edge_cnt(N7); in.read((char*)edge_cnt.data(), 4LL * N7);
    vector<double> pFF(N7);       in.read((char*)pFF.data(), 8LL * N7);
    require_or_die(in.good(), "Truncated header in k4m_n7_data.bin");

    // 1. Brute-force S_7 canonicalization, K_4^{(3)-}-freeness, and edge counts for all 8,157 models.
    vector<uint64_t> bf7(N7);
    atomic<int> bad_k4m{0}, bad_ec{0};
    parallel_for((size_t)N7, nthreads, 32, [&](size_t hh, int /*tid*/) {
        int h = (int)hh;
        uint64_t H = models7[h];
        if (__builtin_popcountll(H) != edge_cnt[h]) bad_ec.fetch_add(1, memory_order_relaxed);
        for (int a = 0; a < 7; a++)
            for (int b = a + 1; b < 7; b++)
                for (int c = b + 1; c < 7; c++)
                    for (int d = c + 1; d < 7; d++) {
                        int ec = (int)(((H >> tidx[a][b][c]) & 1ULL) +
                                       ((H >> tidx[a][b][d]) & 1ULL) +
                                       ((H >> tidx[a][c][d]) & 1ULL) +
                                       ((H >> tidx[b][c][d]) & 1ULL));
                        if (ec > 2) bad_k4m.fetch_add(1, memory_order_relaxed);
                    }
        bf7[h] = canon_bf(H, 7);
    });
    unordered_set<uint64_t> bf_set(bf7.begin(), bf7.end());
    cout << "[AUDIT 1] N7=" << N7 << " | brute-force S_7 unique=" << bf_set.size()
         << " | bad_k4m=" << bad_k4m.load() << " | bad_ec=" << bad_ec.load() << "\n";
    require_or_die((int)bf_set.size() == N7 && bad_k4m.load() == 0 && bad_ec.load() == 0,
                   "Audit 1 failed: duplicate model, K4^- violation, or edge count mismatch");

    // 2. Exhaustive completeness from all induced 6-vertex models back to n = 7.
    unordered_set<uint64_t> m6_set;
    for (int h = 0; h < N7; h++) {
        uint64_t H = models7[h];
        for (int skip = 0; skip < 7; skip++) {
            int v[6], k = 0; for (int i = 0; i < 7; i++) if (i != skip) v[k++] = i;
            uint64_t sub = 0; int ti = 0;
            for (int c = 2; c < 6; c++)
                for (int a = 0; a < c; a++)
                    for (int b = a + 1; b < c; b++) {
                        if ((H >> tidx[v[a]][v[b]][v[c]]) & 1ULL) sub |= (1ULL << ti);
                        ti++;
                    }
            m6_set.insert(canon_bf(sub, 6));
        }
    }
    cout << "[AUDIT 2] Induced n=6 models from models7: " << m6_set.size() << " (expected 106)\n";
    require_or_die(m6_set.size() == 106, "Expected exactly 106 induced n=6 models");

    vector<uint64_t> m6_vec(m6_set.begin(), m6_set.end());
    vector<unordered_set<uint64_t>> tsets(nthreads);
    int new_pairs[15][2], np = 0;
    for (int a = 0; a < 6; a++)
        for (int b = a + 1; b < 6; b++) { new_pairs[np][0] = a; new_pairs[np][1] = b; np++; }
    int pid[6][6];
    for (int i = 0; i < 15; i++) pid[new_pairs[i][0]][new_pairs[i][1]] = pid[new_pairs[i][1]][new_pairs[i][0]] = i;
    struct Q6 { int old_t, b0, b1, b2; };
    vector<Q6> q6;
    for (int a = 0; a < 6; a++)
        for (int b = a + 1; b < 6; b++)
            for (int c = b + 1; c < 6; c++)
                q6.push_back({tidx[a][b][c], pid[a][b], pid[a][c], pid[b][c]});

    parallel_for(m6_vec.size(), nthreads, 1, [&](size_t idx6, int tid) {
        uint64_t base = m6_vec[idx6];
        for (uint32_t ext = 0; ext < (1U << 15); ext++) {
            bool ok = true;
            for (const auto& q : q6) {
                int ec = (int)(((base >> q.old_t) & 1ULL) +
                               ((ext >> q.b0) & 1U) +
                               ((ext >> q.b1) & 1U) +
                               ((ext >> q.b2) & 1U));
                if (ec > 2) { ok = false; break; }
            }
            if (ok) {
                uint64_t full = base | ((uint64_t)ext << 20);
                tsets[tid].insert(full);
            }
        }
    });
    size_t tot_valid_ext = 0;
    for (const auto& ts : tsets) tot_valid_ext += ts.size();
    cout << "[AUDIT 2b] Total valid (m6 + ext) pairs across all 106 n=6 models = " << tot_valid_ext << "\n";
    vector<uint64_t> all_ext;
    all_ext.reserve(tot_valid_ext);
    for (const auto& ts : tsets) for (uint64_t x : ts) all_ext.push_back(x);
    atomic<int> missing{0};
    parallel_for(all_ext.size(), nthreads, 64, [&](size_t i, int /*tid*/) {
        if (bf_set.find(canon_bf(all_ext[i], 7)) == bf_set.end())
            missing.fetch_add(1, memory_order_relaxed);
    });
    cout << "[AUDIT 2c] Exhaustive brute-force S_7 completeness check over all " << all_ext.size()
         << " extensions: missing_from_models7 = " << missing.load() << "\n";
    require_or_die(missing.load() == 0, "Audit 2c failed: missing valid n=7 model(s)");

    // 3. Audit Deg-Stat exact row-sum identities across all 8,157 models.
    int32_t NF15 = 0;
    in.read((char*)&NF15, 4);
    require_or_die(in.good() && NF15 == 24, "Expected NF15 == 24");
    in.seekg(8LL * NF15, ios::cur);
    vector<int32_t> degF(NF15 * N7), flatF(NF15 * N7);
    in.read((char*)degF.data(), 4LL * NF15 * N7);
    in.read((char*)flatF.data(), 4LL * NF15 * N7);
    require_or_die(in.good(), "Truncated Deg-Stat tables");
    for (int h = 0; h < N7; h++) {
        int sf = 0, sd = 0;
        for (int f = 0; f < NF15; f++) { sf += flatF[f * N7 + h]; sd += degF[f * N7 + h]; }
        require_or_die(sf == 105 && sd == 3 * edge_cnt[h], "Deg-Stat sum identity mismatch");
    }
    cout << "[AUDIT 3] Deg-Stat sum identities PASSED on all 8,157 models.\n";

    // 4. Audit all 14 ordinary types (s = 1, 3, 5) exact partition-of-unity sum identities.
    int32_t NT = 0;
    in.read((char*)&NT, 4);
    require_or_die(in.good() && NT == 14, "Expected NT == 14");
    vector<int64_t> sum_s3(N7, 0), sum_s5(N7, 0);
    for (int ti = 0; ti < NT; ti++) {
        int32_t s = 0, k = 0, denom = 0, nf = 0, naut = 0, nnz = 0;
        uint64_t tmask = 0;
        in.read((char*)&s, 4); in.read((char*)&k, 4); in.read((char*)&denom, 4);
        in.read((char*)&tmask, 8); in.read((char*)&nf, 4);
        in.seekg(8LL * nf, ios::cur);
        in.read((char*)&naut, 4);
        in.seekg(4LL * naut * nf, ios::cur);
        in.read((char*)&nnz, 4);
        require_or_die(in.good() && naut > 0, "Truncated ordinary type header");
        vector<int64_t> sum_h(N7, 0);
        for (int e = 0; e < nnz; e++) {
            int32_t a[4];
            in.read((char*)a, 16);
            require_or_die(in.good(), "Truncated ordinary type entry");
            require_or_die(a[0] >= 0 && a[0] < N7 && a[1] >= 0 && a[1] < nf &&
                           a[2] >= a[1] && a[2] < nf && a[3] > 0,
                           "Out-of-range ordinary type entry");
            sum_h[a[0]] += (a[1] == a[2] ? 1LL : 2LL) * (int64_t)a[3];
        }
        if (s == 1) {
            require_or_die(denom == 140, "Unexpected denom for s=1");
            for (int h = 0; h < N7; h++)
                require_or_die(sum_h[h] == 140, "s=1 row sum != 140");
        } else if (s == 3) {
            require_or_die(denom == 1260 && (6 % naut == 0), "Unexpected denom/Aut for s=3");
            int64_t mult = 6 / naut;
            for (int h = 0; h < N7; h++) sum_s3[h] += mult * sum_h[h];
        } else if (s == 5) {
            require_or_die(denom == 5040 && (120 % naut == 0), "Unexpected denom/Aut for s=5");
            int64_t mult = 120 / naut;
            for (int h = 0; h < N7; h++) sum_s5[h] += mult * sum_h[h];
        } else {
            require_or_die(false, "Unexpected type size s");
        }
        double s_ff = 0.0;
        for (int h = 0; h < N7; h++) s_ff += pFF[h] * (double)sum_h[h] / (double)denom;
        cout << "  ord type " << ti << " (s=" << s << ", nf=" << nf << ", |Aut|=" << naut
             << ", denom=" << denom << "): E_FF[1_sigma]=" << s_ff << "\n";
    }
    in.close();
    for (int h = 0; h < N7; h++) {
        require_or_die(sum_s3[h] == 1260, "s=3 weighted partition-of-unity sum != 1260");
        require_or_die(sum_s5[h] == 5040, "s=5 weighted partition-of-unity sum != 5040");
    }
    cout << "[AUDIT 4] All 14 ordinary types (s=1, 3, 5) partition-of-unity identities PASSED.\n";

    // 5. Audit all 4 Var2 cones exact partition-of-unity & edge-count sum identities.
    ifstream vin(work_dir + "/k4m_n7_var2.bin", ios::binary);
    require_or_die(vin.good(), "Failed to open k4m_n7_var2.bin");
    int32_t NV = 0;
    vin.read((char*)&NV, 4);
    require_or_die(vin.good() && NV == 4, "Expected NV == 4");
    vector<int64_t> tot_t4_M(N7, 0), tot_t4_C(N7, 0);
    for (int vi = 0; vi < NV; vi++) {
        int32_t nf = 0, denom = 0, naut = 0, nM = 0, nC = 0;
        vin.read((char*)&nf, 4); vin.read((char*)&denom, 4); vin.read((char*)&naut, 4);
        vin.seekg(4LL * naut * nf, ios::cur);
        vin.read((char*)&nM, 4);
        require_or_die(vin.good() && denom == 5040 && naut > 0, "Invalid Var2 cone header");
        vector<int64_t> sM(N7, 0), sC(N7, 0);
        for (int e = 0; e < nM; e++) {
            int32_t a[4]; vin.read((char*)a, 16);
            require_or_die(vin.good(), "Truncated Var2 M entry");
            require_or_die(a[0] >= 0 && a[0] < N7 && a[1] >= 0 && a[1] < nf &&
                           a[2] >= a[1] && a[2] < nf && a[3] > 0,
                           "Out-of-range Var2 M entry");
            sM[a[0]] += (a[1] == a[2] ? 1LL : 2LL) * (int64_t)a[3];
        }
        vin.read((char*)&nC, 4);
        require_or_die(vin.good(), "Truncated Var2 C count");
        for (int e = 0; e < nC; e++) {
            int32_t a[4]; vin.read((char*)a, 16);
            require_or_die(vin.good(), "Truncated Var2 C entry");
            require_or_die(a[0] >= 0 && a[0] < N7 && a[1] >= 0 && a[1] < nf &&
                           a[2] >= a[1] && a[2] < nf && a[3] > 0,
                           "Out-of-range Var2 C entry");
            sC[a[0]] += (a[1] == a[2] ? 1LL : 2LL) * (int64_t)a[3];
        }
        if (vi < 3) {
            require_or_die(24 % naut == 0, "Unexpected |Aut| in t=4 Var2 cone");
            int64_t mult = 24 / naut;
            for (int h = 0; h < N7; h++) {
                tot_t4_M[h] += mult * sM[h];
                tot_t4_C[h] += mult * sC[h];
            }
        } else {
            for (int h = 0; h < N7; h++) {
                require_or_die(sM[h] == 5040, "Var2 t=2 sM != 5040");
                require_or_die(sC[h] == 144LL * edge_cnt[h], "Var2 t=2 sC != 144*edge_cnt");
            }
        }
        double fM = 0.0, fC = 0.0;
        for (int h = 0; h < N7; h++) {
            fM += pFF[h] * (double)sM[h] / (double)denom;
            fC += pFF[h] * (double)sC[h] / (double)denom;
        }
        cout << "  Var2 cone " << vi << " (nf=" << nf << ", |Aut|=" << naut
             << "): E_FF[M]=" << fM << " E_FF[C]=" << fC
             << " ratio=" << (fC / fM) << " (2/7=" << (2.0 / 7.0) << ")\n";
    }
    vin.close();
    for (int h = 0; h < N7; h++) {
        require_or_die(tot_t4_M[h] == 5040, "Var2 t=4 combined sM != 5040");
        require_or_die(tot_t4_C[h] == 144LL * edge_cnt[h], "Var2 t=4 combined sC != 144*edge_cnt");
    }
    cout << "[AUDIT 5] All 4 Var2 cones exact partition-of-unity & edge-count identities PASSED.\n";
    cout << "[ALL MODEL AND TABLE AUDITS PASSED]\n";
    return 0;
}
