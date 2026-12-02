#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static void require_or_die(bool cond, const string& msg) {
    if (!cond) {
        cerr << "FATAL [build_k4m_n7]: " << msg << "\n";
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

// Exact 3-uniform hypergraph environment for n <= 7 (C(7,3) = 35 bits).
struct HyperEnv {
    int n, num_triples;
    vector<array<int, 3>> triples;
    int tidx[8][8][8];
    vector<int> new_triples;
    struct ExtQuad { int old_t, nt0, nt1, nt2; };
    vector<ExtQuad> ext_quads;

    explicit HyperEnv(int n_) : n(n_) {
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                for (int k = 0; k < 8; k++)
                    tidx[i][j][k] = -1;
        for (int c = 2; c < n; c++)
            for (int a = 0; a < c; a++)
                for (int b = a + 1; b < c; b++) {
                    int idx = (int)triples.size();
                    triples.push_back({a, b, c});
                    tidx[a][b][c] = tidx[a][c][b] =
                    tidx[b][a][c] = tidx[b][c][a] =
                    tidx[c][a][b] = tidx[c][b][a] = idx;
                }
        num_triples = (int)triples.size();
        for (int i = 0; i < num_triples; i++)
            if (triples[i][2] == n - 1) new_triples.push_back(i);
        int base_new = num_triples - (int)new_triples.size();
        for (int a = 0; a < n - 1; a++)
            for (int b = a + 1; b < n - 1; b++)
                for (int c = b + 1; c < n - 1; c++) {
                    ext_quads.push_back({
                        tidx[a][b][c],
                        tidx[a][b][n - 1] - base_new,
                        tidx[a][c][n - 1] - base_new,
                        tidx[b][c][n - 1] - base_new
                    });
                }
    }

    // Canonical form fixing the first `fixed` vertices (0..fixed-1) and permuting fixed..n-1.
    uint64_t canonical_fixed(uint64_t mask, int fixed) const {
        if (mask == 0) return 0;
        int deg[8] = {0};
        int edges[64][3], ne = 0;
        for (int t = 0; t < num_triples; t++) {
            if ((mask >> t) & 1ULL) {
                int a = triples[t][0], b = triples[t][1], c = triples[t][2];
                deg[a]++; deg[b]++; deg[c]++;
                edges[ne][0] = a; edges[ne][1] = b; edges[ne][2] = c;
                ne++;
            }
        }
        uint64_t inv[8] = {0};
        for (int v = fixed; v < n; v++) inv[v] = (uint64_t)deg[v] << 48;
        for (int e = 0; e < ne; e++) {
            int a = edges[e][0], b = edges[e][1], c = edges[e][2];
            auto add_inv = [&](int u, int x, int y) {
                if (u < fixed) return;
                uint64_t vx = (x < fixed) ? (1000ULL + x) : (uint64_t)deg[x];
                uint64_t vy = (y < fixed) ? (1000ULL + y) : (uint64_t)deg[y];
                if (vx > vy) swap(vx, vy);
                inv[u] += (vx * 2053ULL + vy * 131ULL + 7ULL);
            };
            add_inv(a, b, c);
            add_inv(b, a, c);
            add_inv(c, a, b);
        }
        int order[8];
        for (int i = fixed; i < n; i++) order[i] = i;
        sort(order + fixed, order + n, [&](int u, int v) { return inv[u] < inv[v]; });

        pair<int, int> blocks[8];
        int nb = 0, s = fixed;
        while (s < n) {
            int e = s + 1;
            while (e < n && inv[order[e]] == inv[order[s]]) e++;
            blocks[nb++] = {s, e};
            s = e;
        }
        uint64_t best = UINT64_MAX;
        int perm[8];
        for (int i = 0; i < fixed; i++) perm[i] = i;
        auto dfs = [&](auto&& self, int bi) -> void {
            if (bi == nb) {
                uint64_t m = 0;
                for (int e = 0; e < ne; e++)
                    m |= (1ULL << tidx[perm[edges[e][0]]][perm[edges[e][1]]][perm[edges[e][2]]]);
                if (m < best) best = m;
                return;
            }
            int l = blocks[bi].first, r = blocks[bi].second;
            int local[8], len = r - l;
            for (int i = 0; i < len; i++) local[i] = order[l + i];
            sort(local, local + len);
            do {
                for (int i = 0; i < len; i++) perm[local[i]] = l + i;
                self(self, bi + 1);
            } while (next_permutation(local, local + len));
        };
        dfs(dfs, 0);
        return best;
    }

    // Brute-force canonicalizer for self-test verification.
    uint64_t canonical_bruteforce(uint64_t mask, int fixed) const {
        int edges[64][3], ne = 0;
        for (int t = 0; t < num_triples; t++) {
            if ((mask >> t) & 1ULL) {
                edges[ne][0] = triples[t][0];
                edges[ne][1] = triples[t][1];
                edges[ne][2] = triples[t][2];
                ne++;
            }
        }
        int perm[8];
        for (int i = 0; i < n; i++) perm[i] = i;
        uint64_t best = UINT64_MAX;
        do {
            uint64_t m = 0;
            for (int e = 0; e < ne; e++)
                m |= (1ULL << tidx[perm[edges[e][0]]][perm[edges[e][1]]][perm[edges[e][2]]]);
            if (m < best) best = m;
        } while (next_permutation(perm + fixed, perm + n));
        return best;
    }

    uint64_t induce(uint64_t mask, const int* verts, int /*k*/, const HyperEnv& sub_env) const {
        uint64_t res = 0;
        for (int t = 0; t < sub_env.num_triples; t++) {
            int a = verts[sub_env.triples[t][0]];
            int b = verts[sub_env.triples[t][1]];
            int c = verts[sub_env.triples[t][2]];
            if ((mask >> tidx[a][b][c]) & 1ULL) res |= (1ULL << t);
        }
        return res;
    }

    uint64_t relabel(uint64_t mask, const int* perm) const {
        uint64_t res = 0;
        for (int t = 0; t < num_triples; t++) {
            if ((mask >> t) & 1ULL) {
                int a = perm[triples[t][0]];
                int b = perm[triples[t][1]];
                int c = perm[triples[t][2]];
                res |= (1ULL << tidx[a][b][c]);
            }
        }
        return res;
    }
};

static vector<uint64_t> extend_models(const vector<uint64_t>& prev_models, int n, int max_quad_edges, int nthreads) {
    HyperEnv env(n);
    int k = (int)env.new_triples.size();
    int base_new = env.num_triples - k;
    vector<vector<int>> quads_using_bit(k);
    for (int qi = 0; qi < (int)env.ext_quads.size(); qi++) {
        quads_using_bit[env.ext_quads[qi].nt0].push_back(qi);
        quads_using_bit[env.ext_quads[qi].nt1].push_back(qi);
        quads_using_bit[env.ext_quads[qi].nt2].push_back(qi);
    }
    int nt = max(1, nthreads);
    vector<unordered_set<uint64_t>> thread_sets(nt);
    parallel_for(prev_models.size(), nt, 1, [&](size_t idx, int tid) {
        uint64_t base = prev_models[idx];
        int qcnt[64];
        int nq = (int)env.ext_quads.size();
        for (int qi = 0; qi < nq; qi++)
            qcnt[qi] = (int)((base >> env.ext_quads[qi].old_t) & 1ULL);
        uint32_t cur = 0;
        auto bt = [&](auto&& self, int bit) -> void {
            if (bit == k) {
                uint64_t full = base | ((uint64_t)cur << base_new);
                thread_sets[tid].insert(env.canonical_fixed(full, 0));
                return;
            }
            self(self, bit + 1);
            bool ok = true;
            for (int qi : quads_using_bit[bit]) {
                if (qcnt[qi] + 1 > max_quad_edges) { ok = false; break; }
            }
            if (ok) {
                for (int qi : quads_using_bit[bit]) qcnt[qi]++;
                cur |= (1U << bit);
                self(self, bit + 1);
                cur &= ~(1U << bit);
                for (int qi : quads_using_bit[bit]) qcnt[qi]--;
            }
        };
        bt(bt, 0);
    });
    unordered_set<uint64_t> merged;
    for (const auto& ts : thread_sets)
        for (uint64_t x : ts) merged.insert(x);
    vector<uint64_t> res(merged.begin(), merged.end());
    sort(res.begin(), res.end());
    return res;
}

int main(int argc, char** argv) {
    string work_dir = (argc >= 2) ? string(argv[1]) : ".";
    int nthreads = (argc >= 3) ? max(1, atoi(argv[2])) : 4;
    auto T0 = chrono::steady_clock::now();

    // 1. Enumerate all unlabeled K_4^{(3)-}-free 3-graphs for n = 3..7.
    vector<vector<uint64_t>> models(8);
    models[1] = {0};
    models[2] = {0};
    models[3] = {0, 1};
    for (int n = 4; n <= 7; n++) models[n] = extend_models(models[n - 1], n, 2, nthreads);
    for (int n = 3; n <= 7; n++)
        cout << "M_" << n << " (K4^- free): " << models[n].size() << " models\n";

    require_or_die(models[6].size() == 106, "Expected 106 models at n=6");
    require_or_die(models[7].size() == 8157, "Expected 8157 models at n=7");

    // Self-test canonicalizer against brute-force S_6 on all 106 models at n = 6.
    {
        HyperEnv env6(6);
        unordered_set<uint64_t> bf_set;
        for (uint64_t m : models[6]) bf_set.insert(env6.canonical_bruteforce(m, 0));
        require_or_die(bf_set.size() == models[6].size(), "n=6 brute-force canonicalization mismatch");
        cout << "SELF-TEST PASSED: All 106 n=6 models verified pairwise non-isomorphic vs brute-force S_6.\n";
    }

    HyperEnv env7(7);
    int N7 = (int)models[7].size();
    vector<int> edge_cnt(N7);
    for (int h = 0; h < N7; h++) edge_cnt[h] = __builtin_popcountll(models[7][h]);

    // 2. Build all 1-labeled 5-vertex flags for degree stationarity [[(deg(1) - rho) * F]]_0.
    HyperEnv env5(5);
    vector<uint64_t> flags1_5;
    {
        unordered_set<uint64_t> fset;
        for (uint64_t m : models[5]) {
            for (int v = 0; v < 5; v++) {
                int perm[8] = {0, 1, 2, 3, 4, 5, 6, 7};
                swap(perm[0], perm[v]);
                uint64_t rm = env5.relabel(m, perm);
                fset.insert(env5.canonical_fixed(rm, 1));
            }
        }
        flags1_5.assign(fset.begin(), fset.end());
        sort(flags1_5.begin(), flags1_5.end());
    }
    int NF15 = (int)flags1_5.size();
    require_or_die(NF15 == 24, "Expected 24 1-labeled 5-vertex flags");
    unordered_map<uint64_t, int> f15_id;
    for (int i = 0; i < NF15; i++) f15_id[flags1_5[i]] = i;
    cout << "1-labeled flags of size 5 (degree-stationarity basis): " << NF15 << "\n";

    vector<vector<int>> degF(NF15, vector<int>(N7, 0));
    vector<vector<int>> flatF(NF15, vector<int>(N7, 0));
    atomic<int> bad_degstat{0};
    parallel_for((size_t)N7, nthreads, 32, [&](size_t hh, int /*tid*/) {
        int h = (int)hh;
        uint64_t H = models[7][h];
        for (int v = 0; v < 7; v++) {
            int rem[6], ri = 0;
            for (int u = 0; u < 7; u++) if (u != v) rem[ri++] = u;
            for (int i = 0; i < 6; i++)
                for (int j = i + 1; j < 6; j++) {
                    int is_edge = (int)((H >> env7.tidx[v][rem[i]][rem[j]]) & 1ULL);
                    int verts[5];
                    verts[0] = v;
                    int bi = 1;
                    for (int k = 0; k < 6; k++) if (k != i && k != j) verts[bi++] = rem[k];
                    uint64_t sub = env7.induce(H, verts, 5, env5);
                    int fid = f15_id.at(env5.canonical_fixed(sub, 1));
                    flatF[fid][h] += 1;
                    if (is_edge) degF[fid][h] += 1;
                }
        }
        int s_flat = 0, s_deg = 0;
        for (int f = 0; f < NF15; f++) { s_flat += flatF[f][h]; s_deg += degF[f][h]; }
        if (s_flat != 105 || s_deg != 3 * edge_cnt[h]) bad_degstat.fetch_add(1, memory_order_relaxed);
    });
    require_or_die(bad_degstat.load() == 0, "Degree-stationarity sum identity failed");
    cout << "SELF-TEST PASSED: Exact degree-stationarity sums verified for all 8,157 models.\n";

    // 3. Build all 14 ordinary types (s in {1, 3, 5}) and exact product tensors.
    struct TypeData {
        int s, k, denom;
        uint64_t type_mask;
        vector<uint64_t> flags;
        vector<vector<int>> aut_perms;
        vector<array<int, 4>> entries; // (h, i, j, raw_count_ij) for i <= j
    };

    vector<TypeData> all_types;
    int sizes_s[3] = {1, 3, 5};
    for (int si = 0; si < 3; si++) {
        int s = sizes_s[si];
        int k = (7 + s) / 2;
        int ks = k - s;
        int denom = (s == 1) ? 140 : ((s == 3) ? 1260 : 5040);
        HyperEnv env_s(s), env_k(k);

        for (uint64_t tmask : models[s]) {
            TypeData td;
            td.s = s; td.k = k; td.denom = denom; td.type_mask = tmask;

            unordered_set<uint64_t> fset;
            for (uint64_t mk : models[k]) {
                int perm[8];
                for (int i = 0; i < k; i++) perm[i] = i;
                do {
                    uint64_t ind = env_k.induce(mk, perm, s, env_s);
                    if (ind == tmask) {
                        int invp[8];
                        for (int i = 0; i < k; i++) invp[perm[i]] = i;
                        uint64_t rm = env_k.relabel(mk, invp);
                        fset.insert(env_k.canonical_fixed(rm, s));
                    }
                } while (next_permutation(perm, perm + k));
            }
            td.flags.assign(fset.begin(), fset.end());
            sort(td.flags.begin(), td.flags.end());
            int nf = (int)td.flags.size();
            unordered_map<uint64_t, int> flag_id;
            for (int i = 0; i < nf; i++) flag_id[td.flags[i]] = i;

            int sp[8];
            for (int i = 0; i < s; i++) sp[i] = i;
            do {
                if (env_s.relabel(tmask, sp) == tmask) {
                    vector<int> fperm(nf);
                    int kp[8];
                    for (int i = 0; i < s; i++) kp[i] = sp[i];
                    for (int i = s; i < k; i++) kp[i] = i;
                    for (int fi = 0; fi < nf; fi++) {
                        uint64_t r = env_k.relabel(td.flags[fi], kp);
                        fperm[fi] = flag_id.at(env_k.canonical_fixed(r, s));
                    }
                    td.aut_perms.push_back(fperm);
                }
            } while (next_permutation(sp, sp + s));

            int rem_n = 7 - s;
            vector<pair<vector<int>, vector<int>>> parts;
            vector<int> mask_p(rem_n, 0);
            fill(mask_p.end() - ks, mask_p.end(), 1);
            do {
                vector<int> A, B;
                for (int i = 0; i < rem_n; i++) {
                    if (mask_p[i]) A.push_back(i); else B.push_back(i);
                }
                parts.push_back({A, B});
            } while (next_permutation(mask_p.begin(), mask_p.end()));

            vector<array<int, 5>> s_tuples;
            {
                vector<int> sel(7, 0);
                fill(sel.end() - s, sel.end(), 1);
                do {
                    vector<int> chosen;
                    for (int i = 0; i < 7; i++) if (sel[i]) chosen.push_back(i);
                    do {
                        array<int, 5> arr = {0, 0, 0, 0, 0};
                        for (int i = 0; i < s; i++) arr[i] = chosen[i];
                        s_tuples.push_back(arr);
                    } while (next_permutation(chosen.begin(), chosen.end()));
                } while (next_permutation(sel.begin(), sel.end()));
            }

            vector<vector<array<int, 4>>> per_h(N7);
            parallel_for((size_t)N7, nthreads, 16, [&](size_t hh, int /*tid*/) {
                int h = (int)hh;
                uint64_t H = models[7][h];
                unordered_map<int, int> local_cnt;
                int vertsA[7], vertsB[7], rem[7];
                for (const auto& tup : s_tuples) {
                    if (env7.induce(H, tup.data(), s, env_s) != tmask) continue;
                    bool used[7] = {false};
                    for (int i = 0; i < s; i++) {
                        used[tup[i]] = true;
                        vertsA[i] = tup[i];
                        vertsB[i] = tup[i];
                    }
                    int ri = 0;
                    for (int v = 0; v < 7; v++) if (!used[v]) rem[ri++] = v;

                    for (const auto& ab : parts) {
                        for (int i = 0; i < ks; i++) {
                            vertsA[s + i] = rem[ab.first[i]];
                            vertsB[s + i] = rem[ab.second[i]];
                        }
                        int fa = flag_id.at(env_k.canonical_fixed(env7.induce(H, vertsA, k, env_k), s));
                        int fb = flag_id.at(env_k.canonical_fixed(env7.induce(H, vertsB, k, env_k), s));
                        if (fa <= fb) {
                            local_cnt[fa * nf + fb] += 1;
                        }
                    }
                }
                for (const auto& kv : local_cnt) {
                    int fa = kv.first / nf, fb = kv.first % nf;
                    per_h[h].push_back({h, fa, fb, kv.second});
                }
            });
            for (int h = 0; h < N7; h++)
                for (const auto& e : per_h[h]) td.entries.push_back(e);

            cout << "Type s=" << s << " mask=" << tmask << " | flags=" << nf
                 << " | |Aut|=" << td.aut_perms.size()
                 << " | nnz(upper)=" << td.entries.size() << "\n" << flush;
            all_types.push_back(std::move(td));
        }
    }
    require_or_die(all_types.size() == 14, "Expected 14 ordinary flag types");

    // 4. Compute auxiliary 7-vertex model distribution of Frankl-Furedi H_6^infty (2/7 sanity litmus).
    vector<array<int, 3>> ff_edges = {
        {5,0,1},{5,1,2},{5,2,3},{5,3,4},{5,4,0},
        {0,1,3},{1,2,4},{2,3,0},{3,4,1},{4,0,2}
    };
    {
        HyperEnv env6(6);
        uint64_t h6 = 0;
        for (const auto& e : ff_edges) h6 |= (1ULL << env6.tidx[e[0]][e[1]][e[2]]);
        for (int a = 0; a < 6; a++)
            for (int b = a + 1; b < 6; b++)
                for (int c = b + 1; c < 6; c++)
                    for (int d = c + 1; d < 6; d++) {
                        int cnt = (int)(((h6 >> env6.tidx[a][b][c]) & 1ULL) +
                                        ((h6 >> env6.tidx[a][b][d]) & 1ULL) +
                                        ((h6 >> env6.tidx[a][c][d]) & 1ULL) +
                                        ((h6 >> env6.tidx[b][c][d]) & 1ULL));
                        require_or_die(cnt == 2, "H_6 4-subset edge count != 2");
                    }
        cout << "SELF-TEST PASSED: Frankl-Furedi H_6 verified (10 edges, every 4-subset has 2 edges).\n";
    }

    vector<unordered_map<uint64_t, double>> pFF(8);
    bool h6_adj[6][6][6] = {{{false}}};
    for (const auto& e : ff_edges) {
        int a = e[0], b = e[1], c = e[2];
        h6_adj[a][b][c] = h6_adj[a][c][b] = h6_adj[b][a][c] =
        h6_adj[b][c][a] = h6_adj[c][a][b] = h6_adj[c][b][a] = true;
    }
    pFF[0][0] = 1.0; pFF[1][0] = 1.0; pFF[2][0] = 1.0;
    for (int m = 3; m <= 7; m++) {
        HyperEnv envm(m);
        int tot = 1;
        for (int i = 0; i < m; i++) tot *= 6;
        unordered_map<uint64_t, double> acc;
        double self_prob = 6.0 / tot;
        for (int code = 0; code < tot; code++) {
            int col[7], tmp = code;
            int cnt[6] = {0};
            for (int i = 0; i < m; i++) { col[i] = tmp % 6; cnt[col[i]]++; tmp /= 6; }
            int mx = 0;
            for (int c = 0; c < 6; c++) mx = max(mx, cnt[c]);
            if (mx == m) continue;
            uint64_t cross_mask = 0;
            for (int t = 0; t < envm.num_triples; t++) {
                int a = envm.triples[t][0], b = envm.triples[t][1], c = envm.triples[t][2];
                if (h6_adj[col[a]][col[b]][col[c]]) cross_mask |= (1ULL << t);
            }
            vector<pair<int, vector<int>>> big_parts;
            for (int c = 0; c < 6; c++) {
                if (cnt[c] >= 3) {
                    vector<int> vs;
                    for (int i = 0; i < m; i++) if (col[i] == c) vs.push_back(i);
                    big_parts.push_back({c, vs});
                }
            }
            if (big_parts.empty()) {
                acc[envm.canonical_fixed(cross_mask, 0)] += 1.0 / tot;
            } else if (big_parts.size() == 1) {
                const auto& vs = big_parts[0].second;
                int sz = (int)vs.size();
                HyperEnv env_sub(sz);
                for (const auto& kv : pFF[sz]) {
                    uint64_t sub = kv.first;
                    uint64_t full = cross_mask;
                    for (int t = 0; t < env_sub.num_triples; t++) {
                        if ((sub >> t) & 1ULL) {
                            int a = vs[env_sub.triples[t][0]];
                            int b = vs[env_sub.triples[t][1]];
                            int c = vs[env_sub.triples[t][2]];
                            full |= (1ULL << envm.tidx[a][b][c]);
                        }
                    }
                    acc[envm.canonical_fixed(full, 0)] += (kv.second / tot);
                }
            } else {
                const auto& vs0 = big_parts[0].second;
                const auto& vs1 = big_parts[1].second;
                HyperEnv env_sub0((int)vs0.size()), env_sub1((int)vs1.size());
                for (const auto& kv0 : pFF[(int)vs0.size()]) {
                    for (const auto& kv1 : pFF[(int)vs1.size()]) {
                        uint64_t full = cross_mask;
                        for (int t = 0; t < env_sub0.num_triples; t++)
                            if ((kv0.first >> t) & 1ULL)
                                full |= (1ULL << envm.tidx[vs0[env_sub0.triples[t][0]]][vs0[env_sub0.triples[t][1]]][vs0[env_sub0.triples[t][2]]]);
                        for (int t = 0; t < env_sub1.num_triples; t++)
                            if ((kv1.first >> t) & 1ULL)
                                full |= (1ULL << envm.tidx[vs1[env_sub1.triples[t][0]]][vs1[env_sub1.triples[t][1]]][vs1[env_sub1.triples[t][2]]]);
                        acc[envm.canonical_fixed(full, 0)] += (kv0.second * kv1.second / tot);
                    }
                }
            }
        }
        double inv = 1.0 / (1.0 - self_prob);
        double sum_p = 0.0, ed = 0.0;
        for (const auto& kv : acc) {
            pFF[m][kv.first] = kv.second * inv;
            sum_p += kv.second * inv;
            ed += (kv.second * inv) * (__builtin_popcountll(kv.first) / (double)envm.num_triples);
        }
        cout.precision(12);
        cout << "Frankl-Furedi limit m=" << m << ": support=" << pFF[m].size()
             << ", sum_p=" << sum_p << ", edge_density=" << ed << " (2/7=" << (2.0 / 7.0) << ")\n";
        require_or_die(fabs(sum_p - 1.0) < 1e-11, "Frankl-Furedi distribution sum != 1");
        require_or_die(fabs(ed - 2.0 / 7.0) < 1e-11, "Frankl-Furedi edge density != 2/7");
    }

    // 5. Write compact binary file <work_dir>/k4m_n7_data.bin.
    string out_path = work_dir + "/k4m_n7_data.bin";
    ofstream out(out_path, ios::binary);
    require_or_die(out.good(), "Failed to open output file: " + out_path);
    auto wi32 = [&](int32_t x) { out.write((const char*)&x, 4); };
    auto wu64 = [&](uint64_t x) { out.write((const char*)&x, 8); };
    auto wf64 = [&](double x) { out.write((const char*)&x, 8); };

    wi32(N7);
    for (int h = 0; h < N7; h++) wu64(models[7][h]);
    for (int h = 0; h < N7; h++) wi32(edge_cnt[h]);
    for (int h = 0; h < N7; h++) {
        auto it = pFF[7].find(models[7][h]);
        wf64(it == pFF[7].end() ? 0.0 : it->second);
    }
    wi32(NF15);
    for (int f = 0; f < NF15; f++) wu64(flags1_5[f]);
    for (int f = 0; f < NF15; f++)
        for (int h = 0; h < N7; h++) wi32(degF[f][h]);
    for (int f = 0; f < NF15; f++)
        for (int h = 0; h < N7; h++) wi32(flatF[f][h]);
    wi32((int32_t)all_types.size());
    for (const auto& td : all_types) {
        wi32(td.s); wi32(td.k); wi32(td.denom);
        wu64(td.type_mask);
        wi32((int32_t)td.flags.size());
        for (uint64_t fm : td.flags) wu64(fm);
        wi32((int32_t)td.aut_perms.size());
        for (const auto& ap : td.aut_perms)
            for (int x : ap) wi32(x);
        wi32((int32_t)td.entries.size());
        for (const auto& e : td.entries) {
            wi32(e[0]); wi32(e[1]); wi32(e[2]); wi32(e[3]);
        }
    }
    out.flush();
    require_or_die(out.good(), "Write error on output file: " + out_path);
    out.close();
    auto T1 = chrono::steady_clock::now();
    cout << "SAVED " << out_path << " in "
         << chrono::duration<double>(T1 - T0).count() << " s\n";
    return 0;
}
