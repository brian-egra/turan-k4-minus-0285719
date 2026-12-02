#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

static void require_or_die(bool cond, const string& msg) {
    if (!cond) {
        cerr << "FATAL [build_k4m_n7_var2]: " << msg << "\n";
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

// Build 2nd-order weighted-blowup variational PSD cones W_tau(rho) = rho * M_tau - C_tau >= 0
// at n = 7 for all 8,157 K_4^{(3)-}-free 3-graphs:
//   (A) t = 4: all 3 unlabeled K_4^{(3)-}-free 4-graphs (0, 1, 2 edges), denom = 5040.
//   (B) t = 2 with 1 auxiliary vertex u per flag (11 valid flags), denom = 5040.
struct HyperEnv {
    int n, num_triples;
    vector<array<int, 3>> triples;
    int tidx[8][8][8];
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
    }
    uint64_t induce(uint64_t mask, const int* v, int /*k*/, const HyperEnv& sub) const {
        uint64_t r = 0;
        for (int t = 0; t < sub.num_triples; t++)
            if ((mask >> tidx[v[sub.triples[t][0]]][v[sub.triples[t][1]]][v[sub.triples[t][2]]]) & 1ULL)
                r |= (1ULL << t);
        return r;
    }
};

int main(int argc, char** argv) {
    string work_dir = (argc >= 2) ? string(argv[1]) : ".";
    int nthreads = (argc >= 3) ? max(1, atoi(argv[2])) : 4;
    auto T0 = chrono::steady_clock::now();

    string in_path = work_dir + "/k4m_n7_data.bin";
    ifstream in(in_path, ios::binary);
    require_or_die(in.good(), "Failed to open input file: " + in_path);
    int32_t N7 = 0;
    in.read((char*)&N7, 4);
    require_or_die(in.good() && N7 == 8157, "Invalid N7 in k4m_n7_data.bin");
    vector<uint64_t> models7(N7);
    in.read((char*)models7.data(), 8LL * N7);
    vector<int32_t> edge_cnt(N7);
    in.read((char*)edge_cnt.data(), 4LL * N7);
    vector<double> pFF(N7);
    in.read((char*)pFF.data(), 8LL * N7);
    require_or_die(in.good(), "Truncated read in k4m_n7_data.bin");
    in.close();
    cout << "Loaded N7=" << N7 << " from k4m_n7_data.bin\n";

    HyperEnv env7(7), env4(4);
    vector<uint64_t> tau4_masks = {0, 1, 3};
    int p6[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
    int q4[4][3] = {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}};

    struct VarCone {
        int nf, denom;
        string name;
        vector<vector<int>> aut_perms;
        vector<array<int, 4>> ent_M;
        vector<array<int, 4>> ent_C;
    };
    vector<VarCone> cones;

    // (A) Build t = 4 cones (0, 1, 2 edges).
    for (uint64_t tmask : tau4_masks) {
        VarCone vc;
        vc.denom = 5040;
        vc.name = "Var2_t4_m" + to_string(tmask);
        vector<int> valid_bits;
        for (int b = 0; b < 64; b++) {
            bool ok = true;
            for (int t = 0; t < 4; t++) {
                int cnt = (int)(((tmask >> t) & 1ULL) + ((b >> q4[t][0]) & 1) +
                                ((b >> q4[t][1]) & 1) + ((b >> q4[t][2]) & 1));
                if (cnt > 2) { ok = false; break; }
            }
            if (ok) valid_bits.push_back(b);
        }
        vc.nf = (int)valid_bits.size();
        int b2i[64]; fill(b2i, b2i + 64, -1);
        for (int i = 0; i < vc.nf; i++) b2i[valid_bits[i]] = i;

        int sp[4] = {0, 1, 2, 3};
        int pair_idx[4][4];
        for (int i = 0; i < 6; i++) pair_idx[p6[i][0]][p6[i][1]] = pair_idx[p6[i][1]][p6[i][0]] = i;
        do {
            uint64_t rm = 0;
            for (int t = 0; t < 4; t++)
                if ((tmask >> t) & 1ULL)
                    rm |= (1ULL << env4.tidx[sp[env4.triples[t][0]]][sp[env4.triples[t][1]]][sp[env4.triples[t][2]]]);
            if (rm == tmask) {
                vector<int> fp(vc.nf);
                for (int fi = 0; fi < vc.nf; fi++) {
                    int b = valid_bits[fi], nb = 0;
                    for (int pi = 0; pi < 6; pi++)
                        if ((b >> pi) & 1) nb |= (1 << pair_idx[sp[p6[pi][0]]][sp[p6[pi][1]]]);
                    require_or_die(b2i[nb] >= 0, "Invalid Aut(tau) image in t=4 cone");
                    fp[fi] = b2i[nb];
                }
                vc.aut_perms.push_back(fp);
            }
        } while (next_permutation(sp, sp + 4));

        vector<array<int, 4>> tups4;
        vector<int> sel(7, 0); fill(sel.end() - 4, sel.end(), 1);
        do {
            vector<int> ch; for (int i = 0; i < 7; i++) if (sel[i]) ch.push_back(i);
            do { tups4.push_back({ch[0], ch[1], ch[2], ch[3]}); } while (next_permutation(ch.begin(), ch.end()));
        } while (next_permutation(sel.begin(), sel.end()));

        vector<vector<array<int, 4>>> perM(N7), perC(N7);
        atomic<int> bad_fid{0};
        parallel_for((size_t)N7, nthreads, 32, [&](size_t hh, int /*tid*/) {
            int h = (int)hh;
            uint64_t H = models7[h];
            vector<int> cM(vc.nf * vc.nf, 0), cC(vc.nf * vc.nf, 0);
            for (const auto& t4 : tups4) {
                if (env7.induce(H, t4.data(), 4, env4) != tmask) continue;
                bool used[7] = {false};
                for (int i = 0; i < 4; i++) used[t4[i]] = true;
                int rem[3], ri = 0;
                for (int v = 0; v < 7; v++) if (!used[v]) rem[ri++] = v;
                int fid_r[3];
                for (int r = 0; r < 3; r++) {
                    int vr = rem[r], b = 0;
                    for (int pi = 0; pi < 6; pi++)
                        if ((H >> env7.tidx[t4[p6[pi][0]]][t4[p6[pi][1]]][vr]) & 1ULL) b |= (1 << pi);
                    fid_r[r] = b2i[b];
                    if (fid_r[r] < 0) bad_fid.fetch_add(1, memory_order_relaxed);
                }
                int is_e = (int)((H >> env7.tidx[rem[0]][rem[1]][rem[2]]) & 1ULL);
                int perms3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
                for (int pi = 0; pi < 6; pi++) {
                    int fa = fid_r[perms3[pi][0]], fb = fid_r[perms3[pi][1]];
                    if (fa <= fb) {
                        cM[fa * vc.nf + fb] += 1;
                        if (is_e) cC[fa * vc.nf + fb] += 1;
                    }
                }
            }
            for (int i = 0; i < vc.nf; i++)
                for (int j = i; j < vc.nf; j++) {
                    int val_M = cM[i * vc.nf + j], val_C = cC[i * vc.nf + j];
                    if (val_M) perM[h].push_back({h, i, j, val_M});
                    if (val_C) perC[h].push_back({h, i, j, val_C});
                }
        });
        require_or_die(bad_fid.load() == 0, "Encountered non-admissible link pattern in t=4 cone");
        for (int h = 0; h < N7; h++) {
            for (const auto& e : perM[h]) vc.ent_M.push_back(e);
            for (const auto& e : perC[h]) vc.ent_C.push_back(e);
        }
        cout << "Built " << vc.name << " | nf=" << vc.nf << " | |Aut|=" << vc.aut_perms.size()
             << " | nnzM=" << vc.ent_M.size() << " nnzC=" << vc.ent_C.size() << "\n";
        cones.push_back(std::move(vc));
    }

    // (B) Build t = 2 cone with 1 auxiliary vertex u per flag (11 valid flags).
    {
        VarCone vc; vc.denom = 5040; vc.name = "Var2_t2_ext1";
        vector<int> valid_bits;
        for (int b = 0; b < 16; b++) if (__builtin_popcount(b) <= 2) valid_bits.push_back(b);
        vc.nf = (int)valid_bits.size();
        require_or_die(vc.nf == 11, "Expected 11 valid flags in Var2_t2_ext1");
        int b2i[16]; fill(b2i, b2i + 16, -1);
        for (int i = 0; i < vc.nf; i++) b2i[valid_bits[i]] = i;
        vc.aut_perms.resize(2, vector<int>(vc.nf));
        for (int i = 0; i < vc.nf; i++) {
            vc.aut_perms[0][i] = i;
            int b = valid_bits[i];
            int nb = (b & 3) | (((b >> 2) & 1) << 3) | (((b >> 3) & 1) << 2);
            require_or_die(b2i[nb] >= 0, "Invalid Aut(tau) image in t=2 cone");
            vc.aut_perms[1][i] = b2i[nb];
        }
        vector<vector<array<int, 4>>> perM(N7), perC(N7);
        atomic<int> bad_fid{0};
        parallel_for((size_t)N7, nthreads, 32, [&](size_t hh, int /*tid*/) {
            int h = (int)hh;
            uint64_t H = models7[h];
            int cM[11][11] = {{0}}, cC[11][11] = {{0}};
            int p[7] = {0, 1, 2, 3, 4, 5, 6};
            do {
                int bx = (int)((((H >> env7.tidx[p[0]][p[1]][p[2]]) & 1ULL) << 0)
                             | (((H >> env7.tidx[p[0]][p[1]][p[3]]) & 1ULL) << 1)
                             | (((H >> env7.tidx[p[0]][p[2]][p[3]]) & 1ULL) << 2)
                             | (((H >> env7.tidx[p[1]][p[2]][p[3]]) & 1ULL) << 3));
                int by = (int)((((H >> env7.tidx[p[0]][p[1]][p[4]]) & 1ULL) << 0)
                             | (((H >> env7.tidx[p[0]][p[1]][p[5]]) & 1ULL) << 1)
                             | (((H >> env7.tidx[p[0]][p[4]][p[5]]) & 1ULL) << 2)
                             | (((H >> env7.tidx[p[1]][p[4]][p[5]]) & 1ULL) << 3));
                int fa = b2i[bx], fb = b2i[by];
                if (fa < 0 || fb < 0) {
                    bad_fid.fetch_add(1, memory_order_relaxed);
                    continue;
                }
                if (fa <= fb) {
                    cM[fa][fb] += 1;
                    if ((H >> env7.tidx[p[2]][p[4]][p[6]]) & 1ULL) cC[fa][fb] += 1;
                }
            } while (next_permutation(p, p + 7));
            for (int i = 0; i < vc.nf; i++)
                for (int j = i; j < vc.nf; j++) {
                    if (cM[i][j]) perM[h].push_back({h, i, j, cM[i][j]});
                    if (cC[i][j]) perC[h].push_back({h, i, j, cC[i][j]});
                }
        });
        require_or_die(bad_fid.load() == 0, "Encountered non-admissible 4-subset in t=2 cone");
        for (int h = 0; h < N7; h++) {
            for (const auto& e : perM[h]) vc.ent_M.push_back(e);
            for (const auto& e : perC[h]) vc.ent_C.push_back(e);
        }
        cout << "Built " << vc.name << " | nf=" << vc.nf << " | |Aut|=2 | nnzM=" << vc.ent_M.size()
             << " nnzC=" << vc.ent_C.size() << "\n";
        cones.push_back(std::move(vc));
    }
    require_or_die(cones.size() == 4, "Expected 4 Var2 cones");

    string out_path = work_dir + "/k4m_n7_var2.bin";
    ofstream out(out_path, ios::binary);
    require_or_die(out.good(), "Failed to open output file: " + out_path);
    auto wi32 = [&](int32_t x) { out.write((const char*)&x, 4); };
    wi32((int32_t)cones.size());
    for (const auto& vc : cones) {
        wi32(vc.nf); wi32(vc.denom);
        wi32((int32_t)vc.aut_perms.size());
        for (const auto& ap : vc.aut_perms) for (int x : ap) wi32(x);
        wi32((int32_t)vc.ent_M.size());
        for (const auto& e : vc.ent_M) { wi32(e[0]); wi32(e[1]); wi32(e[2]); wi32(e[3]); }
        wi32((int32_t)vc.ent_C.size());
        for (const auto& e : vc.ent_C) { wi32(e[0]); wi32(e[1]); wi32(e[2]); wi32(e[3]); }
    }
    out.flush();
    require_or_die(out.good(), "Write error on output file: " + out_path);
    out.close();
    auto T1 = chrono::steady_clock::now();
    cout << "SAVED " << out_path << " in " << chrono::duration<double>(T1 - T0).count() << " s\n";
    return 0;
}
