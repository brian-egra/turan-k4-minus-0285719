#include <algorithm>
#include <atomic>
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
        cerr << "FATAL [compute_cuts_from_names]: " << msg << "\n";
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

// Standalone explicit-name IndSub7 cut generator.
// Reads raw 7-vertex K_4^{(3)-}-free models from <k4m_n7_data.bin> and explicit combinatorial cut names
// from <names_txt> (t1_ext1_deg, t1_ext1_1mdeg, t3_m<tm>_s<mask>, t4_m<tm>_s<mask>, with optional exp_ prefix),
// computes exact integer (M[h], E[h]) vectors over all 8,157 models directly from raw graphs (denom=5040),
// and writes <out_cuts.bin>.

static int tidx7[8][8][8];
static const int p6[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static const int q4[4][3] = {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}};

static bool parse_strict_u64(const string& s, uint64_t& out) {
    if (s.empty()) return false;
    for (char c : s) {
        if (c < '0' || c > '9') return false;
    }
    size_t pos = 0;
    try {
        out = stoull(s, &pos, 10);
    } catch (...) {
        return false;
    }
    return pos == s.size();
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage: compute_cuts_from_names <k4m_n7_data.bin> <names_txt> <out_cuts.bin> [nthreads]\n";
        return 1;
    }
    string data_bin = argv[1];
    string names_txt = argv[2];
    string out_bin = argv[3];
    int nthreads = (argc >= 5) ? max(1, atoi(argv[4])) : 4;

    int idx = 0;
    for (int c = 2; c < 7; c++)
        for (int a = 0; a < c; a++)
            for (int b = a + 1; b < c; b++) {
                tidx7[a][b][c] = tidx7[a][c][b] =
                tidx7[b][a][c] = tidx7[b][c][a] =
                tidx7[c][a][b] = tidx7[c][b][a] = idx++;
            }
    require_or_die(idx == 35, "Expected 35 triples on 7 vertices");

    ifstream in(data_bin, ios::binary);
    require_or_die(in.good(), "Failed to open data file: " + data_bin);
    int32_t N7 = 0;
    in.read((char*)&N7, 4);
    require_or_die(in.good() && N7 == 8157, "Expected N7 == 8157");
    vector<uint64_t> models7(N7);
    in.read((char*)models7.data(), 8LL * N7);
    require_or_die(in.good(), "Truncated read of models7");
    in.close();

    // Precompute link-pattern indexing for t=4 and t=3 templates so we know exact bit-widths nf.
    int b2i4[4][64];
    int nf4[4] = {0, 0, 0, 0};
    for (int tm : {0, 1, 3}) {
        fill(b2i4[tm], b2i4[tm] + 64, -1);
        int nf = 0;
        for (int b = 0; b < 64; b++) {
            bool ok = true;
            for (int t = 0; t < 4; t++) {
                int cnt = ((tm >> t) & 1) + ((b >> q4[t][0]) & 1) +
                          ((b >> q4[t][1]) & 1) + ((b >> q4[t][2]) & 1);
                if (cnt > 2) { ok = false; break; }
            }
            if (ok) b2i4[tm][b] = nf++;
        }
        nf4[tm] = nf;
    }
    int b2i3[2][8];
    fill(b2i3[0], b2i3[0] + 8, -1); for (int i = 0; i < 7; i++) b2i3[0][i] = i;
    fill(b2i3[1], b2i3[1] + 8, -1); b2i3[1][0] = 0; b2i3[1][1] = 1; b2i3[1][2] = 2; b2i3[1][4] = 3;
    int nf3[2] = {7, 4};

    // Parse and strictly validate every cut name.
    struct Parsed { int kind, tm; uint64_t mask; string nm; };
    vector<Parsed> pc;
    {
        ifstream nf(names_txt);
        require_or_die(nf.good(), "Failed to open cut names file: " + names_txt);
        string nm;
        while (nf >> nm) {
            string s = nm;
            if (s.rfind("exp_", 0) == 0) s = s.substr(4);
            if (s == "t1_ext1_deg") {
                pc.push_back({2, 0, 0, nm});
            } else if (s == "t1_ext1_1mdeg") {
                pc.push_back({3, 0, 0, nm});
            } else if (s.rfind("t3_m", 0) == 0 && s.size() >= 8 && s[5] == '_' && s[6] == 's') {
                int tm = s[4] - '0';
                uint64_t msk = 0;
                if ((tm != 0 && tm != 1) || !parse_strict_u64(s.substr(7), msk)) {
                    cerr << "ERROR: malformed t3 cut name: " << nm << "\n";
                    return 1;
                }
                if (msk == 0 || (msk >> nf3[tm]) != 0) {
                    cerr << "ERROR: out-of-range t3 cut bitmask: " << nm << "\n";
                    return 1;
                }
                pc.push_back({0, tm, msk, nm});
            } else if (s.rfind("t4_m", 0) == 0 && s.size() >= 8 && s[5] == '_' && s[6] == 's') {
                int tm = s[4] - '0';
                uint64_t msk = 0;
                if ((tm != 0 && tm != 1 && tm != 3) || !parse_strict_u64(s.substr(7), msk)) {
                    cerr << "ERROR: malformed t4 cut name: " << nm << "\n";
                    return 1;
                }
                if (msk == 0 || (msk >> nf4[tm]) != 0) {
                    cerr << "ERROR: out-of-range t4 cut bitmask: " << nm << "\n";
                    return 1;
                }
                pc.push_back({1, tm, msk, nm});
            } else {
                cerr << "ERROR: unparsed explicit cut name: " << nm << "\n";
                return 1;
            }
        }
    }
    int K = (int)pc.size();

    int s3p[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    int p4list[24][4];
    {
        int q[4] = {0, 1, 2, 3}, i = 0;
        do { for (int j = 0; j < 4; j++) p4list[i][j] = q[j]; i++; } while (next_permutation(q, q + 4));
    }

    vector<vector<int32_t>> outM(K, vector<int32_t>(N7, 0)), outE(K, vector<int32_t>(N7, 0));
    atomic<int> bad_entry{0};

    parallel_for((size_t)N7, nthreads, 32, [&](size_t hh, int /*tid*/) {
        int h = (int)hh;
        uint64_t H = models7[h];
        int t3M[2][7][7][7] = {{{{0}}}}, t3E[2][7][7][7] = {{{{0}}}};
        for (int a = 0; a < 7; a++)
            for (int b = a + 1; b < 7; b++)
                for (int c = b + 1; c < 7; c++) {
                    int tm = (int)((H >> tidx7[a][b][c]) & 1ULL);
                    int rem[4], nr = 0;
                    for (int u = 0; u < 7; u++) if (u != a && u != b && u != c) rem[nr++] = u;
                    int base[3] = {a, b, c};
                    for (int pi = 0; pi < 6; pi++) {
                        int v0 = base[s3p[pi][0]], v1 = base[s3p[pi][1]], v2 = base[s3p[pi][2]];
                        int fid[4];
                        for (int r = 0; r < 4; r++) {
                            int x = rem[r];
                            int bx = (int)((((H >> tidx7[v0][v1][x]) & 1ULL) << 0)
                                         | (((H >> tidx7[v0][v2][x]) & 1ULL) << 1)
                                         | (((H >> tidx7[v1][v2][x]) & 1ULL) << 2));
                            fid[r] = b2i3[tm][bx];
                            if (fid[r] < 0) bad_entry.fetch_add(1, memory_order_relaxed);
                        }
                        for (int skip = 0; skip < 4; skip++) {
                            int t[3], nt = 0; for (int r = 0; r < 4; r++) if (r != skip) t[nt++] = r;
                            int e = (int)((H >> tidx7[rem[t[0]]][rem[t[1]]][rem[t[2]]]) & 1ULL);
                            t3M[tm][fid[t[0]]][fid[t[1]]][fid[t[2]]] += 6;
                            if (e) t3E[tm][fid[t[0]]][fid[t[1]]][fid[t[2]]] += 6;
                        }
                    }
                }

        int t4_trips[4][840][4], t4_nt[4] = {0, 0, 0, 0};
        for (int a = 0; a < 7; a++)
            for (int b = a + 1; b < 7; b++)
                for (int c = b + 1; c < 7; c++)
                    for (int d = c + 1; d < 7; d++) {
                        int base[4] = {a, b, c, d}, rem[3], nr = 0;
                        for (int u = 0; u < 7; u++) if (u != a && u != b && u != c && u != d) rem[nr++] = u;
                        int e = (int)((H >> tidx7[rem[0]][rem[1]][rem[2]]) & 1ULL);
                        for (int pi = 0; pi < 24; pi++) {
                            int v0 = base[p4list[pi][0]], v1 = base[p4list[pi][1]];
                            int v2 = base[p4list[pi][2]], v3 = base[p4list[pi][3]];
                            int tm = (int)((((H >> tidx7[v0][v1][v2]) & 1ULL) << 0)
                                         | (((H >> tidx7[v0][v1][v3]) & 1ULL) << 1)
                                         | (((H >> tidx7[v0][v2][v3]) & 1ULL) << 2)
                                         | (((H >> tidx7[v1][v2][v3]) & 1ULL) << 3));
                            if (tm != 0 && tm != 1 && tm != 3) continue;
                            int vv[4] = {v0, v1, v2, v3}, fid[3];
                            for (int r = 0; r < 3; r++) {
                                int x = rem[r], bx = 0;
                                for (int k = 0; k < 6; k++)
                                    if ((H >> tidx7[vv[p6[k][0]]][vv[p6[k][1]]][x]) & 1ULL) bx |= (1 << k);
                                fid[r] = b2i4[tm][bx];
                                if (fid[r] < 0) bad_entry.fetch_add(1, memory_order_relaxed);
                            }
                            int nt = t4_nt[tm]++;
                            t4_trips[tm][nt][0] = fid[0];
                            t4_trips[tm][nt][1] = fid[1];
                            t4_trips[tm][nt][2] = fid[2];
                            t4_trips[tm][nt][3] = e;
                        }
                    }

        int t1M0 = 0, t1E0 = 0, t1M1 = 0, t1E1 = 0;
        {
            int p[7] = {0, 1, 2, 3, 4, 5, 6};
            do {
                int e1 = (int)((H >> tidx7[p[0]][p[1]][p[4]]) & 1ULL);
                int e2 = (int)((H >> tidx7[p[0]][p[2]][p[5]]) & 1ULL);
                int e3 = (int)((H >> tidx7[p[0]][p[3]][p[6]]) & 1ULL);
                int ex = (int)((H >> tidx7[p[1]][p[2]][p[3]]) & 1ULL);
                if (e1 && e2 && e3) { t1M0++; if (ex) t1E0++; }
                if (!e1 && !e2 && !e3) { t1M1++; if (ex) t1E1++; }
            } while (next_permutation(p, p + 7));
        }

        for (int ci = 0; ci < K; ci++) {
            const auto& c = pc[ci];
            int sM = 0, sE = 0;
            if (c.kind == 2) {
                sM = t1M0; sE = t1E0;
            } else if (c.kind == 3) {
                sM = t1M1; sE = t1E1;
            } else if (c.kind == 0) {
                int nf = nf3[c.tm];
                for (int i = 0; i < nf; i++) if ((c.mask >> i) & 1ULL)
                    for (int j = 0; j < nf; j++) if ((c.mask >> j) & 1ULL)
                        for (int l = 0; l < nf; l++) if ((c.mask >> l) & 1ULL) {
                            sM += t3M[c.tm][i][j][l];
                            sE += t3E[c.tm][i][j][l];
                        }
            } else {
                for (int t = 0; t < t4_nt[c.tm]; t++) {
                    if (((c.mask >> t4_trips[c.tm][t][0]) & 1ULL) &&
                        ((c.mask >> t4_trips[c.tm][t][1]) & 1ULL) &&
                        ((c.mask >> t4_trips[c.tm][t][2]) & 1ULL)) {
                        sM += 6;
                        if (t4_trips[c.tm][t][3]) sE += 6;
                    }
                }
            }
            if (sE < 0 || sM < sE || sM > 5040) bad_entry.fetch_add(1, memory_order_relaxed);
            outM[ci][h] = sM;
            outE[ci][h] = sE;
        }
    });
    require_or_die(bad_entry.load() == 0, "Invalid cut count or non-admissible link pattern");

    ofstream out(out_bin, ios::binary);
    require_or_die(out.good(), "Failed to open output file: " + out_bin);
    int32_t Ki = K, den = 5040;
    out.write((const char*)&Ki, 4);
    for (int ci = 0; ci < K; ci++) {
        int32_t sl = (int32_t)pc[ci].nm.size();
        out.write((const char*)&sl, 4);
        out.write(pc[ci].nm.data(), sl);
        out.write((const char*)&den, 4);
        out.write((const char*)outM[ci].data(), 4LL * N7);
        out.write((const char*)outE[ci].data(), 4LL * N7);
    }
    out.flush();
    require_or_die(out.good(), "Write error on output file: " + out_bin);
    cout << "[CUTS-FROM-NAMES] Computed " << K << " explicit IndSub7 cuts x " << N7
         << " models from raw 7-graphs.\n";
    return 0;
}
