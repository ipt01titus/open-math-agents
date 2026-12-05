#include "Orbit.hpp"
#include <fstream>
#include <numeric>
using Wide = unsigned __int128;
using Profile = std::array<int, 3>;
using BoxTable = std::array<std::uint64_t, 1000>;
constexpr int P = 220, C = 44;
int rank3(int x, int y, int z) {
    if (x > y)
        std::swap(x, y);
    if (y > z)
        std::swap(y, z);
    if (x > y)
        std::swap(x, y);
    return z * (z + 1) * (z + 2) / 6 + y * (y + 1) / 2 + x;
}
std::string decimal(Wide n) {
    std::string s;
    do {
        s += char('0' + n % 10);
        n /= 10;
    } while (n);
    std::reverse(s.begin(), s.end());
    return s;
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 2;
    std::ifstream bands(argv[1]), masks(argv[2]), tri(argv[3]);
    std::ofstream out(argv[4]);
    Classes classes(bands);
    Catalogue cat;
    std::vector<Lookup> names(2612736);
    std::vector<BoxTable> hist;
    std::string band;
    while (masks >> band) {
        Band native;
        for (int j = 0; j < 27; ++j)
            native[j] = band.at(j) - '1';
        mark(native, cat, hist.size(), names);
        hist.emplace_back();
        for (auto &x : hist.back())
            masks >> x;
    }
    if (hist.size() != 416)
        return 3;
    static unsigned F[6][P][C]{};
    std::array<int, C> size{};
    for (int id = 0; id < C; ++id) {
        auto all = fillings(classes.representatives[id]);
        size[id] = all.size();
        BoxTable sum{};
        for (const auto &g : all) {
            Digits ren;
            for (int j = 0; j < 9; ++j)
                ren[g[j]] = j;
            Band normalized;
            for (int j = 0; j < 27; ++j)
                normalized[j] = ren[g[j]];
            auto frame = names[cat.rank(normalized)];
            for (int q = 0; q < 1000; ++q) {
                Three v{q / 100, q / 10 % 10, q % 10}, t;
                for (int j = 0; j < 3; ++j)
                    t[frame.stack[j]] = v[j];
                sum[q] += hist[frame.id][100 * t[0] + 10 * t[1] + t[2]];
            }
        }
        for (int x = 0; x < 10; ++x)
            for (int y = x; y < 10; ++y)
                for (int z = y; z < 10; ++z) {
                    std::array<std::uint64_t, 6> sorted;
                    Three p{x, y, z};
                    int n = 0;
                    for (auto o : orders)
                        sorted[n++] = sum[100 * p[o[0]] + 10 * p[o[1]] + p[o[2]]];
                    std::sort(sorted.begin(), sorted.end());
                    int h = rank3(x, y, z);
                    for (int t = 0; t < 6; ++t) {
                        if (sorted[t] % 6)
                            throw std::logic_error("row orbit");
                        F[t][h][id] = sorted[t] / 6;
                    }
                }
    }
    static std::uint64_t tensor[C][C][C]{};
    std::uint64_t divisor = 0;
    int a, b, c, n;
    while (tri >> a >> b >> c >> n) {
        auto m = classes.orbit[a] * 362880 / size[a];
        tensor[a][b][c] = m * n;
        divisor = std::gcd(divisor, tensor[a][b][c]);
    }
    if (divisor != 120960)
        return 4;
    for (int a = 0; a < C; ++a)
        for (int b = 0; b < C; ++b)
            for (int c = 0; c < C; ++c)
                tensor[a][b][c] /= divisor;
    std::vector<Wide> upper(P * (P + 1) * (P + 2) / 6);
    for (int l = 0; l < 6; ++l) {
        static std::uint64_t first[P][C][C]{};
        for (int x = 0; x < P; ++x)
            for (int a = 0; a < C; ++a)
                for (int b = 0; b < C; ++b) {
                    Wide v = 0;
                    for (int c = 0; c < C; ++c)
                        v += Wide(tensor[a][b][c]) * F[l][x][c];
                    if (v > UINT64_MAX)
                        throw std::overflow_error("first contraction");
                    first[x][a][b] = v;
                }
        for (int x = 0; x < P; ++x)
            for (int y = 0; y <= x; ++y) {
                std::array<Wide, C> second{};
                for (int a = 0; a < C; ++a)
                    for (int b = 0; b < C; ++b)
                        second[a] += Wide(first[x][a][b]) * F[l][y][b];
                for (int z = 0; z <= y; ++z) {
                    Wide v = 0;
                    for (int a = 0; a < C; ++a)
                        v += second[a] * F[l][z][a];
                    upper[rank3(x, y, z)] += v;
                }
            }
    }
    // ceil of the bound, normalized by the number of grids, for one box-count matrix.
    constexpr std::uint64_t normalizer = 1531935201724416ULL;
    std::vector<std::uint64_t> per_grid;
    for (Wide val : upper)
        per_grid.push_back((val + normalizer - 1) / normalizer);
    std::array<int, 1000> p{}, k{};
    std::vector<int> active;
    for (int i = 0; i < 1000; ++i) {
        p[i] = rank3(i / 100, i / 10 % 10, i % 10);
        k[i] = i / 100 + i / 10 % 10 + i % 10;
        if (std::any_of(F[5][p[i]], F[5][p[i]] + C, [](auto x) { return x != 0; }))
            active.push_back(i);
    }
    std::array<Wide, 82> totals{};
    std::array<Wide, 4060> margins{};
    for (int c : active)
        for (int b : active) {
            if (b > c)
                break;
            int x = 10 * (b / 100) + c / 100, y = 10 * (b / 10 % 10) + c / 10 % 10,
                z = 10 * (b % 10) + c % 10;
            for (int a : active) {
                if (a > b)
                    break;
                auto h = per_grid[rank3(p[a], p[b], p[c])];
                auto v = per_grid[rank3(p[100 * (a / 100) + x], p[100 * (a / 10 % 10) + y],
                                        p[100 * (a % 10) + z])];
                int multiplicity = a == c ? 1 : ((a == b || b == c) ? 3 : 6);
                auto weight = Wide(multiplicity) * std::min(h, v);
                totals[k[a] + k[b] + k[c]] += weight;
                margins[rank3(k[a], k[b], k[c])] += weight;
            }
        }
    for (int k = 0; k <= 81; ++k)
        out << k << ' ' << decimal(totals[k]) << '\n';
    std::ofstream marg(std::string(argv[4]) + ".margins");
    for (int c = 0; c <= 27; ++c)
        for (int b = 0; b <= c; ++b)
            for (int a = 0; a <= b; ++a)
                marg << a << ' ' << b << ' ' << c << ' ' << decimal(margins[rank3(a, b, c)]) << '\n';
}
