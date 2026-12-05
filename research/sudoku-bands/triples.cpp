#include "BandTypes.hpp"
#include <cstdint>
#include <fstream>
#include <map>
#include <numeric>
#include <unordered_map>
using Col = std::array<Three, 9>;
using Key = std::uint64_t;
Key key(const Col &v) {
    std::array<unsigned, 9> labels{};
    for (int c = 0; c < 9; ++c)
        for (int d : v[c])
            labels[d] += std::array{9, 3, 1}[c / 3] * (c % 3);
    std::sort(labels.begin(), labels.end());
    Key k = 0;
    for (auto a : labels)
        k = 32 * k + a;
    return k;
}
struct GeometryClasses {
    std::vector<Col> rep;
    std::unordered_map<Key, int> by_key;
    explicit GeometryClasses(const std::vector<Band> &bands) {
        for (const Band &band : bands) {
            Col c;
            for (int col = 0; col < 9; ++col)
                for (int row = 0; row < 3; ++row)
                    c[col][row] = band[row * 9 + col];
            if (by_key.contains(key(c)))
                continue;
            int id = rep.size();
            rep.push_back(c);
            for (auto stacks : orders)
                for (auto p : orders)
                    for (auto q : orders)
                        for (auto r : orders) {
                            std::array<Three, 3> a{p, q, r};
                            Col v;
                            for (int j = 0; j < 9; ++j)
                                v[j] = c[3 * stacks[j / 3] + a[j / 3][j % 3]];
                            auto [it, new_] = by_key.emplace(key(v), id);
                            if (!new_ && it->second != id)
                                throw std::logic_error("ambiguous geometry class");
                        }
        }
        if (rep.size() != 44)
            throw std::logic_error("expected 44 column classes");
    }
};
// Complement the three-digit columns of one strip within a stack. Each digit
// must choose one of the other two columns for the second strip.
using Stack = std::array<Three, 3>;
using Pair = std::array<Stack, 2>;
std::vector<Pair> options(const Col &c, int t) {
    std::vector<Pair> result;
    for (int s = 0; s < 512; ++s) {
        Pair p{};
        std::array<std::array<int, 3>, 2> n{};
        bool ok = true;
        for (int j = 0; j < 3 && ok; ++j)
            for (int d : c[3 * t + j]) {
                int k = (s >> d) & 1;
                int u = (j + 1 + k) % 3, v = (j + 2 - k) % 3;
                if (n[0][u] == 3 || n[1][v] == 3) {
                    ok = false;
                    break;
                }
                p[0][u][n[0][u]++] = d;
                p[1][v][n[1][v]++] = d;
            }
        if (ok)
            result.push_back(p);
    }
    if (result.size() != 56)
        throw std::logic_error("wrong number of stack allocations");
    return result;
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    Catalogue cat;
    std::vector<int> seen(2612736, -1);
    std::vector<Band> reps;
    for (int i = 0; i < int(seen.size()); ++i)
        if (seen[i] < 0) {
            auto s = cat.unrank(i);
            int id = reps.size();
            reps.push_back(s);
            cat.mark(s, seen, id);
        }
    GeometryClasses gc(reps);
    std::ofstream fills(argv[1]), tri(argv[2]);
    for (int t = 0; t < 44; ++t) {
        const auto &c = gc.rep[t];
        std::map<int, int> counts;
        Band s;
        std::array<int, 3> used{};
        auto go = [&](auto &self, int j) -> void {
            if (j == 9) {
                std::array<int, 9> ren;
                for (int k = 0; k < 9; ++k)
                    ren[s[k]] = k;
                Band x;
                for (int k = 0; k < 27; ++k)
                    x[k] = ren[s[k]];
                ++counts[seen[cat.rank(x)]];
                return;
            }
            for (auto p : orders) {
                bool ok = true;
                for (int r = 0; r < 3; ++r) {
                    s[r * 9 + j] = c[j][p[r]];
                    if (used[r] & (1 << s[r * 9 + j]))
                        ok = false;
                }
                if (!ok)
                    continue;
                for (int r = 0; r < 3; ++r)
                    used[r] ^= 1 << s[r * 9 + j];
                self(self, j + 1);
                for (int r = 0; r < 3; ++r)
                    used[r] ^= 1 << s[r * 9 + j];
            }
        };
        go(go, 0);
        for (auto [k, n] : counts)
            fills << t << ' ' << k << ' ' << n << '\n';
        auto a = options(c, 0), b = options(c, 1), e = options(c, 2);
        std::array<std::array<int, 44>, 44> times{};
        for (const auto &x : a)
            for (const auto &y : b)
                for (const auto &z : e) {
                    int ids[2];
                    for (int h = 0; h < 2; ++h) {
                        Col im;
                        for (int i = 0; i < 3; ++i) {
                            im[i] = x[h][i];
                            im[3 + i] = y[h][i];
                            im[6 + i] = z[h][i];
                        }
                        ids[h] = gc.by_key.at(key(im));
                    }
                    ++times[ids[0]][ids[1]];
                }
        for (int a = 0; a < 44; ++a)
            for (int b = 0; b < 44; ++b)
                if (times[a][b])
                    tri << t << ' ' << a << ' ' << b << ' ' << times[a][b] << '\n';
    }
}
