#include "Patterns.hpp"
#include <fstream>
#include <limits>
#include <numeric>
using Hist = std::array<long long, 28>;
constexpr int levels = 16, base = levels + 1;
using Index = std::array<int, 3>;
struct Record {
    int group;
    bool same;
    unsigned body = 0, leg = 0;
};
int main(int argc, char **argv) {
    if (argc != 5)
        return 2;
    std::ifstream bands(argv[1]), local(argv[2]), eight(argv[4]);
    Classes classes(bands);
    std::array<std::array<Record, 108>, 44> rec{};
    std::array<int, 44> fillings{};
    for (int c = 0; c < 44; ++c) {
        std::array<Hist, 109> hist{};
        std::array<int, 109> same{};
        for (int h = 0; h <= 108; ++h) {
            int id, t, n;
            local >> id >> t >> same[h] >> n;
            if (id != c || t != h)
                throw std::logic_error("order");
            fillings[c] = n;
            for (auto &x : hist[h])
                local >> x;
        }
        for (int h = 0; h < 108; ++h)
            rec[c][h] = {std::min(levels - 1, int(levels * hist[h][9] / hist[108][9])), bool(same[h])};
    }
    for (int c = 0; c < 44; ++c)
        for (int h = 0; h < 108; ++h) {
            int a, b;
            eight >> a >> b >> rec[c][h].body >> rec[c][h].leg;
            if (!eight || a != c || b != h)
                throw std::logic_error("shape data");
        }
    using Wide = unsigned __int128;
    Wide total_eight = 0;
    const int keys = 44 * base;
    // The rank of a sorted triple with repetitions saves space.
    auto rank = [](int a, int b, int c) {
        if (a > b)
            std::swap(a, b);
        if (b > c)
            std::swap(b, c);
        if (a > b)
            std::swap(a, b);
        return (c * (c + 1) * (c + 2)) / 6 + b * (b + 1) / 2 + a;
    };
    std::vector<std::int64_t> output((std::int64_t(keys) * (keys + 1) * (keys + 2)) / 6);
    std::array<std::int64_t, 5> tested{};
    for (int c = 0; c < 44; ++c) {
        auto pattern = classes.representatives[c];
        std::int64_t m = classes.orbit[c] * 362880 / fillings[c];
        if (m * fillings[c] != classes.orbit[c] * 362880)
            throw std::logic_error("multiplicity");
        auto a = options(pattern, 0), b = options(pattern, 1), e = options(pattern, 2);
        // Accumulate the several identical profiles of swaps before expanding their unions.
        std::map<std::uint64_t, int> profile;
        std::uint64_t eight_count = 0;
        for (auto &x : a)
            for (auto &y : b)
                for (auto &z : e) {
                    auto u = classes.locate(assemble(x[0], y[0], z[0]));
                    auto v = classes.locate(assemble(x[1], y[1], z[1]));
                    std::array<int, 4> thresholds{-1, -1, -1, -1};
                    std::array<int, 36> pair_u, pair_v;
                    for (int d = 0; d < 9; ++d)
                        for (int f = d + 1; f < 9; ++f) {
                            int p = pair_id(d, f);
                            pair_u[p] = pair_id(u.labels[d], u.labels[f]);
                            pair_v[p] = pair_id(v.labels[d], v.labels[f]);
                        }
                    for (int t = 0; t < 3; ++t)
                        for (int p = 0; p < 36; ++p) {
                            auto r0 = rec[c][36 * t + p], r1 = rec[u.id][36 * u.stacks[t] + pair_u[p]],
                                 r2 = rec[v.id][36 * v.stacks[t] + pair_v[p]];
                            int keep = r0.same + r1.same + r2.same;
                            if (keep == 3)
                                continue;
                            if (keep == 2)
                                throw std::logic_error("only one band changed");
                            if (keep == 1) {
                                auto one = r0, two = r1;
                                unsigned fill = fillings[v.id];
                                if (r0.same) {
                                    one = r1;
                                    two = r2;
                                    fill = fillings[c];
                                } else if (r1.same) {
                                    one = r0;
                                    two = r2;
                                    fill = fillings[u.id];
                                }
                                eight_count +=
                                    std::uint64_t(fill) * (std::uint64_t(one.body) * two.leg +
                                                           std::uint64_t(two.body) * one.leg);
                            }
                            int which = r0.same ? 0 : (r1.same ? 1 : (r2.same ? 2 : 3));
                            int floor =
                                std::min({r0.same ? levels : r0.group, r1.same ? levels : r1.group,
                                          r2.same ? levels : r2.group});
                            thresholds[which] = std::max(thresholds[which], floor);
                        }
                    std::uint64_t code = 44 * u.id + v.id;
                    for (int f : thresholds)
                        code = code * base + f + 1;
                    ++profile[code];
                }
        total_eight += Wide(m) * eight_count;
        for (const auto &[code, frequency] : profile) {
            auto val = code;
            std::array<int, 4> th;
            for (int i = 3; i >= 0; --i) {
                th[i] = int(val % base) - 1;
                val /= base;
            }
            Index ids{c, int(val / 44), int(val % 44)};
            std::int64_t weight = m * frequency;
            int active = 0;
            for (int h = 0; h < 4; ++h)
                if (th[h] >= 0)
                    active |= 1 << h;
            tested[std::popcount(unsigned(active))] += weight;
            int subset = active;
            for (;;) {
                Index limits{levels, levels, levels};
                for (int h = 0; h < 4; ++h)
                    if (subset >> h & 1)
                        for (int j = 0; j < 3; ++j)
                            if (j != h)
                                limits[j] = std::min(limits[j], th[h]);
                int i = rank(base * ids[0] + limits[0], base * ids[1] + limits[1],
                             base * ids[2] + limits[2]);
                output[i] += (std::popcount(unsigned(subset)) % 2 ? -weight : weight);
                if (!subset)
                    break;
                subset = (subset - 1) & active;
            }
        }
    }
    std::ofstream out(argv[3]);
    for (int c = 0; c < keys; ++c)
        for (int b = 0; b <= c; ++b)
            for (int a = 0; a <= b; ++a) {
                auto v = output[rank(a, b, c)];
                if (v)
                    out << a << ' ' << b << ' ' << c << ' ' << v << '\n';
            }
    std::string digits;
    do {
        digits += char('0' + total_eight % 10);
        total_eight /= 10;
    } while (total_eight);
    std::reverse(digits.begin(), digits.end());
    std::ofstream report(std::string(argv[3]) + ".incidence");
    report << "eight " << digits << '\n';
    for (auto count : tested)
        std::cerr << count << ' ';
    std::cerr << '\n';
}
