#include "Patterns.hpp"
#include <fstream>
bool body_shape(Mask e, int s) {
    unsigned cols[3]{};
    for (int r = 0; r < 3; ++r)
        cols[r] = (e >> (9 * r)) & 511;
    std::sort(cols, cols + 3);
    return cols[0] == 0 && cols[1] == cols[2] && std::popcount(cols[1]) == 3 &&
           std::popcount(cols[1] & (7u << (3 * s))) == 2;
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1]);
    Classes names(in);
    std::ofstream out(argv[2]);
    unsigned maximum = 0;
    for (int id = 0; id < 44; ++id) {
        const auto &pat = names.representatives[id];
        auto native = fillings(pat);
        auto code = digit_codes(pat);
        std::vector<unsigned> potential(native.size());
        for (int s = 0; s < 3; ++s)
            for (int a = 0; a < 9; ++a)
                for (int b = a + 1; b < 9; ++b) {
                    auto changed = swap_stack(pat, s, a, b);
                    unsigned body = 0, leg = 0;
                    if (digit_codes(changed) != code) {
                        auto other = fillings(changed);
                        for (auto &g : native) {
                            if (!(g[0] < g[9] && g[9] < g[18]))
                                continue;
                            auto before = body;
                            std::vector<Mask> base, alt;
                            for (const auto &v : native) {
                                auto e = difference(g, v);
                                if (e && std::popcount(e) <= 6)
                                    base.push_back(e);
                            }
                            for (const auto &v : other) {
                                auto e = difference(g, v);
                                if (std::popcount(e) <= 6)
                                    alt.push_back(e);
                            }
                            for (Mask e : alt) {
                                if (std::popcount(e) == 2) {
                                    auto i = std::countr_zero(e), j = 31 - std::countl_zero(e);
                                    if (i / 9 == j / 9 && i % 9 / 3 == s && j % 9 / 3 == s)
                                        leg += 6;
                                } else if (body_shape(e, s)) {
                                    // With the six cells hidden, each of the two possible
                                    // column systems must have exactly one band filling.
                                    if (std::any_of(base.begin(), base.end(),
                                                    [&](Mask f) { return !(f & ~e); }))
                                        continue;
                                    if (std::count_if(alt.begin(), alt.end(),
                                                      [&](Mask f) { return !(f & ~e); }) == 1)
                                        body += 6;
                                }
                            }
                            potential[&g - native.data()] += (body - before) / 6;
                        }
                    }
                    out << id << ' ' << test_id(s, a, b) << ' ' << body << ' ' << leg << '\n';
                }
        maximum = std::max(maximum, *std::max_element(potential.begin(), potential.end()));
    }
    std::ofstream maxout(std::string(argv[2]) + ".max");
    maxout << maximum << '\n';
}
