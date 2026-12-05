#include "Counting.hpp"
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    std::ifstream in(argv[1]);
    Classes classes(in);
    int radius = std::stoi(argv[2]);
    std::ofstream out(argv[3]);
    for (int id = 0; id < 44; ++id) {
        const auto &c = classes.representatives[id];
        auto all = fillings(c);
        std::array<std::vector<Band>, 108> alternatives;
        std::array<bool, 108> same{};
        auto codes = digit_codes(c);
        for (int t = 0; t < 3; ++t)
            for (int d = 0; d < 9; ++d)
                for (int e = d + 1; e < 9; ++e) {
                    int h = test_id(t, d, e);
                    auto swapped = swap_stack(c, t, d, e);
                    same[h] = digit_codes(swapped) == codes;
                    if (!same[h])
                        alternatives[h] = fillings(swapped);
                }
        std::array<Polynomial, 109> sum{};
        for (const auto &g : all) {
            if (!(g[0] < g[9] && g[9] < g[18]))
                continue;
            LocalCounts local(g, all);
            auto native = local.with_holes(0);
            for (int k = 0; k <= 27; ++k)
                sum[108][k] += 6 * native[k];
            for (int h = 0; h < 108; ++h) {
                auto a = same[h] ? native : local.accepts(g, alternatives[h], radius);
                for (int k = 0; k <= 27; ++k)
                    sum[h][k] += 6 * a[k];
            }
        }
        for (int h = 0; h <= 108; ++h) {
            out << id << ' ' << h << ' ' << (h < 108 && same[h] ? 1 : 0) << ' ' << all.size();
            for (auto v : sum[h])
                out << ' ' << v;
            out << '\n';
        }
        out.flush();
    }
}
