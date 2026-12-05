#include "Forcing.hpp"
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    auto all = layouts();
    std::array<Model, 2> models{Model(parse("123456789456789123789123456"), all),
                                Model(parse("123456789457189236698237145"), all)};
    std::array<std::uint64_t, 7> rank{};
    for (unsigned i = 0; i < 64; ++i)
        rank[std::popcount(i)] |= std::uint64_t(1) << i;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]), boxes(argv[3]);
    std::string txt;
    int orbit;
    while (in >> txt >> orbit) {
        Band b = parse(txt);
        std::array<int, 27> im;
        int t = 0;
        while (t < 2 && !models[t].alignment(b, im))
            ++t;
        if (t == 2)
            throw std::logic_error("unordered layout");
        Bits ambiguous(1u << 21);
        Local local(txt);
        for (auto e : local.edges) {
            Mask changed = 0;
            for (int i = 0; i < 27; ++i)
                if (e >> i & 1)
                    changed |= 1u << im[i];
            set(ambiguous, ((1u << 27) - 1) ^ changed);
        }
        down(ambiguous);
        std::array<unsigned, 28> hist{};
        std::array<unsigned, 1000> bybox{};
        for (unsigned w = 0; w < ambiguous.size(); ++w) {
            auto good = models[t].allowed[w] & ~ambiguous[w];
            auto k = std::popcount(w);
            int x = std::popcount(w & 7), y = std::popcount((w >> 3) & 511), z = std::popcount(w >> 12);
            for (int j = 0; j < 7; ++j) {
                auto hits = std::popcount(good & rank[j]);
                hist[k + j] += hits;
                bybox[(x + j) * 100 + y * 10 + z] += hits;
            }
        }
        boxes << txt;
        for (int a = 0; a < 10; ++a)
            for (int b = 0; b < 10; ++b)
                for (int c = 0; c < 10; ++c) {
                    Three canonical;
                    for (int j = 0; j < 3; ++j)
                        canonical[im[3 * j] / 9] = Three{a, b, c}[j];
                    boxes << ' ' << bybox[100 * canonical[0] + 10 * canonical[1] + canonical[2]];
                }
        boxes << '\n';
        out << txt;
        for (auto n : hist)
            out << ' ' << n;
        out << '\n';
    }
}
