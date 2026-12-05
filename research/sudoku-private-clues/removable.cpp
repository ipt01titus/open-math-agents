#include "../sudoku-mixed-trades/Forcing.hpp"

// For every band count masks by rank and by how many individual deletions
// preserve uniqueness with the complementary 54 cells fixed.
using Histogram = std::array<std::array<unsigned, 28>, 28>;
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    auto all = layouts();
    std::array<Model, 2> models{Model(parse("123456789456789123789123456"), all),
                                Model(parse("123456789457189236698237145"), all)};
    std::array<std::uint64_t, 7> rank{};
    for (unsigned b = 0; b < 64; ++b)
        rank[std::popcount(b)] |= std::uint64_t(1) << b;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::string text;
    int orbit;
    while (in >> text >> orbit) {
        Local local(text);
        Band native = parse(text);
        std::array<int, 27> im;
        int t = 0;
        while (t < 2 && !models[t].alignment(native, im))
            ++t;
        if (t == 2)
            throw std::logic_error("unordered band");
        Bits ambiguous(1u << 21);
        for (Mask edge : local.edges) {
            unsigned d = 0;
            for (int j = 0; j < 27; ++j)
                if (edge >> j & 1)
                    d |= 1u << im[j];
            set(ambiguous, ((1u << 27) - 1) ^ d);
        }
        down(ambiguous);
        Histogram ordinary{}, filtered{};
        for (unsigned w = 0; w < ambiguous.size(); ++w) {
            auto proper = ~ambiguous[w];
            if (!proper)
                continue;
            // Group bits by the number of alternative-solution private clues.
            // Private means deletion exposes an alternative native band.
            std::array<std::uint64_t, 28> groups{};
            groups[0] = proper;
            int top = 0;
            for (unsigned d = 0; d < 27; ++d) {
                std::uint64_t witness;
                if (d < 6) {
                    unsigned jump = 1u << d;
                    auto low = ~std::uint64_t(0) / ((std::uint64_t(1) << jump) + 1);
                    witness = (ambiguous[w] & low) << jump;
                } else {
                    unsigned jump = 1u << (d - 6);
                    witness = w & jump ? ambiguous[w ^ jump] : 0;
                }
                witness &= proper;
                if (!witness)
                    continue;
                if (groups[top] & witness)
                    ++top;
                for (int e = top; e > 0; --e)
                    groups[e] = (groups[e] & ~witness) | (groups[e - 1] & witness);
                groups[0] &= ~witness;
            }
            int base = std::popcount(w);
            for (int e = 0; e <= top; ++e)
                if (groups[e]) {
                    auto both = groups[e] & models[t].allowed[w];
                    for (int j = 0; j <= 6; ++j) {
                        auto n = std::popcount(groups[e] & rank[j]);
                        if (!n)
                            continue;
                        ordinary[base + j][base + j - e] += n;
                        filtered[base + j][base + j - e] += std::popcount(both & rank[j]);
                    }
                }
        }
        out << text;
        for (auto *table : {&ordinary, &filtered})
            for (auto row : *table)
                for (auto v : row)
                    out << ' ' << v;
        out << '\n';
    }
}
