#include "../sudoku-mixed-trades/Forcing.hpp"

// Count outgoing one-cell additions that first destroy the erasure test.
// The test has just two unordered native layout types, even though its
// intersection with uniqueness has 416 native band types.
using Planes = std::array<std::uint64_t, 5>;
using Histogram = std::array<std::array<unsigned, 28>, 28>;
std::vector<Planes> losses(const Bits &ok) {
    std::vector<Planes> out(ok.size());
    for (unsigned w = 0; w < ok.size(); ++w) {
        if (!ok[w])
            continue;
        for (int x = 0; x < 27; ++x) {
            std::uint64_t bad;
            if (x < 6) {
                unsigned d = 1u << x;
                auto blank = ~std::uint64_t(0) / ((std::uint64_t(1) << d) + 1);
                bad = ok[w] & blank & ~(ok[w] >> d);
            } else {
                unsigned bit = 1u << (x - 6);
                if (w & bit)
                    continue;
                bad = ok[w] & ~ok[w | bit];
            }
            for (auto &plane : out[w]) {
                if (!bad)
                    break;
                auto next = plane & bad;
                plane ^= bad;
                bad = next;
            }
        }
    }
    return out;
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::vector<std::string> names;
    std::string text;
    int orbit;
    while (in >> text >> orbit)
        names.push_back(text);
    std::vector<Histogram> hist(names.size());
    auto all = layouts();
    std::array<std::uint64_t, 7> rank{};
    for (unsigned i = 0; i < 64; ++i)
        rank[std::popcount(i)] |= std::uint64_t(1) << i;
    for (std::string rep : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Model model(parse(rep), all);
        auto planes = losses(model.allowed);
#pragma omp parallel for schedule(dynamic)
        for (unsigned id = 0; id < names.size(); ++id) {
            std::array<int, 27> im;
            if (!model.alignment(parse(names[id]), im))
                continue;
            Local local(names[id]);
            Bits bad(1u << 21);
            for (auto edge : local.edges) {
                unsigned d = 0;
                for (int j = 0; j < 27; ++j)
                    if (edge >> j & 1)
                        d |= 1u << im[j];
                set(bad, ((1u << 27) - 1) ^ d);
            }
            down(bad);
            for (unsigned w = 0; w < bad.size(); ++w) {
                auto good = model.allowed[w] & ~bad[w];
                if (!good)
                    continue;
                std::array<std::uint64_t, 32> buckets{};
                buckets[0] = good;
                for (unsigned j = 0; j < 5; ++j)
                    for (unsigned b = 0; b < (1u << j); ++b) {
                        buckets[(1u << j) + b] = buckets[b] & planes[w][j];
                        buckets[b] &= ~planes[w][j];
                    }
                unsigned base = std::popcount(w);
                for (unsigned e = 0; e < 28; ++e)
                    if (buckets[e])
                        for (unsigned j = 0; j <= 6; ++j)
                            hist[id][base + j][e] += std::popcount(buckets[e] & rank[j]);
            }
        }
    }
    for (unsigned id = 0; id < names.size(); ++id) {
        out << names[id];
        for (auto row : hist[id])
            for (auto x : row)
                out << ' ' << x;
        out << '\n';
    }
}
