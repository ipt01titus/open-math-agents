#include "../sudoku-mixed-trades/Forcing.hpp"

// Allowable row changes in the unordered row/box relaxation after erasure.
using Mobility = std::array<std::array<Bits, 2>, 27>;
Mobility mobility(const Band &g, const std::vector<Signature> &all) {
    Mobility out;
    for (auto &cell : out)
        for (auto &v : cell)
            v.resize(1u << 21);
    for (const auto &layout : all) {
        Mask changed = 0;
        for (int i = 0; i < 27; ++i)
            if (layout[g[i]][i % 9 / 3] != i / 9)
                changed |= 1u << box_index(i);
        for (int i = 0; i < 27; ++i) {
            unsigned x = box_index(i);
            if (!(changed >> x & 1))
                continue;
            unsigned d = (layout[g[i]][i % 9 / 3] - i / 9 + 3) % 3;
            set(out[x][d - 1], ((1u << 27) - 1) ^ (changed ^ (1u << x)));
        }
    }
    for (auto &cell : out)
        for (auto &v : cell)
            down(v);
    return out;
}
std::uint64_t bit_at(unsigned w, unsigned x) {
    if (x >= 6)
        return w >> (x - 6) & 1 ? ~std::uint64_t(0) : 0;
    unsigned offset = 1u << x;
    return ~(~std::uint64_t(0) / ((std::uint64_t(1) << offset) + 1));
}
using Hist = std::array<std::array<unsigned, 55>, 28>;
void evaluate(const std::string &text, const Model &model, const Mobility &mobile, Hist &hist) {
    auto g = parse(text);
    std::array<int, 27> im;
    if (!model.alignment(g, im))
        return;
    Local local(text);
    Bits ambiguous(1u << 21);
    for (auto edge : local.edges) {
        Mask diff = 0;
        for (int j = 0; j < 27; ++j)
            if (edge >> j & 1)
                diff |= 1u << im[j];
        set(ambiguous, ((1u << 27) - 1) ^ diff);
    }
    down(ambiguous);
    std::array<std::array<int, 2>, 27> target{};
    for (int i = 0; i < 27; ++i)
        for (int d = 1; d <= 2; ++d) {
            int j = (i + 9 * d) % 27;
            auto x = im[i], y = im[j];
            int step = (y / 3 % 3 - x / 3 % 3 + 3) % 3;
            target[x][step - 1] = y;
        }
    std::array<std::uint64_t, 7> rank{};
    for (unsigned b = 0; b < 64; ++b)
        rank[std::popcount(b)] |= std::uint64_t(1) << b;
    for (unsigned w = 0; w < ambiguous.size(); ++w) {
        auto good = model.allowed[w] & ~ambiguous[w];
        if (!good)
            continue;
        std::array<std::uint64_t, 6> sum{};
        for (unsigned x = 0; x < 27; ++x) {
            auto present = bit_at(w, x) & good;
            if (!present)
                continue;
            auto a = mobile[x][0][w], b = mobile[x][1][w];
            auto fixed = present & ~(a | b);
            auto denied =
                present & ~((a & ~bit_at(w, target[x][0])) | (b & ~bit_at(w, target[x][1])));
            // Add 2 where fixed and 1 where denied but not fixed.
            auto one = denied ^ fixed;
            auto carry = (sum[0] & one) | fixed;
            sum[0] ^= one;
            for (unsigned j = 1; j < 6; ++j) {
                auto next = sum[j] & carry;
                sum[j] ^= carry;
                carry = next;
            }
        }
        unsigned n = std::popcount(w);
        std::array<std::uint64_t, 64> bucket{};
        bucket[0] = good;
        for (unsigned j = 0; j < 6; ++j)
            for (unsigned h = 0; h < (1u << j); ++h) {
                bucket[h + (1u << j)] = bucket[h] & sum[j];
                bucket[h] &= ~sum[j];
            }
        for (unsigned h = 0; h <= 54; ++h)
            if (bucket[h])
                for (unsigned j = 0; j < 7; ++j)
                    hist[n + j][h] += std::popcount(bucket[h] & rank[j]);
    }
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::vector<std::string> names;
    std::string txt;
    int orbit;
    while (in >> txt >> orbit)
        names.push_back(txt);
    std::vector<Hist> hist(names.size());
    auto all = layouts();
    for (std::string rep : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Model model(parse(rep), all);
        auto mobile = mobility(model.g, all);
#pragma omp parallel for schedule(dynamic)
        for (unsigned i = 0; i < names.size(); ++i)
            evaluate(names[i], model, mobile, hist[i]);
    }
    for (unsigned i = 0; i < names.size(); ++i) {
        out << names[i];
        for (auto row : hist[i])
            for (auto v : row)
                out << ' ' << v;
        out << '\n';
    }
}
