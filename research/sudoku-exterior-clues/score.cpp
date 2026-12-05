#include "Mobility.hpp"

using Profiles = std::array<std::array<unsigned, 55>, 1000>;
void incoming_scores(const std::string &text, const Model &model, const Mobility &mobile,
                     Profiles &hist) {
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
    struct Candidate {
        unsigned y, step;
        bool same_column;
    };
    std::array<std::array<Candidate, 6>, 27> candidates{};
    for (int j = 0; j < 27; j++) {
        unsigned h = 0, x = im[j];
        for (int i = 0; i < 27; i++)
            if (i % 9 / 3 == j % 9 / 3 && i / 9 != j / 9) {
                unsigned y = im[i], step = (3 + (x % 9) / 3 - (y % 9) / 3) % 3;
                candidates[x][h++] = {y, step - 1, i % 9 == j % 9};
            }
    }
    std::array<std::uint64_t, 7> rank{};
    for (unsigned b = 0; b < 64; ++b)
        rank[std::popcount(b)] |= std::uint64_t(1) << b;
    std::array<int, 3> place{};
    for (int box = 0; box < 3; box++)
        place[im[3 * box] / 9] = std::array<int, 3>{100, 10, 1}[box];
    for (unsigned w = 0; w < ambiguous.size(); ++w) {
        auto good = model.allowed[w] & ~ambiguous[w];
        if (!good)
            continue;
        std::array<std::uint64_t, 6> sum{};
        for (unsigned x = 0; x < 27; ++x) {
            auto present = bit_at(w, x) & good;
            if (!present)
                continue;
            auto other_row = std::uint64_t(0), same_column = std::uint64_t(0);
            unsigned erased_word = x >= 6 ? w & ~(1u << (x - 6)) : w;
            for (const auto &candidate : candidates[x]) {
                // y is blank. The mobility table ignores its native clue.
                // Query after also clearing x, copying zero-bit lanes to one-bit lanes.
                auto possible = mobile[candidate.y][candidate.step][erased_word];
                if (x < 6)
                    possible = (possible & ~bit_at(w, x)) << (1u << x);
                possible &= ~bit_at(w, candidate.y);
                other_row |= possible;
                if (candidate.same_column)
                    same_column |= possible;
            }
            auto fixed = present & ~other_row;
            auto denied = present & ~same_column;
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
        int base = place[0] * std::popcount(w & 7u) + place[1] * std::popcount((w >> 3) & 511u) +
                   place[2] * std::popcount(w >> 12);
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
                    hist[base + place[0] * j][h] += std::popcount(bucket[h] & rank[j]);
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
    std::vector<Profiles> hist(names.size());
    auto all = layouts();
    for (std::string rep : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Model model(parse(rep), all);
        auto mobile = mobility(model.g, all);
#pragma omp parallel for schedule(dynamic)
        for (unsigned i = 0; i < names.size(); ++i)
            incoming_scores(names[i], model, mobile, hist[i]);
    }
    for (unsigned i = 0; i < names.size(); ++i) {
        out << names[i];
        for (const auto &row : hist[i])
            for (auto v : row)
                out << ' ' << v;
        out << '\n';
    }
}
