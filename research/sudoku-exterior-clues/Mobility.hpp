#pragma once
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
