#pragma once
#include "../sudoku-mixed-trades/Forcing.hpp"

// After conditioning on the nine clue bits of one box, retain the two remaining
// box ranks. All statistics below are invariant under permutations within a box.
constexpr Mask all27 = (1u << 27) - 1;

int rotate(int index, int held) { return 9 * ((index / 9 + 2 - held + 3) % 3) + index % 9; }

Bits rotate_cube(const Bits &old, int held) {
    if (held == 2)
        return old;
    Bits out(1u << 21);
    for (unsigned w = 0; w < old.size(); ++w) {
        auto word = old[w];
        while (word) {
            unsigned mask = w * 64 + std::countr_zero(word);
            word &= word - 1;
            unsigned rotated = 0;
            for (int box = 0; box < 3; ++box)
                rotated |= ((mask >> (9 * box)) & 511u) << rotate(9 * box, held);
            set(out, rotated);
        }
    }
    return out;
}

// Pack the exterior masks of each ordered rank pair contiguously, so that
// the common-neighbour count of any two box masks is a bitset intersection.
#ifdef __BMI2__
#include <immintrin.h>
#endif
std::uint64_t extract(std::uint64_t x, std::uint64_t bits) {
#ifdef __BMI2__
    return _pext_u64(x, bits);
#else
    std::uint64_t out = 0, place = 1;
    while (bits) {
        auto b = bits & -bits;
        if (x & b)
            out |= place;
        place <<= 1;
        bits ^= b;
    }
    return out;
#endif
}
struct Slice {
    unsigned group, word, shift, length;
    std::uint64_t keep;
};
using Packed = std::array<std::vector<std::uint64_t>, 100>;
Packed pack_rows(const Bits &good) {
    std::array<std::vector<std::uint64_t>, 100> data;
    std::array<unsigned, 100> lengths{}, widths{};
    std::array<std::array<Slice, 7>, 4096> slices{};
    std::array<std::uint64_t, 7> rank{};
    for (unsigned b = 0; b < 64; ++b)
        rank[std::popcount(b)] |= std::uint64_t(1) << b;
    for (unsigned w = 0; w < 4096; ++w)
        for (unsigned j = 0; j < 7; ++j) {
            unsigned a = std::popcount(w & 7) + j, b = std::popcount(w >> 3);
            unsigned g = 10 * a + b, len = std::popcount(rank[j]), start = lengths[g];
            slices[w][j] = {g, start / 64, start % 64, len, rank[j]};
            lengths[g] += len;
        }
    for (unsigned g = 0; g < 100; ++g) {
        widths[g] = (lengths[g] + 63) / 64;
        data[g].resize(512 * widths[g]);
    }
    for (unsigned m = 0; m < 512; ++m)
        for (unsigned w = 0; w < 4096; ++w) {
            auto word = good[4096 * m + w];
            if (!word)
                continue;
            for (auto s : slices[w]) {
                auto bits = extract(word, s.keep);
                auto dest = data[s.group].data() + m * widths[s.group] + s.word;
                dest[0] |= bits << s.shift;
                if (s.shift + s.length > 64)
                    dest[1] |= bits >> (64 - s.shift);
            }
        }
    return data;
}
