#pragma once
#include "Packed.hpp"
#include <map>
#include <sstream>

// For a digit native to y in the marked box, index the exterior clue masks
// for which it can move one or two box-rows. The marked-box row is queried
// after deleting x, so every retained clue is respected.
struct Moves {
    std::array<std::array<Packed, 2>, 9> row;
    Moves(const Model &model, int held, const std::vector<Signature> &layouts) {
        std::array<std::array<Bits, 2>, 9> raw;
        for (auto &cell : raw)
            for (auto &side : cell)
                side.resize(1u << 21);
        for (const auto &l : layouts) {
            unsigned delta = 0;
            for (int j = 0; j < 27; j++)
                if (l[model.g[j]][j % 9 / 3] != j / 9)
                    delta |= 1u << rotate(box_index(j), held);
            for (int j = 0; j < 27; j++)
                if (j % 9 / 3 == held) {
                    int d = (3 + l[model.g[j]][held] - j / 9) % 3;
                    if (d)
                        set(raw[3 * (j / 9) + j % 3][d - 1], all27 ^ delta);
                }
        }
        for (int y = 0; y < 9; y++)
            for (int d = 0; d < 2; d++) {
                down(raw[y][d]);
                row[y][d] = pack_rows(raw[y][d]);
                Bits{}.swap(raw[y][d]);
            }
    }
};
