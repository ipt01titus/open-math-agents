#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace box_cycles {
// A cell is classified by the destinations that its original digit could use
// when it moves. Holes of class fixed cannot occur on a nontrivial cycle.
enum CellKind { hole_row, hole_column, hole_any, hole_fixed, clue_row, clue_column, clue_any };
constexpr int decimal_place[] = {1, 10, 100, 1000, 10000, 100000, 0};
constexpr unsigned full = 511;

struct Rectangle {
    int kind, rows, columns;
    constexpr bool operator==(const Rectangle&) const = default;
};

// These are the possible proper subrectangles of the broad cell classes.
// Rectangles for a given are computed after erasing that one given.
constexpr std::array<Rectangle,10> modes{{
    {hole_row,1,2}, {hole_column,2,1}, {hole_any,2,2}, {hole_any,2,3}, {hole_any,3,2},
    {clue_row,1,2}, {clue_column,2,1}, {clue_any,2,2}, {clue_any,2,3}, {clue_any,3,2}
}};

inline unsigned mode_bit(Rectangle rectangle) {
    auto it = std::find(modes.begin(), modes.end(), rectangle);
    return it == modes.end() ? 0u : (1u << (it-modes.begin()));
}

class LayoutCounts {
    std::array<unsigned,9> row{}, column{}, moves{};
    std::array<unsigned,9> viable_clues{};
    int anchor_kind;
    unsigned rectangle = 0;

    // The decimal key records six class counts. The remaining one follows
    // from the fixed number of cells in a box.
    void assign_clues(unsigned remaining, int key, bool admissible) {
        if (remaining == 0) {
            good[key] += admissible;
            return;
        }
        int x = std::countr_zero(remaining);
        for (int kind = clue_row; kind <= clue_any; ++kind)
            assign_clues(remaining & (remaining-1), key+decimal_place[kind],
                         admissible && (viable_clues[x] & (1u<<kind)));
    }

    void evaluate(unsigned clues, int key) {
        unsigned holes = full^clues;
        std::array<unsigned,9> reach{};
        for (int x = 0; x < 9; ++x) if ((holes>>x)&1u) reach[x] = moves[x];
        // Transitive closure uses only holes as intermediate vertices.
        for (int z = 0; z < 9; ++z) if ((holes>>z)&1u)
            for (int x = 0; x < 9; ++x) if ((reach[x]>>z)&1u) reach[x] |= reach[z];

        bool anchored_clue_works = true;
        for (int x = 0; x < 9; ++x) if ((clues>>x)&1u) {
            unsigned towards = 0;
            for (int z = 0; z < 9; ++z)
                if (((holes>>z)&1u) && ((reach[z]>>x)&1u)) towards |= 1u<<z;
            viable_clues[x] = 0;
            if (towards & row[x]) viable_clues[x] |= 1u<<clue_row;
            if (towards & column[x]) viable_clues[x] |= 1u<<clue_column;
            if (towards) viable_clues[x] |= 1u<<clue_any;
            if (x==0 && anchor_kind>=clue_row) anchored_clue_works = towards & rectangle;
        }
        if (anchor_kind >= clue_row)
            assign_clues(clues^1u,key+decimal_place[anchor_kind],anchored_clue_works);
        else
            assign_clues(clues,key,true);
    }

    void assign_holes(int pos, unsigned clues, int key) {
        if (pos == 9) {
            evaluate(clues,key);
            return;
        }
        assign_holes(pos+1,clues|(1u<<pos),key);
        std::array<unsigned,4> destinations{row[pos], column[pos], full, 0};
        for (int kind = hole_row; kind <= hole_fixed; ++kind) {
            moves[pos] = destinations[kind];
            assign_holes(pos+1,clues,key+decimal_place[kind]);
        }
    }

public:
    std::vector<int> good = std::vector<int>(1000000);
    explicit LayoutCounts(Rectangle anchor = {-1,0,0}) : anchor_kind(anchor.kind) {
        for (int x = 0; x < 9; ++x) {
            row[x] = 7u << (3*(x/3));
            column[x] = 73u << (x%3);
        }
        if (anchor_kind < 0) assign_holes(0,0,0);
        else {
            for (int r = 0; r < anchor.rows; ++r)
                for (int c = 0; c < anchor.columns; ++c) rectangle |= 1u<<(3*r+c);
            if (anchor_kind < clue_row) {
                moves[0] = rectangle;
                assign_holes(1,0,decimal_place[anchor_kind]);
            } else assign_holes(1,1u,0);
        }
    }

};


// Only existence matters. Bit 10 means no colouring works even without an
// anchor. Each of the ten low bits refers to a particular anchor rectangle.
class Tables {
public:
    std::vector<unsigned short> impossible = std::vector<unsigned short>(1000000);
    Tables() {
        LayoutCounts basic;
        for (int k=0; k<int(impossible.size()); ++k)
            if (!basic.good[k]) impossible[k] |= 1024;
        for (unsigned j=0; j<modes.size(); ++j) {
            LayoutCounts anchored(modes[j]);
            for (int k=0; k<int(impossible.size()); ++k)
                if (!anchored.good[k]) impossible[k] |= 1u<<j;
        }
    }
};
}
