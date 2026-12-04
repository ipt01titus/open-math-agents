#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <unordered_map>
#include <stdexcept>
#include <vector>

namespace strip_layouts {
using Nine = std::array<int,9>;
using Three = std::array<int,3>;
struct Layout {
    std::array<Three,9> row{};                     // row[digit][box]
    std::array<std::array<unsigned,3>,3> group{};   // digit bitsets [box][row]
};

// Six bits describe one digit in a band (or in the transposed stack).
// Low bits mark hole boxes. High bits allow a change of column within the
// home box, either from a hole or after erasing this digit's given there.
inline int signature(unsigned mask, int strip, bool transpose) {
    int holes = 0, can_change_column = 0;
    for (int s = 0; s < 3; ++s) {
        int box = transpose ? 3*s+strip : 3*strip+s;
        int hole = (mask>>box)&1;
        int n = std::popcount(mask & (transpose ? (7u<<(3*s)) : (73u<<s)));
        holes |= hole<<s;
        if (n>hole) can_change_column |= 1<<s;
    }
    return holes|(can_change_column<<3);
}

inline bool all_givens_on_cycles(unsigned holes, const std::array<unsigned,9>& arcs) {
    std::array<unsigned,9> reach{};
    for (int i = 0; i < 9; ++i) if ((holes>>i)&1u) reach[i] = arcs[i];
    for (unsigned z = holes; z; z &= z-1) {
        int k = std::countr_zero(z);
        for (int i = 0; i < 9; ++i) if ((reach[i]>>k)&1u) reach[i] |= reach[k];
    }
    for (int i = 0; i < 9; ++i) if (!((holes>>i)&1u)) {
        bool on_cycle = false;
        for (unsigned j = arcs[i]&holes; j; j &= j-1)
            if ((reach[std::countr_zero(j)]>>i)&1u) { on_cycle = true; break; }
        if (!on_cycle) return false;
    }
    return true;
}

inline bool viable(const Nine& codes, const Layout& layout, const Three& holes) {
    // All three boxes use the same positions of the nine digits in their rows.
    for (int s = 0; s < 3; ++s) {
        std::array<unsigned,9> arcs{};
        for (int d = 0; d < 9; ++d) {
            unsigned destinations = 0;
            for (int t = 0; t < 3; ++t) if (codes[d]&(1<<t))
                destinations |= layout.group[s][layout.row[d][t]];
            unsigned home_row = layout.group[s][layout.row[d][s]];
            if (codes[d]&(8<<s)) destinations |= home_row;
            else destinations &= ~home_row;
            arcs[d] = destinations & ~(1u<<d);
            if (!(holes[s]&(1<<d)) && !(arcs[d]&holes[s])) return false;
        }
        if (!all_givens_on_cycles(holes[s],arcs)) return false;
    }
    // Within a physical row, changing boxes requires a hole in the destination
    // box. Staying in the same box requires a different available column.
    for (int r = 0; r < 3; ++r) {
        unsigned blank = 0;
        std::array<unsigned,9> arcs{};
        for (int s = 0; s < 3; ++s)
            for (unsigned cells = layout.group[s][r]; cells; cells &= cells-1) {
                int d = std::countr_zero(cells);
                if (codes[d]&(1<<s)) blank |= 1u<<d;
                for (int t = 0; t < 3; ++t) {
                    int bit = (t==s ? 8 : 1)<<t;
                    if (codes[d]&bit) arcs[d] |= layout.group[t][r];
                }
                arcs[d] &= ~(1u<<d);
            }
        if (!all_givens_on_cycles(blank,arcs)) return false;
    }
    return true;
}

class Layouts {
    std::unordered_map<std::uint64_t,bool> cache;
    std::array<std::array<unsigned char,64>,6> box_permutations{};
    static std::uint64_t sorted_key(Nine& codes) {
        std::sort(codes.begin(),codes.end());
        std::uint64_t key=0;
        for (int code : codes) key=(key<<6)|code;
        return key;
    }
    void generate(int d, Layout& layout) {
        if (d==9) {
            all.push_back(layout);
            return;
        }
        Three row{0,1,2};
        do {
            bool room = true;
            for (int s = 0; s < 3; ++s) if (std::popcount(layout.group[s][row[s]])==3) room = false;
            if (room) {
                layout.row[d] = row;
                for (int s = 0; s < 3; ++s) layout.group[s][row[s]] |= 1u<<d;
                generate(d+1,layout);
                for (int s = 0; s < 3; ++s) layout.group[s][row[s]] ^= 1u<<d;
            }
            if (d==0) break;  // Fix one digit by permuting the three rows.
        } while (std::next_permutation(row.begin(),row.end()));
    }
public:
    std::vector<Layout> all;
    Layouts() {
        Three order{0,1,2};
        int index=0;
        do {
            for (int code=0; code<64; ++code)
                for (int i=0; i<6; ++i) if (code&(1<<i))
                    box_permutations[index][code]|=1u<<(order[i%3]+3*(i/3));
            ++index;
        } while (std::next_permutation(order.begin(),order.end()));
        Layout layout{};
        generate(0,layout);
        if (all.size()!=15680) throw std::logic_error("wrong number of strip layouts");
    }
    bool possible(Nine codes) {
        auto key=sorted_key(codes);
        if (auto it=cache.find(key); it!=cache.end()) return it->second;
        // Reordering a strip's three boxes preserves existence of a layout.
        // Look up the original key first, so repeated queries need no remap.
        auto canonical=key;
        Nine best=codes;
        for (int p=1; p<6; ++p) {
            Nine image;
            for (int d=0; d<9; ++d) image[d]=box_permutations[p][codes[d]];
            auto k=sorted_key(image);
            if (k<canonical) { canonical=k; best=image; }
        }
        if (auto it=cache.find(canonical); it!=cache.end()) {
            bool exists=it->second;
            cache.emplace(key,exists);
            return exists;
        }
        codes=best;
        Three holes{};
        for (int d=0; d<9; ++d) for (int s=0; s<3; ++s) if (codes[d]&(1<<s)) holes[s]|=1<<d;
        bool exists = std::any_of(all.begin(),all.end(),[&](const Layout& layout) {
            return viable(codes,layout,holes);
        });
        cache.emplace(canonical,exists);
        cache.emplace(key,exists);
        return exists;
    }
};
}
