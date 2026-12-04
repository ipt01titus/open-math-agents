#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <numeric>
#include <stdexcept>
#include <vector>

// For a digit with at most 25 possible off-diagonal positions, compute the
// maximum number of edges having private witness permutations exactly.
inline int small_capacity(unsigned mask) {
    std::vector<int> boxes;
    for (int b = 0; b < 9; ++b) if ((mask>>b)&1u) boxes.push_back(b);
    int h = boxes.size(), count = 0;
    std::array<std::array<unsigned,9>,9> edge{};
    for (int i = 0; i < h; ++i) for (int j = 0; j < h; ++j) {
        int destination = 3*(boxes[i]/3)+boxes[j]%3;
        if (i != j && ((mask>>destination)&1u)) {
            if (count == 25) return -1;
            edge[i][j] = 1u<<count++;
        }
    }

    std::vector<unsigned> achievable(1u<<count);
    std::vector<int> perm(h);
    std::iota(perm.begin(),perm.end(),0);
    do {
        unsigned occupied = 0, moved = 0;
        for (int i = 0; i < h; ++i) {
            occupied |= 1u << (3*(boxes[i]/3)+boxes[perm[i]]%3);
            moved |= edge[i][perm[i]];
        }
        if (occupied == mask) achievable[moved] = moved;
    } while (std::next_permutation(perm.begin(),perm.end()));

    // Subset transform. Afterwards achievable[B] is the union of the supports
    // of all legal permutations whose entire moved support is contained in B.
    for (unsigned bit = 1; bit < achievable.size(); bit *= 2)
        for (unsigned base = 0; base < achievable.size(); base += 2*bit)
            for (unsigned j = 0; j < bit; ++j) achievable[base+bit+j] |= achievable[base+j];

    int best = 0;
    unsigned full = achievable.size()-1;
    for (unsigned blank = 0; blank <= full; ++blank) {
        if (count-std::popcount(blank) <= best) continue;
        int individually_supported = 0;
        for (unsigned rest = full^blank; rest; rest &= rest-1) {
            unsigned e = rest & -rest;
            if (achievable[blank|e] & e) ++individually_supported;
        }
        best = std::max(best,individually_supported);
    }
    return best;
}
