#pragma once
#include "StripLayouts.hpp"
#include <set>
#include <fstream>
#include <numeric>
#include "BoxCycles.hpp"
#include "SmallCapacities.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <map>
#include <utility>
#include <vector>

using Mask = unsigned;
using Wide = unsigned __int128;

constexpr Mask full = 511;
using Nine = std::array<int, 9>;


int size(Mask m) { return std::popcount(m); }
bool contains(Mask m, int i) { return (m & (1u << i)) != 0; }

Mask representative(Mask mask) {
    std::array<int, 3> bands{0, 1, 2};
    std::vector<Mask> images;
    do {
        std::array<int, 3> stacks{0, 1, 2};
        do {
            auto image = [&](Mask m, bool transpose) {
                Mask result = 0;
                for (int b = 0; b < 9; ++b) if (contains(m,b)) {
                    int r = bands[b/3], c = stacks[b%3];
                    result |= 1u << (transpose ? 3*c+r : 3*r+c);
                }
                return result;
            };
            for (bool transpose : {false,true})
                images.push_back(image(mask,transpose));
        } while (std::next_permutation(stacks.begin(), stacks.end()));
    } while (std::next_permutation(bands.begin(), bands.end()));
    return *std::min_element(images.begin(),images.end());
}

struct Shape {
    Mask holes = 0, representative = 0;
    int clues = 0, capacity = 0;
    // Nine independent byte counters. Each coordinate sum is at most 81.
    Wide rectangle_area = 0;
    Mask mobile = 0;
    Nine key{}, signature{};
    std::array<unsigned,9> modes{};
    std::array<signed char, 512> balance{};
};

using ShapeGroups = std::array<std::vector<Shape>, 7>;

ShapeGroups make_shapes() {
    std::map<Mask,int> small;
    ShapeGroups groups;
    for (Mask holes = 0; holes <= full; ++holes) {
        std::array<int, 3> rows{}, columns{};
        for (int j = 0; j < 3; ++j) {
            rows[j] = size(holes & (7u << (3*j)));
            columns[j] = size(holes & (73u << j));
        }
        if (std::ranges::min(rows) == 0 && std::ranges::min(columns) == 0) continue;
        Shape s;
        s.holes = holes;
        s.clues = 9-size(holes);
        const auto shape_rep=representative(holes);
        s.representative=shape_rep;
        Nine extra{};
        int edges = 0;
        for (int b = 0; b < 9; ++b) {
            Wide unit = Wide(1) << (8*b);
            int r = rows[b/3], c = columns[b%3];
            bool hole = contains(holes,b);
            int kind;
            using namespace box_cycles;
            if (hole) {
                if (r==1 && c==1) kind = hole_fixed;
                else if (r==1) kind = hole_row;
                else if (c==1) kind = hole_column;
                else kind = hole_any;
                if (kind != hole_fixed) s.mobile |= 1u<<b;
                s.rectangle_area += (r*c)*unit;
                extra[b] = r*c-1;
                edges += extra[b];
            } else {
                if (r==0) kind = clue_row;
                else if (c==0) kind = clue_column;
                else kind = clue_any;
            }
            s.key[b] = decimal_place[kind];
            s.modes[b] = mode_bit({kind,r+!hole,c+!hole});
        }
        for (int u=0; u<6; ++u) s.signature[u]=strip_layouts::signature(holes,u%3,u>=3);
        for (int t = 0; t <= edges; ++t) {
            int n = std::min(t, size(holes));
            int pairs = n*n-std::max(0, 2*n-size(holes));
            s.capacity = std::max(s.capacity, std::min(edges-t, pairs));
        }
        if (!small.contains(shape_rep)) small[shape_rep] = small_capacity(shape_rep);
        if (small[shape_rep]>=0) s.capacity = std::min(s.capacity,small[shape_rep]);
        // Three LRAT-verified bounds replayable from the linked prior supplement.
        if (shape_rep == 63) s.capacity = std::min(s.capacity,21);
        if (shape_rep == 127) s.capacity = std::min(s.capacity,27);
        if (shape_rep == 239) s.capacity = std::min(s.capacity,25);
        for (Mask subset = 0; subset <= full; ++subset) {
            int supply = 0;
            for (int b = 0; b < 9; ++b) if (contains(subset,b)) supply += extra[b];
            s.balance[subset] = std::min(s.capacity, supply)-size(subset & ~holes);
        }
        groups[s.clues].push_back(s);
    }
    for (auto &group : groups) {
        std::sort(group.begin(), group.end(), [](const Shape &a, const Shape &b) {
            return a.capacity != b.capacity ? a.capacity > b.capacity : a.holes < b.holes;
        });
    }
    return groups;
}
