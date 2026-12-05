#pragma once
#include "../sudoku-dense-cycles/StripLayouts.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using Mask = std::uint32_t;
struct Geometry {
    std::vector<Mask> edges;
    explicit Geometry(std::string g) {
        strip_layouts::Layouts geom;
        std::vector<Mask> diffs;
        for (const auto &l : geom.all) {
            std::array<int, 3> rows{0, 1, 2};
            do {
                Mask dif = 0;
                for (int i = 0; i < 27; ++i)
                    if (rows[l.row[g[i] - '1'][(i % 9) / 3]] != i / 9)
                        dif |= Mask(1) << i;
                if (dif)
                    diffs.push_back(dif);
            } while (std::next_permutation(rows.begin(), rows.end()));
        }
        std::sort(diffs.begin(), diffs.end(), [](Mask a, Mask b) {
            return std::pair(std::popcount(a), a) < std::pair(std::popcount(b), b);
        });
        for (auto d : diffs)
            if (std::none_of(edges.begin(), edges.end(), [&](Mask e) { return (d & e) == e; }))
                edges.push_back(d);
    }
    bool unique(Mask s) const {
        for (auto e : edges)
            if (!(s & e))
                return false;
        return true;
    }
};
