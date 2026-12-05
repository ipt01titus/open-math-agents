#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask = std::uint32_t;
using Three = std::array<int, 3>;

struct Local {
    std::array<int, 27> digits;
    std::vector<Mask> differences, edges, solutions;
    std::array<Mask, 3> used{};
    void enumerate(int col, Mask changed) {
        if (col == 9) {
            if (changed)
                differences.push_back(changed);
            return;
        }
        Three p{0, 1, 2};
        do {
            Three v;
            Mask delta = 0;
            bool fits = true;
            for (int r = 0; r < 3; ++r) {
                int d = digits[9 * p[r] + col];
                v[r] = 1u << d;
                if (used[r] & v[r]) {
                    fits = false;
                    break;
                }
                if (r != p[r])
                    delta |= 1u << (9 * r + col);
            }
            if (!fits)
                continue;
            for (int r = 0; r < 3; ++r)
                used[r] ^= v[r];
            enumerate(col + 1, changed | delta);
            for (int r = 0; r < 3; ++r)
                used[r] ^= v[r];
        } while (std::next_permutation(p.begin(), p.end()));
    }
    void hit(Mask given, Mask forbidden) {
        Mask private_cells = 0, candidate = 0;
        int choices = 28;
        for (Mask e : edges) {
            Mask h = e & given;
            if (std::has_single_bit(h))
                private_cells |= h;
            if (!h) {
                Mask avail = e & ~forbidden;
                int n = std::popcount(avail);
                if (!n)
                    return;
                if (n < choices) {
                    choices = n;
                    candidate = avail;
                }
            }
        }
        if (private_cells != given)
            return;
        if (!candidate) {
            solutions.push_back(given);
            return;
        }
        while (candidate) {
            Mask x = candidate & -candidate;
            candidate ^= x;
            hit(given | x, forbidden);
            forbidden |= x;
        }
    }
    explicit Local(const std::string &band) {
        for (int i = 0; i < 27; ++i)
            digits[i] = band[i] - '1';
        enumerate(0, 0);
        std::sort(differences.begin(), differences.end(), [](Mask a, Mask b) {
            return std::pair(std::popcount(a), a) < std::pair(std::popcount(b), b);
        });
        for (Mask e : differences)
            if (std::none_of(edges.begin(), edges.end(), [&](Mask f) { return (e & f) == f; }))
                edges.push_back(e);
        hit(0, 0);
    }
};
