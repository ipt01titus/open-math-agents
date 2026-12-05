#pragma once
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Band = std::array<int, 27>;
using Three = std::array<int, 3>;
using Six = std::array<Three, 6>;
const Six orders = [] {
    Six out;
    Three p{0, 1, 2};
    int j = 0;
    do {
        out[j++] = p;
    } while (std::next_permutation(p.begin(), p.end()));
    return out;
}();
const std::array<int, 3> blocks{7, 56, 448};

// With the first row fixed to 0,...,8, the middle row chooses three of
// the six remaining digits in each box, with each digit used just once.
struct Catalogue {
    std::vector<Band> seeds;
    int index[512][512]{};
    std::array<int, 27> order_id{};
    Catalogue() {
        for (auto &row : index)
            std::fill_n(row, 512, -1);
        for (int a = 0; a < 512; ++a)
            for (int b = 0; b < 512; ++b) {
                int c = 511 ^ (a | b);
                if ((a & b) || (a & 7) || (b & 56) || (c & 448) || __builtin_popcount(a) != 3 ||
                    __builtin_popcount(b) != 3)
                    continue;
                Band s;
                for (int j = 0; j < 9; ++j)
                    s[j] = j;
                for (int t = 0; t < 3; ++t) {
                    int j = 0, k = 0;
                    int mid = std::array{a, b, c}[t];
                    for (int d = 0; d < 9; ++d)
                        if (!(blocks[t] & (1 << d))) {
                            if (mid & (1 << d))
                                s[9 + 3 * t + j++] = d;
                            else
                                s[18 + 3 * t + k++] = d;
                        }
                }
                index[a][b] = seeds.size();
                seeds.push_back(s);
            }
        if (seeds.size() != 56)
            throw std::logic_error("unexpected seed count");
        for (int i = 0; i < 6; ++i) {
            auto p = orders[i];
            order_id[9 * p[0] + 3 * p[1] + p[2]] = i;
        }
    }
    int rank(const Band &v) const {
        std::array<int, 3> sets{};
        int positions = 0;
        for (int r = 1; r < 3; ++r)
            for (int t = 0; t < 3; ++t) {
                int i = 9 * r + 3 * t, x = v[i], y = v[i + 1], z = v[i + 2];
                if (r == 1)
                    sets[t] = (1 << x) | (1 << y) | (1 << z);
                int order = 9 * ((y < x) + (z < x)) + 3 * ((x < y) + (z < y)) + (x < z) + (y < z);
                positions = 6 * positions + order_id[order];
            }
        return index[sets[0]][sets[1]] * 46656 + positions;
    }
    Band unrank(int n) const {
        Band s = seeds[n / 46656], v = s;
        for (int i = 24; i >= 9; i -= 3) {
            auto p = orders[n % 6];
            n /= 6;
            for (int j = 0; j < 3; ++j)
                v[i + j] = s[i + p[j]];
        }
        return v;
    }
    int mark(const Band &s, std::vector<int> &seen, int cls) const {
        int size = 0;
        Band image;
        for (auto r : orders)
            for (auto stacks : orders)
                for (auto p : orders)
                    for (auto q : orders)
                        for (auto t : orders) {
                            std::array<Three, 3> within{p, q, t};
                            std::array<int, 9> rename, columns;
                            for (int j = 0; j < 9; ++j) {
                                int k = 3 * stacks[j / 3] + within[j / 3][j % 3];
                                columns[j] = k;
                                rename[s[9 * r[0] + k]] = j;
                                image[j] = j;
                            }
                            for (int i = 1; i < 3; ++i)
                                for (int j = 0; j < 9; ++j)
                                    image[9 * i + j] = rename[s[9 * r[i] + columns[j]]];
                            int pos = rank(image);
                            if (seen[pos] < 0) {
                                seen[pos] = cls;
                                ++size;
                            } else if (seen[pos] != cls)
                                throw std::logic_error("overlapping orbits");
                        }
        return size;
    }
};
