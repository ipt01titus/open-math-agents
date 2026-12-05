#pragma once
#include "../sudoku-bands/BandTypes.hpp"
#include <bit>
#include <cstdint>
#include <map>
#include <unordered_map>
#include <utility>
using Columns = std::array<Three, 9>;
using Digits = std::array<int, 9>;
using Mask = std::uint32_t;
using Stack = std::array<Three, 3>;
using StackPair = std::array<Stack, 2>;

inline Columns columns(const Band &band) {
    Columns result;
    for (int j = 0; j < 9; ++j)
        for (int r = 0; r < 3; ++r)
            result[j][r] = band[9 * r + j];
    return result;
}
inline Digits digit_codes(const Columns &c) {
    Digits codes{};
    for (int j = 0; j < 9; ++j)
        for (int d : c[j])
            codes[d] += (j % 3) * std::array{9, 3, 1}[j / 3];
    return codes;
}
inline std::uint64_t key(Digits codes) {
    std::sort(codes.begin(), codes.end());
    std::uint64_t v = 0;
    for (int x : codes)
        v = (v << 5) | x;
    return v;
}
inline std::vector<Band> fillings(const Columns &c) {
    std::vector<Band> out;
    Band b;
    std::array<unsigned, 3> used{};
    auto visit = [&](auto &self, int j) -> void {
        if (j == 9) {
            out.push_back(b);
            return;
        }
        for (auto p : orders) {
            std::array<unsigned, 3> bits;
            bool ok = true;
            for (int r = 0; r < 3; ++r) {
                b[9 * r + j] = c[j][p[r]];
                bits[r] = 1u << b[9 * r + j];
                ok &= !(bits[r] & used[r]);
            }
            if (!ok)
                continue;
            for (int r = 0; r < 3; ++r)
                used[r] ^= bits[r];
            self(self, j + 1);
            for (int r = 0; r < 3; ++r)
                used[r] ^= bits[r];
        }
    };
    visit(visit, 0);
    return out;
}
// Codes distinguish digits up to ties. Equal codes permit an arbitrary bijection.
struct Frame {
    int id;
    Three stacks;
    Digits codes;
};
struct Location {
    int id;
    Three stacks;
    Digits labels;
};
struct Classes {
    std::vector<Columns> representatives;
    std::vector<long long> orbit;
    std::unordered_map<std::uint64_t, Frame> lookup;
    explicit Classes(std::istream &in) {
        std::string text;
        int size, n = 0;
        while (in >> text >> size) {
            Band b;
            for (int j = 0; j < 27; ++j)
                b[j] = text.at(j) - '1';
            auto c = columns(b);
            auto k = key(digit_codes(c));
            ++n;
            auto hit = lookup.find(k);
            if (hit != lookup.end()) {
                orbit[hit->second.id] += size;
                continue;
            }
            int id = representatives.size();
            representatives.push_back(c);
            orbit.push_back(size);
            for (auto stacks : orders)
                for (auto p : orders)
                    for (auto q : orders)
                        for (auto r : orders) {
                            Columns image;
                            std::array<Three, 3> within{p, q, r};
                            for (int j = 0; j < 9; ++j)
                                image[j] = c[3 * stacks[j / 3] + within[j / 3][j % 3]];
                            auto codes = digit_codes(image);
                            auto [it, ok] = lookup.emplace(key(codes), Frame{id, stacks, codes});
                            if (!ok && it->second.id != id)
                                throw std::logic_error("overlapping column classes");
                        }
        }
        if (n != 416 || representatives.size() != 44)
            throw std::logic_error("incomplete catalogue");
    }
    Location locate(const Columns &c) const {
        auto codes = digit_codes(c);
        const auto &f = lookup.at(key(codes));
        Location out{f.id, f.stacks, {}};
        unsigned used = 0;
        for (int d = 0; d < 9; ++d) {
            int t = 0;
            while (t < 9 && ((used >> t & 1) || codes[d] != f.codes[t]))
                ++t;
            if (t == 9)
                throw std::logic_error("no digit bijection");
            used |= 1u << t;
            out.labels[d] = t;
        }
        return out;
    }
};
inline std::vector<StackPair> options(const Columns &c, int t) {
    std::vector<StackPair> result;
    for (int s = 0; s < 512; ++s) {
        StackPair a{};
        std::array<std::array<int, 3>, 2> counts{};
        bool ok = true;
        for (int j = 0; j < 3 && ok; ++j)
            for (int d : c[3 * t + j]) {
                int b = s >> d & 1;
                int u = (j + 1 + b) % 3, v = (j + 2 - b) % 3;
                if (counts[0][u] == 3 || counts[1][v] == 3) {
                    ok = false;
                    break;
                }
                a[0][u][counts[0][u]++] = d;
                a[1][v][counts[1][v]++] = d;
            }
        if (ok)
            result.push_back(a);
    }
    if (result.size() != 56)
        throw std::logic_error("stack count");
    return result;
}
inline Columns assemble(const Stack &a, const Stack &b, const Stack &c) {
    return {a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2]};
}
inline int pair_id(int d, int e) {
    if (d > e)
        std::swap(d, e);
    return d * (17 - d) / 2 + e - d - 1;
}
inline int test_id(int t, int d, int e) { return 36 * t + pair_id(d, e); }
inline Columns swap_stack(Columns c, int t, int d, int e) {
    for (int j = 3 * t; j < 3 * t + 3; ++j)
        for (int &x : c[j]) {
            if (x == d)
                x = e;
            else if (x == e)
                x = d;
        }
    return c;
}
inline Mask difference(const Band &a, const Band &b) {
    Mask m = 0;
    for (int i = 0; i < 27; ++i)
        if (a[i] != b[i])
            m |= 1u << i;
    return m;
}
