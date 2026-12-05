#pragma once
#include "../sudoku-bands/Local.hpp"
#include "Patterns.hpp"
#include <fstream>
#include <numeric>
// Enumerate the permutations of rows for each digit in the three boxes of one band.
using Signature = std::array<Three, 9>;
Signature layout(const Band &b, const Three &r, const Three &s) {
    Signature sig;
    for (int i = 0; i < 27; ++i)
        sig[b[i]][s[i % 9 / 3]] = r[i / 9];
    return sig;
}
std::vector<Signature> layouts() {
    Signature sig;
    std::array<Three, 3> occupancy{};
    std::vector<Signature> out;
    auto visit = [&](auto &self, int d) -> void {
        if (d == 9) {
            out.push_back(sig);
            return;
        }
        for (auto p : orders) {
            bool ok = true;
            for (int s = 0; s < 3; ++s)
                ok &= occupancy[s][p[s]] < 3;
            if (!ok)
                continue;
            sig[d] = p;
            for (int s = 0; s < 3; ++s)
                ++occupancy[s][p[s]];
            self(self, d + 1);
            for (int s = 0; s < 3; ++s)
                --occupancy[s][p[s]];
        }
    };
    visit(visit, 0);
    if (out.size() != 94080)
        throw std::logic_error("unordered layouts");
    return out;
}
using Bits = std::vector<std::uint64_t>;
void down(Bits &bits) {
    for (unsigned b = 1; b < 64; b *= 2) {
        auto low = ~std::uint64_t(0) / ((std::uint64_t(1) << b) + 1);
        for (auto &x : bits)
            x |= (x >> b) & low;
    }
    for (unsigned b = 1; b < bits.size(); b *= 2)
        for (unsigned base = 0; base < bits.size(); base += 2 * b)
            for (unsigned j = 0; j < b; ++j)
                bits[base + j] |= bits[base + b + j];
}
void set(Bits &bits, Mask n) { bits[n / 64] |= std::uint64_t(1) << (n % 64); }
Band parse(const std::string &text) {
    Band b;
    for (int i = 0; i < 27; ++i)
        b[i] = text[i] - '1';
    return b;
}
inline int box_index(int i) { return 9 * (i % 9 / 3) + 3 * (i / 9) + i % 3; }
struct Model {
    Band g;
    Signature sig;
    Bits allowed;
    explicit Model(const Band &b, const std::vector<Signature> &all)
        : g(b), sig(layout(b, orders[0], orders[0])), allowed(1u << 21, ~std::uint64_t(0)) {
        for (int j = 0; j < 9; ++j) {
            int shift = 3 * j;
            unsigned low = (1u << shift) - 1, segment = 7u << shift;
            std::array<Bits, 3> witnesses;
            for (auto &v : witnesses)
                v.resize(1u << 18);
            for (const auto &l : all) {
                Mask change = 0;
                for (int i = 0; i < 27; ++i)
                    if (l[b[i]][i % 9 / 3] != i / 9)
                        change |= 1u << box_index(i);
                Mask in = (change >> shift) & 7;
                if (!std::has_single_bit(in))
                    continue;
                // All other givens must lie among unchanged native digit occurrences.
                Mask compact = (change & low) | ((change >> 3) & ~low);
                set(witnesses[std::countr_zero(in)], ((1u << 24) - 1) ^ compact);
            }
            for (auto &v : witnesses)
                down(v);
            for (unsigned w = 0; w < witnesses[0].size(); ++w) {
                auto bad = ~(witnesses[0][w] & witnesses[1][w] & witnesses[2][w]);
                while (bad) {
                    auto s = 64 * w + std::countr_zero(bad);
                    bad &= bad - 1;
                    auto cell = (s & low) | ((s & ~low) << 3) | segment;
                    allowed[cell / 64] &= ~(std::uint64_t(1) << (cell % 64));
                }
            }
        }
    }
    bool alignment(const Band &b, std::array<int, 27> &image) const {
        for (auto r : orders)
            for (auto s : orders) {
                auto native = layout(b, r, s);
                Digits rename;
                unsigned used = 0;
                bool ok = true;
                for (int d = 0; d < 9; ++d) {
                    int e = 0;
                    while (e < 9 && (used >> e & 1 || native[d] != sig[e]))
                        ++e;
                    if (e == 9) {
                        ok = false;
                        break;
                    }
                    used |= 1u << e;
                    rename[d] = e;
                }
                if (!ok)
                    continue;
                for (int i = 0; i < 27; ++i) {
                    int j = 9 * r[i / 9] + 3 * s[i % 9 / 3];
                    while (g[j] != rename[b[i]])
                        ++j;
                    image[i] = box_index(j);
                }
                return true;
            }
        return false;
    }
};
