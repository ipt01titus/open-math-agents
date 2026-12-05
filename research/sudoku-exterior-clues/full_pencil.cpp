#include "../sudoku-mixed-trades/Forcing.hpp"
#include <iostream>
// Exact fixed-boundary erasures for all 2^27 inside masks of the pilot grid.
constexpr Mask full = (1u << 27) - 1;
const std::string pilot =
    "534678912672195348198342567859761423426853791713924856961537284287419635345286179";
using Choices = std::array<std::vector<unsigned>, 9>;
std::vector<Mask> mutable_cells(const Band &g, const std::array<int, 9> &blocked,
                                const std::vector<Signature> &all) {
    std::vector<Mask> possible(1u << 27);
    for (const auto &layout : all) {
        Choices options;
        bool failed = false;
        for (int r = 0; r < 3 && !failed; r++)
            for (int b = 0; b < 3; b++) {
                Three digits{};
                int n = 0;
                for (int d = 0; d < 9; d++)
                    if (layout[d][b] == r)
                        digits[n++] = d;
                if (n != 3)
                    throw std::logic_error("segment size");
                unsigned seen = 0;
                for (auto p : orders) {
                    int diff = 0;
                    bool valid = true;
                    for (int t = 0; t < 3; t++) {
                        int col = 3 * b + t, d = digits[p[t]];
                        valid &= !(blocked[col] >> d & 1);
                        if (d != g[9 * r + col])
                            diff |= 1 << t;
                    }
                    if (valid && !(seen >> diff & 1)) {
                        seen |= 1u << diff;
                        options[3 * r + b].push_back(unsigned(diff) << (9 * r + 3 * b));
                    }
                }
                if (!seen) {
                    failed = true;
                    break;
                }
            }
        if (failed)
            continue;
        auto visit = [&](auto &self, int j, Mask diff) -> void {
            if (j == 9) {
                possible[full ^ diff] = diff;
                return;
            }
            for (auto d : options[j])
                self(self, j + 1, diff | d);
        };
        visit(visit, 0, 0);
    }
    for (unsigned bit = 1; bit <= full; bit <<= 1)
        for (unsigned base = 0; base <= full; base += 2 * bit)
            for (unsigned j = 0; j < bit; j++)
                possible[base + j] |= possible[base + bit + j];
    return possible;
}
// Compare with a cell-by-cell Latin backtracker on a fixed sequence of erasures.
bool scalar(const Band &g, const std::array<int, 9> &outside, Mask m, int x) {
    std::array<int, 3> rows{}, boxes{};
    auto cols = outside;
    std::vector<int> blank;
    for (int j = 0; j < 27; j++) {
        if (!(m >> j & 1)) {
            blank.push_back(j);
            continue;
        }
        int bit = 1 << g[j];
        rows[j / 9] |= bit;
        boxes[j % 9 / 3] |= bit;
        cols[j % 9] |= bit;
    }
    auto allowed = [&](int j) {
        return 511 & ~(rows[j / 9] | boxes[j % 9 / 3] | cols[j % 9] | (j == x ? 1 << g[x] : 0));
    };
    auto search = [&](auto &self, int pos) -> bool {
        if (pos == int(blank.size()))
            return true;
        int choice = pos;
        for (int i = pos + 1; i < int(blank.size()); i++)
            if (std::popcount(unsigned(allowed(blank[i]))) <
                std::popcount(unsigned(allowed(blank[choice]))))
                choice = i;
        std::swap(blank[pos], blank[choice]);
        int j = blank[pos];
        bool found = false;
        for (unsigned bits = allowed(j); bits && !found; bits &= bits - 1) {
            auto d = bits & -bits;
            rows[j / 9] ^= d;
            cols[j % 9] ^= d;
            boxes[j % 9 / 3] ^= d;
            found = self(self, pos + 1);
            rows[j / 9] ^= d;
            cols[j % 9] ^= d;
            boxes[j % 9 / 3] ^= d;
        }
        std::swap(blank[pos], blank[choice]);
        return found;
    };
    return search(search, 0);
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::ofstream out(argv[1]);
    auto all = layouts();
    for (int band = 0; band < 3; band++) {
        auto name = pilot.substr(27 * band, 27);
        auto g = parse(name);
        Local native(name);
        Model model(g, all);
        Bits ambiguous(1u << 21);
        for (auto d : native.edges)
            set(ambiguous, full ^ d);
        down(ambiguous);
        for (int per_col : {2, 3}) {
            std::array<int, 9> blocked{};
            for (int col = 0; col < 9; col++)
                for (int j = 0; j < per_col; j++) {
                    // Choose two or three distinct exterior rows in each column.
                    int off = (col + 2 * j) % 6;
                    int row = (3 * (band + 1) + off) % 9;
                    blocked[col] |= 1 << (pilot[9 * row + col] - '1');
                }
            auto reach = mutable_cells(g, blocked, all);
            unsigned seed = 381241u, yes = 0, no = 0;
            for (int i = 0; i < 512; i++) {
                seed = 1664525u * seed + 1013904223u;
                int x = seed % 27;
                seed = 1664525u * seed + 1013904223u;
                auto m = (seed & full) & ~(1u << x);
                auto value = scalar(g, blocked, m, x);
                if (value != bool(reach[m] >> x & 1))
                    throw std::logic_error("literal exterior erasure");
                value ? ++yes : ++no;
            }
            if (!yes || !no)
                return 3;
            std::array<unsigned, 28> eligible{}, survived{};
            for (unsigned m = 0; m <= full; m++) {
                if (ambiguous[m / 64] >> (m % 64) & 1)
                    continue;
                // The old standalone test uses box-major model coordinates.
                unsigned box = 0;
                for (int r = 0; r < 3; r++)
                    for (int b = 0; b < 3; b++)
                        box |= ((m >> (9 * r + 3 * b)) & 7u) << (9 * b + 3 * r);
                if (!(model.allowed[box / 64] >> (box % 64) & 1))
                    continue;
                int k = std::popcount(m);
                eligible[k]++;
                bool ok = true;
                for (unsigned bits = m; bits; bits &= bits - 1) {
                    unsigned bit = bits & -bits;
                    if (!(reach[m ^ bit] & bit)) {
                        ok = false;
                        break;
                    }
                }
                survived[k] += ok;
            }
            for (int k = 0; k <= 27; k++)
                out << band << ' ' << per_col << ' ' << k << ' ' << eligible[k] << ' '
                    << survived[k] << '\n';
            out.flush();
        }
    }
}
