#include "Counting.hpp"
#include "Forcing.hpp"
// Find all local hitting masks with at most three locally redundant cells.
template <class F> void sparse_masks(const Local &l, F count) {
    constexpr int bound = 3;
    std::array<std::vector<Mask>, bound + 1> state;
    state[0] = l.solutions;
    Bits seen(1u << 21);
    for (int j = 0; j <= bound; ++j)
        for (Mask m : state[j]) {
            count(m, j);
            if (j == bound)
                continue;
            std::array<Mask, 27> lost;
            lost.fill((1u << 27) - 1);
            Mask essential = 0;
            for (Mask e : l.edges) {
                auto h = e & m;
                if (std::has_single_bit(h)) {
                    essential |= h;
                    lost[std::countr_zero(h)] &= e;
                }
            }
            if (std::popcount(m ^ essential) != j)
                throw std::logic_error("wrong local redundancy");
            std::array<unsigned char, 27> next;
            next.fill(j + 1);
            for (auto a = essential; a; a &= a - 1)
                for (auto b = lost[std::countr_zero(a)] & ~m; b; b &= b - 1)
                    ++next[std::countr_zero(b)];
            for (auto b = ((1u << 27) - 1) ^ m; b; b &= b - 1) {
                auto z = std::countr_zero(b);
                if (next[z] > bound)
                    continue;
                auto v = m | (1u << z);
                auto bit = std::uint64_t(1) << (v % 64);
                if (seen[v / 64] & bit)
                    continue;
                seen[v / 64] |= bit;
                state[next[z]].push_back(v);
            }
        }
}
using PairBits = std::array<std::uint64_t, 2>;
constexpr int choices = 8;
using Table = std::array<std::array<std::array<PairBits, 512>, 3>, choices>;
using Small = std::array<std::array<unsigned, 28>, 4>;
using Larger = std::array<std::array<long long, 28>, 4>;
#include "Orbit.hpp"
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream input(argv[1]);
    Classes classes(input);
    input.clear();
    input.seekg(0);
    std::ofstream out(argv[2]);
    Catalogue cat;
    std::vector<Lookup> names(2612736);
    auto all = layouts();
    std::array<Model, 2> models{Model(parse("123456789456789123789123456"), all),
                                Model(parse("123456789457189236698237145"), all)};
    std::vector<std::array<Small, 109>> data;
    std::string txt;
    int orbit;
    while (input >> txt >> orbit) {
        Band g = parse(txt);
        mark(g, cat, data.size(), names);
        Local l(txt);
        auto c = columns(g);
        std::array<int, 27> image;
        int typ = 0;
        while (typ < 2 && !models[typ].alignment(g, image))
            ++typ;
        if (typ == 2)
            return 3;
        std::array<std::array<Mask, 512>, 3> mapped{};
        for (int a = 0; a < 3; ++a)
            for (unsigned m = 1; m < 512; ++m)
                mapped[a][m] = mapped[a][m & (m - 1)] | (1u << image[9 * a + std::countr_zero(m)]);
        Table lookup{};
        for (int s = 0; s < 3; ++s)
            for (int d = 0; d < 9; ++d)
                for (int e = d + 1; e < 9; ++e) {
                    int h = test_id(s, d, e);
                    auto col = swap_stack(c, s, d, e);
                    std::vector<Mask> diff;
                    for (const auto &v : fillings(col))
                        diff.push_back(difference(g, v));
                    diff = undominated(std::move(diff));
                    int z = 0;
                    for (auto delta : diff) {
                        int first = z++;
                        // Sort by cardinality, then mask; any selection gives genuine witnesses.
                        for (int block = 0; block < 3; ++block) {
                            unsigned free = 511 ^ ((delta >> (9 * block)) & 511);
                            for (unsigned x = free;; x = (x - 1) & free) {
                                lookup[first][block][x][h / 64] |= std::uint64_t(1) << (h % 64);
                                if (!x)
                                    break;
                            }
                        }
                        if (z == choices)
                            break;
                    }
                }
        data.emplace_back();
        auto &count = data.back();
        sparse_masks(l, [&](Mask m, int j) {
            unsigned a = m & 511, b = (m >> 9) & 511, c = m >> 18;
            Mask transformed = mapped[0][a] | mapped[1][b] | mapped[2][c];
            if (!(models[typ].allowed[transformed / 64] >> (transformed % 64) & 1))
                return;
            int k = std::popcount(m);
            ++count[108][j][k];
            PairBits pass{};
            for (const auto &table : lookup)
                for (int block = 0; block < 2; ++block)
                    pass[block] |= table[0][a][block] & table[1][b][block] & table[2][c][block];
            for (int block = 0; block < 2; ++block)
                for (auto mask = pass[block]; mask; mask &= mask - 1)
                    ++count[64 * block + std::countr_zero(mask)][j][k];
        });
    }
    for (int a = 0; a < 44; ++a) {
        std::array<Larger, 109> sum{};
        for (auto &g : fillings(classes.representatives[a])) {
            Band normalized;
            Digits rename;
            for (int j = 0; j < 9; ++j)
                rename[g[j]] = j;
            for (int i = 0; i < 27; ++i)
                normalized[i] = rename[g[i]];
            const auto &shape = names[cat.rank(normalized)];
            for (int h = 0; h <= 108; ++h) {
                int t = h;
                if (h < 108) {
                    int d = 0, e = 1;
                    while (pair_id(d, e) != h % 36) {
                        ++e;
                        if (e == 9) {
                            ++d;
                            e = d + 1;
                        }
                    }
                    t = test_id(shape.stack[h / 36], shape.digit[rename[d]], shape.digit[rename[e]]);
                }
                auto &n = data.at(shape.id)[t];
                for (int j = 0; j < 4; ++j)
                    for (int k = 0; k < 28; ++k)
                        sum[h][j][k] += n[j][k];
            }
        }
        for (int h = 0; h <= 108; ++h) {
            out << a << ' ' << h;
            for (auto &r : sum[h])
                for (auto v : r)
                    out << ' ' << v;
            out << '\n';
        }
    }
}
