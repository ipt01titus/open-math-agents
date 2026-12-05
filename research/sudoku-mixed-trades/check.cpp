#include "Forcing.hpp"
#include <random>

// Decide isolated-band feasibility by assigning to each digit a row permutation
// across boxes. Required cells restrict the permutations. The three-digit
// capacities of segments suffice to fill their unprescribed positions.
bool band_completion(const Band &g, Mask fixed, int x, int replacement) {
    std::array<std::vector<Three>, 9> choices;
    for (int digit = 0; digit < 9; ++digit)
        for (auto p : orders) {
            bool fits = true;
            for (int i = 0; i < 27; ++i)
                if ((fixed >> i & 1) && (i == x ? replacement : g[i]) == digit && p[i % 9 / 3] != i / 9)
                    fits = false;
            if (fits)
                choices[digit].push_back(p);
        }
    // A duplicated digit fixed in the same segment is impossible.
    for (int i = 0; i < 27; ++i)
        if (i != x && (fixed >> i & 1) && g[i] == replacement &&
            (i / 9 == x / 9 || i % 9 / 3 == x % 9 / 3))
            return false;
    std::sort(choices.begin(), choices.end(),
              [](const auto &a, const auto &b) { return a.size() < b.size(); });
    std::array<Three, 3> used{};
    auto dfs = [&](auto &self, int d) -> bool {
        if (d == 9)
            return true;
        for (auto p : choices[d]) {
            if (used[0][p[0]] == 3 || used[1][p[1]] == 3 || used[2][p[2]] == 3)
                continue;
            for (int j = 0; j < 3; ++j)
                ++used[j][p[j]];
            if (self(self, d + 1))
                return true;
            for (int j = 0; j < 3; ++j)
                --used[j][p[j]];
        }
        return false;
    };
    return dfs(dfs, 0);
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream bands(argv[1]), polys(argv[2]);
    Classes classes(bands);
    auto all = layouts();
    std::mt19937 rng(62701);
    int samples = 0;
    for (const auto &source : {"123456789456789123789123456", "123456789457189236698237145"}) {
        auto g = parse(source);
        Model model(g, all);
        for (int n = 0; n < 100; ++n) {
            Mask m = rng() & ((1u << 27) - 1), t = 0;
            bool necessary = true;
            for (int i = 0; i < 27; ++i)
                if (m >> i & 1) {
                    t |= 1u << box_index(i);
                    bool can = false;
                    for (int e = 0; e < 9 && !can; ++e)
                        if (g[i] != e)
                            can = band_completion(g, m, i, e);
                    necessary &= can;
                }
            if (necessary != bool(model.allowed[t / 64] >> (t % 64) & 1))
                throw std::logic_error("relaxation mismatch");
            ++samples;
        }
    }
    // Two full-cube checks in a different column class via downward transforms.
    int id = 43;
    auto pat = classes.representatives[id];
    auto fillings0 = fillings(pat);
    std::array<int, 2> hs{0, 37};
    std::array<std::array<std::uint64_t, 28>, 2> counts{};
    for (auto g : fillings0) {
        if (!(g[0] < g[9] && g[9] < g[18]))
            continue;
        Bits bad(1u << 21);
        for (auto b : fillings0)
            if (b != g)
                set(bad, ((1u << 27) - 1) ^ difference(g, b));
        down(bad);
        for (int t = 0; t < 2; ++t) {
            int h = hs[t], p = h % 36;
            int d = 0, e = 1;
            while (pair_id(d, e) != p) {
                ++e;
                if (e == 9) {
                    ++d;
                    e = d + 1;
                }
            }
            Bits alt(1u << 21);
            for (auto b : fillings(swap_stack(pat, h / 36, d, e)))
                set(alt, ((1u << 27) - 1) ^ difference(g, b));
            down(alt);
            std::array<std::uint64_t, 7> rank{};
            for (unsigned i = 0; i < 64; ++i)
                rank[std::popcount(i)] |= std::uint64_t(1) << i;
            for (unsigned w = 0; w < alt.size(); ++w) {
                auto good = alt[w] & ~bad[w];
                int k = std::popcount(w);
                for (int j = 0; j < 7; ++j)
                    counts[t][k + j] += 6 * std::popcount(good & rank[j]);
            }
        }
    }
    int a, h, unchanged, n;
    int verified = 0;
    while (polys >> a >> h >> unchanged >> n) {
        for (int k = 0; k < 28; ++k) {
            long long v;
            polys >> v;
            for (int t = 0; t < 2; ++t)
                if (a == id && h == hs[t]) {
                    if (v != static_cast<long long>(counts[t][k]))
                        throw std::logic_error("union mismatch");
                    ++verified;
                }
        }
    }
    if (verified != 56)
        return 3;
    std::cout << "relaxation_checks " << samples << "\nfull_cube_swap_checks 2\n";
}
