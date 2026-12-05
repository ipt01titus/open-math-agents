#include "../sudoku-mixed-trades/Forcing.hpp"
#include <sstream>

// Native coordinates throughout. Enumerate layout changes directly, without
// a canonical band frame, cube transform, compressed flag or bit-matrix product.
struct Native {
    Local local;
    std::array<std::array<std::vector<Mask>, 2>, 27> moves;
    Native(const std::string &name, const std::vector<Signature> &all) : local(name) {
        auto g = parse(name);
        for (const auto &l : all) {
            Mask diff = 0;
            for (int j = 0; j < 27; ++j)
                if (l[g[j]][j % 9 / 3] != j / 9)
                    diff |= 1u << j;
            for (int j = 0; j < 27; ++j)
                if (diff >> j & 1) {
                    int step = (3 + l[g[j]][j % 9 / 3] - j / 9) % 3;
                    moves[j][step - 1].push_back(diff ^ (1u << j));
                }
        }
        for (auto &cell : moves)
            for (auto &list : cell) {
                std::sort(list.begin(), list.end(), [](Mask x, Mask y) {
                    return std::pair(std::popcount(x), x) < std::pair(std::popcount(y), y);
                });
                list.erase(std::unique(list.begin(), list.end()), list.end());
                std::vector<Mask> keep;
                for (auto x : list)
                    if (std::none_of(keep.begin(), keep.end(),
                                     [&](Mask y) { return (x & y) == y; }))
                        keep.push_back(x);
                list = std::move(keep);
            }
    }
    bool proper(Mask m) const {
        return std::none_of(local.differences.begin(), local.differences.end(),
                            [&](Mask d) { return !(d & m); });
    }
    bool inspect(Mask m, Mask &forced, int &score) const {
        forced = 0;
        score = 0;
        for (Mask left = m; left; left &= left - 1) {
            int j = std::countr_zero(left);
            bool movable = false, straight = false;
            for (int d = 0; d < 2; ++d) {
                const auto &v = moves[j][d];
                bool ok = std::any_of(v.begin(), v.end(), [&](Mask x) { return !(m & x); });
                movable |= ok;
                straight |= ok && !(m >> ((j + 9 * (d + 1)) % 27) & 1);
            }
            if (!movable) {
                auto segment = 7u << (j - j % 3);
                if ((m & segment) == segment)
                    return false;
                forced |= 1u << j;
            }
            score += !movable + !straight;
        }
        return true;
    }
};
using GramMoments = std::array<std::uint64_t, 6>;
GramMoments matrix(const Native &n, int held, Three sizes) {
    std::array<std::vector<Mask>, 3> options;
    for (int t = 0; t < 3; ++t)
        for (unsigned m = 0; m < 512; ++m)
            if (std::popcount(m) == sizes[t]) {
                unsigned z = 0;
                for (int j = 0; j < 9; ++j)
                    if (m >> j & 1)
                        z |= 1u << (9 * (j / 3) + 3 * ((held + t) % 3) + j % 3);
                options[t].push_back(z);
            }
    std::vector<std::vector<int>> flags;
    for (auto m : options[0]) {
        flags.emplace_back();
        for (auto a : options[1])
            for (auto b : options[2]) {
                auto p = m | a | b;
                Mask f;
                int score;
                flags.back().push_back(n.proper(p) && n.inspect(p, f, score) ? int(f & m) : -1);
            }
    }
    GramMoments out{};
    for (unsigned i = 0; i < flags.size(); ++i)
        for (const auto &peer : flags) {
            std::vector<unsigned> positions;
            for (Mask m = options[0][i]; m; m &= m - 1)
                positions.push_back(std::countr_zero(m));
            std::uint64_t total = 0, single[9]{}, both[9][9]{};
            for (unsigned j = 0; j < peer.size(); ++j)
                if (peer[j] >= 0 && flags[i][j] >= 0) {
                    ++total;
                    for (unsigned x = 0; x < positions.size(); ++x)
                        if (flags[i][j] >> positions[x] & 1) {
                            ++single[x];
                            for (unsigned y = 0; y < x; ++y)
                                both[x][y] += (flags[i][j] >> positions[y]) & 1;
                        }
                }
            out[0] += total * total;
            for (unsigned x = 0; x < positions.size(); ++x) {
                auto a = single[x];
                out[1] += total * a;
                out[2] += a * a;
                for (unsigned y = 0; y < x; ++y) {
                    auto b = single[y], c = both[x][y];
                    out[3] += total * total + a * a + b * b + c * c;
                    out[4] += (a + b) * (total + c);
                    out[5] += total * c + a * b;
                }
            }
        }
    return out;
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 2;
    std::ifstream bands(argv[1]), mom(argv[2]), scores(argv[3]), private_counts(argv[4]);
    std::string name, line, sline, pline;
    int orbit, cases = 0;
    auto all = layouts();
    for (int id = 0; bands >> name >> orbit; ++id) {
        std::getline(scores, sline);
        std::getline(private_counts, pline);
        bool test = id == 0 || id == 57 || id == 415;
        std::array<std::string, 3> rows;
        for (auto &r : rows)
            std::getline(mom, r);
        if (!test)
            continue;
        Native n(name, all);
        for (int h = 0; h < 3; ++h) {
            std::istringstream input(rows[h]);
            std::array<GramMoments, 1000> data{};
            for (auto &row : data)
                for (auto &v : row)
                    if (!(input >> v))
                        return 3;
            for (Three sizes : {Three{4, 1, 2}, Three{6, 2, 1}}) {
                if (matrix(n, h, sizes) != data[100 * sizes[0] + 10 * sizes[1] + sizes[2]])
                    return 4;
                ++cases;
            }
        }
        std::istringstream ss(sline), ps(pline);
        std::string t1, t2;
        ss >> t1;
        ps >> t2;
        if (t1 != name || t2 != name)
            return 5;
        unsigned scores_ref[28][55]{}, private_ref[2][28][28]{};
        for (auto &row : scores_ref)
            for (auto &v : row)
                ss >> v;
        for (auto &part : private_ref)
            for (auto &row : part)
                for (auto &v : row)
                    ps >> v;
        for (int k : {5, 6}) {
            unsigned sc[55]{}, priv[2][28]{};
            for (Mask m = (1u << k) - 1; m < (1u << 27);) {
                if (n.proper(m)) {
                    int r = 0, score;
                    Mask forced;
                    for (auto u = m; u; u &= u - 1)
                        r += n.proper(m ^ (u & -u));
                    ++priv[0][r];
                    if (n.inspect(m, forced, score)) {
                        ++sc[score];
                        ++priv[1][r];
                    }
                }
                auto bit = m & -m, r = m + bit;
                m = r | (((m ^ r) / bit) >> 2);
            }
            if (!std::equal(sc, sc + 55, scores_ref[k]))
                return 6;
            for (int j = 0; j < 2; ++j)
                if (!std::equal(priv[j], priv[j] + 28, private_ref[j][k]))
                    return 7;
        }
    }
    if (cases != 18)
        return 8;
    std::cout << "scalar marked-box profiles " << cases << ", native rank histograms 6\n";
}
