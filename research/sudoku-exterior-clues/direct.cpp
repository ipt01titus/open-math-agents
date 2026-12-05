#define main private_clues_direct_main
#include "../sudoku-private-clues/direct.cpp"
#undef main

// Return native 27-cell positions using the physical layout antichains,
// independent of the packed model coordinate frame or its downward transforms.
Mask incoming(const Native &n, Mask m, int x) {
    Mask options = 0, erased = m ^ (1u << x);
    for (int y = 0; y < 27; y++) {
        if (y % 9 / 3 != x % 9 / 3 || (m >> y & 1))
            continue;
        int d = (3 + x / 9 - y / 9) % 3;
        if (!d || std::any_of(n.moves[y][d - 1].begin(), n.moves[y][d - 1].end(),
                              [&](Mask delta) { return !(delta & erased); }))
            options |= 1u << y;
    }
    return options;
}
int check_score(const Native &n, Mask m) {
    int score = 0;
    for (Mask left = m; left; left &= left - 1) {
        int x = std::countr_zero(left);
        Mask opts = incoming(n, m, x);
        if (!opts)
            throw std::logic_error("empty native incoming set");
        bool other = false, straight = false;
        for (; opts; opts &= opts - 1) {
            auto y = int(std::countr_zero(opts));
            other |= y / 9 != x / 9;
            straight |= y % 9 == x % 9;
        }
        score += !other + !straight;
    }
    return score;
}
using MomentBins = std::map<Three, std::uint64_t>;
std::vector<Mask> positions(int box, int size) {
    std::vector<Mask> out;
    for (unsigned m = 0; m < 512; m++)
        if (std::popcount(m) == size) {
            Mask z = 0;
            for (int p = 0; p < 9; p++)
                if (m >> p & 1)
                    z |= 1u << (9 * (p / 3) + 3 * box + p % 3);
            out.push_back(z);
        }
    return out;
}
MomentBins native_moments(const Native &n, int held, Three sizes) {
    auto marked = positions(held, sizes[0]);
    std::vector<Mask> exterior;
    for (auto a : positions((held + 1) % 3, sizes[1]))
        for (auto b : positions((held + 2) % 3, sizes[2]))
            exterior.push_back(a | b);
    std::vector<std::vector<bool>> keep(marked.size(), std::vector<bool>(exterior.size()));
    for (unsigned i = 0; i < marked.size(); i++)
        for (unsigned e = 0; e < exterior.size(); e++) {
            auto p = marked[i] | exterior[e];
            Mask ignored;
            int score;
            keep[i][e] = n.proper(p) && n.inspect(p, ignored, score);
        }
    MomentBins out;
    for (unsigned i = 0; i < marked.size(); i++)
        for (auto left = marked[i]; left; left &= left - 1) {
            std::vector<Mask> opt(exterior.size());
            for (unsigned e = 0; e < exterior.size(); e++)
                if (keep[i][e])
                    opt[e] = incoming(n, marked[i] | exterior[e], std::countr_zero(left));
            for (unsigned j = 0; j < marked.size(); j++) {
                std::map<Mask, unsigned> v;
                for (unsigned e = 0; e < opt.size(); e++)
                    if (opt[e] && keep[j][e])
                        v[opt[e]]++;
                for (auto [a, count] : v)
                    for (auto [b, amount] : v) {
                        int small = std::popcount(a), large = std::popcount(b);
                        if (small > large)
                            std::swap(small, large);
                        out[{small, large, std::popcount(a & b)}] += std::uint64_t(count) * amount;
                    }
            }
        }
    return out;
}
std::map<int, std::uint64_t> native_box(const Native &n, int held, Three sizes) {
    auto marked = positions(held, sizes[0]);
    std::vector<Mask> ext;
    for (auto a : positions((held + 1) % 3, sizes[1]))
        for (auto b : positions((held + 2) % 3, sizes[2]))
            ext.push_back(a | b);
    std::vector<std::vector<int>> states(marked.size(), std::vector<int>(ext.size(), -1));
    for (unsigned i = 0; i < marked.size(); i++)
        for (unsigned j = 0; j < ext.size(); j++) {
            auto m = marked[i] | ext[j];
            Mask ignored;
            int score;
            if (!n.proper(m) || !n.inspect(m, ignored, score))
                continue;
            int e = 0, w = 0;
            for (auto bits = marked[i]; bits; bits &= bits - 1) {
                auto x = int(std::countr_zero(bits));
                bool turn = false, straight = false;
                for (auto q = incoming(n, m, x); q; q &= q - 1) {
                    auto y = int(std::countr_zero(q));
                    turn |= y / 9 != x / 9;
                    straight |= y % 9 == x % 9;
                }
                e += !turn;
                w += straight;
            }
            states[i][j] = e * (sizes[0] + 1) - e * (e - 1) / 2 + w;
        }
    std::map<int, std::uint64_t> out;
    for (auto &a : states)
        for (auto &b : states) {
            std::map<int, unsigned> v;
            for (unsigned j = 0; j < a.size(); j++)
                if (a[j] >= 0 && b[j] >= 0)
                    v[a[j]]++;
            for (auto [i, c] : v)
                for (auto [j, d] : v) {
                    auto hi = std::max(i, j), lo = std::min(i, j);
                    out[hi * (hi + 1) / 2 + lo] += std::uint64_t(c) * d;
                }
        }
    return out;
}
int main(int argc, char **argv) {
    if (argc != 6)
        return 2;
    std::ifstream bands(argv[1]), moms(argv[2]), scores(argv[3]), box_mom(argv[4]),
        boundary(argv[5]);
    auto all = layouts();
    std::string name, line;
    int orbit, cases = 0;
    for (int id = 0; bands >> name >> orbit; id++) {
        std::string sc;
        std::getline(scores, sc);
        std::array<std::string, 3> rows;
        for (auto &r : rows)
            std::getline(moms, r);
        std::array<std::string, 3> shape_rows;
        for (auto &r : shape_rows)
            std::getline(box_mom, r);
        if (id != 0 && id != 57 && id != 415)
            continue;
        Native n(name, all);
        for (int h = 0; h < 3; h++) {
            std::istringstream bb(shape_rows[h]);
            for (int s = 1; s <= 8; s++)
                for (int a = 0; a < 10; a++)
                    for (int b = 0; b < 10; b++) {
                        int length;
                        if (!(bb >> length))
                            return 9;
                        bool test = (s == 4 && a == 1 && b == 2) || (s == 6 && a == 2 && b == 1) ||
                                    (s == 7 && a == 2 && b == 2);
                        std::map<int, std::uint64_t> expected;
                        if (test)
                            expected = native_box(n, h, {s, a, b});
                        if (test && length != int(expected.size()))
                            return 10;
                        for (int l = 0; l < length; l++) {
                            int key;
                            std::uint64_t val;
                            if (!(bb >> key >> val) || (test && expected[key] != val))
                                return 11;
                        }
                    }
            std::istringstream inp(rows[h]);
            for (int s = 3; s <= 8; s++)
                for (int a = 0; a < 10; a++)
                    for (int b = 0; b < 10; b++) {
                        bool test = (s == 4 && a == 1 && b == 2) || (s == 6 && a == 2 && b == 1) ||
                                    (s == 7 && a == 2 && b == 2);
                        MomentBins expected;
                        if (test) {
                            expected = native_moments(n, h, {s, a, b});
                            cases++;
                        }
                        for (int i = 1; i <= 9 - s; i++)
                            for (int j = i; j <= 9 - s; j++)
                                for (int t = std::max(0, i + j - (9 - s)); t <= i; t++) {
                                    std::uint64_t v;
                                    if (!(inp >> v) || (test && expected[{i, j, t}] != v))
                                        return 3;
                                }
                    }
        }
        std::istringstream ss(sc);
        std::string text;
        ss >> text;
        if (text != name)
            return 4;
        std::string brecord;
        std::getline(boundary, brecord);
        std::istringstream bp(brecord);
        unsigned br, pop;
        std::uint64_t b0, b1, exact1 = 0;
        std::string bname;
        if (!(bp >> bname >> br >> pop >> b0 >> b1) || bname != name || br != 6 || pop != b0)
            return 12;
        for (int r = 0; r < 28; r++) {
            std::array<unsigned, 55> data{}, actual{};
            for (auto &v : data)
                if (!(ss >> v))
                    return 5;
            if (r != 5 && r != 6)
                continue;
            for (Mask m = (1u << r) - 1; m < (1u << 27);) {
                Mask ignored;
                int score;
                if (n.proper(m) && n.inspect(m, ignored, score)) {
                    actual[check_score(n, m)]++;
                    if (r == 6) {
                        std::array<unsigned, 9> forbidden{};
                        auto g = parse(name);
                        for (auto bits = m; bits; bits &= bits - 1) {
                            int x = std::countr_zero(bits);
                            auto opt = incoming(n, m, x);
                            if (std::popcount(opt) == 1) {
                                int y = std::countr_zero(opt);
                                if (x % 9 != y % 9)
                                    forbidden[x % 9] |= 1u << g[y];
                            }
                        }
                        exact1 += 54;
                        for (auto f : forbidden)
                            exact1 -= std::popcount(f);
                    }
                }
                Mask b = m & -m, up = m + b;
                m = up | (((m ^ up) / b) >> 2);
            }
            if (data != actual)
                return 6;
        }
        if (exact1 != b1)
            return 13;
        for (int i = 0; i < 3; i++)
            std::getline(boundary, brecord);
    }
    if (cases != 27)
        return 7;
    std::cout << "checked 27 digit and box profiles, six score histograms and three "
                 "one-exterior-clue totals\n";
}
