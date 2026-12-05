// Use exactly the catalogue, marked-box transport and integer transfer of the
// preceding certificate. Its command-line entry point is not called here.
#define SUDOKU_BOX_OPERATORS_NO_MAIN
#include "../sudoku-box-operators/contraction.cpp"
#include <memory>
#undef SUDOKU_BOX_OPERATORS_NO_MAIN
int main(int argc, char **argv) {
    if (argc != 10)
        return 2;
    bool initial = std::string(argv[8]) == "-";
    std::ifstream previous;
    if (!initial)
        previous.open(argv[8], std::ios::binary);
    std::ofstream next(argv[9], std::ios::binary);
    if ((!initial && !previous) || !next)
        return 2;
    unsigned scale = std::stoul(argv[7]);
    if (scale != 1 && scale != 2 && scale != 4)
        return 2;
    std::ifstream bands(argv[1]), masks(argv[2]), tri(argv[3]), moments(argv[4]), norms(argv[5]);
    std::ofstream out(argv[6]);
    Classes classes(bands);
    // moments.py has already rounded the squared local bounds upward.
    Tables quartic(classes, masks, moments);
    std::ifstream masks2(argv[2]);
    Tables spectral(classes, masks2, norms);
    Tensor T{};
    int a, b, c, n;
    std::array<int, C> sizes{};
    for (int k = 0; k < C; ++k)
        sizes[k] = fillings(classes.representatives[k]).size();
    while (tri >> a >> b >> c >> n) {
        auto weight = std::uint64_t(n) * (classes.orbit[a] * 362880 / sizes[a]);
        if (weight % 120960)
            throw std::logic_error("tensor divisor");
        T[a][b][c] = weight / 120960;
    }
    Product two(T, spectral.cut, quartic.cut), three(T, quartic.cut, quartic.cut);
    std::unique_ptr<Product> flat, split;
    if (initial) {
        flat = std::make_unique<Product>(T, spectral.plain, spectral.plain);
        split = std::make_unique<Product>(T, spectral.plain, spectral.cut);
    }
    auto &tab = quartic;
    std::array<int, 1000> sum{};
    std::array<std::array<int, 6>, 1000> perm{};
    std::vector<int> active;
    for (int i = 0; i < 1000; ++i) {
        auto x = digits(i);
        sum[i] = x[0] + x[1] + x[2];
        if (tab.simple[i] >= 0)
            active.push_back(i);
        for (int p = 0; p < 6; ++p) {
            auto o = orders[p];
            perm[i][p] = code({x[o[0]], x[o[1]], x[o[2]]});
        }
    }
    std::array<std::vector<int>, 82> groups;
    std::array<int, 4060> index{};
    for (int c = 0; c <= 27; ++c)
        for (int b = 0; b <= c; ++b)
            for (int a = 0; a <= b; ++a) {
                auto &g = groups[a + b + c];
                int id = rank3(a, b, c);
                index[id] = g.size();
                g.push_back(id);
                if (g.size() > 105)
                    throw std::logic_error("rank group size");
            }
    static Wide joint[4060][105]{};
    for (int c : active)
        for (int b : active) {
            if (b > c)
                break;
            for (int a : active) {
                if (a > b)
                    break;
                Profile row{a, b, c}, col{100 * (a / 100) + 10 * (b / 100) + c / 100,
                                          100 * (a / 10 % 10) + 10 * (b / 10 % 10) + c / 10 % 10,
                                          100 * (a % 10) + 10 * (b % 10) + c % 10};
                if (tab.simple[col[0]] < 0 || tab.simple[col[1]] < 0 || tab.simple[col[2]] < 0)
                    continue;
                bool canonical = true;
                int stabilizer = 1;
                for (int p = 1; p < 6; ++p) {
                    Profile v{perm[a][p], perm[b][p], perm[c][p]};
                    std::sort(v.begin(), v.end());
                    if (v < row) {
                        canonical = false;
                        break;
                    }
                    stabilizer += (v == row);
                }
                if (!canonical)
                    continue;
                std::uint64_t universe = 1;
                static constexpr unsigned choose9[] = {1, 9, 36, 84, 126, 126, 84, 36, 9, 1};
                for (auto v : row)
                    for (auto x : digits(v))
                        universe *= choose9[x];
                Wide best = Wide(universe) * universe;
                // The common catalogue order is checked at each record. Take
                // minima on this exact matrix before aggregating by strip ranks.
                std::uint32_t key = a + 1000 * b + 1000000 * c;
                if (initial) {
                    auto plain = [&](Profile v) {
                        return flat->get(tab.simple[v[0]], tab.simple[v[1]], tab.simple[v[2]]);
                    };
                    auto limit = std::min(plain(row), plain(col));
                    best = std::min(best, Wide(limit) * limit);
                    for (auto h : orders)
                        for (auto v : orders) {
                            int r = h[0], s = v[2];
                            auto U = split->get(tab.simple[row[r]], tab.pointed[row[h[1]]][v[0]],
                                                tab.pointed[row[h[2]]][s]);
                            auto W = split->get(tab.simple[col[s]], tab.pointed[col[v[0]]][r],
                                                tab.pointed[col[v[1]]][h[2]]);
                            best = std::min(best, Wide(U) * W);
                        }
                    for (int r = 0; r < 3; ++r)
                        for (int s = 0; s < 3; ++s) {
                            auto U =
                                split->get(tab.simple[row[r]], tab.pointed[row[(r + 1) % 3]][s],
                                           tab.pointed[row[(r + 2) % 3]][s]);
                            auto W =
                                split->get(tab.simple[col[s]], tab.pointed[col[(s + 1) % 3]][r],
                                           tab.pointed[col[(s + 2) % 3]][r]);
                            best = std::min(best, Wide(U) * W);
                        }
                } else {
                    std::uint32_t id;
                    std::uint64_t bound;
                    if (!previous.read(reinterpret_cast<char *>(&id), sizeof(id)) || id != key ||
                        !previous.read(reinterpret_cast<char *>(&bound), sizeof(bound)))
                        throw std::logic_error("preceding matrix bound");
                    best = std::min(best, Wide(bound) * bound);
                }
                for (auto v : orders) {
                    // Three disjoint pairs, with remaining legs forming a triangle.
                    auto H = three.get(tab.pointed[row[0]][v[0]], tab.pointed[row[1]][v[1]],
                                       tab.pointed[row[2]][v[2]]);
                    auto V = three.get(tab.pointed[col[v[0]]][0], tab.pointed[col[v[1]]][1],
                                       tab.pointed[col[v[2]]][2]);
                    Wide raw = Wide(H) * V;
                    unsigned factor = scale * scale * scale * scale * scale * scale;
                    if (raw <= best / factor)
                        best = raw * factor;
                    for (auto h : orders) {
                        int r0 = h[0], r1 = h[1], r2 = h[2], c0 = v[0], c1 = v[1], c2 = v[2];
                        // Fuse the first two and last two strips of either
                        // HVHVHV or HVVHHV; contract the middle strips as maps.
                        int rA = tab.pointed[row[r0]][c0], vA = tab.pointed[col[c0]][r0];
                        int rB = tab.pointed[row[r2]][c2], vB = tab.pointed[col[c2]][r2];
                        for (int order = 0; order < 2; ++order) {
                            auto U = two.get(tab.pointed[row[r1]][order ? c2 : c0], rA, rB);
                            auto W = two.get(tab.pointed[col[c1]][order ? r0 : r2], vA, vB);
                            Wide raw = Wide(U) * W;
                            unsigned factor = scale * scale * scale * scale;
                            if (raw <= best / factor)
                                best = raw * factor;
                        }
                    }
                }
                int multi = (a == c ? 1 : ((a == b || b == c) ? 3 : 6)) * (6 / stabilizer);
                int i = rank3(sum[a], sum[b], sum[c]),
                    j = rank3(sum[col[0]], sum[col[1]], sum[col[2]]);
                auto bound = ceil_root(best);
                next.write(reinterpret_cast<const char *>(&key), sizeof(key));
                next.write(reinterpret_cast<const char *>(&bound), sizeof(bound));
                joint[i][index[j]] += Wide(multi) * bound;
            }
        }
    if (!next || (!initial && previous.peek() != std::char_traits<char>::eof()))
        throw std::logic_error("matrix stream size");
    for (const auto &g : groups)
        for (int i : g)
            for (int j : g) {
                auto n = joint[i][index[j]];
                if (n != joint[j][index[i]])
                    throw std::logic_error("transpose check");
                if (n)
                    out << i << ' ' << j << ' ' << decimal(n) << '\n';
            }
    return 0;
}
