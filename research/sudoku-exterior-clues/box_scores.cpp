#include "Moves.hpp"
using Word = std::uint64_t;
struct Bin {
    int score;
    std::vector<Word> words;
};
int index_of(int s, int e, int w) { return e * (s + 1) - e * (e - 1) / 2 + w; }
void measure(const Packed &good, const Moves &moves, const std::array<int, 9> &columns,
             std::vector<std::vector<Word>> &total) {
    for (int s = 1; s <= 8; s++) {
        int n = (s + 1) * (s + 2) / 2;
        for (int g = 0; g < 100; g++)
            total[s * 100 + g].resize(n * (n + 1) / 2);
        std::vector<int> masks;
        for (unsigned m = 0; m < 512; m++)
            if (std::popcount(m) == s)
                masks.push_back(m);
        for (int m : masks)
            for (int g = 0; g < 100; g++) {
                const auto &mat = good[g];
                int width = mat.size() / 512;
                const auto *origin = mat.data() + m * width;
                if (std::none_of(origin, origin + width, [](Word z) { return z != 0; }))
                    continue;
                std::vector<Bin> classes;
                std::vector<int> lookup(n, -1);
                for (int j = 0; j < width; j++)
                    if (origin[j]) {
                        Word er[4]{}, wild[4]{};
                        auto add = [](Word *sum, Word carry) {
                            for (int i = 0; i < 4; i++) {
                                Word next = sum[i] & carry;
                                sum[i] ^= carry;
                                carry = next;
                            }
                        };
                        for (int x = 0; x < 9; x++)
                            if (m >> x & 1) {
                                Word other = 0, straight = 0;
                                for (int y = 0; y < 9; y++)
                                    if (y / 3 != x / 3 && !(m >> y & 1)) {
                                        int d = (3 + x / 3 - y / 3) % 3;
                                        Word allowed =
                                            moves.row[y][d - 1][g][(m ^ (1 << x)) * width + j];
                                        other |= allowed;
                                        if (columns[x] == columns[y])
                                            straight |= allowed;
                                    }
                                add(er, ~other);
                                add(wild, straight);
                            }
                        std::array<Word, 9> e_bits{}, w_bits{};
                        for (int a = 0; a <= s; a++) {
                            Word E = origin[j], W = origin[j];
                            for (int b = 0; b < 4; b++) {
                                E &= (a >> b & 1) ? er[b] : ~er[b];
                                W &= (a >> b & 1) ? wild[b] : ~wild[b];
                            }
                            e_bits[a] = E;
                            w_bits[a] = W;
                        }
                        for (int e = 0; e <= s; e++)
                            if (e_bits[e])
                                for (int w = 0; w <= s - e; w++) {
                                    Word bits = e_bits[e] & w_bits[w];
                                    if (!bits)
                                        continue;
                                    int id = index_of(s, e, w);
                                    if (lookup[id] < 0) {
                                        lookup[id] = classes.size();
                                        classes.push_back({id, std::vector<Word>(width)});
                                    }
                                    classes[lookup[id]].words[j] = bits;
                                }
                    }
                std::vector<std::vector<std::uint16_t>> count(
                    classes.size(), std::vector<std::uint16_t>(masks.size()));
                for (int k = 0; k < int(classes.size()); k++)
                    for (int i = 0; i < int(masks.size()); i++) {
                        auto q = mat.data() + masks[i] * width;
                        unsigned sum = 0;
                        for (int j = 0; j < width; j++)
                            sum += std::popcount(q[j] & classes[k].words[j]);
                        count[k][i] = sum;
                    }
                auto &out = total[s * 100 + g];
                for (int a = 0; a < int(classes.size()); a++)
                    for (int b = 0; b <= a; b++) {
                        Word sum = 0;
                        for (int i = 0; i < int(masks.size()); i++)
                            sum += unsigned(count[a][i]) * unsigned(count[b][i]);
                        auto lo = std::min(classes[a].score, classes[b].score),
                             hi = std::max(classes[a].score, classes[b].score);
                        out[hi * (hi + 1) / 2 + lo] += sum * (a == b ? 1 : 2);
                    }
            }
    }
}
struct Job {
    int index, box;
    std::array<int, 27> im;
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1]);
    std::vector<std::string> names;
    std::string txt;
    int orbit;
    while (in >> txt >> orbit)
        names.push_back(txt);
    auto all = layouts();
    std::vector<std::array<std::string, 3>> answers(names.size());
    for (std::string rep : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Model model(parse(rep), all);
        for (int held = 0; held < 3; held++) {
            std::vector<Job> jobs;
            for (int i = 0; i < int(names.size()); i++) {
                std::array<int, 27> im;
                if (!model.alignment(parse(names[i]), im))
                    continue;
                for (int h = 0; h < 3; h++)
                    if (im[3 * h] / 9 == held)
                        jobs.push_back({i, h, im});
            }
            if (jobs.empty())
                continue;
            auto allowed = rotate_cube(model.allowed, held);
            Moves moves(model, held, all);
#pragma omp parallel for schedule(dynamic)
            for (int ii = 0; ii < int(jobs.size()); ii++) {
                auto [id, h, im] = jobs[ii];
                Local local(names[id]);
                Bits bad(1u << 21);
                for (auto e : local.edges) {
                    unsigned d = 0;
                    for (int j = 0; j < 27; j++)
                        if (e >> j & 1)
                            d |= 1u << rotate(im[j], held);
                    set(bad, all27 ^ d);
                }
                down(bad);
                for (unsigned j = 0; j < bad.size(); j++)
                    bad[j] = allowed[j] & ~bad[j];
                std::vector<std::vector<Word>> totals(1000);
                std::array<int, 9> cols{};
                for (int y = 0; y < 27; y++)
                    if (y % 9 / 3 == h)
                        cols[im[y] % 9] = y % 3;
                measure(pack_rows(bad), moves, cols, totals);
                bool reverse = rotate(im[3 * ((h + 1) % 3)], held) / 9 != 0;
                std::ostringstream out;
                for (int s = 1; s <= 8; s++)
                    for (int a = 0; a < 10; a++)
                        for (int b = 0; b < 10; b++) {
                            auto &v = totals[100 * s + (reverse ? 10 * b + a : 10 * a + b)];
                            out << std::count_if(v.begin(), v.end(), [](Word x) { return x != 0; })
                                << ' ';
                            for (int i = 0; i < int(v.size()); i++)
                                if (v[i])
                                    out << i << ' ' << v[i] << ' ';
                        }
                answers[id][h] = out.str();
            }
        }
    }
    std::ofstream out(argv[2]);
    for (const auto &row : answers)
        for (const auto &s : row) {
            if (s.empty())
                return 3;
            out << s << '\n';
        }
}
