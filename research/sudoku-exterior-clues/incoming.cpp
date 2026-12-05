#include "Moves.hpp"
using Word = std::uint64_t;
struct Bin {
    int mask;
    std::vector<Word> bits;
};
using Block = std::array<std::uint64_t, 343>;
const int max_rank = 8, min_rank = 3;
int type(int a, int b) {
    int i = std::popcount(unsigned(a)), j = std::popcount(unsigned(b)),
        t = std::popcount(unsigned(a & b));
    return (7 * std::min(i, j) + std::max(i, j)) * 7 + t;
}
using Narrow = std::uint16_t;
void measure(const Packed &good, const Moves &moves, std::vector<Block> &total) {
    for (int rank = min_rank; rank <= max_rank; ++rank) {
        std::vector<int> masks;
        for (int m = 0; m < 512; m++)
            if (std::popcount(unsigned(m)) == rank)
                masks.push_back(m);
        for (int m : masks)
            for (int x = 0; x < 9; x++)
                if (m >> x & 1) {
                    std::vector<int> blanks;
                    for (int y = 0; y < 9; y++)
                        if (!(m >> y & 1))
                            blanks.push_back(y);
                    int guaranteed = 0;
                    for (int z = 0; z < int(blanks.size()); z++)
                        if (blanks[z] / 3 == x / 3)
                            guaranteed |= 1 << z;
                    for (int g = 0; g < 100; g++) {
                        const auto &mat = good[g];
                        int W = mat.size() / 512;
                        const Word *origin = mat.data() + m * W;
                        if (std::none_of(origin, origin + W, [](Word z) { return z != 0; }))
                            continue;
                        std::vector<Bin> classes{
                            {guaranteed, std::vector<Word>(origin, origin + W)}};
                        for (int z = 0; z < int(blanks.size()); z++) {
                            int y = blanks[z], d = (3 + x / 3 - y / 3) % 3;
                            if (!d)
                                continue;
                            auto allowed = moves.row[y][d - 1][g].data() + (m ^ (1 << x)) * W;
                            int count = classes.size();
                            for (int u = 0; u < count; u++) {
                                auto &b = classes[u];
                                std::vector<Word> yes(W);
                                Word any = 0, all = 0;
                                for (int j = 0; j < W; j++) {
                                    yes[j] = b.bits[j] & allowed[j];
                                    b.bits[j] ^= yes[j];
                                    any |= yes[j];
                                    all |= b.bits[j];
                                }
                                if (any) {
                                    if (!all) {
                                        b.mask |= 1 << z;
                                        b.bits = std::move(yes);
                                    } else
                                        classes.push_back({b.mask | (1 << z), std::move(yes)});
                                }
                            }
                        }
                        std::vector<std::vector<Narrow>> counts(classes.size(),
                                                                std::vector<Narrow>(masks.size()));
                        for (int u = 0; u < int(classes.size()); u++) {
                            if (!classes[u].mask)
                                throw std::logic_error(
                                    "old erasure filter admitted no alternative");
                            auto &bits = classes[u].bits;
                            for (int i = 0; i < int(masks.size()); i++) {
                                const Word *q = mat.data() + masks[i] * W;
                                unsigned sum = 0;
                                for (int j = 0; j < W; j++)
                                    sum += std::popcount(bits[j] & q[j]);
                                counts[u][i] = sum;
                            }
                        }
                        auto &out = total[100 * rank + g];
                        for (int u = 0; u < int(classes.size()); u++)
                            for (int v = 0; v <= u; v++) {
                                Word dot = 0;
                                for (int i = 0; i < int(masks.size()); i++)
                                    dot += unsigned(counts[u][i]) * unsigned(counts[v][i]);
                                out[type(classes[u].mask, classes[v].mask)] +=
                                    dot * (u == v ? 1 : 2);
                            }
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
                std::vector<Block> totals(1000);
                measure(pack_rows(bad), moves, totals);
                bool reverse = rotate(im[3 * ((h + 1) % 3)], held) / 9 != 0;
                std::ostringstream out;
                for (int s = min_rank; s <= max_rank; s++)
                    for (int a = 0; a < 10; a++)
                        for (int b = 0; b < 10; b++) {
                            auto &v = totals[100 * s + (reverse ? 10 * b + a : 10 * a + b)];
                            for (int i = 1; i <= 9 - s; i++)
                                for (int j = i; j <= 9 - s; j++)
                                    for (int t = std::max(0, i + j - (9 - s)); t <= i; t++)
                                        out << v[(7 * i + j) * 7 + t] << ' ';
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
