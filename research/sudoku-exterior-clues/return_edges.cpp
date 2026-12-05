#include "../sudoku-mixed-trades/Forcing.hpp"
using Word = std::uint64_t;
struct Bins {
    std::array<std::array<std::array<unsigned, 28>, 28>, 28> rejected{};
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::vector<std::string> names;
    std::string txt;
    int orbit;
    while (in >> txt >> orbit)
        names.push_back(txt);
    std::vector<Bins> hist(names.size());
    auto all = layouts();
    std::array<Word, 7> rank{};
    for (int b = 0; b < 64; b++)
        rank[std::popcount(unsigned(b))] |= Word(1) << b;
    for (std::string rep : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Model model(parse(rep), all);
#pragma omp parallel for schedule(dynamic)
        for (unsigned id = 0; id < names.size(); id++) {
            std::array<int, 27> im;
            if (!model.alignment(parse(names[id]), im))
                continue;
            Local local(names[id]);
            Bits bad(1u << 21);
            for (auto edge : local.edges) {
                unsigned d = 0;
                for (int j = 0; j < 27; j++)
                    if (edge >> j & 1)
                        d |= 1u << im[j];
                set(bad, ((1u << 27) - 1) ^ d);
            }
            down(bad);
            for (unsigned w = 0; w < bad.size(); w++) {
                Word targets = ~(bad[w] | model.allowed[w]);
                if (!targets)
                    continue;
                Word pass[5]{}, fail[5]{};
                auto add = [](Word *sum, Word bits) {
                    for (int i = 0; bits && i < 5; i++) {
                        Word next = sum[i] & bits;
                        sum[i] ^= bits;
                        bits = next;
                    }
                };
                for (int x = 0; x < 27; x++) {
                    Word proper, eligible;
                    if (x < 6) {
                        unsigned d = 1u << x;
                        Word zero = ~Word(0) / ((Word(1) << d) + 1);
                        proper = ((~bad[w] & zero) << d) & targets;
                        eligible = model.allowed[w] << d;
                    } else {
                        unsigned bit = 1u << (x - 6);
                        if (!(w & bit))
                            continue;
                        proper = ~bad[w ^ bit] & targets;
                        eligible = model.allowed[w ^ bit];
                    }
                    add(pass, proper & eligible);
                    add(fail, proper & ~eligible);
                }
                std::array<Word, 32> a{}, b{};
                a[0] = b[0] = targets;
                for (int z = 0; z < 5; z++)
                    for (int h = 0; h < (1 << z); h++) {
                        a[h + (1 << z)] = a[h] & pass[z];
                        a[h] &= ~pass[z];
                        b[h + (1 << z)] = b[h] & fail[z];
                        b[h] &= ~fail[z];
                    }
                int base = std::popcount(w);
                for (int r = 0; r < 28; r++)
                    if (a[r])
                        for (int j = 0; j < 28; j++)
                            if (auto mask = a[r] & b[j])
                                for (int k = 0; k < 7; k++)
                                    hist[id].rejected[base + k][r][j] +=
                                        std::popcount(mask & rank[k]);
            }
        }
    }
    for (unsigned id = 0; id < names.size(); id++)
        for (int k = 0; k <= 27; k++)
            for (int r = 0; r <= k; r++)
                for (int j = 0; j <= k - r; j++)
                    if (auto n = hist[id].rejected[k][r][j])
                        out << id << ' ' << k << ' ' << r << ' ' << j << ' ' << n << '\n';
}
