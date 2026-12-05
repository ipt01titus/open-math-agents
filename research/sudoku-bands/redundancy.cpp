#include "Local.hpp"
#include <cstring>
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    int bound = std::stoi(argv[1]);
    std::string g;
    int orbit;
    while (std::cin >> g >> orbit) {
        Local l(g);
        std::vector<std::vector<Mask>> state(bound + 1);
        state[0] = l.solutions;
        std::vector<std::uint64_t> seen((1 << 27) / 64);
        std::vector<std::array<unsigned, 28>> counts(bound + 1);
        for (int j = 0; j <= bound; ++j)
            for (Mask m : state[j]) {
                ++counts[j][std::popcount(m)];
                if (j == bound)
                    continue;
                // x is new and therefore redundant. An old essential cell y remains
                // essential unless every one of its private edges contains x.
                std::array<Mask, 27> lost;
                lost.fill((1u << 27) - 1);
                Mask essential = 0;
                for (Mask e : l.edges) {
                    Mask h = e & m;
                    if (std::has_single_bit(h)) {
                        essential |= h;
                        lost[std::countr_zero(h)] &= e;
                    }
                }
                if (std::popcount(m ^ essential) != j)
                    throw std::logic_error("bad redundancy layer");
                std::array<unsigned char, 27> new_count;
                new_count.fill(j + 1);
                for (Mask a = essential; a; a &= a - 1)
                    for (Mask b = lost[std::countr_zero(a)] & ~m; b; b &= b - 1)
                        ++new_count[std::countr_zero(b)];
                for (Mask b = ((1u << 27) - 1) ^ m; b; b &= b - 1) {
                    int x = std::countr_zero(b), k = new_count[x];
                    if (k > bound)
                        continue;
                    Mask next = m | (1u << x);
                    auto bit = std::uint64_t(1) << (next % 64);
                    auto &word = seen[next / 64];
                    if (word & bit)
                        continue;
                    word |= bit;
                    state[k].push_back(next);
                }
            }
        std::cout << g;
        for (const auto &row : counts)
            for (unsigned n : row)
                std::cout << ' ' << n;
        std::cout << std::endl;
    }
}
