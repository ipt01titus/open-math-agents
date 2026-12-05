#include "Geometry.hpp"
#include <cassert>
int main(int argc, char **argv) {
    int type = 0;
    for (std::string g : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Geometry x(g);
        std::vector<std::uint16_t> table(1u << 27);
        unsigned full = table.size() - 1;
        for (int p = 0; p < 19683; ++p) {
            int v = p;
            Mask holes = 0;
            for (int j = 0; j < 9; ++j) {
                holes |= 1u << (3 * j + v % 3);
                v /= 3;
            }
            if (x.unique(full ^ holes))
                ++table[full ^ holes];
        }
        for (unsigned bit = 1; bit <= full; bit *= 2)
            for (unsigned base = 0; base <= full; base += bit * 2)
                for (unsigned j = 0; j < bit; ++j)
                    table[base + j] += table[base + bit + j];
        std::array<int, 28> hi{};
        for (unsigned i = 0; i <= full; ++i)
            hi[std::popcount(i)] = std::max(hi[std::popcount(i)], int(table[i]));
        std::cout << g;
        for (int n : hi)
            std::cout << ' ' << n;
        std::cout << std::endl;
        if (argc != 2)
            return 2;
        // Build the ternary segment-count profile of a mask from three 9-bit chunks.
        std::array<int, 512> trits;
        for (unsigned m = 0; m < 512; ++m) {
            int v = 0, place = 1;
            for (int j = 0; j < 3; ++j) {
                int k = std::popcount((m >> (3 * j)) & 7);
                if (k == 3) {
                    v = -1;
                    break;
                }
                v += k * place;
                place *= 3;
            }
            trits[m] = v;
        }
        std::array<std::uint16_t, 19683> profile{};
        for (unsigned m = 0; m <= full; ++m)
            if (table[m]) {
                int a = trits[m & 511], b = trits[(m >> 9) & 511], c = trits[m >> 18];
                if (a < 0 || b < 0 || c < 0)
                    throw std::logic_error("parent contains an entire segment");
                auto &value = profile[a + 27 * b + 729 * c];
                value = std::max(value, table[m]);
            }
        std::ofstream f(std::string(argv[1]) + std::to_string(type) + ".bin", std::ios::binary);
        f.write(reinterpret_cast<const char *>(profile.data()), profile.size() * sizeof(profile[0]));
        ++type;
    }
}
