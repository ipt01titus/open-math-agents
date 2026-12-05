#include "BandTypes.hpp"
#include "Local.hpp"
#include <numeric>

// A digit's unordered layout is its triple of row numbers indexed by stack.
using Signatures = std::array<Three, 9>;
Signatures signatures(const std::string &band, const Three &row, const Three &stack) {
    Signatures result{};
    for (int r = 0; r < 3; ++r)
        for (int s = 0; s < 3; ++s)
            for (int j = 0; j < 3; ++j) {
                int d = band[9 * r + 3 * s + j] - '1';
                result[d][stack[s]] = row[r];
            }
    std::sort(result.begin(), result.end());
    return result;
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::ofstream out(argv[1], std::ios::binary);
    const Three identity{0, 1, 2};
    const std::array reference{signatures("123456789456789123789123456", identity, identity),
                               signatures("123456789457189236698237145", identity, identity)};
    std::string band;
    int orbit;
    while (std::cin >> band >> orbit) {
        int type = -1;
        Three row, stack;
        for (auto r : orders)
            for (auto s : orders) {
                auto sig = signatures(band, r, s);
                for (int t = 0; t < 2; ++t)
                    if (type == -1 && sig == reference[t]) {
                        type = t;
                        row = r;
                        stack = s;
                    }
            }
        if (type < 0)
            throw std::logic_error("unordered band classification failed");
        std::array<unsigned char, 19683> eligible{};
        std::array<int, 9> powers{};
        int power = 1;
        for (int &n : powers) {
            n = power;
            power *= 3;
        }
        for (Mask mask : Local(band).solutions) {
            int index = 0;
            bool fits = true;
            for (int r = 0; r < 3; ++r)
                for (int s = 0; s < 3; ++s) {
                    int count = std::popcount((mask >> (9 * r + 3 * s)) & 7);
                    if (count == 3)
                        fits = false;
                    index += count * powers[3 * row[r] + stack[s]];
                }
            if (fits)
                eligible[index] = 1;
        }
        for (int p : powers)
            for (int i = p; i < 19683; ++i)
                if (i / p % 3)
                    eligible[i] |= eligible[i - p];
        out.put(char(type));
        out.write(reinterpret_cast<const char *>(eligible.data()), eligible.size());
    }
    return out ? 0 : 1;
}
