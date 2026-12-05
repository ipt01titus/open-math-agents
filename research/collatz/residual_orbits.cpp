// Independent check using actual positive representatives modulo 2^h.
// Compares the affine data along the two orbits for each admissible deletion.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
int main(int argc, char** argv) {
    unsigned h = argc == 2 ? std::atoi(argv[1]) : 16;
    if (h < 2 || h > 26) return 2;
    const unsigned size = 1u << h, mask = size - 1;
    std::vector<std::int64_t> intercept(size / 2);
    std::vector<unsigned char> odds(size / 2);
    for (unsigned u = 1; u < size; u += 2) {
        std::uint64_t x = u - 1;
        std::int64_t c = -1;
        unsigned p = 0;
        for (unsigned i = 0; i < h; ++i) {
            if (x % 2) {
                ++p;
                c = 3 * c + (std::int64_t{1} << i);
                x = (3*x + 1)/2;
            } else x /= 2;
        }
        odds[u/2] = p;
        intercept[u/2] = c;
    }
    const unsigned inv3 = (h % 2 ? (size + 1) : (2*size + 1))/3;
    if (((3*inv3) & mask) != 1) return 3;
    std::vector<unsigned> counts(h + 1);
    for (unsigned u = 3; u < size; u += 4) {
        unsigned v = u;
        for (unsigned s = 1; s + odds[u/2] < h; ++s) {
            v = (v * inv3) & mask;
            if (odds[v/2] == s + odds[u/2] && intercept[v/2] == intercept[u/2]) {
                ++counts[s];
                break;
            }
        }
    }
    std::cout << h << " " << size/4;
    for (unsigned s = 1; s <= h; ++s)
        if (counts[s]) std::cout << " " << s << ":" << counts[s];
    std::cout << "\n";
}
