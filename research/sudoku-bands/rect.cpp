#include "Geometry.hpp"
#include <numeric>
#include <string>
using Half = std::uint16_t;
const std::array<int, 10> pow3{1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683};
// Compute maxima of subbox masses in the 3^9 tensor for every vector of
// coordinate side lengths. Each coordinate has seven nonempty subsets.
struct Rectangle {
    std::vector<Half> maxima;
    int minimum;
    Rectangle(const Geometry &g, unsigned singles) : maxima(19683, 0), minimum(19684) {
        std::vector<Half> current(19683);
        unsigned all = (1u << 27) - 1, one = 0;
        for (int j = 0; j < 9; ++j)
            if (singles >> j & 1)
                one |= 7u << (3 * j);
        for (int p = 0; p < 19683; ++p) {
            int v = p;
            Mask chosen = 0;
            for (int j = 0; j < 9; ++j) {
                chosen |= 1u << (3 * j + v % 3);
                v /= 3;
            }
            current[p] = g.unique((chosen & one) | (~chosen & ~one & all));
        }
        int lower = 1;
        // The chosen order groups the 3 singleton, 3 doubleton and full sets.
        for (int j = 0; j < 9; ++j) {
            int dims = (singles >> j & 1) ? 6 : 7, upper = pow3[8 - j];
            std::vector<Half> next(lower * dims * upper);
            for (int u = 0; u < upper; ++u) {
                auto src = current.data() + u * 3 * lower;
                auto dst = next.data() + u * dims * lower;
                for (int k = 0; k < lower; ++k) {
                    int a = src[k], b = src[lower + k], c = src[2 * lower + k];
                    dst[k] = a;
                    dst[lower + k] = b;
                    dst[2 * lower + k] = c;
                    dst[3 * lower + k] = b + c;
                    dst[4 * lower + k] = a + c;
                    dst[5 * lower + k] = a + b;
                    if (dims == 7)
                        dst[6 * lower + k] = a + b + c;
                }
            }
            current.swap(next);
            lower *= dims;
        }
        // Keep the side-length code, recording (length - 1) in base three.
        auto reduce = [&](auto &self, int j, int index, int key, bool den) -> void {
            if (j < 0) {
                maxima[key] = std::max(maxima[key], current[index]);
                if (den)
                    minimum = std::min(minimum, int(current[index]));
                return;
            }
            bool single = (singles >> j) & 1;
            int dims = single ? 6 : 7;
            for (int a = 0; a < dims; ++a) {
                int size = a < 3 ? 1 : (a == 6 ? 3 : 2);
                self(self, j - 1, index * dims + a, 3 * key + size - 1,
                     den && size == (single ? 2 : 3));
            }
        };
        reduce(reduce, 8, 0, 0, true);
    }
};
using Perm = std::array<int, 3>;
struct Image {
    unsigned mask;
    std::array<int, 9> cell;
};
std::vector<Image> transform(unsigned mask) {
    std::vector<Image> images;
    Perm r{0, 1, 2};
    do {
        Perm c{0, 1, 2};
        do {
            auto sign = [](Perm a) { return ((a[0] > a[1]) + (a[0] > a[2]) + (a[1] > a[2])) % 2; };
            if (sign(r) != sign(c))
                continue;
            for (int transpose = 0; transpose < 2; ++transpose) {
                Image v{};
                for (int j = 0; j < 9; ++j) {
                    int a = r[j / 3], b = c[j % 3];
                    int k = transpose ? 3 * b + a : 3 * a + b;
                    v.cell[j] = k;
                    if (mask >> j & 1)
                        v.mask |= 1u << k;
                }
                images.push_back(v);
            }
        } while (std::next_permutation(c.begin(), c.end()));
    } while (std::next_permutation(r.begin(), r.end()));
    return images;
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::ofstream f(argv[1], std::ios::binary);
    for (std::string g : {"123456789456789123789123456", "123456789457189236698237145"}) {
        Geometry geometry(g);
        std::array<bool, 512> done{};
        for (unsigned sub = 0; sub < 512; ++sub) {
            int h = std::popcount(sub);
            if (done[sub] || h > 7)
                continue;
            Rectangle rect(geometry, sub);
            for (auto im : transform(sub)) {
                if (done[im.mask])
                    continue;
                done[im.mask] = true;
                std::array<std::uint16_t, 19683> counts{};
                if (rect.minimum)
                    for (int q = 0; q < 19683; ++q) {
                        int v = q, key = 0;
                        bool ok = true;
                        for (int j = 0; j < 9; ++j) {
                            int s = v / pow3[im.cell[j]] % 3;
                            bool single = (sub >> j) & 1;
                            if (single && s == 2) {
                                ok = false;
                                break;
                            }
                            int n = single ? 2 - s : 3 - s;
                            key += (n - 1) * pow3[j];
                        }
                        if (ok)
                            counts[q] = rect.maxima[key];
                    }
                std::uint16_t id = im.mask, den = rect.minimum;
                f.write(reinterpret_cast<const char *>(&id), 2);
                f.write(reinterpret_cast<const char *>(&den), 2);
                f.write(reinterpret_cast<const char *>(counts.data()), 2 * counts.size());
            }
        }
    }
}
