#include "../sudoku-mixed-trades/Forcing.hpp"

// After conditioning on the nine clue bits of one box, retain the two remaining
// box ranks. All statistics below are invariant under permutations within a box.
using Histogram = std::array<std::array<unsigned, 100>, 512>;
constexpr Mask all27 = (1u << 27) - 1;

int rotate(int index, int held) { return 9 * ((index / 9 + 2 - held + 3) % 3) + index % 9; }

Bits rotate_cube(const Bits &old, int held) {
    if (held == 2)
        return old;
    Bits out(1u << 21);
    for (unsigned w = 0; w < old.size(); ++w) {
        auto word = old[w];
        while (word) {
            unsigned mask = w * 64 + std::countr_zero(word);
            word &= word - 1;
            unsigned rotated = 0;
            for (int box = 0; box < 3; ++box)
                rotated |= ((mask >> (9 * box)) & 511u) << rotate(9 * box, held);
            set(out, rotated);
        }
    }
    return out;
}

// Pack the exterior masks of each ordered rank pair contiguously, so that
// the common-neighbour count of any two box masks is a bitset intersection.
#ifdef __BMI2__
#include <immintrin.h>
#endif
std::uint64_t extract(std::uint64_t x, std::uint64_t bits) {
#ifdef __BMI2__
    return _pext_u64(x, bits);
#else
    std::uint64_t out = 0, place = 1;
    while (bits) {
        auto b = bits & -bits;
        if (x & b)
            out |= place;
        place <<= 1;
        bits ^= b;
    }
    return out;
#endif
}
using Moment = std::array<std::uint64_t, 1000>;
struct Slice {
    unsigned group, word, shift, length;
    std::uint64_t keep;
};
using Packed = std::array<std::vector<std::uint64_t>, 100>;
Packed pack_rows(const Bits &good) {
    std::array<std::vector<std::uint64_t>, 100> data;
    std::array<unsigned, 100> lengths{}, widths{};
    std::array<std::array<Slice, 7>, 4096> slices{};
    std::array<std::uint64_t, 7> rank{};
    for (unsigned b = 0; b < 64; ++b)
        rank[std::popcount(b)] |= std::uint64_t(1) << b;
    for (unsigned w = 0; w < 4096; ++w)
        for (unsigned j = 0; j < 7; ++j) {
            unsigned a = std::popcount(w & 7) + j, b = std::popcount(w >> 3);
            unsigned g = 10 * a + b, len = std::popcount(rank[j]), start = lengths[g];
            slices[w][j] = {g, start / 64, start % 64, len, rank[j]};
            lengths[g] += len;
        }
    for (unsigned g = 0; g < 100; ++g) {
        widths[g] = (lengths[g] + 63) / 64;
        data[g].resize(512 * widths[g]);
    }
    for (unsigned m = 0; m < 512; ++m)
        for (unsigned w = 0; w < 4096; ++w) {
            auto word = good[4096 * m + w];
            if (!word)
                continue;
            for (auto s : slices[w]) {
                auto bits = extract(word, s.keep);
                auto dest = data[s.group].data() + m * widths[s.group] + s.word;
                dest[0] |= bits << s.shift;
                if (s.shift + s.length > 64)
                    dest[1] |= bits >> (64 - s.shift);
            }
        }
    return data;
}
struct FlagData {
    std::array<Packed, 9> mobile;
    FlagData(const Model &model, int held, const std::vector<Signature> &all) {
        std::array<Bits, 9> raw;
        for (auto &r : raw)
            r.resize(1u << 21);
        for (const auto &layout : all) {
            unsigned changed = 0;
            for (int j = 0; j < 27; ++j)
                if (layout[model.g[j]][j % 9 / 3] != j / 9)
                    changed |= 1u << rotate(box_index(j), held);
            for (unsigned x = 0; x < 9; ++x)
                if (changed >> (18 + x) & 1)
                    set(raw[x], ((1u << 27) - 1) ^ (changed ^ (1u << (18 + x))));
        }
        for (unsigned x = 0; x < 9; ++x) {
            down(raw[x]);
            mobile[x] = pack_rows(raw[x]);
            for (auto &slab : mobile[x]) {
                // Stored masks contain the marked bit. Remove that always-one
                // bit from the row index after copying the relevant slices.
                auto W = slab.size() / 512;
                for (unsigned m = 0; m < 512; ++m)
                    if (m >> x & 1) {
                        unsigned idx = (m & ((1u << x) - 1)) | ((m >> (x + 1)) << x);
                        std::copy_n(slab.data() + m * W, W, slab.data() + idx * W);
                    }
                slab.resize(256 * W);
                slab.shrink_to_fit();
            }
            Bits{}.swap(raw[x]);
        }
    }
};
using MarkedMoments = std::array<Moment, 6>;
MarkedMoments count_flags(const Bits &good, const FlagData &flags) {
    auto data = pack_rows(good);
    MarkedMoments out{};
    for (unsigned g = 0; g < 100; ++g) {
        auto &mat = data[g];
        unsigned W = mat.size() / 512;
        for (unsigned s = 0; s < 10; ++s) {
            std::vector<unsigned> masks;
            for (unsigned m = 0; m < 512; ++m)
                if (std::popcount(m) == s)
                    masks.push_back(m);
            std::array<std::uint64_t, 6> total{};
            for (auto m : masks) {
                auto p = mat.data() + m * W;
                std::vector<unsigned> common;
                for (unsigned v : masks) {
                    auto q = mat.data() + v * W;
                    unsigned n = 0;
                    for (unsigned t = 0; t < W; ++t)
                        n += std::popcount(p[t] & q[t]);
                    common.push_back(n);
                    total[0] += std::uint64_t(n) * n;
                }
                std::vector<std::vector<std::uint64_t>> fixed;
                std::vector<std::vector<unsigned>> singles;
                for (unsigned x = 0; x < 9; ++x)
                    if (m >> x & 1) {
                        unsigned idx = (m & ((1u << x) - 1)) | ((m >> (x + 1)) << x);
                        auto mobile = flags.mobile[x][g].data() + idx * W;
                        fixed.emplace_back(W);
                        singles.emplace_back(masks.size());
                        auto &bits = fixed.back();
                        auto &single = singles.back();
                        for (unsigned t = 0; t < W; ++t)
                            bits[t] = p[t] & ~mobile[t];
                        for (unsigned j = 0; j < masks.size(); ++j) {
                            auto q = mat.data() + masks[j] * W;
                            unsigned f = 0;
                            for (unsigned t = 0; t < W; ++t)
                                f += std::popcount(bits[t] & q[t]);
                            single[j] = f;
                            total[1] += std::uint64_t(common[j]) * f;
                            total[2] += std::uint64_t(f) * f;
                        }
                    }
                std::vector<std::uint64_t> pair(W);
                for (unsigned x = 0; x < fixed.size(); ++x)
                    for (unsigned y = 0; y < x; ++y) {
                        for (unsigned t = 0; t < W; ++t)
                            pair[t] = fixed[x][t] & fixed[y][t];
                        for (unsigned j = 0; j < masks.size(); ++j) {
                            auto q = mat.data() + masks[j] * W;
                            unsigned f = 0;
                            for (unsigned t = 0; t < W; ++t)
                                f += std::popcount(pair[t] & q[t]);
                            std::uint64_t g = common[j], a = singles[x][j], b = singles[y][j],
                                          c = f;
                            total[3] += g * g + a * a + b * b + c * c;
                            total[4] += (a + b) * (g + c);
                            total[5] += g * c + a * b;
                        }
                    }
            }
            for (unsigned u = 0; u < 6; ++u)
                out[u][100 * s + g] = total[u];
        }
    }
    return out;
}
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    auto all = layouts();
    std::array<Model, 2> models{Model(parse("123456789456789123789123456"), all),
                                Model(parse("123456789457189236698237145"), all)};
    std::array<std::array<Bits, 3>, 2> allowed;
    for (int t = 0; t < 2; ++t)
        for (int h = 0; h < 3; ++h)
            allowed[t][h] = rotate_cube(models[t].allowed, h);
    std::vector<FlagData> flags;
    for (int t = 0; t < 2; ++t)
        for (int h = 0; h < 3; ++h)
            flags.emplace_back(models[t], h, all);
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::string text;
    int orbit;
    while (in >> text >> orbit) {
        Band native = parse(text);
        Local local(text);
        std::array<int, 27> im;
        int t = 0;
        while (t < 2 && !models[t].alignment(native, im))
            ++t;
        if (t == 2)
            throw std::logic_error("alignment");

        for (int h = 0; h < 3; ++h) {
            int held = im[3 * h] / 9;
            Bits ambiguous(1u << 21);
            for (Mask edge : local.edges) {
                unsigned diff = 0;
                for (int j = 0; j < 27; ++j)
                    if (edge >> j & 1)
                        diff |= 1u << rotate(im[j], held);
                set(ambiguous, all27 ^ diff);
            }
            down(ambiguous);
            for (unsigned w = 0; w < ambiguous.size(); ++w)
                ambiguous[w] = allowed[t][held][w] & ~ambiguous[w];
            auto upper = count_flags(ambiguous, flags[3 * t + held]);
            bool reverse = rotate(im[3 * ((h + 1) % 3)], held) / 9 != 0;
            for (int s = 0; s < 10; ++s)
                for (int a = 0; a < 10; ++a)
                    for (int b = 0; b < 10; ++b)
                        for (auto &u : upper)
                            out << u[100 * s + (reverse ? 10 * b + a : 10 * a + b)] << ' ';
            out << '\n';
        }
    }
}
