#include "Local.hpp"
#include <sstream>

// A published 40-given minimal puzzle also checks the erasure interpretation.
int example(bool transpose) {
    std::string grid =
        "576821349812934567934576182741358296358692471629147853463715928185269734297483615";
    std::string puzzle =
        "000000000012034567034506182001058206008600001020007050003705028080060700207083615";
    int total = 0;
    for (int band = 0; band < 3; ++band) {
        std::string digits;
        Mask mask = 0;
        for (int p = 0; p < 27; ++p) {
            int i = 27 * band + p;
            if (transpose)
                i = 9 * (i % 9) + i / 9;
            digits.push_back(grid[i]);
            if (puzzle[i] != '0') {
                if (puzzle[i] != grid[i])
                    throw std::logic_error("inconsistent example");
                mask |= 1u << p;
            }
        }
        Local local(digits);
        Mask essential = 0;
        for (Mask e : local.differences) {
            Mask intersection = e & mask;
            if (!intersection)
                throw std::logic_error("locally ambiguous example");
            if (std::has_single_bit(intersection))
                essential |= intersection;
        }
        total += std::popcount(mask ^ essential);
    }
    return total;
}

// Independently compute local redundancy for selected band types. Seed nonunique
// masks with complements of individual differences and take downward closure.
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    int limit = std::stoi(argv[1]);
    std::ifstream input(argv[2]);
    std::string line;
    constexpr Mask size = 1u << 27, full = size - 1;
    int index = 0, verified = 0;
    while (std::getline(input, line)) {
        int id = index++;
        if (id != 0 && id != 207 && id != 415)
            continue;
        std::istringstream row(line);
        std::string band;
        row >> band;
        std::vector<std::uint64_t> invalid(size / 64);
        Local local(band);
        for (Mask difference : local.differences) {
            Mask holes = full ^ difference;
            invalid[holes / 64] |= std::uint64_t(1) << (holes % 64);
        }
        for (unsigned bit = 1; bit < 64; bit *= 2) {
            std::uint64_t low = ~std::uint64_t(0) / ((std::uint64_t(1) << bit) + 1);
            for (auto &word : invalid)
                word |= (word >> bit) & low;
        }
        for (unsigned bit = 1; bit < invalid.size(); bit *= 2)
            for (unsigned base = 0; base < invalid.size(); base += 2 * bit)
                for (unsigned j = 0; j < bit; ++j)
                    invalid[base + j] |= invalid[base + bit + j];
        std::vector<std::array<unsigned, 28>> counts(limit + 1);
        for (unsigned i = 0; i < invalid.size(); ++i)
            for (auto valid = ~invalid[i]; valid; valid &= valid - 1) {
                Mask mask = 64 * i + std::countr_zero(valid);
                int redundant = 0;
                for (Mask bits = mask; bits && redundant <= limit; bits &= bits - 1) {
                    Mask sub = mask ^ (bits & -bits);
                    redundant += 1 - ((invalid[sub / 64] >> (sub % 64)) & 1);
                }
                if (redundant <= limit)
                    ++counts[redundant][std::popcount(mask)];
            }
        for (const auto &counts_by_size : counts)
            for (unsigned count : counts_by_size) {
                unsigned expected;
                if (!(row >> expected) || count != expected)
                    throw std::logic_error("full-cube mismatch");
            }
        ++verified;
    }
    if (index != 416 || verified != 3)
        return 3;
    if (example(false) != 37 || example(true) != 38)
        return 4;
    std::cout << "40_givens_horizontal_vertical 37 38\n";
    std::cout << "full_cube_checks " << verified << "\n";
}
