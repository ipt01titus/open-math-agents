// Count upper bounds on labelled 49-clue minimal puzzles for one arbitrary solution.
// Build with g++ -O3 -march=native -std=c++20 upper49.cpp -o upper49
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

using Mask = unsigned;
using Wide = unsigned __int128;
using Count = std::uint64_t;
constexpr int target = 49;
constexpr Mask full = 511;
constexpr int permutations = 362880;
constexpr int factorial[] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880};
using Nine = std::array<int, 9>;
using LocalTable = std::array<std::array<std::array<int, 10>, 10>, 10>;

int size(Mask m) { return std::popcount(m); }
bool contains(Mask m, int i) { return (m & (1u << i)) != 0; }

std::pair<Mask, int> orbit(Mask mask) {
    std::array<int, 3> bands{0, 1, 2};
    std::vector<Mask> images;
    do {
        std::array<int, 3> stacks{0, 1, 2};
        do {
            Mask ordinary = 0, transposed = 0;
            for (int b = 0; b < 9; ++b) {
                if (!contains(mask, b)) continue;
                int r = bands[b/3], c = stacks[b%3];
                ordinary |= 1u << (3*r+c);
                transposed |= 1u << (3*c+r);
            }
            images.push_back(ordinary);
            images.push_back(transposed);
        } while (std::next_permutation(stacks.begin(), stacks.end()));
    } while (std::next_permutation(bands.begin(), bands.end()));
    std::sort(images.begin(), images.end());
    return {images.front(), int(std::unique(images.begin(), images.end()) - images.begin())};
}

struct Shape {
    Mask holes = 0, representative = 0;
    int clues = 0, capacity = 0, orbit_size = 0;
    // Nine independent byte counters. Each coordinate sum is at most 81.
    Wide rectangle_area = 0, blank = 0, needs_row = 0, needs_column = 0;
    std::array<signed char, 512> balance{};
};

using ShapeGroups = std::array<std::vector<Shape>, 7>;

ShapeGroups make_shapes(bool use_certificates) {
    ShapeGroups groups;
    for (Mask holes = 0; holes <= full; ++holes) {
        std::array<int, 3> rows{}, columns{};
        for (int j = 0; j < 3; ++j) {
            rows[j] = size(holes & (7u << (3*j)));
            columns[j] = size(holes & (73u << j));
        }
        if (std::ranges::min(rows) == 0 && std::ranges::min(columns) == 0) continue;
        Shape s;
        s.holes = holes;
        s.clues = 9-size(holes);
        auto [representative, orbit_size] = orbit(holes);
        s.representative = representative;
        s.orbit_size = orbit_size;
        Nine extra{};
        int edges = 0;
        for (int b = 0; b < 9; ++b) {
            Wide unit = Wide(1) << (8*b);
            if (contains(holes, b)) {
                int area = rows[b/3]*columns[b%3];
                s.rectangle_area += area*unit;
                s.blank += unit;
                extra[b] = area-1;
                edges += extra[b];
            } else {
                if (rows[b/3] == 0) s.needs_row += unit;
                if (columns[b%3] == 0) s.needs_column += unit;
            }
        }
        for (int t = 0; t <= edges; ++t) {
            int n = std::min(t, size(holes));
            int pairs = n*n-std::max(0, 2*n-size(holes));
            s.capacity = std::max(s.capacity, std::min(edges-t, pairs));
        }
        if (use_certificates) {
            if (representative == 63) s.capacity = std::min(s.capacity, 21);
            if (representative == 127) s.capacity = std::min(s.capacity, 27);
            if (representative == 239) s.capacity = std::min(s.capacity, 25);
        }
        for (Mask subset = 0; subset <= full; ++subset) {
            int supply = 0;
            for (int b = 0; b < 9; ++b) if (contains(subset,b)) supply += extra[b];
            s.balance[subset] = std::min(s.capacity, supply)-size(subset & ~holes);
        }
        groups[s.clues].push_back(s);
    }
    for (auto &group : groups) {
        std::sort(group.begin(), group.end(), [](const Shape &a, const Shape &b) {
            return a.capacity != b.capacity ? a.capacity > b.capacity : a.holes < b.holes;
        });
    }
    return groups;
}

// Probability in units of 1/9! for the constraints within one fixed box.
// Enumerate four disjoint classes: blank, needs row, needs column, unrestricted.
LocalTable native_weights() {
    LocalTable all{}, good{}, weight{};
    for (Mask blank = 0; blank <= full; ++blank) {
        Mask row_neighbors = 0, column_neighbors = 0;
        for (int b = 0; b < 9; ++b) {
            if (blank & (7u << (3*(b/3)))) row_neighbors |= 1u << b;
            if (blank & (73u << (b%3))) column_neighbors |= 1u << b;
        }
        Mask available = full ^ blank;
        for (Mask row = available;; row = (row-1) & available) {
            Mask rest = available ^ row;
            for (Mask col = rest;; col = (col-1) & rest) {
                int h = size(blank), r = size(row), c = size(col);
                ++all[h][r][c];
                if (!(row & ~row_neighbors) && !(col & ~column_neighbors)) ++good[h][r][c];
                if (col == 0) break;
            }
            if (row == 0) break;
        }
    }
    for (int h = 0; h <= 9; ++h) for (int r = 0; r <= 9; ++r) for (int c = 0; c <= 9; ++c) {
        if (all[h][r][c]) weight[h][r][c] = permutations/all[h][r][c]*good[h][r][c];
    }
    return weight;
}

// Number of ordered assignments of distinct digit-shape tokens to these sets.
int pair_count(Mask a, Mask b) { return size(a)*size(b)-size(a&b); }
int triple_count(Mask a, Mask b, Mask c) {
    return pair_count(a,b)*size(c) - pair_count(a&c,b) - pair_count(a,b&c);
}
int four_count(Mask a, Mask b, Mask c, Mask d) {
    return triple_count(a,b,c)*size(d) - triple_count(a&d,b,c)
           - triple_count(a,b&d,c) - triple_count(a,b,c&d);
}

// Two targets in each pair have different original digits. The seven possible
// equality patterns between the pairs give an upper bound uniform in the grid.
int four_target_weight(Mask a, Mask b, Mask c, Mask d) {
    int two = std::max(pair_count(a&c,b&d), pair_count(a&d,b&c));
    int three = std::max({triple_count(a&c,b,d), triple_count(a&d,b,c),
                          triple_count(b&c,a,d), triple_count(b&d,a,c)});
    int four = four_count(a,b,c,d);
    return std::max({two*(permutations/56), three*(permutations/336), four*(permutations/1680)});
}

class Enumeration {
    ShapeGroups shapes;
    const LocalTable native = native_weights();
    std::array<const Shape*, 9> selected{};
    Nine profile{};
    std::array<int, 10> remaining_capacity{};
    Wide byte_offset = 0, high_bits = 0, weighted_sum = 0;
    Count total_upper = 0;

    int stripe_weight(int bound) const {
        std::array<Mask, 9> available{};
        for (int i = 0; i < 9; ++i) for (int b = 0; b < 9; ++b) {
            if (contains(selected[i]->holes,b)) available[b] |= 1u << i;
        }
        Mask previous = 0;
        for (const Shape *s : selected) {
            if (s->representative != 7 || s->holes == previous) continue;
            previous = s->holes;
            bool horizontal = s->holes == 7 || s->holes == 56 || s->holes == 448;
            std::array<std::array<Mask, 2>, 3> pairs{};
            for (int strip = 0; strip < 3; ++strip) {
                int used = 0;
                for (int k = 0; k < 3; ++k) {
                    int box = horizontal ? 3*k+strip : 3*strip+k;
                    if (!contains(s->holes,box)) pairs[strip][used++] = available[box];
                }
            }
            for (int j = 0; j < 3; ++j) {
                auto a = pairs[j], b = pairs[(j+1)%3];
                bound = std::min(bound, four_target_weight(a[0],a[1],b[0],b[1]));
            }
        }
        return bound;
    }

    int labelling_weight(Wide area) const {
        // Necessary for a box: sum of rectangle areas is at least nine.
        if (((area+byte_offset)&high_bits) != high_bits) return 0;
        Wide holes = 0, rows = 0, cols = 0;
        for (const Shape *s : selected) {
            holes += s->blank; rows += s->needs_row; cols += s->needs_column;
        }
        int q = permutations;
        for (int b = 0; b < 9; ++b, holes >>= 8, rows >>= 8, cols >>= 8) {
            q = std::min(q, native[holes&15][rows&15][cols&15]);
            if (q == 0) return 0;
        }
        // Every subset must have enough incoming digits for its clues.
        // Batching lets a compiler vectorize the independent subset tests.
        for (int first = 0; first < 512; first += 32) {
            std::array<short, 32> sums{};
            for (const Shape *s : selected) {
                for (int j = 0; j < 32; ++j) sums[j] += s->balance[first+j];
            }
            if (std::ranges::min(sums) < 0) return 0;
        }
        return stripe_weight(q);
    }

    void select_shapes(int pos, int first, int capacity, int denominator,
                       int repeat, int orbit_size, Wide area) {
        if (pos == 9) {
            weighted_sum += Wide(permutations/denominator)*orbit_size*labelling_weight(area);
            return;
        }
        const auto &options = shapes[profile[pos]];
        for (int i = first; i < int(options.size()); ++i) {
            const Shape &s = options[i];
            if (capacity+s.capacity+remaining_capacity[pos+1] < target) break;
            int orbit_multiplier = 1;
            if (pos == 0 && profile[0] < profile[1]) {
                if (s.holes != s.representative) continue;
                orbit_multiplier = s.orbit_size;
            }
            int next_repeat = pos && selected[pos-1]->holes == s.holes ? repeat+1 : 1;
            bool same_next = pos < 8 && profile[pos+1] == profile[pos];
            selected[pos] = &s;
            select_shapes(pos+1, same_next ? i : 0, capacity+s.capacity,
                          denominator*next_repeat, next_repeat,
                          orbit_size*orbit_multiplier, area+s.rectangle_area);
        }
    }

    void choose_profile(int pos, int minimum, int count) {
        if (count+minimum*(9-pos) > target || count+6*(9-pos) < target) return;
        if (pos == 9) {
            for (int j = 8; j >= 0; --j)
                remaining_capacity[j] = remaining_capacity[j+1]+shapes[profile[j]].front().capacity;
            weighted_sum = 0;
            select_shapes(0,0,0,1,0,1,0);
            Count upper = static_cast<Count>(weighted_sum/permutations);
            total_upper += upper;
            for (int k : profile) std::cout << k;
            std::cout << " " << upper << std::endl;
            return;
        }
        for (int k = minimum; k <= 6; ++k) {
            profile[pos] = k;
            choose_profile(pos+1,k,count+k);
        }
    }

public:
    explicit Enumeration(bool certificates) : shapes(make_shapes(certificates)) {
        for (int b = 0; b < 9; ++b) {
            byte_offset += Wide(119) << (8*b);
            high_bits += Wide(128) << (8*b);
        }
    }
    Count run() {
        choose_profile(0,0,0);
        std::cout << "Total per grid: " << total_upper << std::endl;
        return total_upper;
    }
};

int main(int argc, char **argv) {
    bool elementary = argc == 2 && std::string_view(argv[1]) == "--elementary";
    if (argc != 1 && !elementary) throw std::invalid_argument("expected --elementary or no argument");
    Count expected = elementary ? 2120256508788ULL : 918431501796ULL;
    if (Enumeration(!elementary).run() != expected) throw std::logic_error("unexpected count");
}
