#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

// Count distinct Boolean suffix functions at each cut, then minimize the maximum
// count over every variable order. Includes constant residuals as states.
using Mask = std::uint32_t;
struct Grid {
    int rows, cols, n;
    Mask full;
    std::vector<Mask> adjacent, neighbours;
    std::vector<bool> independent;
    Grid(int r, int c) : rows(r), cols(c), n(r*c), full((1u << n)-1),
        adjacent(n), neighbours(full+1), independent(full+1, true) {
        for (int i=0; i<n; ++i) {
            if (i%cols+1 < cols) add_edge(i, i+1);
            if (i+cols < n) add_edge(i, i+cols);
        }
        for (Mask s=1; s<=full; ++s) {
            Mask rest = s & (s-1);
            int i = __builtin_ctz(s);
            neighbours[s] = neighbours[rest] | adjacent[i];
            independent[s] = independent[rest] && !(rest & adjacent[i]);
        }
    }
    void add_edge(int a, int b) {
        adjacent[a] |= 1u << b;
        adjacent[b] |= 1u << a;
    }
    int direct_width(Mask prefix) const {
        std::set<std::vector<bool>> signatures;
        for (Mask z=prefix;; z=(z-1)&prefix) {
            std::vector<bool> signature;
            Mask suffix = full ^ prefix;
            for (Mask y=suffix;; y=(y-1)&suffix) {
                signature.push_back(independent[z | y]);
                if (!y) break;
            }
            signatures.insert(signature);
            if (!z) break;
        }
        return static_cast<int>(signatures.size());
    }
    void solve() const {
        std::vector<int> stamp(full+1, -1), width(full+1), optimum(full+1);
        for (Mask s=0; s<=full; ++s) {
            int distinct = independent[s] ? 0 : 1;
            for (Mask z=s;; z=(z-1)&s) {
                if (independent[z]) {
                    Mask boundary = neighbours[z] & ~s;
                    if (stamp[boundary] != static_cast<int>(s)) {
                        stamp[boundary] = s;
                        ++distinct;
                    }
                }
                if (!z) break;
            }
            width[s] = distinct;
            if (n <= 9 && direct_width(s) != distinct)
                throw std::logic_error("suffix truth tables disagree");
            int best = s ? std::numeric_limits<int>::max() : 1;
            for (Mask bits=s; bits; bits &= bits-1) {
                Mask last = bits & -bits;
                best = std::min(best, optimum[s ^ last]);
            }
            optimum[s] = std::max(distinct, best);
        }
        if (n <= 9) {
            std::vector<int> order(n);
            std::iota(order.begin(), order.end(), 0);
            int best = std::numeric_limits<int>::max();
            do {
                Mask s=0;
                int peak=width[0];
                for (int v: order) {
                    s |= 1u << v;
                    peak = std::max(peak, width[s]);
                }
                best = std::min(best, peak);
            } while (std::next_permutation(order.begin(), order.end()));
            if (best != optimum[full]) throw std::logic_error("order enumeration disagrees");
        }
        std::cout << rows << "x" << cols << "   " << optimum[full]
                  << "   " << full+1 << " cuts\n";
    }
};
int main() {
    for (auto shape : {std::pair<int,int>{2,2}, {2,3}, {2,4}, {3,3}, {3,4}, {3,5}, {4,4}})
        Grid(shape.first, shape.second).solve();
}
