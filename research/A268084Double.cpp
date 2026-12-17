// A finite check of the extremal parity class for A268084.
// Build with g++ -std=c++17 -O3 A268084Double.cpp -o doubled
// Run ./doubled 43 to check every input length 3 through 43.
//
// D(v) replaces each bit by two copies. The even-even prefix class has
// |v|+1 visits, so the stronger parity conjecture predicts T(D(v)) >= |v|.
// We also test whether equality is impossible for v with >=3 runs.
// Count T by the pair (half-length, number of ones in a half). The search
// updates only squares ending in newly appended letters. Prefixes may be
// pruned once the current T is already >= |v|+1 because counts are monotone.
// Symmetry under exchanging letters permits fixing the first bit to zero.
//
// This is a finite computation, with no extrapolation to larger n.
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

struct Search {
    int n;
    int types = 0;
    long long nodes = 0;
    std::vector<int> wt;
    std::vector<std::vector<int>> count;
    std::string v;

    explicit Search(int n) : n(n), wt(2*n+1), count(n+1, std::vector<int>(n+1)) {}

    // Add or remove occurrences ending at j, where j is a prefix length.
    void adjust(int j, int delta) {
        for (int d=1; 2*d<=j; ++d) {
            int h = wt[j] - wt[j-d];
            if (wt[j-d] - wt[j-2*d] != h) continue;
            auto &freq = count[d][h];
            if (delta == 1 && freq == 0) ++types;
            freq += delta;
            if (delta == -1 && freq == 0) --types;
        }
    }

    bool walk(int L, int changes) {
        ++nodes;
        if (types >= n+1) return true;
        if (L == 2*n) {
            if (types >= n && changes < 2) return true;
            std::cout << "exception v=" << v << ", T=" << types << '\n';
            return false;
        }
        for (int b=0; b<=(L ? 1 : 0); ++b) {
            v.push_back(char('0'+b));
            wt[L+1] = wt[L]+b;
            wt[L+2] = wt[L]+2*b;
            adjust(L+1, 1);
            adjust(L+2, 1);
            int next = changes + (L && b != wt[L]-wt[L-1]);
            if (!walk(L+2, next)) return false;
            adjust(L+2, -1);
            adjust(L+1, -1);
            v.pop_back();
        }
        return true;
    }
};

int main(int argc, char **argv) {
    int limit = argc > 1 ? std::atoi(argv[1]) : 20;
    if (limit < 3 || limit > 100) return 2;
    for (int n=3; n<=limit; ++n) {
        Search s(n);
        if (!s.walk(0,0)) return 1;
        std::cout << "pass " << n << ", visited " << s.nodes << std::endl;
    }
}
