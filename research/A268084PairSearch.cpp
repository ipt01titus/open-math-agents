// Test the unrestricted complementary-pair claim within 2-balanced words.
// Build with a C++17 compiler. The optional cutoff is at most 88.
// Compare A268084Pairs.lean for the threshold theorem used for pruning.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>

namespace {
constexpr int cap = 88;
int n, d, e;
int pref[cap+1], lo[cap+1][cap+1], hi[cap+1][cap+1];
std::string word;
long long nodes;

int delta(int end, int h) {
    return pref[end] - 2*pref[end-h] + pref[end-2*h];
}

bool extend(int i) {
    if (i == n) return true;
    ++nodes;
    const int j = i+1;
    for (int bit : {0,1}) {
        pref[j] = pref[i]+bit;
        // Reject squares ending at the new position for either half-length.
        if (j >= 2*d && delta(j,d) == 0) continue;
        if (j >= 2*e && delta(j,e) == 0) continue;
        // A threshold at a missing d makes adjacent comparisons alternate.
        if (j >= 3*d && delta(j,d)*delta(j-d,d) >= 0) continue;
        bool balanced = true;
        for (int h=1; h<j; ++h) {
            const int value = pref[j]-pref[j-h];
            lo[j][h] = std::min(lo[i][h], value);
            hi[j][h] = std::max(hi[i][h], value);
            if (hi[j][h] - lo[j][h] > 2) {
                balanced = false;
                break;
            }
        }
        if (!balanced) continue;
        lo[j][j] = hi[j][j] = pref[j];
        word[i] = char('0'+bit);
        if (extend(j)) return true;
    }
    return false;
}
}

int main(int argc, char **argv) {
    const int limit = argc==2 ? std::atoi(argv[1]) : 48;
    if (argc>2 || limit<4 || limit>cap) return 2;
    for (n=4; n<=limit; n+=4) {
        // Complementation allows the initial 0. The initial prefix weights
        // and the range at length 1 are zero by static initialization.
        word.assign(n,'0');
        nodes = 0;
        // If d=1 is missing the word alternates and e=n/2 occurs.
        for (d=2; d<=n/4; ++d) {
            e = n/2+1-d;
            if (extend(1)) {
                std::cout << "Counterexample " << n << ' ' << d << ' ' << e
                          << ' ' << word << std::endl;
                return 1;
            }
        }
        std::cout << n << ' ' << nodes << std::endl;
    }
}
