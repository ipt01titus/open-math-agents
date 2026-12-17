// Search for a shortest violation of T(w) >= M(w)-1, where M is the
// largest parity-class occupancy of the binary prefix path (including
// both endpoints) and T counts types of abelian squares.
//
// Build with c++ -std=c++17 -O3 A268084Parity.cpp -o parity
// Run ./parity 44  to check every length through 44.
// This finite calculation is separate from the Lean statements.
//
// A shortest violation begins and ends in its offending parity class.
// Otherwise removing the first or last letter would preserve that
// class size (possibly relabeling the class), and could only lower T.
// Thus that class is 00. Symmetry exchanging letters lets us fix the
// first letter to zero. Every 00 visit is at an even prefix length.
// Future 00 visits therefore number at most N/2 - i/2 after i letters.
// All present types persist, which makes the pruning below exact.

#include <cstdlib>
#include <iostream>
#include <string>

constexpr int max_length = 120;
int limit;
int ones[max_length + 1];
int multiplicity[max_length + 1][max_length + 1];
std::string word;

bool violation(int i, int visits, int types) {
    if (visits > types + 1) {
        std::cout << "Candidate " << word << " with " << visits
                  << " visits to 00 and " << types << " types\n";
        return true;
    }
    if (visits + limit/2 - i/2 <= types + 1) return false;
    for (int bit = 0; bit <= (i == 0 ? 0 : 1); ++bit) {
        const int j = i + 1;
        ones[j] = ones[i] + bit;
        int new_types = types;
        // Only squares ending at the appended letter can be new.
        // Store their types so that backtracking restores multiplicities.
        int changed[max_length / 2];
        int count = 0;
        for (int d = 1; 2*d <= j; ++d) {
            const int b = ones[j] - ones[j-d];
            if (b == ones[j-d] - ones[j-2*d]) {
                if (multiplicity[d][b]++ == 0) ++new_types;
                changed[count++] = d;
            }
        }
        word.push_back(char('0'+bit));
        int new_visits = visits + (j%2 == 0 && ones[j]%2 == 0);
        if (violation(j, new_visits, new_types)) return true;
        word.pop_back();
        for (int h = 0; h < count; ++h) {
            const int d = changed[h];
            --multiplicity[d][ones[j] - ones[j-d]];
        }
    }
    return false;
}

int main(int argc, char** argv) {
    limit = argc > 1 ? std::atoi(argv[1]) : 44;
    if (limit < 1 || limit > max_length) return 2;
    if (violation(0, 1, 0)) return 1;
    std::cout << "No violation through length " << limit << ".\n";
}
