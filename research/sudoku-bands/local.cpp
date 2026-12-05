#include "Local.hpp"
int main() {
    std::string band;
    int multiplicity;
    while (std::cin >> band >> multiplicity) {
        Local l(band);
        std::array<int, 28> hist{};
        for (Mask s : l.solutions)
            ++hist[std::popcount(s)];
        std::cout << band << ' ' << multiplicity << ' ' << l.differences.size() + 1 << ' '
                  << l.edges.size() << ' ' << l.solutions.size();
        for (int n : hist)
            std::cout << ' ' << n;
        std::cout << '\n';
    }
}
