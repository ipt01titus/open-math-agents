#include "BandTypes.hpp"
int main() {
    Catalogue c;
    std::vector<int> seen(56 * 46656, -1);
    int total = 0, classes = 0;
    for (int i = 0; i < int(seen.size()); ++i)
        if (seen[i] < 0) {
            auto s = c.unrank(i);
            if (c.rank(s) != i)
                throw std::logic_error("rank mismatch");
            int n = c.mark(s, seen, classes);
            if (!n || 7776 % n)
                throw std::logic_error("orbit size");
            for (int d : s)
                std::cout << char('1' + d);
            std::cout << ' ' << n << '\n';
            total += n;
            ++classes;
        }
    if (total != 56 * 46656 || classes != 416)
        throw std::logic_error("catalogue did not partition all bands");
}
