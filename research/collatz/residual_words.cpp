// Enumerate the residual prefix EO. Both EO and EE have signed intercept -1
// at step two. EO uses one more odd departure, hence supplies each maximum.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using Entry = std::pair<std::int64_t, unsigned>;
void enumerate(unsigned j, unsigned horizon, std::int64_t c, unsigned p,
               std::vector<Entry>& words) {
    if (j == horizon) {
        words.emplace_back(c, p);
        return;
    }
    enumerate(j + 1, horizon, c, p, words);
    enumerate(j + 1, horizon, 3 * c + (std::int64_t{1} << j), p + 1, words);
}
int main(int argc, char** argv) {
    unsigned h = argc == 2 ? std::atoi(argv[1]) : 16;
    if (h < 2 || h > 26) return 2;
    std::vector<Entry> words;
    words.reserve(std::size_t{1} << (h - 2));
    enumerate(2, h, -1, 1, words);
    std::sort(words.begin(), words.end());
    std::size_t passing = 0;
    std::vector<std::size_t> minimumGap(h + 1);
    for (std::size_t i = 0; i < words.size();) {
        std::size_t end = i + 1;
        while (end < words.size() && words[end].first == words[i].first) ++end;
        const unsigned maximum = words[end - 1].second;
        unsigned nextGreater = maximum;
        for (auto k = end; k-- > i;) {
            const unsigned p = words[k].second;
            if (k + 1 < end && p < words[k + 1].second) nextGreater = words[k + 1].second;
            if (p < maximum) {
                ++passing;
                ++minimumGap[nextGreater - p];
            }
        }
        i = end;
    }
    std::cout << h << " " << passing << " " << words.size();
    for (unsigned gap = 1; gap <= h; ++gap)
        if (minimumGap[gap]) std::cout << " " << gap << ":" << minimumGap[gap];
    std::cout << "\n";
}
