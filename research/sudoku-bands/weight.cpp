#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using Wide = unsigned __int128;
std::string decimal(Wide n) {
    std::string result;
    do {
        result.push_back('0' + int(n % 10));
        n /= 10;
    } while (n);
    std::reverse(result.begin(), result.end());
    return result;
}

int main() {
    int categories, entries;
    std::cin >> categories >> entries;
    static std::uint64_t tensor[44][44][44]{};
    for (int i = 0; i < entries; ++i) {
        int a, b, c;
        std::cin >> a >> b >> c;
        std::cin >> tensor[a][b][c];
    }
    std::array<int, 416> geometry, fills, category;
    std::array<std::array<int, 8>, 416> histogram;
    for (int i = 0; i < 416; ++i) {
        std::cin >> geometry[i] >> fills[i] >> category[i];
        for (int &n : histogram[i])
            std::cin >> n;
    }
    std::vector<std::array<int, 8>> covers(categories * categories);
    for (int r = 0; r < 8; ++r)
        for (auto &row : covers)
            std::cin >> row[r];
    if (!std::cin)
        return 1;
    auto bound = [&](int i, int j, int k) {
        const auto &coverage = covers[category[j] * categories + category[k]];
        int sum = 0;
        for (int r = 0; r < 8; ++r)
            sum += coverage[r] * histogram[i][r];
        return sum;
    };
    Wide grids = 0, total = 0;
    int least = std::numeric_limits<int>::max();
    for (int i = 0; i < 416; ++i)
        for (int j = i; j < 416; ++j)
            for (int k = j; k < 416; ++k) {
                Wide mass = tensor[geometry[i]][geometry[j]][geometry[k]];
                if (!mass)
                    continue;
                int orders = i == k ? 1 : (i == j || j == k ? 3 : 6);
                mass *= Wide(orders) * fills[i] * fills[j] * fills[k];
                int n = std::max({bound(i, j, k), bound(j, i, k), bound(k, i, j)});
                least = std::min(n, least);
                grids += mass;
                total += mass * n;
            }
    if (decimal(grids) != "6670903752021072936960")
        return 2;
    std::cout << "grids " << decimal(grids) << "\nper_grid " << least << "\nlower " << decimal(total)
              << "\n";
}
