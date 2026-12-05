#pragma once
#include "Patterns.hpp"
#include <fstream>
#include <numeric>
using Polynomial = std::array<long long, 28>;
using Coefficients = std::vector<std::pair<Mask, std::int64_t>>;
const auto binomial = [] {
    std::array<Polynomial, 28> b{};
    b[0][0] = 1;
    for (int i = 1; i <= 27; ++i)
        for (int j = 0; j <= i; ++j)
            b[i][j] = (j ? b[i - 1][j - 1] : 0) + b[i - 1][j];
    return b;
}();

std::vector<Mask> undominated(std::vector<Mask> edges) {
    std::sort(edges.begin(), edges.end(), [](Mask a, Mask b) {
        return std::pair(std::popcount(a), a) < std::pair(std::popcount(b), b);
    });
    std::vector<Mask> keep;
    for (auto e : edges)
        if (std::none_of(keep.begin(), keep.end(), [&](Mask f) { return (e & f) == f; }))
            keep.push_back(e);
    return keep;
}
Coefficients mobius(const std::vector<Mask> &edges) {
    std::unordered_map<Mask, std::int64_t> acc{{0, 1}};
    for (auto e : edges) {
        Coefficients old(acc.begin(), acc.end());
        for (auto [k, v] : old)
            acc[k | e] -= v;
        std::erase_if(acc, [](auto x) { return x.second == 0; });
    }
    return {acc.begin(), acc.end()};
}
struct LocalCounts {
    Coefficients native;
    std::unordered_map<Mask, Polynomial> memo;
    explicit LocalCounts(const Band &b, const std::vector<Band> &completions) {
        std::vector<Mask> edges;
        for (const auto &v : completions) {
            auto e = difference(b, v);
            if (e)
                edges.push_back(e);
        }
        native = mobius(undominated(std::move(edges)));
    }
    const Polynomial &with_holes(Mask holes) {
        auto [p, inserted] = memo.try_emplace(holes);
        if (inserted) {
            Polynomial spectrum{};
            for (auto [e, c] : native)
                spectrum[27 - std::popcount(e | holes)] += c;
            for (int n = 0; n <= 27; ++n)
                if (spectrum[n])
                    for (int k = 0; k <= n; ++k)
                        p->second[k] += spectrum[n] * binomial[n][k];
        }
        return p->second;
    }
    Polynomial accepts(const Band &band, const std::vector<Band> &alternatives, int radius) {
        std::vector<Mask> edges;
        int nearest = 28;
        for (const auto &b : alternatives) {
            Mask e = difference(band, b);
            edges.push_back(e);
            nearest = std::min(nearest, std::popcount(e));
        }
        // Retain every nearest filling and every filling within the selected radius.
        // Ties are retained, so the count is independent of representation.
        std::erase_if(edges, [&](Mask e) { return std::popcount(e) > std::max(nearest, radius); });
        auto rejected = mobius(undominated(std::move(edges)));
        // If a native clue mask agrees with any chosen filling it avoids that filling's difference.
        Polynomial out = with_holes(0);
        for (auto [e, c] : rejected) {
            auto &v = with_holes(e);
            for (int k = 0; k <= 27; ++k)
                out[k] -= c * v[k];
        }
        for (auto x : out)
            if (x < 0)
                throw std::logic_error("negative count");
        return out;
    }
};
