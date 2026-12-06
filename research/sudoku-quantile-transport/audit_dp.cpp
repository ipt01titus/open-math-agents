#define SUDOKU_DP_TEST
#include "rank_dp.cpp"
#include <bit>
int main() {
  C[0][0] = 1;
  for (int n = 1; n < 28; ++n) {
    C[n][0] = 1;
    for (int j = 1; j <= n; ++j)
      C[n][j] = C[n - 1][j - 1] + C[n - 1][j];
  }
  int checked = 0;
  for (int d = 1; d <= 4; ++d)
    for (unsigned family = 0; family < (1u << (1 << d)); ++family) {
      std::vector<unsigned> hits;
      for (unsigned a = 0; a < (1u << d); ++a)
        if ((family >> a) & 1)
          hits.push_back(a);
      bool valid = true;
      for (auto a : hits)
        for (auto b : hits)
          if (a != b && (a & b) == a)
            valid = false;
      if (!valid)
        continue;
      std::array<int, 28> minimal{}, proper{};
      for (auto a : hits)
        ++minimal[std::popcount(a)];
      for (unsigned x = 0; x < (1u << d); ++x)
        if (std::any_of(hits.begin(), hits.end(),
                        [&](unsigned a) { return (a & x) == a; }))
          ++proper[std::popcount(x)];
      for (int seed = 1; seed <= 24; ++seed) {
        Domain D;
        Query q{};
        std::array<Row, 55> block{};
        Profile bins;
        I actual = 0;
        for (int j = 0; j <= d; ++j) {
          D.eligible[j] = std::min<U>(C[d][j], minimal[j] + seed % 3);
          block[0][j] = D.eligible[j];
          q.weights[j] = ((seed + 11 * j) * (5 * j + seed)) % 29;
        }
        for (int h = 0; h <= d + 2; ++h)
          if ((h + seed) % 3 == 0)
            q.prices[h] = (h * 11 + seed) % 7;
        for (int j = 0; j <= d; ++j) {
          actual += I(q.weights[j]) * minimal[j];
          for (int h = j; h <= j + 27 - d; ++h)
            actual -= I(q.prices[h]) * C[27 - d][h - j] * proper[j];
          int maximum = std::min<int>(C[d][j], proper[j] + seed % 5);
          for (int lo = 0; lo <= maximum;) {
            int hi = std::min(maximum, lo + seed % 4);
            bins[j].push_back({lo, hi, j == d ? 0 : shadow(d - j, lo, d)});
            lo = hi + 1;
          }
        }
        I answer = dpValue(q, D, bins, block, d, I(1) << 90);
        if (actual > answer)
          return 1;
        ++checked;
      }
    }
  std::cout << "physical antichain/rank-score controls " << checked << "\n";
}
