// Refine a pay-off on one band by tracking the number of reached proper sets.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main inherited_shadow_program
#include "shadow.cpp"
#undef main
#pragma GCC diagnostic pop
#include <set>
struct CellBin {
  int lo, hi, shadow;
};
using Partition = std::vector<CellBin>;
using Profile = std::array<Partition, 28>;

Profile partitions(const std::array<Domain, 28> &domains, int d) {
  Profile result;
  for (int j = 0; j <= d; ++j) {
    int m = domains[d].proper[j];
    std::set<int> cuts{0, m, m + 1};
    for (int x = 1; x <= m && x <= 16; ++x)
      cuts.insert(x);
    for (int x = 1; x <= m; x *= 2)
      cuts.insert(x);
    for (int k = 1; k < 16; ++k)
      cuts.insert(int(int64_t(m) * k / 16));
    // Binomial breakpoints are the whole-coordinate colex families.
    if (j < d)
      for (int x = d - j; x <= d; ++x)
        if (C[x][d - j] <= unsigned(m))
          cuts.insert(C[x][d - j]);
    for (auto it = cuts.begin(); std::next(it) != cuts.end(); ++it) {
      int lo = *it, hi = *std::next(it) - 1;
      result[j].push_back({lo, hi, j == d ? 0 : shadow(d - j, lo, d)});
    }
  }
  return result;
}

I dpValue(const Query &q, const Domain &D, const Profile &bins,
          const std::array<Row, 55> &block, int d, I fallback) {
  int last = -1, terms = 0;
  for (int j = 0; j <= d; ++j)
    if (q.weights[j] && D.eligible[j] && block[q.r + q.i][j]) {
      last = j;
      ++terms;
    }
  if (terms < 2 || !fallback)
    return fallback;
  for (int j = d; j > last; --j) {
    bool paid = false;
    for (int h = j; h <= j + 27 - d; ++h)
      paid |= bool(q.prices[h]);
    if (paid) {
      last = j;
      break;
    }
  }
  constexpr I impossible = -(I(1) << 120);
  std::vector<I> previous{0};
  std::vector<int> lowerShadow{0};
  for (int j = 0; j <= last; ++j) {
    const auto &current = bins[j];
    std::vector<I> next(current.size(), impossible);
    U eligible = std::min(D.eligible[j], block[q.r + q.i][j]);
    I reward = q.weights[j], fee = 0;
    for (int h = j; h <= j + 27 - d; ++h)
      fee += I(q.prices[h]) * C[27 - d][h - j];
    for (size_t i = 0; i < previous.size(); ++i) {
      if (previous[i] == impossible)
        continue;
      int base = lowerShadow[i];
      int largest = base + (reward ? int(eligible) : 0);
      // A smaller reached family pays no more and leaves at least as much
      // room for each later hit. For any actual m hits use base+m here.
      auto it = std::lower_bound(
          current.begin(), current.end(), base,
          [](const CellBin &bin, int target) { return bin.hi < target; });
      for (; it != current.end() && it->lo <= largest; ++it) {
        size_t t = it - current.begin();
        int left = std::max(it->lo, base), right = std::min(it->hi, largest);
        int count = reward <= fee ? left : right;
        I gain = reward * (count - base) - fee * count;
        next[t] = std::max(next[t], previous[i] + gain);
      }
    }
    previous = std::move(next);
    lowerShadow.clear();
    for (auto bin : current)
      lowerShadow.push_back(bin.shadow);
  }
  return std::min(fallback,
                  *std::max_element(previous.begin(), previous.end()));
}
#ifndef SUDOKU_DP_TEST
int main(int argc, char **argv) {
  if (argc != 6)
    return 2;
  C[0][0] = 1;
  for (int d = 1; d < 28; ++d) {
    C[d][0] = 1;
    for (int j = 1; j <= d; ++j)
      C[d][j] = C[d - 1][j - 1] + C[d - 1][j];
  }
  auto dom = load_domains(argv[1]);
  std::vector<std::array<Profile, 28>> parts(416);
  for (int a = 0; a < 416; ++a)
    for (int d = 0; d < 28; ++d)
      parts[a][d] = partitions(dom[a], d);
  std::ifstream bl(argv[2]), fi(argv[3]), queries(argv[4]);
  std::ofstream out(argv[5]);
  std::vector<std::array<Row, 55>> blocked(416);
  for (int a = 0; a < 416; ++a)
    for (int j = 0; j < 28; ++j) {
      int u, i;
      bl >> u >> i;
      if (u != a || i != j)
        return 1;
      for (int s = 0; s < 55; ++s)
        bl >> blocked[a][s][j];
    }
  std::array<std::pair<int, int>, 416> catalogue;
  std::array<bool, 416> seen{};
  int c, n, m;
  while (fi >> c >> n >> m) {
    if (c < 0 || c >= 44 || n < 0 || n >= 416 || seen[n] || m <= 0)
      return 1;
    catalogue[n] = {c, m};
    seen[n] = true;
  }
  if (!bl || !std::all_of(seen.begin(), seen.end(), [](bool x) { return x; }))
    return 1;
  std::vector<Query> bank;
  int id;
  while (queries >> id) {
    if (id != int(bank.size()))
      return 1;
    Query q{};
    queries >> q.r >> q.i;
    for (auto &v : q.weights)
      queries >> v;
    for (auto &v : q.prices)
      queries >> v;
    if (!queries || q.r < 0 || q.i < 0 || q.r + q.i > 54)
      return 1;
    for (auto v : q.weights)
      if (v > 1000000000000000ULL)
        return 1;
    for (auto v : q.prices)
      if (v > 1000000000000000ULL)
        return 1;
    bank.push_back(q);
  }
  using Costs = std::array<std::array<I, 28>, 44>;
  std::vector<Costs> result(bank.size());
#pragma omp parallel for schedule(dynamic)
  for (int i = 0; i < int(bank.size()); ++i) {
    auto &q = bank[i];
    for (int a = 0; a < 416; ++a)
      for (int d = 0; d < 28; ++d) {
        auto [c, m] = catalogue[a];
        I old = value(q, dom[a][d], blocked, a, d);
        result[i][c][d] +=
            m * dpValue(q, dom[a][d], parts[a][d], blocked[a], d, old);
      }
  }
  for (size_t i = 0; i < bank.size(); ++i)
    for (int c = 0; c < 44; ++c) {
      out << i << " " << c;
      for (auto val : result[i][c])
        out << " " << dec(val);
      out << "\n";
    }
  return !out;
}

#endif
