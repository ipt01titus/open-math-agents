#include "geometry.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using Wide = unsigned __int128;
using U = uint64_t;
struct Cube {
  U end[28][28][55]{}, proper[28][28]{};
};
static Cube cl[44];
static U tensor[44][44][44];
string decimal(Wide n) {
  string s;
  do {
    s += char('0' + n % 10);
    n /= 10;
  } while (n);
  reverse(s.begin(), s.end());
  return s;
}
int main(int argc, char **argv) {
  if (argc != 11)
    return 2;
  ifstream fills(argv[1]), bands(argv[2]), tri(argv[3]), compressed(argv[4]),
      both(argv[5]), blocked(argv[6]), profiles(argv[7]);
  ofstream dest(argv[8]);
  array<int, 416> ids{}, freq{};
  array<U, 44> size{}, norm{};
  vector<U> orbit;
  string label;
  U orbitSize;
  while (bands >> label >> orbitSize)
    orbit.push_back(orbitSize * 362880);
  if (orbit.size() != 416)
    return 1;
  int a, n, m, b, c;
  while (fills >> a >> n >> m) {
    ids[n] = a;
    freq[n] = m;
    size[a] += m;
    norm[a] += orbit[n];
  }
  while (tri >> a >> b >> c >> m) {
    if (norm[a] % size[a])
      return 1;
    tensor[a][b][c] = (norm[a] / size[a]) * m;
  }
  for (int u = 0; u < 416; u++) {
    array<array<U, 55>, 28> K;
    for (int j = 0; j < 28; j++) {
      int n, k;
      blocked >> n >> k;
      if (n != u || k != j)
        return 1;
      for (auto &x : K[j])
        blocked >> x;
    }
    for (int t = 0; t < 2; t++)
      for (int d = 0; d < 28; d++) {
        int i, k, l, x, y, z;
        both >> i >> k >> l;
        compressed >> x >> y >> z;
        if (i != u || k != t || l != d || x != u || y != t || z != d)
          return 1;
        for (int j = 0; j < 28; j++) {
          U v, w;
          both >> v;
          compressed >> w;
          auto &cc = cl[ids[u]];
          if (!t)
            cc.proper[d][j] += freq[u] * v;
          else
            for (int e = 0; e <= 54; e++)
              cc.end[d][j][e] += freq[u] * min(w, K[j][e]);
        }
      }
  }
  if (!both || !compressed || !blocked || !profiles || !dest)
    return 1;
  int r, f;
  set<pair<int, int>> keys;
  while (profiles >> r >> f)
    keys.emplace(r, f);
  ifstream incidence(argv[9]);
  array<vector<Geometry>, 44 * 44> byPair;
  unsigned nalloc;
  size_t records = 0;
  while (incidence >> a >> b >> c >> nalloc) {
    Geometry g{a, b, c, nalloc};
    array<unsigned, 54> marginal;
    for (auto &v : marginal)
      incidence >> v;
    if (!is_sorted(marginal.begin(), marginal.end()))
      return 1;
    for (int j = 1; j <= 54; ++j) {
      g.low[j] = g.low[j - 1] + marginal[j - 1];
      g.high[j] = g.high[j - 1] + marginal[54 - j];
    }
    for (auto &v : g.variance)
      incidence >> v;
    if (!incidence || g.low[54] != 27 * nalloc ||
        tensor[a][b][c] != norm[a] / size[a] * nalloc)
      return 1;
    byPair[b * 44 + c].push_back(g);
    ++records;
  }
  if (records != 60713)
    return 1;
  ifstream partition(argv[10]);
  int group[44][44]{};
  for (auto &row : group)
    for (auto &k : row) {
      partition >> k;
      if (!partition || k < 0 || k >= 8)
        return 1;
    }
  vector<pair<int, int>> jobs(keys.begin(), keys.end());
  vector<string> outputs(jobs.size());
#pragma omp parallel for schedule(dynamic)
  for (int job = 0; job < int(jobs.size()); ++job) {
    auto [r, f] = jobs[job];
    int d = 54 - f, low = max(0, f - 27), high = min(27, f);
    using Layer = array<Wide, 55>;
    struct Pair {
      Layer proper{}, eligible{};
    };
    array<Pair, 352> total{};
    for (int b = 0; b < 44; ++b)
      for (int c = 0; c < 44; ++c) {
        auto &classes = byPair[44 * b + c];
        if (classes.empty())
          continue;
        array<Pair, 28> curve{};
        for (int t = low; t <= high; ++t) {
          int x = 27 - t, y = 27 - f + t;
          auto &v = curve[t];
          for (int i = 0; i <= x; ++i)
            for (int k = 0; k <= y; ++k) {
              v.proper[i + k] += Wide(cl[b].proper[x][i]) * cl[c].proper[y][k];
              v.eligible[i + k] +=
                  min(Wide(cl[b].end[x][i][r]) * cl[c].end[y][k][r + i],
                      Wide(cl[b].end[x][i][r + k]) * cl[c].end[y][k][r]);
            }
        }
        // Pay for each quantile slab at the worst feasible split for that slab.
        // Disjoint slabs can reuse a numeric split; their multiplicities sum to
        // n.
        using Charge = pair<int, U>;
        array<array<vector<Charge>, 28>, 28> spans;
        for (const auto &g : classes) {
          array<int, 28> upperCount{}, lowerCount{};
          for (int t = low; t <= high; ++t) {
            auto [up, down] = tail_caps(g, f, t);
            upperCount[t] = up;
            lowerCount[t] = down;
          }
          // Breakpoints give every distinct interval allowed by the tail
          // counts.
          vector<int> ends{0, int(g.n)};
          for (int t = low; t <= high; ++t) {
            ends.push_back(lowerCount[t]);
            ends.push_back(int(g.n) - upperCount[t]);
          }
          sort(ends.begin(), ends.end());
          ends.erase(unique(ends.begin(), ends.end()), ends.end());
          int last = 0;
          for (int end : ends) {
            if (end == last)
              continue;
            int l = low, h = high;
            for (int t = low; t <= high; ++t) {
              if (lowerCount[t] < last + 1)
                l = max(l, t + 1);
              if (int(g.n) - upperCount[t] >= end)
                h = min(h, t - 1);
            }
            if (l > h)
              throw logic_error("inconsistent order-statistic interval");
            U weight = U(end - last) * (norm[g.a] / size[g.a]);
            spans[l][h].emplace_back(g.a, weight);
            last = end;
          }
          if (last != int(g.n))
            throw logic_error("incomplete partition");
        }
        for (int l = low; l <= high; ++l) {
          Pair peak{};
          for (int h = l; h <= high; ++h) {
            for (int j = 0; j <= d; ++j) {
              peak.proper[j] = max(peak.proper[j], curve[h].proper[j]);
              peak.eligible[j] = max(peak.eligible[j], curve[h].eligible[j]);
            }
            for (auto [a, w] : spans[l][h])
              for (int j = 0; j <= d; ++j) {
                total[8 * a + group[b][c]].proper[j] += w * peak.proper[j];
                total[8 * a + group[b][c]].eligible[j] += w * peak.eligible[j];
              }
          }
        }
      }
    ostringstream s;
    for (int a = 0; a < 352; ++a) {
      s << r << " " << f << " " << a;
      for (const auto *layer : {&total[a].proper, &total[a].eligible})
        for (auto x : *layer)
          s << " " << decimal(x);
      s << "\n";
    }
    outputs[job] = s.str();
  }
  for (const auto &s : outputs)
    dest << s;
  return !dest;
}
