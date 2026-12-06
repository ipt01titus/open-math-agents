#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Wide = unsigned __int128;
using U = uint64_t;
#include "geometry.hpp"
using Vec = array<Wide, 28>;
struct Interval {
  array<Vec, 28> joint{};
};
struct Band {
  U vals[28][28][28]{};
};
static Band classes[44];
static Wide tails[28][28][44][28]{};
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
  if (argc != 9)
    return 2;
  ifstream fills(argv[1]), bands(argv[2]), comp(argv[3]), blocks(argv[4]),
      inc(argv[5]), profiles(argv[6]), ref(argv[7]);
  ofstream out(argv[8]);
  array<int, 416> ids{}, freq{};
  array<U, 44> size{}, orbit{};
  vector<U> labelled;
  string str;
  U amount;
  while (bands >> str >> amount)
    labelled.push_back(amount * 362880);
  if (labelled.size() != 416)
    return 1;
  int a, n, m, b, c;
  while (fills >> a >> n >> m) {
    ids[n] = a;
    freq[n] = m;
    size[a] += m;
    orbit[a] += labelled.at(n);
  }
  for (int a = 0; a < 44; a++) {
    if (orbit[a] % size[a])
      return 1;
    orbit[a] /= size[a];
  }
  // Literal native eligibility on d positions and blockers from r external
  // givens.
  for (int i = 0; i < 416; i++) {
    U K[28][55];
    for (int j = 0; j < 28; j++) {
      int t, k;
      blocks >> t >> k;
      if (t != i || k != j)
        return 1;
      for (auto &x : K[j])
        blocks >> x;
    }
    for (int t = 0; t < 2; t++)
      for (int d = 0; d < 28; d++) {
        int h, k, v;
        comp >> h >> k >> v;
        if (h != i || k != t || v != d)
          return 1;
        for (int j = 0; j < 28; j++) {
          U w;
          comp >> w;
          if (t)
            for (int r = 0; r < 28; r++)
              classes[ids[i]].vals[r][j][27 - d] += freq[i] * min(w, K[j][r]);
        }
      }
  }
  vector<Geometry> geom;
  unsigned times;
  while (inc >> a >> b >> c >> times) {
    Geometry g{a, b, c, times};
    array<unsigned, 54> marg;
    for (auto &v : marg)
      inc >> v;
    if (!is_sorted(marg.begin(), marg.end()))
      return 1;
    for (int f = 1; f <= 54; f++) {
      g.low[f] = g.low[f - 1] + marg[f - 1];
      g.high[f] = g.high[f - 1] + marg[54 - f];
    }
    for (auto &v : g.variance)
      inc >> v;
    int ra, rb, rc;
    unsigned rm;
    ref >> ra >> rb >> rc >> rm;
    if (!ref || a != ra || b != rb || c != rc || times != rm ||
        g.low[54] != 27 * times)
      return 1;
    geom.push_back(g);
  }
  if (!comp || !blocks || !profiles || !out || geom.size() != 60713)
    return 1;
  int r, f;
  unsigned profilesSeen = 0;
  while (profiles >> r >> f) {
    array<U, 44> masks;
    for (auto &h : masks)
      profiles >> h;
    int low = max(0, f - 27), high = min(f, 27);
    vector<Interval> hist(44 * 44);
    for (auto &g : geom)
      if (masks[g.a]) {
        auto &h = hist[44 * g.b + g.c];
        Wide multiplier = Wide(masks[g.a]) * orbit[g.a];
        array<U, 28> upper{}, lower{};
        for (int t = low; t <= high; ++t) {
          auto [up, down] = tail_caps(g, f, t);
          upper[t] = up;
          lower[t] = down;
        }
        // Taking the minimum first preserves the native class of the frozen
        // mask.
        for (int u = low; u <= high; ++u)
          for (int v = u; v <= high; ++v)
            h.joint[u][v] += multiplier * min(upper[u], lower[v]);
      }
    for (int b = 0; b < 44; b++)
      for (int c = 0; c < 44; c++) {
        auto &h = hist[44 * b + c];
        if (!h.joint[low][high])
          continue;
        for (int i = 0; i < 28; i++) {
          array<U, 29> J{};
          for (int t = low; t <= high; t++) {
            J[t] = classes[b].vals[r][i][t];
            if (t > low)
              J[t] = min(J[t], J[t - 1]);
          }
          Vec cost{};
          for (int u = low; u <= high; u++) {
            for (int v = u; v <= high; v++)
              cost[u] += h.joint[u][v] * (J[v] - J[v + 1]);
          }
          for (int d = 0; d <= 27; d++) {
            int u = max(low, f + d - 27);
            if (u <= high)
              tails[r][i][c][d] += cost[u] * size[c];
          }
        }
      }
    profilesSeen++;
  }
  if (profilesSeen != 260)
    return 1;
  for (int r = 0; r < 28; r++)
    for (int i = r; i < 28; i++)
      for (int c = 0; c < 44; c++) {
        out << r << " " << i << " " << c;
        for (int d = 0; d < 28; d++)
          out << " " << decimal(min(tails[r][i][c][d], tails[i][r][c][d]));
        out << "\n";
      }
  return !out;
}
