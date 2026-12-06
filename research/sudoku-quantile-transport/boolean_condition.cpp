#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
using namespace std;
using U = uint64_t;
using I = unsigned __int128;
using Row = array<U, 55>;
constexpr U precision = 100000000;
I parse(const string &s) {
  I x = 0;
  for (char c : s) {
    if (c < '0' || c > '9')
      throw runtime_error("invalid integer");
    x = x * 10 + (c - '0');
  }
  return x;
}
U C[55][55]{};
struct Caps {
  Row proper{}, eligible{};
};
using Group = array<Caps, 352>;
U ceilRatio(I a, I b) {
  if (!b)
    throw runtime_error("zero denominator");
  I x = (a + b - 1) / b; // The consumer intersects with a physical cap below
                         // 2^55, or a probability cap.
  return U(min<I>(x, UINT64_MAX));
}
void write32(ostream &out, uint32_t x) {
  for (int i = 0; i < 4; i++) {
    out.put(char(x & 255));
    x >>= 8;
  }
}
int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  C[0][0] = 1;
  for (int d = 1; d <= 54; d++) {
    C[d][0] = 1;
    for (int j = 1; j <= d; j++)
      C[d][j] = C[d - 1][j - 1] + C[d - 1][j];
  }
  // Full Boolean chains inside the allowed domain, with optional restoration.
  static U lifted[55][55][55]{};
  for (int f = 0; f <= 54; ++f) {
    int d = 54 - f;
    for (int h = 0; h <= 54; ++h) {
      U value = 0;
      for (int j = min(d, h); j >= 0; --j) {
        if (h - j <= f)
          value += C[d][j] * C[f][h - j];
        lifted[f][j][h] = value;
      }
    }
  }
  ifstream base(argv[1]), local(argv[2]), profiles(argv[3]);
  ofstream out(argv[4], ios::binary);
  array<I, 352> norm;
  Group raw;
  int r, f, c, u;
  string ns;
  for (int k = 0; k < 352; k++) {
    base >> c >> ns;
    if (k != c)
      return 1;
    norm[c] = parse(ns);
    for (auto &x : raw[c].proper)
      base >> x;
    for (auto &x : raw[c].eligible)
      base >> x;
  }
  map<pair<int, int>, Group> table;
  while (local >> r >> f >> c) {
    auto &v = table[{r, f}][c];
    for (auto &x : v.proper)
      local >> x;
    for (auto &x : v.eligible)
      local >> x;
    if (!local)
      return 1;
  }
  if (!base || !profiles || !out)
    return 1;
  int count = 0;
  while (profiles >> r >> f >> u >> ns) {
    int d = 54 - f;
    I n = parse(ns);
    array<I, 352> pop;
    I check = 0;
    array<U, 44> nativeMasks;
    for (auto &m : nativeMasks)
      profiles >> m;
    for (int a = 0; a < 352; a++) {
      pop[a] = norm[a] * nativeMasks[a / 8];
      check += pop[a];
    }
    if (check != n || u > 7 || n >= (I(1) << 95))
      return 1;
    Row R, real;
    for (auto &x : R)
      profiles >> x;
    for (auto &x : real)
      profiles >> x;
    if (!profiles)
      return 1;
    // Nonincreasing density is checked for each concrete rank polynomial.
    // It lets the last rank give a common lower payment for every earlier hit.
    for (int j = 1; j <= d; ++j)
      if (I(R[j]) * C[d][j - 1] > I(R[j - 1]) * C[d][j])
        throw runtime_error("rank density increased");
    auto &g = table.at({r, f});
    U scale = precision << u;
    array<I, 55> up{}, ep{};
    array<U, 352> suffix;
    suffix.fill(precision);
    for (int j = 54; j >= 0; j--) {
      U restored[5]{}, kkFull[5]{}, kkInside[5]{}, den = 1;
      constexpr int gaps[] = {0, 1, 2, 4, 8};
      if (R[j]) {
        if (j > d)
          return 1;
        int x = d - j;
        // Every single-grid hit family fits the colex initial segment on x
        // complementary coordinates by its size, even before class averaging.
        while (C[x][d - j] < real[j])
          ++x;
        den = C[x][d - j];
        for (int t = 0; t < 5; t++) {
          int h = j + gaps[t];
          if (h > 54)
            continue;
          I v = 0, w = 0;
          for (int k = max(j, h - f); k <= min(h, d); k++) {
            v += I(R[k]) * C[f][h - k];
            w += I(C[x][d - k]) * C[f][h - k];
          }
          if (v > UINT64_MAX || w > UINT64_MAX)
            return 1;
          restored[t] = v;
          kkFull[t] = w;
          if (h <= d)
            kkInside[t] = C[x][d - h];
        }
      }
      Row inside{}, outside{};
      if (j <= d && R[j]) {
        for (int h = j; h <= 54; ++h) {
          outside[h] = I(R[j]) * lifted[f][j][h] / C[d][j];
          if (h <= d)
            inside[h] = I(R[j]) * C[d][h] / C[d][j];
        }
      }
      for (int a = 0; a < 352; a++)
        if (pop[a]) {
          U pt = 0, bnd = suffix[a];
          if (R[j]) {
            U hits = min({real[j], g[a].eligible[j], raw[a].eligible[j]});
            bnd = min(bnd, ceilRatio(I(scale) * g[a].proper[j], R[j]));
            for (int t = 0; t < 5; t++) {
              int h = j + gaps[t];
              if (h > 54)
                continue;
              if (restored[t])
                bnd = min(bnd,
                          ceilRatio(I(scale) * raw[a].proper[h], restored[t]));
              if (kkFull[t])
                hits =
                    min(hits, ceilRatio(I(raw[a].proper[h]) * den, kkFull[t]));
              if (kkInside[t])
                hits =
                    min(hits, ceilRatio(I(g[a].proper[h]) * den, kkInside[t]));
            }
            for (int h = j; h <= 54 && bnd; ++h) {
              I fullTop = I(scale) * raw[a].proper[h];
              if (fullTop < I(bnd) * outside[h])
                bnd = ceilRatio(fullTop, outside[h]);
              if (h <= d) {
                I localTop = I(scale) * g[a].proper[h];
                if (localTop < I(bnd) * inside[h])
                  bnd = ceilRatio(localTop, inside[h]);
              }
            }
            pt = min(bnd, ceilRatio(I(scale) * hits, R[j]));
          }
          suffix[a] = bnd;
          up[j] += pop[a] * bnd;
          ep[j] += pop[a] * pt;
        }
    }
    for (auto &row : {up, ep})
      for (auto v : row)
        write32(out, ceilRatio(v, n));
    count++;
  }
  if (count != 45359 || !out)
    return 1;
}
