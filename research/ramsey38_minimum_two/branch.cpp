#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = uint32_t;
constexpr Mask allRows = (1u << 21) - 1;
int popcount(Mask m) { return __builtin_popcount(m); }
int lowestBit(Mask m) { return __builtin_ctz(m); }
struct Graph {
  array<Mask, 21> present{}, undecided{};
};
struct Proof {
  array<Mask, 21> support{};
  vector<uint32_t> certificate;
  uint64_t count = 0;
  int fewestUndecided = 0;
  Mask witness = 0;
  void findDeficientSet(const Graph &g, Mask available, Mask selected, int n,
                        Mask colors, int cost, int ceiling) {
    if (cost > ceiling || cost >= fewestUndecided)
      return;
    if (n > popcount(colors)) {
      witness = selected;
      fewestUndecided = cost;
      return;
    }
    if (n >= 8 || n + popcount(available) <= popcount(colors))
      return;
    while (available && n + popcount(available) > popcount(colors) &&
           cost < fewestUndecided) {
      int i = lowestBit(available);
      Mask b = 1u << i;
      available ^= b;
      int c = cost + popcount(g.undecided[i] & selected);
      if (c > ceiling || c >= fewestUndecided)
        continue;
      Mask rest = available & ~g.present[i];
      // Once the allowance for undecided edges is used, every further
      // vertex must have no undecided edge to the vertices already chosen.
      if (c == ceiling || c + 1 == fewestUndecided) {
        for (Mask t = selected | b; t; t &= t - 1)
          rest &= ~g.undecided[lowestBit(t)];
      }
      findDeficientSet(g, rest, selected | b, n + 1, colors | support[i], c,
                       ceiling);
    }
  }
  static void forbid(Graph &g, int a, int b) {
    g.undecided[a] &= ~(1u << b);
    g.undecided[b] &= ~(1u << a);
  }
  static void accept(Graph &g, int a, int b) {
    forbid(g, a, b);
    g.present[a] |= 1u << b;
    g.present[b] |= 1u << a;
    for (Mask t = g.present[a] & g.undecided[b]; t; t &= t - 1)
      forbid(g, b, lowestBit(t));
    for (Mask t = g.present[b] & g.undecided[a]; t; t &= t - 1)
      forbid(g, a, lowestBit(t));
  }
  bool branch(Graph g) {
    count++;
    fewestUndecided = 29;
    witness = 0;
    for (int m : {0, 1, 2, 4, 8, 28}) {
      findDeficientSet(g, allRows, 0, 0, 0, 0, m);
      if (witness)
        break;
    }
    if (!witness)
      return false;
    Mask s = witness;
    certificate.push_back(s);
    for (Mask t = s; t; t &= t - 1) {
      int a = lowestBit(t);
      for (Mask v = (t & (t - 1)) & g.undecided[a]; v; v &= v - 1) {
        int b = lowestBit(v);
        Graph child = g;
        accept(child, a, b);
        if (!branch(child))
          return false;
        forbid(g, a, b);
      }
    }
    return true;
  }
  bool solve() {
    Graph g;
    for (int i = 0; i < 21; i++)
      for (int j = 0; j < 21; j++)
        if (!(support[i] & support[j]))
          g.undecided[i] |= 1u << j;
    return branch(g);
  }
};
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  ifstream in(argv[1]);
  ofstream out(argv[2], ios::binary);
  string line;
  uint64_t cases = 0, total = 0, maxlen = 0;
  while (getline(in, line)) {
    istringstream row(line);
    Proof f;
    for (auto &s : f.support)
      if (!(row >> s))
        throw runtime_error("invalid input");
    if (!f.solve()) {
      cerr << "candidate " << cases << endl;
      return 2;
    }
    uint32_t len = f.certificate.size();
    out.write((char *)&len, 4);
    out.write((char *)f.certificate.data(), len * 4);
    total += len;
    maxlen = max(maxlen, (uint64_t)len);
    cases++;
    if (cases % 1000 == 0)
      cerr << "verified trees " << cases << " nodes " << total << endl;
  }
  cout << "instances " << cases << " tree nodes " << total << " largest tree "
       << maxlen << endl;
}
