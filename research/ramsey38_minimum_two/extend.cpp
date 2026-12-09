#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Perm = array<int, 128>;
int popcount(int x) { return __builtin_popcount((unsigned)x); }
struct Palette {
  int mask;
  vector<int> ed;
};
struct Census {
  vector<int> profile, largeSupports, options[8], pairList;
  array<int, 128> pairIndex{};
  int weak = -1;
  vector<Perm> colorPermutations, stabilizer;
  vector<Palette> triples, quadruples;
  int remainingDegree[7]{}, pairCap[21]{}, multiplicity[21]{},
      remainingCapacity[22][7]{}, largerRowsContained[128]{},
      mixedLowerBound = 0, n = 0;
  long long patterns = 0, count = 0, labeledCandidates = 0;
  ofstream out;
  Census(string input, string dest) : out(dest) {
    for (char c : input)
      profile.push_back(c - '0');
    sort(profile.rbegin(), profile.rend());
    n = 21 - (int)profile.size();
    for (int m = 0; m < 128; m++)
      options[popcount(m)].push_back(m);
    pairList = options[2];
    for (int j = 0; j < 21; j++)
      pairIndex[pairList[j]] = j;
    for (int k : {3, 4})
      for (int u : options[k]) {
        Palette q{u, {}};
        for (int e = 0; e < 21; e++)
          if (!(pairList[e] & ~u))
            q.ed.push_back(e);
        (k == 3 ? triples : quadruples).push_back(q);
      }
    int firstSupport = (1 << profile[0]) - 1;
    int wt = n * 2;
    for (int a : profile)
      wt += a;
    vector<int> roots = wt == 49 ? vector<int>{-1}
                                 : (profile[0] < 7 ? vector<int>{0, profile[0]}
                                                   : vector<int>{0});
    for (int root : roots) {
      weak = root;
      colorPermutations.clear();
      array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
      do {
        if (weak >= 0 && p[weak] != weak)
          continue;
        Perm tr{};
        for (int u = 1; u < 128; u++)
          tr[u] = tr[u & (u - 1)] | (1 << p[__builtin_ctz((unsigned)u)]);
        if (tr[firstSupport] == firstSupport)
          colorPermutations.push_back(tr);
      } while (next_permutation(p.begin(), p.end()));
      largeSupports = {firstSupport};
      extendBig(1);
    }
    cout << "patterns " << patterns << " labeled-pair candidates "
         << labeledCandidates << " representatives " << count << endl;
  }
  void extendBig(int k) {
    if (k == (int)profile.size()) {
      initializePairSearch();
      return;
    }
    for (int u : options[profile[k]]) {
      if (k > 1 && profile[k] == profile[k - 1] && u < largeSupports.back())
        continue;
      largeSupports.push_back(u);
      extendBig(k + 1);
      largeSupports.pop_back();
    }
  }
  void initializePairSearch() {
    vector<int> sorted;
    stabilizer.clear();
    for (auto &p : colorPermutations) {
      sorted = largeSupports;
      for (size_t j = 1; j < sorted.size(); j++)
        sorted[j] = p[largeSupports[j]];
      for (size_t j = 1; j < sorted.size();) {
        size_t e = j + 1;
        while (e < sorted.size() && profile[e] == profile[j])
          e++;
        sort(sorted.begin() + j, sorted.begin() + e);
        j = e;
      }
      if (sorted < largeSupports)
        return;
      if (sorted == largeSupports)
        stabilizer.push_back(p);
    }
    patterns++;
    for (int c = 0; c < 7; c++) {
      remainingDegree[c] = 7 - (weak == c);
      for (int u : largeSupports)
        remainingDegree[c] -= (u >> c) & 1;
      if (remainingDegree[c] < 0)
        return;
    }
    for (int u = 0; u < 128; u++) {
      largerRowsContained[u] = 0;
      for (int b : largeSupports)
        if (!(b & ~u))
          largerRowsContained[u]++;
    }
    // Every saturated color missing from a large row must occur at some
    // neighbor. A pair neighbor covers at most two such colors.
    mixedLowerBound = 0;
    for (int b : largeSupports) {
      int missing = 127 & ~b;
      if (weak >= 0)
        missing &= ~(1 << weak);
      for (int e : largeSupports)
        if (!(b & e))
          missing &= ~e;
      mixedLowerBound += (popcount(missing) + 1) / 2;
    }
    for (int j = 20; j >= 0; j--) {
      int u = pairList[j], firstColor = __builtin_ctz((unsigned)u),
          secondColor = __builtin_ctz((unsigned)(u & (u - 1)));
      int triples = 0;
      for (int b : largeSupports)
        if (popcount(b) == 3 && (b & u) == u)
          triples++;
      pairCap[j] = 1 + (remainingDegree[firstColor] +
                            remainingDegree[secondColor] + triples <=
                        9);
      for (int c = 0; c < 7; c++)
        remainingCapacity[j][c] =
            remainingCapacity[j + 1][c] + ((u >> c) & 1) * pairCap[j];
    }
    enumeratePairs(0);
  }
  void enumeratePairs(int j) {
    for (int i = 0; i < 7; i++)
      if (remainingDegree[i] < 0 ||
          remainingDegree[i] > remainingCapacity[j][i])
        return;
    if (j == 21) {
      checkPalettes();
      return;
    }
    int e = pairList[j], a = __builtin_ctz((unsigned)e),
        b = __builtin_ctz((unsigned)(e & (e - 1)));
    for (int x = 0;
         x <= min({pairCap[j], remainingDegree[a], remainingDegree[b]}); x++) {
      multiplicity[j] = x;
      remainingDegree[a] -= x;
      remainingDegree[b] -= x;
      enumeratePairs(j + 1);
      remainingDegree[a] += x;
      remainingDegree[b] += x;
    }
  }
  void checkPalettes() {
    for (auto &p : triples) {
      int nr = largerRowsContained[p.mask];
      for (int e : p.ed)
        nr += multiplicity[e];
      if (nr > 3)
        return;
    }
    int needed = 0;
    for (auto &u : quadruples) {
      int rows = largerRowsContained[u.mask], twiceMatchingSize = 0;
      for (int e : u.ed) {
        rows += multiplicity[e];
        twiceMatchingSize +=
            min(multiplicity[e], multiplicity[pairIndex[u.mask ^ pairList[e]]]);
      }
      if (rows - twiceMatchingSize / 2 > 4)
        return;
      needed += max(0, rows - 4);
    }
    if (2 * needed + mixedLowerBound > 5 * n)
      return;
    labeledCandidates++;
    for (auto &p : stabilizer) {
      for (int j = 0; j < 21; j++) {
        int cmp = multiplicity[pairIndex[p[pairList[j]]]] - multiplicity[j];
        if (cmp < 0)
          return;
        if (cmp > 0)
          break;
      }
    }
    count++;
    bool sep = false;
    for (int b : largeSupports) {
      if (sep)
        out << ' ';
      out << b;
      sep = true;
    }
    for (int j = 0; j < 21; j++)
      for (int x = 0; x < multiplicity[j]; x++)
        out << ' ' << pairList[j];
    out << '\n';
  }
};
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  Census c(argv[1], argv[2]);
}
