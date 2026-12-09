#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using List = vector<int>;
using Key = string;
int popcount(int x) { return __builtin_popcount((unsigned)x); }
int first(int x) { return __builtin_ctz((unsigned)x); }
struct P {
  array<int, 128> image;
  array<int, 7> inv;
};
vector<P> perms;
map<array<int, 7>, vector<int>> orders;
vector<int> bySize[8];
void init() {
  array<int, 7> x{0, 1, 2, 3, 4, 5, 6};
  do {
    P p{};
    for (int u = 1; u < 128; u++)
      p.image[u] = p.image[u & (u - 1)] | (1 << x[first(u)]);
    for (int i = 0; i < 7; i++)
      p.inv[x[i]] = i;
    perms.push_back(p);
  } while (next_permutation(x.begin(), x.end()));
  for (int i = 0; i < 128; i++)
    bySize[popcount(i)].push_back(i);
}
// Canonical encoding up to arbitrary permutations of all seven colors and all
// rows. The optional singleton records the unique weak color during
// enumeration.
Key canonical(const List &S) {
  array<int, 7> signature{};
  for (int u : S)
    for (int c = 0; c < 7; c++)
      if ((u >> c) & 1)
        signature[c] += 1 << (3 * (popcount(u) - 1));
  // The signature only partitions colors; collisions preserve completeness.
  array<int, 7> sorted = signature;
  sort(sorted.begin(), sorted.end());
  array<int, 7> ranks{};
  for (int i = 0; i < 7; i++)
    ranks[i] = lower_bound(sorted.begin(), sorted.end(), signature[i]) -
               sorted.begin();
  auto it = orders.find(ranks);
  if (it == orders.end()) {
    vector<int> v;
    for (int j = 0; j < (int)perms.size(); j++) {
      bool ok = true;
      auto &inverse = perms[j].inv;
      for (int a = 1; a < 7; a++)
        if (ranks[inverse[a]] < ranks[inverse[a - 1]]) {
          ok = false;
          break;
        }
      if (ok)
        v.push_back(j);
    }
    it = orders.emplace(ranks, std::move(v)).first;
  }
  Key best;
  for (int k : it->second) {
    Key q;
    for (int m : S)
      q.push_back((char)perms[k].image[m]);
    sort(q.begin(), q.end());
    if (best.empty() || q < best)
      best = q;
  }
  return best;
}
struct Checker {
  string profile, dir;
  set<Key> firstEnumeration, secondEnumeration;
  int weight = 42, n, histogram[128]{}, remainingDegree[7]{}, weak = -1,
      mixedLowerBound = 0;
  vector<int> big;
  Checker(string p, string directory) : profile(p), dir(directory) {
    for (char c : p)
      weight += c - '2';
    n = 21 - p.size();
    ifstream f(dir + "/p" + p + "/instances.txt");
    if (!f)
      throw runtime_error("missing cases");
    string line;
    while (getline(f, line)) {
      istringstream is(line);
      int a;
      List l;
      while (is >> a)
        l.push_back(a);
      firstEnumeration.insert(canonical(l));
    }
    set<Key> prefixes{weight == 48 ? Key(1, 1) : Key()};
    for (auto it = p.rbegin(); it != p.rend(); it++) {
      set<Key> next;
      for (auto &key : prefixes) {
        List v(key.begin(), key.end());
        for (int u : bySize[*it - '0']) {
          v.push_back(u);
          next.insert(canonical(v));
          v.pop_back();
        }
      }
      prefixes.swap(next);
    }
    for (const Key &key : prefixes) {
      weak = -1;
      big.clear();
      for (int u : key) {
        if (popcount(u) == 1)
          weak = first(u);
        else
          big.push_back(u);
      }
      for (int i = 0; i < 7; i++) {
        remainingDegree[i] = 7 - (weak == i);
        for (int u : big)
          remainingDegree[i] -= (u >> i) & 1;
      }
      if (*min_element(remainingDegree, remainingDegree + 7) < 0)
        continue;
      mixedLowerBound = 0;
      for (int u : big) {
        int need = 127 ^ u;
        if (weak >= 0)
          need &= ~(1 << weak);
        for (int v : big)
          if ((v & u) == 0)
            need &= ~v;
        mixedLowerBound += (popcount(need) + 1) / 2;
      }
      fill(histogram, histogram + 128, 0);
      for (int u : big)
        histogram[u]++;
      fillPairRow(0, 1);
    }
    if (secondEnumeration != firstEnumeration) {
      cerr << p << " missing/extra orbit: " << secondEnumeration.size()
           << " vs " << firstEnumeration.size() << endl;
      exit(2);
    }
    cout << p << " " << prefixes.size() << " patterns "
         << secondEnumeration.size() << " distinct support orbits" << endl;
  }
  void fillPairRow(int i, int j) {
    if (i == 6) {
      if (remainingDegree[6] == 0)
        checkPalettes();
      return;
    }
    if (j == 7) {
      if (remainingDegree[i] == 0)
        fillPairRow(i + 1, i + 2);
      return;
    }
    if (remainingDegree[i] > 2 * (7 - j))
      return;
    int u = (1 << i) | (1 << j);
    for (int k = 0; k <= min({2, remainingDegree[i], remainingDegree[j]});
         k++) {
      bool good = true;
      // At this point all three pair multiplicities on triples {h,i,j}, h<i,
      // are known.
      for (int h = 0; h < i; h++)
        if (histogram[u | (1 << h)] + histogram[(1 << h) | (1 << i)] +
                histogram[(1 << h) | (1 << j)] + k >
            3) {
          good = false;
          break;
        }
      if (!good)
        continue;
      histogram[u] = k;
      remainingDegree[i] -= k;
      remainingDegree[j] -= k;
      fillPairRow(i, j + 1);
      remainingDegree[i] += k;
      remainingDegree[j] += k;
    }
    histogram[u] = 0;
  }
  void checkPalettes() {
    int edgesNeeded = 0;
    for (int u : bySize[4]) {
      int m = 0, maximumIndependent = 0;
      for (int a = (u - 1) & u; a; a = (a - 1) & u) {
        if (popcount(a) == 3)
          m += histogram[a], maximumIndependent += histogram[a];
        if (popcount(a) == 2) {
          m += histogram[a];
          if (a < (u ^ a))
            maximumIndependent += max(histogram[a], histogram[u ^ a]);
        }
      }
      m += histogram[u];
      maximumIndependent += histogram[u];
      if (maximumIndependent > 4)
        return;
      edgesNeeded += max(0, m - 4);
    }
    if (2 * edgesNeeded + mixedLowerBound > 5 * n)
      return;
    List A = big;
    for (int u : bySize[2])
      for (int j = 0; j < histogram[u]; j++)
        A.push_back(u);
    secondEnumeration.insert(canonical(A));
  }
};
void selectReps(const string &dir, const string &p) {
  ifstream in(dir + "/p" + p + "/instances.txt");
  ifstream proof(dir + "/p" + p + "/trees.bin", ios::binary);
  ofstream out(dir + "/p" + p + "/selected.txt");
  map<Key, pair<uint32_t, int>> selected;
  string line;
  int idx = 0;
  while (getline(in, line)) {
    istringstream is(line);
    int a;
    List l;
    while (is >> a)
      l.push_back(a);
    uint32_t len;
    if (!proof.read((char *)&len, 4))
      throw runtime_error("truncated tree");
    proof.seekg(4ULL * len, ios::cur);
    auto key = canonical(l);
    auto cand = make_pair(len, idx++);
    if (!selected.count(key) || selected[key] > cand)
      selected[key] = cand;
  }
  for (auto &x : selected)
    out << x.second.second << " " << x.second.first << '\n';
}
int main(int argc, char **argv) {
  if (argc < 3)
    return 1;
  init();
  for (int i = 2; i < argc; i++) {
    Checker c(argv[i], argv[1]);
    selectReps(argv[1], argv[i]);
  }
}
