// SPDX-License-Identifier: Apache-2.0
// Secondary algorithm from the earlier edge-bounds experiment: no pivots,
// degree bounds or column-cover pruning. Test every subfamily explicitly.
#include <fstream>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr unsigned FULL = (1u << 20) - 1;
using Family = std::array<unsigned, 128>;
using Levels = std::array<uint64_t,8>;

struct Search {
  std::array<unsigned,20> graph{};
  std::vector<uint8_t> alpha = std::vector<uint8_t>(FULL+1);
  std::vector<unsigned> rows;
  std::array<Family,8> uncovered{};
  Levels levels{};
  void prepare() {
    for (unsigned m=1; m<=FULL; ++m) {
      auto i=__builtin_ctz(m);
      auto rest=m&(m-1);
      alpha[m]=std::max<unsigned>(alpha[rest], 1+alpha[rest&~graph[i]]);
      if (alpha[m]!=__builtin_popcount(m)) continue;
      auto covered=m;
      for(auto s=m;s;s&=s-1) covered |= graph[__builtin_ctz(s)];
      if (covered==FULL) rows.push_back(m);
    }
    uncovered[0][0]=FULL;
  }
  bool extend(int k, unsigned start) {
    ++levels[k];
    if(k==7) return true;
    const auto &prev=uncovered[k];
    auto &next=uncovered[k+1];
    unsigned n=1u<<k;
    std::copy_n(prev.begin(),n,next.begin());
    for(unsigned i=start; i<rows.size(); ++i) {
      auto outside=FULL^rows[i];
      bool feasible=true;
      for(unsigned j=n;j--;) {
        auto mask=prev[j]&outside;
        if(alpha[mask]+1+__builtin_popcount(j)>=8) {feasible=false;break;}
        next[n+j]=mask;
      }
      if(feasible && extend(k+1,i)) return true;
    }
    return false;
  }
};

bool hasIndependent(const std::array<unsigned,20>& g,unsigned m,int need) {
  while (__builtin_popcount(m)>=need) {
    if (need==1) return true;
    unsigned i=__builtin_ctz(m);
    m&=m-1;
    if(hasIndependent(g,m&~g[i],need-1)) return true;
  }
  return false;
}

int main() {
  std::ifstream in("cores.bin",std::ios::binary);
  if(!in) return 1;
  using Key=std::array<uint64_t,3>;
  static_assert(sizeof(Key)==24);
  Key key{},prev{};
  const int stride[6]={1,3,64,800,7000,36000};
  const int expected[6]={15,479,10119,132965,1090842,5739644};
  int counts[6]={}, trials[6]={};
  while(in.read(reinterpret_cast<char*>(&key),sizeof key)) {
    if(!(prev<key) || (key[2]>>62)) return 2;
    prev=key;
    std::array<unsigned,20> graph{};
    int edges=0;
    for(int w=0;w<3;++w) {
      auto bits=key[w];
      for(;bits;bits&=bits-1) {
        ++edges;
        int b=64*w+__builtin_ctzll(bits);
        int i=1;
        while(b>=i) b-=i++;
        graph[i]|=1u<<b;
        graph[b]|=1u<<i;
      }
    }
    if(edges<44 || edges>49) return 3;
    for(auto adj:graph)
      for(auto s=adj;s;s&=s-1)
        if(adj & graph[__builtin_ctz(s)]) return 4;
    if(hasIndependent(graph,FULL,7)) return 5;
    int a=edges-44;
    if(counts[a]++ % stride[a]==0) {
      Search test;
      test.graph=graph;
      test.prepare();
      if(test.extend(0,0)) return 6;
      ++trials[a];
    }
  }
  if(!in.eof() || in.gcount()!=0) return 7;
  for(int a=0;a<6;++a) {
    if(counts[a]!=expected[a]) return 8;
    std::cout << 44+a << " " << counts[a] << " " << trials[a] << " 0\n";
  }
}
