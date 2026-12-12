// Check TwoContacts.NoPair by dynamic programming on induced vertex sets.
// C++17. Inputs are the seven labelled graphs from RCSevenData.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using M = unsigned;
constexpr M FULL=(1u<<17)-1;
constexpr int countBits(M m){return __builtin_popcount(m);}
int low(M x){return __builtin_ctz(x);}
struct Search {
  M g[17], outside[8][128]{};
  vector<unsigned char> alpha=vector<unsigned char>(FULL+1);
  vector<M> stable, maximal;
  array<M,7> row{};
  int id,profiles=0,live=0,total=0;
  void prepare(){
    for(M m=0;m<=FULL;++m){
      if(m){
        M r=m&(m-1);
        alpha[m]=max<int>(alpha[r],1+alpha[r&~g[low(m)]]);
      }
      if(alpha[m]!=countBits(m))continue;
      stable.push_back(m);
      M blocked=m;
      for(M r=m;r;r&=r-1)blocked|=g[low(r)];
      if(blocked==FULL)maximal.push_back(m);
    }
    if(alpha[FULL]!=5)abort();
  }
  // With U fixed, the common complement of rows indexed by j in A,
  // k outside A, is (Z[j] union U) intersect Z[k].
  bool feasible(M u,M A,const M *Z){
    M X=127^A;
    for(M k=X;k;k=(k-1)&X)
      if(alpha[Z[k]&~u]>6-countBits(k))return false;
    for(M j=A;j;j=(j-1)&A){
      if(alpha[Z[j]|u]>6-countBits(j))return false;
      for(M k=X;k;k=(k-1)&X)
        if(alpha[(Z[j]|u)&Z[k]]>7-countBits(j)-countBits(k))return false;
    }
    return true; // J empty is automatic, since alpha(K)=5.
  }
  void finish(){
    ++profiles;
    auto r=row;
    sort(r.begin(),r.end());
    M Z[128]; Z[0]=FULL;
    for(M j=1;j<128;++j){
      Z[j]=Z[j&(j-1)]&~r[low(j)];
      if(alpha[Z[j]]>7-countBits(j))abort();
    }
    cout<<id;
    for(auto x:r)cout<<' '<<x;
    vector<M> seen;
    // A=0 is impossible by taking all seven indices and S empty.
    for(M u:stable)for(M A=1;A<128;++A)if(feasible(u,A,Z)){
      cout<<' '<<u<<':'<<A;
      ++total;
      seen.push_back(u);
      for(M v:seen)if(alpha[FULL&~(u|v)]<5){
        cerr<<"compatible pair on graph "<<id<<endl;exit(1);
      }
    }
    live+=!seen.empty();
    cout<<'\n';
  }
  void choose(int d,const vector<M>& options,M missing){
    // If a vertex is missing, some remaining row must cover it, by
    // Good with J all rows. Select the least such row of the multiset.
    // Keep rows before it which do not meet the pivot, and allow repeats.
    M pivot=missing&-missing;
    int n=1<<d;
    auto Z=outside[d+1];
    copy_n(outside[d],n,Z);
    for(M r:options){
      if(pivot&&!(r&pivot))continue;
      row[d]=r;
      if(d==6){finish();continue;}
      for(int j=0;j<n;++j)Z[j+n]=Z[j]&~r;
      vector<M> keep;
      M left=missing&~r;
      for(M t:options){
        if(t<r&&(!pivot||(t&pivot)))continue;
        // A new violation must include both r and t.
        bool good=true;
        for(int j=n-1;j>=0;--j)if(alpha[Z[j+n]&~t]>5-countBits(j)){
          good=false;break;
        }
        if(good){keep.push_back(t);left&=~t;}
      }
      if(!left&&!keep.empty())choose(d+1,keep,missing&~r);
    }
  }
  void run(int index){
    id=index;
    for(M& v:g)if(!(cin>>v)||v>FULL)abort();
    prepare();outside[0][0]=FULL;
    choose(0,maximal,FULL);
    cerr<<id<<" "<<maximal.size()<<" "<<profiles<<" "<<live<<" "<<total<<"\n";
  }
};
int main(){
  for(int id=0;id<7;++id){Search s;s.run(id);}
  cin>>ws;return cin.eof()?0:2;
}
