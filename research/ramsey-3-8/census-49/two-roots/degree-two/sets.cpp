// Independent check using stable sets instead of common complements.
// The three bit planes encode |S| + number of rows missing S.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Wide=__uint128_t;
using Bits=bitset<1536>;
constexpr int universe=131071;
int pop(int x){return __builtin_popcount(x);}
Wide allowed[6][128][128];
struct Check {
  int id,profiles=0,live=0,total=0;
  int g[17],row[7],indexOf[universe+1]{};
  vector<int> sets,covers,fives;
  vector<Bits> miss;
  void list(int start,int s,int blocked){
    indexOf[s]=sets.size();
    sets.push_back(s);
    if(pop(s)>5)abort();
    if(pop(s)==5)fives.push_back(s);
    if(blocked==universe)covers.push_back(s);
    for(int i=start;i<17;i++)if(!(blocked>>i&1))
      list(i+1,s|(1<<i),blocked|g[i]|(1<<i));
  }
  void finish(){
    ++profiles;
    int m[1536]={};
    cout<<id;
    for(int i=0;i<7;++i){
      cout<<" "<<row[i];
      for(int j=0;j<int(sets.size());++j)
        if(!(sets[j]&row[i]))m[j]|=1<<i;
    }
    vector<int> valid;
    vector<int> order(sets.size());
    for(int j=0;j<int(sets.size());++j)order[j]=j;
    // The tightest tests first. The exact numerical masks are
    // independent of the order in which the sets are considered.
    sort(order.begin(),order.end(),[&](int a,int b){
      return pop(sets[a])+pop(m[a])>pop(sets[b])+pop(m[b]);});
    for(int u:sets){
      Wide keep=~Wide(0);
      for(int j:order){
        int s=sets[j],k=pop(s);
        int a=m[j],b=m[indexOf[s&~u]];
        keep&=allowed[k][a][b];
        // If S avoids U, the new vertex with contacts U can be added.
        if(!(s&u)&&pop(a)+k==7){
          // A must meet the rows missing S. Build a 128-bit truth table.
          static const auto meets=[](){
            array<Wide,128> result{};
            for(int r=0;r<128;++r)for(int A=0;A<128;++A)
              if(A&r)result[r]|=Wide(1)<<A;
            return result;
          }();
          keep&=meets[a];
        }
        if(!keep)break;
      }
      if(!keep)continue;
      valid.push_back(u);
      for(int A=0;A<128;++A)if((keep>>A)&1){
        cout<<' '<<u<<':'<<A;
        ++total;
      }
    }
    for(int u:valid)for(int w:valid){
      bool found=false;
      for(int s:fives)if(!(s&(u|w))){found=true;break;}
      if(!found){cerr<<"pair found on "<<id<<endl;exit(1);}
    }
    live+=!valid.empty();
    cout<<'\n';
  }
  void search(int depth,int start,Bits a,Bits b,Bits c){
    auto tight=a&b&c;
    for(int r=start;r<int(covers.size());++r){
      auto& x=miss[r];
      if((tight&x).any())continue;
      row[depth]=covers[r];
      if(depth==6)finish();
      else search(depth+1,r,a^x,b^(a&x),c^(a&b&x));
    }
  }
  void run(int index){
    id=index;
    for(auto& x:g)if(!(cin>>x)||x<0||x>universe)abort();
    for(int i=0;i<17;i++)for(int j=0;j<17;j++)
      if(((g[i]>>j)&1)!=((g[j]>>i)&1)||(g[i]>>i&1)||
        ((g[i]>>j&1)&&(g[i]&g[j])))abort();
    list(0,0,0);
    if(sets.size()>Bits().size()||fives.empty())abort();
    sort(covers.begin(),covers.end());
    sort(sets.begin(),sets.end());
    Bits a,b,c;
    for(int j=0;j<int(sets.size());++j){
      indexOf[sets[j]]=j;int k=pop(sets[j]);
      a[j]=k&1;b[j]=k&2;c[j]=k&4;
    }
    for(auto t:covers){
      Bits x;
      for(int j=0;j<int(sets.size());++j)x[j]=!(sets[j]&t);
      miss.push_back(x);
    }
    search(0,0,a,b,c);
    cerr<<id<<" "<<covers.size()<<" "<<profiles<<" "<<live<<" "<<total<<"\n";
  }
};
int main(){
  // a indexes rows missing S. b indexes rows missing S minus U.
  // For a choice A of rows containing the extra vertex, the rows
  // missing S after the cut are precisely (a minus A) union (b and A).
  for(int k=0;k<=5;++k)for(int a=0;a<128;++a)for(int b=0;b<128;++b)
    for(int A=0;A<128;++A)
      if(k+pop((a&~A)|(b&A))<=7 && k+pop(b&A)<=6)
        allowed[k][a][b]|=Wide(1)<<A;
  for(int id=0;id<7;++id){Check c;c.run(id);}
  cin>>ws;return cin.eof()?0:2;
}
