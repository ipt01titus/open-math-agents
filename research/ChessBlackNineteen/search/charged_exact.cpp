#include "rules.hpp"
// Exact finite safety game with two White budgets (upper landings and
// lower destinations), and a third budget on upper captures. Draw
// rights are deliberately ignored, which only strengthens a SAFE result.
// A resource cutoff is UNKNOWN, never SAFE.
using Key=array<BB,12>;
struct Hash{size_t operator()(const Key&a)const{BB h=0x9e3779b97f4a7c15ull;for(BB u:a)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);}};
Key key(const Board&b,int c,int d,int n,int w){Key k{b.side[0],b.side[1]};copy(b.pc,b.pc+6,k.begin()+2);k[8]=b.ep+1;k[9]=b.rights;k[10]=c;k[11]=d+8*n+64*w;return k;}
enum V {SAFE,WIN,UNKNOWN};
struct A{V v;M m;};unordered_map<Key,A,Hash> mem;long long visits=0,limit=0,cut=0;
string name(int i){string s="a8";s[0]+=i%8;s[1]-=i/8;return s;}
string uci(M m){return name(m.a)+name(m.b)+(m.t==m.u?"":string(1,"pnbrqk"[m.u]));}
vector<M> legal(const Board&b,int c){vector<M>a;b.each<0>(c,[&](M m){if(!(b.pc[K]&b.side[!c]&bit(m.b))&&!b.moved(c,m).checked(c))a.push_back(m);return false;});return a;}
int charge(const Board&b,M m){return m.b<32&&(!!(b.side[0]&bit(m.b))||(m.t==P&&b.ep==m.b));}
A solve(const Board&b,int c,int d,int n,int w){
 if(++visits>limit){++cut;return {UNKNOWN,{}};}
 auto k=key(b,c,d,n,w);if(auto it=mem.find(k);it!=mem.end())return it->second;
 // A Black node on the very last allowed landing only fails for actual mate.
 if(!d){A a{SAFE,{}};if(!c&&b.checked(0)&&legal(b,0).empty())a.v=WIN;return a;}
 auto ms=legal(b,c);A result{c?SAFE:WIN,{}};bool unknown=false;
 if(!c&&ms.empty())result.v=b.checked(0)?WIN:SAFE;
 else if(c){
  stable_sort(ms.begin(),ms.end(),[&](M a,M z){return b.moved(1,a).checked(0)>b.moved(1,z).checked(0);});
  for(M m:ms){int u=m.b<32,q=charge(b,m);if(q>n||!u&&!w)continue;
   auto a=solve(b.moved(1,m),0,d-u,n-q,w-!u);
   if(a.v==WIN){result={WIN,m};break;}
   unknown|=a.v==UNKNOWN;
  }
  if(result.v!=WIN&&unknown)result.v=UNKNOWN;
 }else{
  // Prefer captures and checking replies. This changes order only.
  stable_sort(ms.begin(),ms.end(),[&](M a,M z){auto score=[&](M m){return 4*bool(b.side[1]&bit(m.b))+2*b.moved(0,m).checked(1)+(m.t==K);};return score(a)>score(z);});
  for(M m:ms){auto a=solve(b.moved(0,m),1,d,n,w);if(a.v==SAFE){result={SAFE,m};break;}unknown|=a.v==UNKNOWN;}
  if(result.v!=SAFE&&unknown)result.v=UNKNOWN;
 }
 if(result.v!=UNKNOWN){if(mem.size()>2000000)mem.clear();mem.emplace(k,result);}return result;
}
int main(int argc,char**argv){if(argc!=3)return 2;init();limit=atoll(argv[1]);int wait=atoi(argv[2]);int id,c,d,n;
 while(cin>>id>>c>>d>>n){Board b;cin>>b.side[0]>>b.side[1];for(BB &u:b.pc)cin>>u;cin>>b.ep>>b.rights;mem.clear();visits=cut=0;
  auto a=solve(b,c,d,n,wait);cout<<"case "<<id<<" "<<c<<" "<<d<<" "<<n<<" "<<wait<<" "<< (a.v==WIN?"WIN":a.v==SAFE?"SAFE":"UNKNOWN")<<" "<<(a.v==SAFE&&!c||a.v==WIN&&c?uci(a.m):"-")<<" visits "<<visits<<" cuts "<<cut<<" @"<<clock()*1e-6<<endl;
 }
}
