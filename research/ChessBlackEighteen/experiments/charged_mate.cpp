#include "rules.hpp"
// Deliberately searches only consecutive white upper landings,
// which is a subset of legal White strategies. Black has ALL replies.
using Key=array<BB,12>;
struct Hash{size_t operator()(const Key&a)const{BB h=0x9e3779b97f4a7c15ull;for(BB u:a)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);}};
Key key(const Board&b,int c,int d,int n){Key k{b.side[0],b.side[1]};copy(b.pc,b.pc+6,k.begin()+2);k[8]=b.ep+1;k[9]=b.rights;k[10]=c;k[11]=5*d+n;return k;}
struct A{bool ok;M m;};
unordered_map<Key,A,Hash> mem;long long visits=0,limit=0;
string name(int i){string s="a8";s[0]+=i%8;s[1]-=i/8;return s;}
string uci(M m){return name(m.a)+name(m.b)+(m.t==m.u?"":string(1,"pnbrqk"[m.u]));}
vector<M> legal(const Board&b,int c){
 vector<M>a;b.each<0>(c,[&](M m){if(!(b.pc[K]&b.side[!c]&bit(m.b))&&!b.moved(c,m).checked(c))a.push_back(m);return false;});return a;}
int cap(const Board&b,M m){return !!(b.side[0]&bit(m.b))||(m.t==P&&b.ep==m.b);}
bool win(const Board&b,int c,int d,int n){
 if(++visits>limit)return false;
 auto k=key(b,c,d,n);auto it=mem.find(k);if(it!=mem.end())return it->second.ok;
 auto ms=legal(b,c);bool ok=false;M m{};
 if(c==0){
   if(ms.empty())ok=b.checked(c);
   else if(d>0){
     ok=true;for(M r:ms)if(!win(b.moved(0,r),1,d,n)){ok=false;break;}
   }
 }else if(d>0){
   // Try checks first, but include quiet upper destinations.
   stable_sort(ms.begin(),ms.end(),[&](M a,M c){return b.moved(1,a).checked(0)>b.moved(1,c).checked(0);});
   for(M r:ms)if(r.b<32&&cap(b,r)<=n&&win(b.moved(1,r),0,d-1,n-cap(b,r))){ok=true;m=r;break;}
 }
 if(mem.size()>1000000)mem.clear();
 mem.emplace(k,A{ok,m});
 return ok;
}
void print(const Board&b,int c,int d,int n,string path){
 auto k=key(b,c,d,n);
 if(c==0){
  auto ms=legal(b,c);
  cout<<"defend "<<path<<" "<<ms.size()<<endl;
  if(ms.empty()){if(!b.checked(0))abort();return;}
  for(M r:ms)print(b.moved(0,r),1,d,n,path+" "+uci(r));
 }else{
   auto it=mem.find(k);
   if(it==mem.end()||!it->second.ok){if(!win(b,c,d,n))abort();it=mem.find(k);}
   M m=it->second.m;cout<<"attack "<<path<<" "<<uci(m)<<endl;
   print(b.moved(1,m),0,d-1,n-cap(b,m),path+" "+uci(m));
 }
}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();limit=atoll(argv[1]);int id,c,d,n;while(cin>>id>>c>>d>>n){
   Board b;cin>>b.side[0]>>b.side[1];for(BB &u:b.pc)cin>>u;cin>>b.ep>>b.rights;
   mem.clear();visits=0;bool ok=win(b,c,d,n);
   cout<<"case "<<id<<" "<<c<<" "<<d<<" "<<n<<" "<<(ok?"FORCED_MATE":"NOT_SHOWN")<<" nodes "<<visits<<" @"<<clock()*1e-6<<endl;
   if(ok){limit+=100000000;print(b,c,d,n,"root");}
 }
}
