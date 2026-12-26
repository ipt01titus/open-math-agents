#include "rules.hpp"
// Exact concrete game. Full checked keys; direct-mapped eviction only
// loses speed. Componentwise monotonicity of the three upper bounds
// allows reuse of a SAFE result at smaller budgets and WIN at larger.
// d<=4, q<=2, w<=3. A cutoff is UNKNOWN, never a proof.
using Key=array<BB,9>;
Key key(const Board&b,int c){Key k{b.side[0],b.side[1]};copy(b.pc,b.pc+6,k.begin()+2);k[8]=BB(b.ep+1)+65*(b.rights+16*c);return k;}
enum V {SAFE,WIN,UNKNOWN};
struct A {V v;M m;};
struct Entry{Key k{};BB hash=0,safe=0,win=0;M hint{};};
constexpr size_t tableSize=1u<<20;
vector<Entry> table(tableSize);
BB down[5][3][4],up[5][3][4];
long long visits=0,limit=0,cut=0,hits=0;
BB idx(int d,int q,int w){return BB(1)<<(12*d+4*q+w);}
void initMasks(){
 for(int d=0;d<=4;d++)for(int q=0;q<=2;q++)for(int w=0;w<=3;w++)
  for(int a=0;a<=4;a++)for(int b=0;b<=2;b++)for(int c=0;c<=3;c++){
   if(a<=d&&b<=q&&c<=w)down[d][q][w]|=idx(a,b,c);
   if(a>=d&&b>=q&&c>=w)up[d][q][w]|=idx(a,b,c);
  }
}
BB hashKey(const Key&k){BB h=0x9e3779b97f4a7c15ull;for(BB u:k)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);}
bool legal(const Board&b,int c,M m,const Board&a){
 return !(b.pc[K]&b.side[!c]&bit(m.b))&&!a.checked(c);
}
bool hasMove(const Board&b,int c){return b.each<0>(c,[&](M m){return legal(b,c,m,b.moved(c,m));});}
int charge(const Board&b,M m){return m.b<32&&(!!(b.side[0]&bit(m.b))||(m.t==P&&b.ep==m.b));}
string name(int i){string s="a8";s[0]+=i%8;s[1]-=i/8;return s;}
string uci(M m){return name(m.a)+name(m.b)+(m.t==m.u?"":string(1,"pnbrqk"[m.u]));}
bool eq(M a,M b){return a.a==b.a&&a.b==b.b&&a.t==b.t&&a.u==b.u;}
A solve(const Board&b,int c,int d,int q,int w,bool root=false){
 if(++visits>limit){++cut;return {UNKNOWN,{}};}
 if(!d)return {!c&&b.checked(0)&&!hasMove(b,0)?WIN:SAFE,{}};
 q=min(q,d);Key k=key(b,c);BB h=hashKey(k),tag=idx(d,q,w);
 size_t slot=h&(tableSize-1);M hint{};bool hinted=false;
 {
  const Entry&e=table[slot];
  if(e.hash==h&&e.k==k){
   if(!root&&(e.safe&tag)){++hits;return {SAFE,e.hint};}
   if(!root&&(e.win&tag)){++hits;return {WIN,e.hint};}
   hint=e.hint;hinted=bool(c?e.win:e.safe);
  }
 }
 A result{c?SAFE:WIN,{}};bool unknown=false;
 if(c&&d==1&&!w){
  // A last allowed White landing is bad only if it is itself mate.
  // All non-checking landings are safe, including discovered-check
  // candidates tested on the full successor board rather than the target.
  b.each<0>(1,[&](M m){
    if(m.b>=32||charge(b,m)>q)return false;
    Board a=b.moved(1,m);
    if(!legal(b,1,m,a)||!a.checked(0)||hasMove(a,0))return false;
    result={WIN,m};return true;
  });
 }else{
  struct C{Board b;M m;int score;int u,q;};vector<C> children;
  b.each<0>(c,[&](M m){
   int u=m.b<32,z=c?charge(b,m):0;
   if(c&&(z>q||!u&&!w))return false;
   Board a=b.moved(c,m);
   if(!legal(b,c,m,a))return false;
   int value=0;
   for(int t=0;t<K;t++)if(b.side[!c]&b.pc[t]&bit(m.b))value=t+1;
   int score=c?20*a.checked(0)+value:30*value+15*a.checked(1)+2*(m.t==K);
   if(hinted&&eq(m,hint))score+=1000;
   children.push_back({a,m,score,u,z});return false;
  });
  stable_sort(children.begin(),children.end(),[](auto&a,auto&b){return a.score>b.score;});
  if(!c&&children.empty())result.v=b.checked(0)?WIN:SAFE;
  else for(auto &a:children){
   if(visits>=limit){unknown=true;++cut;break;}
   auto r=solve(a.b,!c,d-(c&&a.u),q-a.q,w-(c&&!a.u));
   if((c&&r.v==WIN)||(!c&&r.v==SAFE)){result={r.v,a.m};break;}
   unknown|=r.v==UNKNOWN;
  }
  if(unknown&&(c?result.v!=WIN:result.v!=SAFE))result.v=UNKNOWN;
 }
 if(result.v!=UNKNOWN){
  auto&e=table[slot];
  if(e.hash!=h||e.k!=k){e={k,h,0,0,{}};}
  #ifdef NO_DOMINANCE
  if(result.v==SAFE)e.safe|=tag;else e.win|=tag;
#else
  if(result.v==SAFE)e.safe|=down[d][q][w];else e.win|=up[d][q][w];
#endif
  if((e.safe&e.win)!=0)abort();
  if((!c&&result.v==SAFE)||(c&&result.v==WIN))e.hint=result.m;
 }
 return result;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;init();initMasks();limit=atoll(argv[1]);int w=atoi(argv[2]);
 if(w<0||w>3)return 2;
 int id,c,d,q;
 while(cin>>id>>c>>d>>q){
   if(d<1||d>4||q<0||q>2)return 2;
   Board b;cin>>b.side[0]>>b.side[1];for(BB&u:b.pc)cin>>u;cin>>b.ep>>b.rights;
   visits=cut=hits=0;auto a=solve(b,c,d,q,w,true);
   cout<<"case "<<id<<" "<<c<<" "<<d<<" "<<q<<" "<<w<<" "<<(a.v==WIN?"WIN":a.v==SAFE?"SAFE":"UNKNOWN")
     <<" "<<(a.v==SAFE&&!c||a.v==WIN&&c?uci(a.m):"-")<<" visits "<<visits<<" cuts "<<cut<<" hits "<<hits<<" @ "<<clock()*1e-6<<endl;
 }
}
