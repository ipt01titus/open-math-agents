#include "rules.hpp"
// Exact concrete game. Full checked keys; two-way eviction only
// loses speed. Componentwise monotonicity of the three upper bounds
// allows reuse of a SAFE result at smaller budgets and WIN at larger.
// d<=4, q<=2, w<=3. A cutoff is UNKNOWN, never a proof.
using Key=array<BB,9>;
Key key(const Board&b,int c){Key k{b.side[0],b.side[1]};copy(b.pc,b.pc+6,k.begin()+2);k[8]=BB(b.ep+1)+65*(b.rights+16*c);return k;}
enum V {SAFE,WIN,UNKNOWN};
struct A {V v;M m;};
struct Entry{Key k{};BB hash=0,safe=0,win=0;M hint{};uint32_t work=0;};
#ifndef TABLE_BITS
#define TABLE_BITS 21
#endif
constexpr size_t tableSize=1u<<TABLE_BITS;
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
// Exact candidate filter for check on a last allowed landing.
// A new check is direct, discovered by vacating a king ray, or
// involves en passant/castling/promotion. An already checked king
// invokes full enumeration. Every candidate still checks the FULL
// resulting board and mover legality. This is not a last-target-only prune.
template<class F> bool checking_candidates(const Board&b,F f){
#ifdef FULL_CHECK_ENUM
 return b.each<0>(1,f);
#else
 if(b.checked(0))return b.each<0>(1,f);
 int k=__builtin_ctzll(b.side[0]&b.pc[K]);BB occ=b.all();
 BB r=rook(k,occ),l=bishop(k,occ);
 BB direct[6]={pawn[0][k],jump[k],l,r,l|r,king[k]};
 BB reveal=(alignR[k]|alignB[k])&b.side[1];
 return b.checks(direct,reveal,f);
#endif
}
size_t bucket(BB h){return 2*(h&(tableSize/2-1));}
Entry* lookup(const Key&k,BB h){
 size_t i=bucket(h);for(size_t j=i;j<i+2;j++)if(table[j].hash==h&&table[j].k==k)return &table[j];return nullptr;
}
Entry& insert(const Key&k,BB h){
 if(auto*p=lookup(k,h))return *p;
 size_t i=bucket(h);auto&a=table[i];auto&b=table[i+1];
 auto&e=(!a.safe&&!a.win)?a:(!b.safe&&!b.win)?b:(a.work<=b.work?a:b);
 e={k,h,0,0,{},0};return e;
}
bool eq(M a,M b){return a.a==b.a&&a.b==b.b&&a.t==b.t&&a.u==b.u;}
// A coarse, lossy key is used ONLY to predict move order, never for a
// truth value. Identical upper positions often admit the same defence
// after different lower-half waits. A predicted move is tried only if
// it is an actual generated legal move in the full board.
struct Hint {BB h=0; M m{};};
vector<Hint> coreHints(1u<<18);
BB coreHash(const Board&b,int d,int q){
 BB mask=b.side[0]|0xffffffffULL;
 Key k=key(b,0);k[1]&=mask;for(int t=2;t<8;t++)k[t]&=mask;
 return hashKey(k)^((BB(d)*19+q)*0x9e3779b97f4a7c15ull);
}
Hint& getHint(BB h){return coreHints[h&(coreHints.size()-1)];}
long long predictions=0,predWins=0;
A solve(const Board&b,int c,int d,int q,int w,bool root=false){
 if(++visits>limit){++cut;return {UNKNOWN,{}};}
 long long entered=visits;
 if(!d)return {!c&&b.checked(0)&&!hasMove(b,0)?WIN:SAFE,{}};
 q=min(q,d);Key k=key(b,c);BB h=hashKey(k),tag=idx(d,q,w);
 M hint{};bool hinted=false;
 {
  if(auto*ep=lookup(k,h)){const Entry&e=*ep;
   if(!root&&(e.safe&tag)){++hits;return {SAFE,e.hint};}
   if(!root&&(e.win&tag)){++hits;return {WIN,e.hint};}
   hint=e.hint;hinted=bool(c?e.win:e.safe);
  }
 }
 A result{c?SAFE:WIN,{}};bool unknown=false,early=false;
 vector<M> tried;
 BB ch=0;
 if(!c){
   ch=coreHash(b,d,q);auto ph=getHint(ch);
   auto tryHint=[&](M want){
     if(early||visits>=limit)return;
     for(auto m:tried)if(eq(m,want))return;
     bool found=b.each<0>(0,[&](M m){
       if(!eq(m,want))return false;
       Board a=b.moved(0,m);if(!legal(b,0,m,a))return true;
       ++predictions;tried.push_back(m);
       A r=solve(a,1,d,q,w);
       if(r.v==SAFE){result={SAFE,m};early=true;++predWins;}
       else unknown|=r.v==UNKNOWN;
       return true;
     });
   };
   if(hinted)tryHint(hint);
   if(ph.h==ch)tryHint(ph.m);
 }
 bool last=c&&d==1;
 if(last){
  // A last allowed White landing is bad only if it is itself mate.
  // All non-checking landings are safe, including discovered-check
  // candidates tested on the full successor board rather than the target.
  checking_candidates(b,[&](M m){
    if(m.b>=32||charge(b,m)>q)return false;
    Board a=b.moved(1,m);
    if(!legal(b,1,m,a)||!a.checked(0)||hasMove(a,0))return false;
    result={WIN,m};return true;
  });
 }
 if(!early&&(!last||(result.v!=WIN&&w))){
  struct C{Board b;M m;int score;int u,q;};vector<C> children;
  b.each<0>(c,[&](M m){
   int u=m.b<32,z=c?charge(b,m):0;
   if(c&&(z>q||!u&&!w||last&&u))return false;
   if(!c){for(auto t:tried)if(eq(t,m))return false;}
   Board a=b.moved(c,m);
   if(!legal(b,c,m,a))return false;
   int value=0;
   for(int t=0;t<K;t++)if(b.side[!c]&b.pc[t]&bit(m.b))value=t+1;
   int score=c?20*a.checked(0)+value:30*value+15*a.checked(1)+2*(m.t==K);
   if(hinted&&eq(m,hint))score+=1000;
   children.push_back({a,m,score,u,z});return false;
  });
  stable_sort(children.begin(),children.end(),[](auto&a,auto&b){return a.score>b.score;});
  if(!c&&children.empty()&&tried.empty())result.v=b.checked(0)?WIN:SAFE;
  else for(auto &a:children){
   if(visits>=limit){unknown=true;++cut;break;}
   auto r=solve(a.b,!c,d-(c&&a.u),q-a.q,w-(c&&!a.u));
   if((c&&r.v==WIN)||(!c&&r.v==SAFE)){result={r.v,a.m};break;}
   unknown|=r.v==UNKNOWN;
  }
  if(unknown&&(c?result.v!=WIN:result.v!=SAFE))result.v=UNKNOWN;
 }
 if(result.v!=UNKNOWN){
  auto&e=insert(k,h);
  e.work=max(e.work,uint32_t(min<long long>(UINT32_MAX,visits-entered+1)));
  #ifdef NO_DOMINANCE
  if(result.v==SAFE)e.safe|=tag;else e.win|=tag;
#else
  if(result.v==SAFE)e.safe|=down[d][q][w];else e.win|=up[d][q][w];
#endif
  if((e.safe&e.win)!=0)abort();
  if((!c&&result.v==SAFE)||(c&&result.v==WIN))e.hint=result.m;
  if(!c&&result.v==SAFE)getHint(ch)={ch,result.m};
 }
 return result;
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;init();initMasks();long long cap=atoll(argv[1]);int w=atoi(argv[2]);int warm=argc==4?atoi(argv[3]):1;limit=cap;
 if(w<0||w>3)return 2;
 int id,c,d,q;
 while(cin>>id>>c>>d>>q){
   if(d<1||d>4||q<0||q>2)return 2;
   Board b;cin>>b.side[0]>>b.side[1];for(BB&u:b.pc)cin>>u;cin>>b.ep>>b.rights;
   if(warm){for(int v=0;v<w;v++){
     visits=cut=hits=0;limit=max(2000000LL,cap/3);
     auto a=solve(b,c,d,q,v,true);
     cout<<"warm "<<id<<" "<<v<<" "<<(a.v==WIN?"WIN":a.v==SAFE?"SAFE":"UNKNOWN")<<" visits "<<visits<<" cuts "<<cut<<" hits "<<hits<<endl;
   }}
   limit=cap;visits=cut=hits=predictions=predWins=0;auto a=solve(b,c,d,q,w,true);
   cout<<"case "<<id<<" "<<c<<" "<<d<<" "<<q<<" "<<w<<" "<<(a.v==WIN?"WIN":a.v==SAFE?"SAFE":"UNKNOWN")
     <<" "<<(a.v==SAFE&&!c||a.v==WIN&&c?uci(a.m):"-")<<" visits "<<visits<<" cuts "<<cut<<" hits "<<hits<<" pred "<<predictions<<" won "<<predWins<<" @ "<<clock()*1e-6<<endl;
 }
}
