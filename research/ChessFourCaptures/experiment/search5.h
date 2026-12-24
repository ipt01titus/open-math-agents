#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using List=vector<int>;
enum {P,N,B,R,Q,K};
constexpr U bit(int i){return U(1)<<i;}
inline int fst(U b){return __builtin_ctzll(b);}
inline int pop(U &b){int i=fst(b);b&=b-1;return i;}
U jump[64],king[64],pawn[2][64],ray[8][64],alignR[64],alignB[64];
int rankdir[]={1,1,1,0,0,-1,-1,-1},filedir[]={-1,0,1,-1,1,-1,0,1};
void init(){
 for(int i=0;i<64;i++){
  for(int j=0;j<64;j++){
   int dy=j/8-i/8,dx=j%8-i%8;
   if(abs(dx*dy)==2) jump[i]|=bit(j);
   if(max(abs(dx),abs(dy))==1) king[i]|=bit(j);
   if(abs(dx)==1&&abs(dy)==1) pawn[dy<0][i]|=bit(j);
  }
  for(int d=0;d<8;d++){
   int x=i%8,y=i/8;
   while(true){
    x+=filedir[d];y+=rankdir[d];if((unsigned)x>=8||(unsigned)y>=8)break;ray[d][i]|=bit(8*y+x);
   }
   if(rankdir[d]&&filedir[d])alignB[i]|=ray[d][i];else alignR[i]|=ray[d][i];
  }
 }
}
template<int D> inline U slide(int i,U obs){
 U r=ray[D][i], blockers=r&obs;
 if(!blockers)return r;
 int j = (D<3 || D==4)?__builtin_ctzll(blockers):63-__builtin_clzll(blockers);
 return r^ray[D][j];
}
inline U bishop(int i,U obs){return slide<0>(i,obs)|slide<2>(i,obs)|slide<5>(i,obs)|slide<7>(i,obs);}
inline U rook(int i,U obs){return slide<1>(i,obs)|slide<3>(i,obs)|slide<4>(i,obs)|slide<6>(i,obs);}
inline U queen(int i,U obs){return bishop(i,obs)|rook(i,obs);}
inline U extcheck(int i,U obs){return queen(i,obs)|jump[i];}
string sym="PNBRQK";
int sq(string s){return s[0]-'a'+8*(s[1]-'1');}
string name(int i){string s="a1";s[0]+=i%8;s[1]+=i/8;return s;}
inline U attacks(int t,int i,U o){switch(t){case P:return pawn[0][i];case N:return jump[i];case B:return bishop(i,o);case R:return rook(i,o);case Q:return queen(i,o);default:return king[i];}}
U area=0x7effff;
bool kmove=true;
struct Board{
 U pc[6],o;
 Board(string s="RNBQKBNRPPPPPPPP"){memset(this,0,sizeof(*this));for(int i=0;i<s.size();i++)if(s[i]!='.'){pc[sym.find(s[i])]|=bit(i);o|=bit(i);}}
 int at(int i)const{for(int j=0;j<6;j++)if(pc[j]&bit(i))return j;return -1;}
 string str()const{string s(32,'.');U b=o;while(b){int i=pop(b);s[i]=sym[at(i)];}return s;}
 bool safe()const{return !(extcheck(fst(pc[K]),o)&~area);}
 Board move(int a,int b)const{
  Board c=*this;
  int t=at(a);
  for(auto&z:c.pc)z&=~bit(b);
  c.o=(o&~bit(a))|bit(b);
  c.pc[t]^=bit(a)|bit(b);
  return c;
 }
 Board go(string moves)const{auto b=*this;istringstream inp(moves);string m;while(inp>>m)b=b.move(sq(m),sq(m.substr(2)));return b;}
 U atk(int t)const{
  U obs=o|~area;
  return (pc[N]&jump[t])|(pc[P]&pawn[1][t])|(pc[K]&king[t])|((pc[B]|pc[Q])&bishop(t,obs))|((pc[R]|pc[Q])&rook(t,obs));
 }
 bool evade(int t)const{
  int k=fst(pc[K]);
  U inc=extcheck(t,o)&~area;
  bool knight=bool(jump[k]&bit(t))&&bool((jump[t]|(t<8?pawn[0][t]:0))&~area);
  bool slider=bool(queen(k,o)&bit(t))&&bool(queen(t,o)&~area);
  bool pawncheck=bool(pawn[1][t]&bit(k))&&bool(pawn[0][t]&~area);
  if(!knight&&!slider&&!pawncheck)return true;
  U destinations=king[k]&area&~o;
  U occ=o&~bit(k);
  while(destinations){
   int x=pop(destinations);if(extcheck(x,occ)&~area)continue;
   if(!(jump[t]&bit(x)))knight=false;
   if(!(queen(t,occ)&bit(x)))slider=false;
   if(!(pawn[1][t]&bit(x)))pawncheck=false;
   if(!knight&&!slider&&!pawncheck)return true;
  }
  if(knight||pawncheck)return false;
  U free=area&~o;
  while(free){
   int x=pop(free);
   if(queen(k,o|bit(x))&bit(t))continue;
   U candidates=(atk(x)&~pc[K]&~pc[P])|((bit(x)>>8)&pc[P]);
   candidates&=~bit(t);while(candidates){int a=pop(candidates);U o2=(o&~bit(a))|bit(x);if(!(extcheck(k,o2)&~area)&&!(queen(t,o2)&bit(k)))return true;}
  }
  return false;
 }
 U quiet(int a)const{int t=at(a);return (t==P?bit(a+8):attacks(t,a,o|~area))&~o&area;}
 bool operator==(const Board&b)const{return !memcmp(this,&b,sizeof(*this));}
};
struct Hash{size_t operator()(const Board&b)const{
 size_t h=0;for(U z:b.pc)h=(h^(z*0xc99fa188533b9ad1ULL))*0x9e3779b97f4a7c15ull;return h^(h>>23);
}};
#include "candidate.h"
struct Key{
 Board b; U m;
 bool operator==(const Key&q)const{return m==q.m&&b==q.b;}
};
struct H{size_t operator()(const Key& k)const{return Hash{}(k.b)^(k.m*162137390821887ULL);}};
unordered_map<Key,int,H> memo[5];
vector<Key> visited;
bool solved(const Board&b,int d);
int maxShrinks=2;
bool shrink(const Board&b,int t,int rem){
 if(__builtin_popcountll(area)<=21-maxShrinks)return false;
 auto x=area;area^=bit(t);auto c=without(b,t);
 U own=c.o;
 while(own){
   int i=pop(own);U q=c.quiet(i);
   while(q){int j=pop(q);
      auto y=c.move(i,j);
      if(y.safe()&&solved(y,rem)){area=x;return true;}
   }
 }
 area=x;return false;
}
bool hit(const Board&b,int d,int t,bool deep=true){
 if(!((extcheck(t,b.o))&~area))return true;
 int remaining=d-1-bool(b.o&bit(t));
 U opts=b.atk(t);
 while(opts){int a=pop(opts);
  if(b.pc[K]&bit(a)&&!kmove)continue;Board c=b.move(a,t);
  if(c.safe()&&(remaining<=0||!deep||solved(c,remaining)))return true;
 }
 if(remaining<0)return b.evade(t);
 if(remaining==0&&soft(b,t))return true;
 return visited.empty()&&shrink(b,t,remaining+1);
}
bool valid(const Board&b,int d){
 if(!b.safe())return false;
 U u=area&~b.pc[K];
 U priority=u&0x3c00;
 while(priority){int t=pop(priority);if(!hit(b,d,t))return false;}
 u&=~0x3c00;
 while(u){int t=pop(u);if(!hit(b,d,t))return false;}
 return true;
}
bool solved(const Board&b,int d){
 auto &m=memo[d];auto it=m.find(Key{b,area});if(it!=m.end())return it->second>=2;
 if(!valid(b,d)){m[Key{b,area}]=0;return false;}
 U men=b.o&~b.pc[P];if(!kmove)men&=~b.pc[K];
 while(men){int a=pop(men);U dest=b.quiet(a);
 while(dest){int t=pop(dest);Board c=b.move(a,t);auto it=m.find(Key{c,area});if(it!=m.end()?it->second>0:valid(c,d)){m[Key{b,area}]=2+a*64+t;m[Key{c,area}]=2+t*64+a;return true;}}}
 m[Key{b,area}]=1;return false;
}
void dump(const Board&b,int d,int level){
 cout<<b.str()<<" n="<<d<<" solv "<<solved(b,d)<<" errors: ";
 U u=area&~b.pc[K];List bad;
 while(u){int t=pop(u);if(!hit(b,d,t)){cout<<name(t)<<" ";bad.push_back(t);}}
 cout<<endl;
 if(level>0)for(int t:bad){
  U opts=b.atk(t);while(opts){
   int a=pop(opts);auto c=b.move(a,t);
   if(c.safe()&&d>1){cout<<name(a)<<name(t)<<" => ";dump(c,d-1-bool(b.o&bit(t)),level-1);}
  }
 }
}


bool oktrial(const Board&b){
 if(!valid(b,1))return false;
 U men=b.o&~b.pc[P];if(!kmove)men&=~b.pc[K];
 while(men){int a=pop(men);U dest=b.quiet(a);
 while(dest){int t=pop(dest);Board c=b.move(a,t);if(valid(c,1))return true;}}
 return false;
}
bool deeper(Board const&b){
 if(find(visited.begin(),visited.end(),Key{b,area})!=visited.end())return true;
 if(visited.size()>=2)return false;
 visited.push_back(Key{b,area});
 U own=b.o;
 while(own){
   int i=pop(own);U q=b.quiet(i);
   while(q){int j=pop(q);
      auto y=b.move(i,j);
      if(y.safe()&&oktrial(y)){visited.pop_back();return true;}
   }
 }
 visited.pop_back();return false;
}
