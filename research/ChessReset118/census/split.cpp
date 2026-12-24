#include <bits/stdc++.h>
using namespace std;
using BB=uint64_t;
enum {P,N,B,R,Q,K};
constexpr BB bit(int i){return BB(1)<<i;}
inline int pop(BB &b){int i=__builtin_ctzll(b);b&=b-1;return i;}
BB jump[64],king[64],pawn[2][64],ray[8][64],alignR[64],alignB[64];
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
template<int D> inline BB slide(int i,BB obs){
 BB r=ray[D][i], blockers=r&obs;
 if(!blockers)return r;
 int j = (D<3 || D==4)?__builtin_ctzll(blockers):63-__builtin_clzll(blockers);
 return r^ray[D][j];
}
inline BB bishop(int i,BB obs){return slide<0>(i,obs)|slide<2>(i,obs)|slide<5>(i,obs)|slide<7>(i,obs);}
inline BB rook(int i,BB obs){return slide<1>(i,obs)|slide<3>(i,obs)|slide<4>(i,obs)|slide<6>(i,obs);}
struct M {
 int a,b,t,u;
 string uci() const {string s;for(int x:{a,b}){s+=char('a'+x%8);s+=char('1'+x/8);}if(t!=u)s+="pnbrqk"[u];return s;}
};
struct Board{
 BB side[2],pc[6];
 int ep,rights;
 BB all()const{return side[0]|side[1];}
 bool attacked(int i,int e)const{
  BB o=side[e],r=(pc[R]|pc[Q])&o&alignR[i],b=(pc[B]|pc[Q])&o&alignB[i];
  return o&((pc[N]&jump[i])|(pc[K]&king[i])|(pc[P]&pawn[!e][i])) ||
   (r&&r&rook(i,all())) || (b&&b&bishop(i,all()));
 }
 bool checked(int c)const{return attacked(__builtin_ctzll(side[c]&pc[K]),!c);}
 static int castleMask(int a){return a==0?1:a==7?2:a==4?3:a==56?4:a==63?8:a==60?12:0;}
 bool zero(int c,M m)const{return m.t==P||(bit(m.b)&side[!c]);}
 Board moved(int c,M m)const{
  Board a=*this;a.ep=-1;a.rights&=~(castleMask(m.a)|castleMask(m.b));
  BB victim=bit(m.b)&side[!c];
  if(m.t==P){
   if(m.b==ep)victim=bit(m.b^8);
   if(abs(m.b-m.a)==16)a.ep=m.b^8;
  }
  a.side[c]^=bit(m.a)|bit(m.b);
  a.side[!c]^=victim;
  for(BB& k:a.pc)k&=~victim;
  a.pc[m.t]^=bit(m.a);a.pc[m.u]|=bit(m.b);
  if(m.t==K&&abs(m.a-m.b)==2){
    BB rookmask=bit(m.a+(m.b<m.a?-4:3))|bit((m.a+m.b)/2);
    a.side[c]^=rookmask;a.pc[R]^=rookmask;
  }
  return a;
 }
 // mode 0 = all, 1 = zeroing only, 2 = quiet only. Stop when callback returns true.
 template<int mode,class G> bool each(int c,G visit)const {
  BB o=side[c],e=side[!c],occ=o|e,mask=mode==1?e:mode==2?~occ:~o;
  if(mode!=2){
   BB pawns=o&pc[P],possible=e|(ep>=0?bit(ep):0);
   while(pawns){
    int i=pop(pawns),step=c?-8:8,j=i+step;
    BB tgt=pawn[c][i]&possible;
    if(!(bit(j)&occ)){
     tgt|=bit(j);
     if(i/8==(c?6:1)&&!(bit(j+step)&occ))tgt|=bit(j+step);
    }
    while(tgt){
     int k=pop(tgt);
     if(k<8||k>=56){for(int u=Q;u>=N;u--)if(visit(M{i,k,P,u}))return true;}
     else if(visit(M{i,k,P,P}))return true;
    }
   }
  }
  for(int t=N;t<=K;t++){
   BB men=o&pc[t];
   while(men){
    int i=pop(men);
    BB tgt=(t==N?jump[i]:t==K?king[i]:(t!=R?bishop(i,occ):0)|(t!=B?rook(i,occ):0))&mask;
    while(tgt)if(visit(M{i,pop(tgt),t,t}))return true;
   }
  }
  if(mode!=1){
   int i=c?60:4,flags=(rights>>(2*c))&3;
   if(flags&&!attacked(i,!c)){
    if(flags&1&&!(occ&(bit(i-1)|bit(i-2)|bit(i-3)))&&!attacked(i-1,!c)&&!attacked(i-2,!c)&&visit(M{i,i-2,K,K}))return true;
    if(flags&2&&!(occ&(bit(i+1)|bit(i+2)))&&!attacked(i+1,!c)&&!attacked(i+2,!c)&&visit(M{i,i+2,K,K}))return true;
   }
  }
  return false;
 }
};
Board start{{65535,65535ULL<<48},{0xff00000000ff00ULL,0x4200000000000042ULL,0x2400000000000024ULL,0x8100000000000081ULL,0x800000000000008ULL,0x1000000000000010ULL},-1,15};
uint64_t perft(Board p,int c,int d){if(!d)return 1;uint64_t n=0;p.each<0>(c,[&](M m){auto q=p.moved(c,m);if(!q.checked(c))n+=perft(q,!c,d-1);return false;});return n;}
uint64_t an, dn, tries,hits,leaves;vector<M> path;
struct Entry {Board b; int left;};
const int sizeTT=1<<21;
vector<Entry> tt;
uint32_t slot(const Board& p) {
 BB v=0x9e3779b97f4a7c15ULL;
 for(BB b:p.side)v=(v^b)*0x9e3779b97f4a7c15ULL;
 for(BB b:p.pc)v=(v^b)*0x9e3779b97f4a7c15ULL;
 return (v>>43);
}
bool equal(const Board& a,const Board& b){
 return a.side[0]==b.side[0]&&a.side[1]==b.side[1]&&a.ep==b.ep&&a.rights==b.rights&&
   std::equal(a.pc,a.pc+6,b.pc);
}
bool ttOn=true;
bool strictMate=true;
int priority(M m,int c,const Board&p){
 int a=m.a^(c?56:0),b=m.b^(c?56:0);
 if(p.side[!c]&bit(m.b))return -10;
 if(m.t!=P)return 40;
 if(a/8==1&&b/8==2)return string("edchbagf").find('a'+(a%8));
 if(a/8==1)return 14;
 return 10;
}
bool defend(const Board&p,int c,int left);
bool attack(const Board&p,int c,int left){
 ++an;
 Entry *cache=nullptr;
 if(ttOn){
  cache=&tt[slot(p)];
  if (cache->left>=left&&equal(p,cache->b)){ ++hits; return true; }
 }
 auto v=[&](M m){
  auto q=p.moved(c,m); if(q.checked(c))return false;
  if(left==1&&p.zero(c,m)){
   ++leaves;
   return q.checked(!c)&&!q.each<0>(!c,[&](M r){return !q.moved(!c,r).checked(!c);});
  }
  bool ok=defend(q,!c,left-p.zero(c,m));
  if(!ok)path.push_back(m);
  return !ok;
 };
 bool ok=!(left==1&&!strictMate?p.each<2>(c,v):p.each<0>(c,v));
 if(ok&&ttOn)*cache={p,left};
 return ok;
}
bool defend(const Board&p,int c,int left){
 ++dn;
 if(left==1){
  if(p.each<1>(c,[&](M m){return !p.moved(c,m).checked(c);}))return true;
 }else{
  pair<int,M> ms[256];int n=0;
  p.each<1>(c,[&](M m){ms[n++]={priority(m,c,p),m};return false;});
  for(int j=0;j<n;j++){
   int k=j;for(int x=j+1;x<n;x++) if(ms[x].first<ms[k].first)k=x;
   swap(ms[j],ms[k]);M m=ms[j].second;
   auto q=p.moved(c,m);if(q.checked(c))continue;
   tries++;if(attack(q,!c,left-1))return true;
  }
 }
 // Can also finish if stalemated.
 if(!p.checked(c)&&!p.each<0>(c,[&](M m){return !p.moved(c,m).checked(c);}))return true;
 path.clear();return false;
}
int main(int argc,char**argv){
 init();
 if(argc==1){for(int d=1;d<=5;d++)cout<<d<<" "<<perft(start,0,d)<<endl;return 0;}
 if(string(argv[1])=="list"){
  for(string line;getline(cin,line);){
   Board p=start;int c=0;istringstream ss(line);
   for(string s;ss>>s;){
    Board q;bool found=p.each<0>(c,[&](M m){if(m.uci()!=s)return false;q=p.moved(c,m);return !q.checked(c);});assert(found);p=q;c=!c;
   }
   cout<<p.checked(c);
   p.each<0>(c,[&](M m){if(!p.moved(c,m).checked(c))cout<<" "<<m.uci()<<p.zero(c,m);return false;});cout<<"\n";
  }
  return 0;
 }
 ttOn=!getenv("NO_TT");
 strictMate=!getenv("ALLOW_FINAL_MATE");
 cout<<"strictMate="<<strictMate<<" TT="<<ttOn<<endl;
 if(ttOn)tt.resize(sizeTT);
 for(int z=atoi(argv[1]);z<=atoi(argv[2]);z++)for(int d=0;d<2;d++){
  if(argc==4&&d==0)continue;
  if(getenv("SIDE")&&d!=atoi(getenv("SIDE")))continue;
  if(ttOn)fill(tt.begin(),tt.end(),Entry{});
  hits=leaves=an=dn=tries=0;path.clear();double t=clock();
  bool ok=false;
  if(argc==4){
   bool found=start.each<0>(0,[&](M m){
    if(m.uci()!=argv[3])return false;
    ok=defend(start.moved(0,m),1,z-start.zero(0,m));return true;
   });
   assert(found);cout<<argv[3]<<" ";
  }else ok=d?attack(start,0,z):defend(start,0,z);
  cout<<z<<" "<<(d?"black":"white")<<" "<<ok<<" attacks="<<an<<" defenses="<<dn<<" attempts="<<tries<<" cached="<<hits<<" lastChecks="<<leaves<<" cpu="<<(clock()-t)/CLOCKS_PER_SEC;
  if(!ok){reverse(path.begin(),path.end());for(M m:path)cout<<" "<<m.uci();}
  cout<<endl;
 }
}
