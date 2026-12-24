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
 template<class G> bool checks(const BB* direct,BB reveal,G visit)const {
  constexpr int mode=0,c=1;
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
    if(!(reveal&bit(i))&&j>=8)tgt&=direct[P]|(ep>=0?bit(ep):0);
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
    if(!(reveal&bit(i)))tgt&=direct[t];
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
