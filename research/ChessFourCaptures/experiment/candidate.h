struct Foe{
 int t,k;
 Foe(int square=-1,int kind=0):t(square),k(kind){}
 U where()const{return t==-1?0:bit(t);}
 U atk(U occ)const{return t==-1?0:k==P?pawn[1][t]:attacks(k,t,occ);}
};
U vacant=0;
struct Pair{
 Foe x,y;
 Pair(Foe a={},Foe b={}):x(a),y(b){}
 U spots()const{return x.where()|y.where();}
 bool safe(Board const&b)const{
  U occ=b.o|spots();int k=fst(b.pc[K]);return !(extcheck(k,occ)&~(area|vacant))&&!((x.atk(occ)|y.atk(occ))&bit(k));
 }
 bool take(Board const&b)const{
   if(canTake(b,x,y))return true;
   return canTake(b,y,x);
 }
 bool canTake(Board const&b,Foe a,Foe w)const{
   if(a.t<0||a.k==K)return false;
   int t=a.t;Board p=b;p.o|=w.where();
   U caps=p.atk(t);
   while(caps){int s=pop(caps);if(Pair(w).safe(b.move(s,t)))return true;}
   return false;
 }
 bool survives(Board const&b)const{
  if(safe(b)||take(b))return true;
  Board p=b;p.o|=spots();
  U sources=b.o;
  while(sources){int a=pop(sources);U q=p.quiet(a);while(q){int x=pop(q);if(safe(b.move(a,x)))return true;}}
  return false;
 }
};
Board without(Board b,int t){for(U& x:b.pc)x&=~bit(t);b.o&=~bit(t);return b;}
template<class Fn>
bool inbound(Board const&b,U extra,int t,Fn f){
 U occ=b.o|extra;bool cap=b.o&bit(t);
 if(jump[t]&~area&&!f(Foe(t,N)))return false;
 if(t<8&&(!cap?(bit(t+8)&~area):(pawn[0][t]&~area)))for(int j=N;j<=Q;j++)if(!f(Foe(t,j)))return false;
 bool r=rook(t,occ)&~area, l=bishop(t,occ)&~area;
 if((r||l)&&!f(Foe(t,Q)))return false;
 if(l&&!f(Foe(t,B)))return false;
 if(r&&!f(Foe(t,R)))return false;
 if(t>=8&&(!cap?(bit(t+8)&~area):(pawn[0][t]&~area))&&!f(Foe(t,P)))return false;
 Board p=b;p.o=occ;
 if((king[t]&~area)&&!p.atk(t)&&!f(Foe(t,K)))return false;
 return true;
}
bool solved(const Board&b,int d);
bool valid(const Board&b,int d);
bool plain(Board const&b){
 if(!b.safe())return false;
 U u=area&~b.pc[K];
 while(u){
  int t=pop(u);if(!(extcheck(t,b.o)&~area))continue;
  if((b.o&bit(t))&&b.evade(t))continue;
  U opts=b.atk(t);bool ok=false;
  while(opts){int a=pop(opts);if(b.move(a,t).safe()){ok=true;break;}}
  if(!ok)return false;
 }
 return true;
}
bool plainReturn(Board const&b){
 U own=b.o;
 while(own){int a=pop(own);U q=b.quiet(a);while(q){
  int x=pop(q);auto c=b.move(a,x);
  if(!plain(c))continue;
  if(!(b.pc[P]&bit(a))&&plain(b))return true;
  U u=c.o&~c.pc[P];while(u){int i=pop(u);U d=c.quiet(i);while(d){int j=pop(d);if(plain(c.move(i,j)))return true;}}
 }}
 return false;
}
bool postOne(Board const&b,Foe w,bool needReturn=true, U justLeft=0);
bool deeper(Board const&b);
bool postBody(Board const&b,Foe w,U justLeft=0){
 U u=area&~b.pc[K]&~w.where();
 while(u){
  int t=pop(u);bool cap=b.o&bit(t);
  if(!inbound(b,w.where(),t,[&](Foe x){
    auto c=without(b,t);Pair p(w,x);
    return cap?p.survives(c):p.take(c);
  }))return false;
 }
 auto land=[&](int t,int k){
  auto c=without(b,t);bool cap=b.o&bit(t);
  if(k==P&&t<8){for(int j=N;j<=Q;j++){Pair p(Foe(t,j));if(cap?!p.survives(c):!p.take(c))return false;}return true;}
  Pair p(Foe(t,k)); 
  vacant=justLeft;
  bool ok=cap?p.survives(c):p.take(c);
  vacant=0;
  return ok;
 };
 U possible=w.atk(b.o)&area;
 if(w.k==P)possible=(possible&b.o)|(bit(w.t-8)&~b.o&area);
 while(possible){
  int t=pop(possible);
  if((w.k==K)&&b.atk(t))continue;
  if(!land(t,w.k))return false;
 }
 if(((w.k!=P?w.atk(b.o):bit(w.t-8))&~area)&&!plainReturn(b)&&!deeper(b))return false;
 return true;
}
bool postOne(Board const&b,Foe w,bool needReturn,U justLeft){
 Pair p(w);
 if(!p.safe(b)||!postBody(b,w,p.take(b)?justLeft:0))return false;
 if(!needReturn||p.take(b))return true;
 U own=b.o&~b.pc[P];Board v=b;v.o|=w.where();
 while(own){int a=pop(own);U q=v.quiet(a);while(q){int t=pop(q);auto c=b.move(a,t);if(postOne(c,w,false))return true;}}
 return false;
}
U guards(Board const&b,Foe w){
 Pair p(w);if(!p.safe(b))return 0;
 U avail=0,own=b.o&~b.pc[K];
 while(own){
  int i=pop(own);auto c=without(b,i);if(!p.safe(c))continue;
  U to=attacks(b.at(i),i,b.o|w.where());
  avail|=to&0xffffffffull&~area;
 }
 return avail;
}
bool strong(Board const&b,Foe w){
 Pair p(w);if(!p.safe(b))return false;
 U own=b.o;
 Board v=b;v.o|=w.where();
 U g=guards(b,w);
 while(own){int a=pop(own);U q=v.quiet(a);while(q){
  int x=pop(q);auto c=b.move(a,x);
  U keep=g&guards(c,w);
  if(!keep)continue;
  U old=area;area|=keep;
  if(!postBody(c,w)){area=old;continue;}
  if(p.take(c)){area=old;return true;}
  U men=c.o&~c.pc[P];Board cv=c;cv.o|=w.where();
  bool pass=false;
  while(men){int i=pop(men);U d=cv.quiet(i)&old;
   while(d){
    int j=pop(d);auto e=c.move(i,j);
    area=old;
    bool ok=(guards(e,w)&keep)==keep;
    area|=keep;
    if(ok&&postBody(e,w)){pass=true;break;}
   }
   if(pass)break;
  }
  area=old;
  if(pass)return true;
 }}
 return false;
}

bool responseOne(Board const&b,Foe w){
 Pair p(w);
 if(p.take(b))return true;
 U source=(w.t>=8&&w.k!=P)?attacks(w.k,w.t,b.o)&~area:0;
 if(source&(source-1))source=0;
 U own=b.o;Board v=b;v.o|=w.where();
 while(own){int a=pop(own);U q=v.quiet(a);while(q){int t=pop(q);auto c=b.move(a,t);if(postOne(c,w,true,source))return true;}}
 return strong(b,w);
}
bool soft(const Board &b,int t){
 return inbound(b,0,t,[&](Foe w){return responseOne(without(b,t),w);});
}
