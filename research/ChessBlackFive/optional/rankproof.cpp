#include "fixed.hpp"

// All indices are rank-reflected: 0 = a8 and 31 = h5.
// The masks overapproximate the possible locations of optional attackers.
// Reset the cache before using a different set of source masks.
void sources(U p=0,U n=0,U b=0,U r=0){
 ghostP=p; ghostN=n; ghostB=b; ghostR=r; ghostL=b|r;
 fill(Known::cache.begin(),Known::cache.end(),Known::Stored{});
}
void require(bool ok){ if(!ok){cerr<<"verification failed"<<endl;exit(1);} }
string square(int t){string s="a8";s[0]+=t%8;s[1]-=t/8;return s;}
string name(Foe w){return string(1,"PNBRQK"[w.k])+square(w.t);}
constexpr U fifth=0xff000000, mid=0x7e000000, open=fifth|0x00c30000;

// After a quiet move, check that the resulting local board has a
// four-entry strategy even with the indicated optional attackers.
void holds(const Home&b,int i,int j){
 require((b.o&bit(i))&&(b.quiet(i)&bit(j)));
 require(Known::keep(b.go(i,j),4));
}
// Verify one prescribed response to each additional first arrival. Only
// non-pawn attackers occur here, so no White pawn is on rank 5. This
// makes a Black double step free of en passant rights.
void reply(const Home&b,Foe w,int i,int j){
 require(!(b.o&w.where())&&(b.o&bit(i))&&w.k!=P);
 if(w.t==j){
  require(w.k!=K&&(b.from(j)&bit(i)));
  require(Known::keep(b.go(i,j),4));
 }else{
  if(i==14&&j==30){
   require((b.pc[P]&bit(i))&&!((b.o|w.where())&(bit(22)|bit(30))));
  }else require(b.quiet(i,w.where())&bit(j));
  require(Fixed::afterMove(b.go(i,j),w,4));
 }
}
// The recapture ...hxg6 opens the h-file. For every next arrival,
// first try the usual test, then allow an explicit third-turn response
// retaining a tracked attacker with three entries still to come.
void afterHxg6(const Home&b){
 require(one(b));
 U targets=core&~b.pc[K];
 while(targets){
  int t=pop(targets);
  if(Known::block(b,4,t))continue;
  require(inbound(b,{},t,[&](Foe w){
   return Fixed::respond(b.remove(t),w,{},3);
  }));
 }
}
int main(){
 init();core=0xffffffff;
 Home b(start);
 for(auto [i,j]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{3,11},{6,21}}){
  require((b.o&bit(i))&&(b.quiet(i)&bit(j)));
  b=b.go(i,j); require(b.safe());
 }
 Home c=b.go(0,2);
 require((b.quiet(0)&bit(2))&&(c.quiet(2)&bit(0))&&c.go(2,0)==b);
 require(!(open&(b.o|c.o)));

 // Tag every arrival certified in each phase. A source at a square
 // denotes any matching real attacker there, whether present or absent.
 set<string> certified;
 auto record=[&](int k,U mask){
  while(mask)certified.insert(name(Foe(pop(mask),k)));
 };
 sources(fifth,bit(31),mid,open);
 holds(b,0,2);holds(c,2,0);
 record(P,fifth);record(R,open);record(B,mid);record(Q,mid);record(N,bit(31));
 sources(0,bit(24));
 holds(b,7,6);holds(c,2,0);
 record(N,bit(24));
 sources(0,0,bit(24),bit(24));
 holds(b,0,2);holds(c,7,6);
 record(B,bit(24));record(Q,bit(24));
 sources(0,0,bit(16),bit(16));
 holds(b,7,6);holds(c,2,0);
 record(B,bit(16));record(Q,bit(16));
 cout<<"Optional attackers in both phases: "<<certified.size()<<endl;
 sources();
 auto verify=[&](Foe w,int i,int j,int x,int y){
  reply(b,w,i,j);reply(c,w,x,y);
  certified.insert(name(w));
  cout<<name(w)<<" "<<square(i)<<square(j)<<" "<<square(x)<<square(y)<<endl;
 };
 for(int k:{N,B,Q})verify(Foe(17,k),10,17,8,17);
 for(int k:{B,Q})verify(Foe(23,k),0,2,14,30);
 verify(Foe(25,K),14,30,14,30);
 verify(Foe(30,K),0,2,2,0);
 for(int t:{16,25,27})verify(Foe(t,N),14,30,14,30);
 verify(Foe(26,N),7,6,2,0);
 verify(Foe(29,N),8,16,14,30);

 // A noncapturing arrival on g6 can be taken by the h7-pawn.
 // Verify both endpoints of the rook shuttle after this capture.
 require((b.from(22)&c.from(22)&bit(15))&&(b.pc[P]&c.pc[P]&bit(15)));
 auto x=b.go(15,22),y=c.go(15,22);
 require((x.quiet(0)&bit(2))&&(y.quiet(2)&bit(0)));
 require(x.go(0,2)==y&&y.go(2,0)==x);
 afterHxg6(x);afterHxg6(y);
 for(int k:{N,B,Q})record(k,bit(22));
 cout<<"Ng6 Bg6 Qg6 h7g6 in both phases"<<endl;

 // Report the coverage against an overapproximation of first arrivals.
 for(auto q:{b,c}){
  set<string> candidates;
  U squares=core&~q.o;
  while(squares)inbound(q,{},pop(squares),[&](Foe w){
   bool attacksF7=w.reach(q.o)&bit(13);
   require(certified.count(name(w))==(!attacksF7||w.t==22));
   candidates.insert(name(w));return true;
  });
  for(auto s:certified)require(candidates.count(s));
  cout<<"First noncapture targets by type, covered "<<certified.size()
      <<" of "<<candidates.size()<<". Remaining";
  for(auto s:candidates)if(!certified.count(s))cout<<" "<<s;
  cout<<endl;
 }
}
