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
// One move earlier than the rook shuttle. Against certain first
// noncaptures on turn five, Black can complete development with Qd7.
int main(){
 init();
 core=0xffffffff;
 Home b(start);
 for(auto [i,j]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{6,21}}){
  require((b.o&bit(i))&&(b.quiet(i)&bit(j)));
  b=b.go(i,j); require(b.safe());
 }
 set<string> certified;
 auto record=[&](int k,U mask){
  while(mask)certified.insert(name(Foe(pop(mask),k)));
 };
 sources(fifth,bit(31),mid,open);
 holds(b,3,11);
 record(P,fifth);record(R,open);record(B,mid);record(Q,mid);record(N,bit(31));
 sources(0,bit(24));
 holds(b,3,11);record(N,bit(24));
 sources(0,0,bit(16),bit(16));
 holds(b,3,11);record(B,bit(16));record(Q,bit(16));
 sources();
 auto answer=[&](Foe w){
  require(!(b.o&w.where())&&(b.quiet(3,w.where())&bit(11)));
  require(Fixed::afterMove(b.go(3,11),w,4));
  record(w.k,w.where());
 };
 for(int k:{N,B,Q})answer(Foe(17,k));
 for(int k:{B,Q})answer(Foe(23,k));
 for(int t:{25,30})answer(Foe(t,K));
 for(int t:{25,26})answer(Foe(t,N));
 set<string> candidates;
 U u=core&~b.o;
 while(u)inbound(b,{},pop(u),[&](Foe w){
  candidates.insert(name(w));return true;
 });
 for(auto s:certified)require(candidates.count(s));
 cout<<"Turn 5 noncaptures after Nf6, Qd7 against "<<certified.size()
     <<" of "<<candidates.size()<<". Remaining";
 for(auto s:candidates)if(!certified.count(s))cout<<" "<<s;
 cout<<endl;
}
