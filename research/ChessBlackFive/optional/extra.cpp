#include "fixed.hpp"
void require(bool ok){if(!ok){cerr<<"verification failed"<<endl;exit(1);}}
void covers4(const Home&b){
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
// The two boards have individually passed all four-entry branches.
// Their reversible rook move covers arbitrarily many exterior turns.
void pairProof(const Home&b,const Home&c,int to){
 require((b.pc[R]&bit(0))&&(b.quiet(0)&bit(to)));
 require((c.pc[R]&bit(to))&&(c.quiet(to)&bit(0)));
 require(b.go(0,to)==c&&c.go(to,0)==b);
 covers4(b);covers4(c);
}
int main(){
 init();core=0xffffffff;
 Home b(start);
 for(auto [i,j]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{3,11},{6,21}}){
  require((b.o&bit(i))&&(b.quiet(i)&bit(j)));
  b=b.go(i,j); require(b.safe());
 }
 Home c=b.go(0,2);
 require((b.quiet(0)&bit(2))&&(c.quiet(2)&bit(0))&&c.safe()&&c.go(2,0)==b);
 for(auto [i,t]:vector<pair<int,int>>{{10,19},{7,15}}){
  require(b.o&c.o&bit(t));
  require(b.from(t)&c.from(t)&bit(i));
  pairProof(b.go(i,t),c.go(i,t),2);
  cout<<(t==19?"capture on d6, ...cxd6":"capture on h7, ...Rxh7")
      <<", both phases PASS"<<endl;
 }

 // In the a8 phase a White bishop or queen on h5 can be met by
 // ...g6. Black then uses a different reversible rook shuttle.
 ghostL=ghostR=ghostB=bit(31);
 fill(Known::cache.begin(),Known::cache.end(),Known::Stored{});
 require(!(b.o&bit(31))&&(b.pc[P]&bit(14))&&(b.quiet(14)&bit(22)));
 auto v=b.go(14,22);
 pairProof(v,v.go(0,1),1);
 cout<<"Bh5 or Qh5, ...g6, a8 phase PASS"<<endl;
}
