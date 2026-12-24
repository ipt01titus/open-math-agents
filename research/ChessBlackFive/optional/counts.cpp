#include "fixed.hpp"
int main(){init();core=0xffffffff;
 Home b(start);
 for(auto [i,j]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{3,11},{6,21}})b=b.go(i,j);
 for(auto q:{b,b.go(0,2)}){
  int n=0,caps=0;U u=core&~q.pc[K];
  while(u){
   int t=pop(u);inbound(q,{},t,[&](Foe w){n++;if(q.o&bit(t)){caps++;cout<<"PNBRQK"[w.k]<<"x"<<char(97+t%8)<<char(56-t/8)<<" ";}return true;});
  }
  cout<<"captures "<<caps<<" total "<<n<<endl;
 }
}
