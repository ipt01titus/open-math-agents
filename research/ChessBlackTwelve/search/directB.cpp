#define LATE_OMITTED
#include "arriveB.hpp"
using namespace Arrive;
// Two explicit rook phases, with a chosen capture or a square omitted.
// Score is uniform over all allowed first arrivals (full exterior supply).
int main(int argc,char**argv){
 if(argc<4||argc>5)return 2;
 init();int t=atoi(argv[1]),i=atoi(argv[2]),n=atoi(argv[3]);
 if(t<0||t>=32||i>=32||n<0||n>4)return 2;
 for(int p:{0,1}){
    Home b=setup(p);
    if(b.at(t)==K)return 2;
    if(i>=0){
      if(!(b.from(t)&bit(i)))return 2;
      b=b.go(i,t);
    }else{
      if(b.o&bit(t)||t<8)return 2;
      core=half^bit(t);
      if(i==-2){if(!(b.quiet(14)&bit(22)))return 2;b=b.go(14,22);}
    }
    int u=p?1:0,v=p?0:1;
    if(b.at(u)!=R||!(b.quiet(u)&bit(v))||!(b.go(u,v).quiet(v)&bit(u)))return 2;
    White z;z.quota=n;int k=argc==5?atoi(argv[4]):-1;if(k>=0){if(i<0||k>Q)return 2;z.s-=unit(Foe(t,k));}
    bool ok=z.phase(b,5);
    cout<<t<<" "<<i<<" "<<p<<" "<<k<<" 5/"<<n<<" "<<(ok?"PASS":"OPEN")<<endl;
    if(!ok)return 1;
    core=half;
 }
}
