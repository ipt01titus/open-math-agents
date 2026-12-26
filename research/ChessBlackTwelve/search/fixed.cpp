#define LATE_OMITTED
#include "arrivef.hpp"
using namespace Arrive;
// Check a selected actual reply to the first arrival followed by a
// full local wait policy. The material of a captured first intruder
// can be subtracted only on a recapture.
int main(int argc,char**argv){
 if(argc!=7)return 2;
 init();int t=atoi(argv[1]),i=atoi(argv[2]),n=atoi(argv[3]),p=atoi(argv[4]),k=atoi(argv[5]),kind=atoi(argv[6]);
 if(t<0||t>=32||i>=32||n<0||n>4||p<0||p>1||k< -1||k>Q||kind<0||kind>2)return 2;
 Home b=setup(p);
 if(b.at(t)==K)return 2;
 White z;z.quota=n;
 if(i>=0){
    if(!(b.from(t)&bit(i)))return 2;
    b=b.go(i,t);
    if(k>=0)z.s-=unit(Foe(t,k));
 }else{
    if(b.o&bit(t)||t<8||k!=-1)return 2;
    core=half^bit(t);
    if(i==-2){if(!(b.quiet(14)&bit(22)))return 2;b=b.go(14,22);}
    if(i==-3){if(!(b.quiet(15)&bit(23)))return 2;b=b.go(15,23);}
    if(i==-1||i==-4){
      int a=p?2:0,c=i==-4?1:(p?0:2);
      if(!(b.quiet(a)&bit(c)))return 2;
      b=b.go(a,c);
    }
 }
 U required=core;
 if(!z.safe(b))return 2;
 bool ok=false;
 if(kind==0)ok=z.hold(b,5);
 if(kind==1){
   if(!z.phase(b,5))ok=false;
   else{
     // Prefer a two-state rook shuttle to b8 when possible.
     if(b.at(0)==R&&(b.quiet(0)&bit(1)))ok=z.phase(b.go(0,1),5);
     if(b.at(2)==R&&(b.quiet(2)&bit(1)))ok=z.phase(b.go(2,1),5);
     if(b.at(1)==R&&(b.quiet(1)&bit(0)))ok=z.phase(b.go(1,0),5);
   }
 }
 if(kind==2)ok=z.phase(b,5); // diagnostic, needs an additional wait proof
 if(core!=required)abort();
 cout<<t<<" "<<i<<" "<<n<<" "<<p<<" "<<k<<" "<<kind<<" "<<(ok?"PASS":"OPEN")<<endl;
 return !ok;
}
