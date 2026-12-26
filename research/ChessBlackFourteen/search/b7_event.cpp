#include "b7_event.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=11)return 2;
 init();int first=atoi(argv[1]),op=atoi(argv[2]),u=atoi(argv[3]),x=atoi(argv[4]),
 kind=atoi(argv[5]), lo=atoi(argv[6]),hi=atoi(argv[7]),dep=atoi(argv[8]),tight=atoi(argv[10]);
 Watch::effort=atoll(argv[9]);
 if(tight!=0)return 2;
 State s=event(first,op,u,x);
 if(kind<0){
   bool ok=Watch::generic(s.b,s.w,s.d);
   cout<<"generic "<<first<<" "<<op<<" "<<u<<" "<<x<<" "<<s.d<<" "<<s.w.quota<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
   return !ok;
 }
 int gap=0,n=0;U mask=0;
 for(int q=lo;q<hi;q++){
   Watch::Outside v=s.known;
   if(kind>0){
     if(v.occupied()&bit(q))continue;
     v=v.add(Foe(q,kind));
   }
   if(!Watch::valid(s.w,v))continue;
   if(!v.n)abort();
   cerr<<"start "<<first<<" "<<op<<" "<<u<<" "<<x<<" "<<kind<<" "<<q<<" "<<dep<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(s.b,s.w,v,s.d,dep,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(s.b.o&~Watch::rootWitness.o):-1;
   U to=Watch::rootWitness.o&~s.b.o;
   // A trade outside can only remove an observed defender, and the
   // exterior destination is reconstructed by piece geometry in audit.
   int dest=ok?(to?fst(to):v.a[0].t):-1;
   cout<<"event "<<first<<" "<<op<<" "<<u<<" "<<x<<" "<<kind<<" "<<q<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<dest<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"mask "<<first<<" "<<op<<" "<<u<<" "<<x<<" "<<kind<<" "<<lo<<" "<<hi<<" "<<dep<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
