#include "watch16.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 init();int id,d,n;
 int dep=argc>1?atoi(argv[1]):2;
 Watch::effort=argc>2?atoll(argv[2]):8000000;
 while(cin>>id>>d>>n){
   Board p;
   cin>>p.side[0]>>p.side[1];for(U &k:p.pc)cin>>k;
   cin>>p.ep>>p.rights;
   if(p.side[0]&~half||p.ep!=-1)abort();
   Home b(p);White w;w.s=0;w.quota=n;
   Watch::Outside v;
   U o=p.side[1];
   while(o){
     int i=pop(o),k=0;while(!(p.pc[k]&bit(i)))++k;
     Foe f(i,k);
     if(i<32)w=w.add(f,false);
     else{
       w.s+=unit(f);
       if(unit(f)||k==P&&i%8==1)v=v.add(f);
     }
   }
   if(!Watch::valid(w,v))abort();
   Watch::mem.clear();
   bool ok=Watch::reply(b,w,v,d,dep,false);
   cout<<"case "<<id<<" "<<d<<" "<<n<<" exact "<<v.n<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?Watch::rootFrom:-1)<<" "<<(ok?Watch::rootTo:-1)<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 }
}
