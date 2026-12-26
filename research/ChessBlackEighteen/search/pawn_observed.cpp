#include "watch18.hpp"
using namespace Arrive;
// id index d q followed by actual bitboards and ep/rights. Mode 0
// observes all pawns, and knows there are no other exterior pawns;
// mode 1 retains the traditional unlimited unobserved-pawn model but
// includes selected known pawns; mode 2 uses original b-file pawn only.
int main(int argc,char**argv){
 if(argc<4||argc%2!=0)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);int mode=atoi(argv[3]);
 int id,index,d,q;
 while(cin>>id>>index>>d>>q){
   Board p;cin>>p.side[0]>>p.side[1];for(U &u:p.pc)cin>>u;cin>>p.ep>>p.rights;
   if(p.ep>=0||p.side[0]&~half)abort();
   Home b(p);White w;w.s=0;w.quota=q;Watch::Outside v;v.unknownPawns=mode==0?0:-1;
   U o=p.side[1];while(o){int i=pop(o),k=0;while(!(p.pc[k]&bit(i)))++k;
    if(i<32)w=w.add({i,k},false);
    else{w.s+=unit({i,k});if(unit({i,k})||k==P&&(mode<=1||i%8==1))v=v.add({i,k});}
   }
   if(!Watch::valid(w,v))abort();
   bool ok=false;int f=-1,t=-1;Watch::mem.clear();auto start=Watch::cuts;
   if(argc==4){ok=Watch::reply(b,w,v,d,dep,false);if(ok){f=Watch::rootFrom;t=Watch::rootTo;}}
   else for(int i=4;i<argc;i+=2){
    f=atoi(argv[i]);t=atoi(argv[i+1]);White nw=w;
    if(f<0||f>=32||t<0||t>=32||b.at(f)<0)continue;
    int j=0;while(j<w.n&&w.a[j].t!=t)++j;
    if(j<w.n){if(w.a[j].k==K||!(b.from(t,w.o)&bit(f)))continue;nw=w.drop(j);}
    else if(!(b.quiet(f,w.o)&bit(t)))continue;
    if(Watch::phase(b.go(f,t),nw,v,d,dep-1)){ok=true;break;}
   }
   cout<<"exact "<<id<<" "<<index<<" "<<d<<" "<<q<<" "<<v.n<<" "<<v.unknownPawns<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?f:-1)<<" "<<(ok?t:-1)<<" cuts "<<Watch::cuts-start<<" @"<<clock()*1e-6<<endl;
 }
}
