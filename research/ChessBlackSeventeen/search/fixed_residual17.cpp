#include "phase17.hpp"
using namespace B7Event;
// Input identical to residual17. Restrict root to supplied choices; a
// PASS still requires the entire observed recursive phase certificate.
int main(int argc,char**argv){
 if(argc<5||argc%2!=1)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 int id,stage,t,k,root,d,q;
 while(cin>>id>>stage>>t>>k>>root>>d>>q){
  Board p;cin>>p.side[0]>>p.side[1];for(U &u:p.pc)cin>>u;cin>>p.ep>>p.rights;Home b(p);White w;w.s=0;w.quota=q;Watch::Outside v;U all=p.side[1];while(all){int i=pop(all),j=0;while(!(p.pc[j]&bit(i)))++j;if(i<32)w=w.add({i,j},false);else{w.s+=unit({i,j});if(unit({i,j})||j==P&&i%8==1)v=v.add({i,j});}}
  if(!Watch::valid(w,v)||p.ep>=0||p.side[0]&~half)abort();bool yes=false;int f=-1,to=-1;
  for(int m=3;m<argc;m+=2){
    f=atoi(argv[m]);to=atoi(argv[m+1]);White nw=w;
    if(f<0||f>=32||to<0||to>=32||b.at(f)<0)continue;
    int j=0;while(j<w.n&&w.a[j].t!=to)++j;
    if(j<w.n){if(w.a[j].k==K||!(b.from(to,w.o)&bit(f)))continue;nw=w.drop(j);}
    else if(!(b.quiet(f,w.o)&bit(to)))continue;
    if(!Watch::phase(b.go(f,to),nw,v,d,dep-1))continue;
    yes=true;break;
  }
  cout<<"case "<<id<<" "<<stage<<" "<<t<<" "<<k<<" "<<root<<" "<<d<<" "<<q<<" NEW "<<(yes?"PASS":"OPEN")<<" "<<(yes?f:-1)<<" "<<(yes?to:-1)<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 }
}
