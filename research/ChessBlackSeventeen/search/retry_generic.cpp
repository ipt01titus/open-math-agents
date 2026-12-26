#include "phase17.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=2)return 2;init();Watch::effort=atoll(argv[1]);int id,j,t,k,root,d,q;
 while(cin>>id>>j>>t>>k>>root>>d>>q){Board p;cin>>p.side[0]>>p.side[1];for(U &u:p.pc)cin>>u;cin>>p.ep>>p.rights;Home b(p);White w;w.s=0;w.quota=q;U a=p.side[1];while(a){int i=pop(a),x=0;while(!(p.pc[x]&bit(i)))++x;if(i<32)w=w.add({i,x},false);else w.s+=unit({i,x});}
  Watch::mem.clear();auto old=Watch::cuts;bool ok=Watch::generic(b,w,d);cout<<"retry "<<id<<" "<<j<<" "<<t<<" "<<k<<" "<<d<<" "<<q<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts-old<<" @"<<clock()*1e-6<<endl;
 }
}
