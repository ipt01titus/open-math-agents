#include "phase16.hpp"
using namespace B7Event;
struct Result{bool pass;int f,t;long cuts;};
int main(int argc,char**argv){
 // Read records emitted by early_plan (without the fixture tag).
 if(argc!=4)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);int gen=atoi(argv[3]);map<array<U,18>,Result>results;
 int id,stage,t,k,root,d,q;
 while(cin>>id>>stage>>t>>k>>root>>d>>q){Board p;cin>>p.side[0]>>p.side[1];for(U &u:p.pc)cin>>u;cin>>p.ep>>p.rights;Home b(p);White w;w.s=0;w.quota=q;Watch::Outside v;U all=p.side[1];while(all){int i=pop(all),j=0;while(!(p.pc[j]&bit(i)))++j;if(i<32)w=w.add({i,j},false);else{w.s+=unit({i,j});if(unit({i,j})||j==P&&i%8==1)v=v.add({i,j});}}
  if(!Watch::valid(w,v)||p.ep>=0||p.side[0]&~half)abort();
  auto key=Watch::key(b,w,d,v,dep).a;auto hit=results.find(key);bool same=hit!=results.end();Result r;
  if(!same){Watch::mem.clear();auto old=Watch::cuts;bool ok=Watch::reply(b,w,v,d,dep,gen);r={ok,ok?Watch::rootFrom:-1,ok?Watch::rootTo:-1,Watch::cuts-old};results[key]=r;}else r=hit->second;
  // If gen=1, a generic proof may not write a root coordinate: use
  // gen=0 for positive explicit witnesses intended for auditing.
  cout<<"case "<<id<<" "<<stage<<" "<<t<<" "<<k<<" "<<root<<" "<<d<<" "<<q<<" "<<(same?"REF":"NEW")<<" "<<(r.pass?"PASS":"OPEN")<<" "<<r.f<<" "<<r.t<<" cuts "<<r.cuts<<" @"<<clock()*1e-6<<endl;
 }
}
