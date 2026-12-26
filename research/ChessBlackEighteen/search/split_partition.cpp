#include "phase17.hpp"
using namespace B7Event;

struct Leaf {int k,s;int f,t;};
vector<Leaf> proof;
bool split_proof(const State&v,const Watch::Outside&known,int dep,int clsnum,U mask){
 int s=v.w.s-known.stock();
 const int typ[5]={N,R,B,B,Q};
 int k=typ[clsnum];
 int unitcode=clsnum==0?1:clsnum==1?4:clsnum==2?16:clsnum==3?32:64;
 if(!Watch::count(s,unitcode))return false;
 U opts=mask&~half&~known.occupied()&~known.deny[clsnum];
 if(k==B){U v=opts;while(v){int i=pop(v);if(color(i)!=clsnum-2)opts^=bit(i);}}
 if(!opts)return false;
 Watch::Outside no=known;U vopts=opts;
 while(vopts)no=no.forbid(k,pop(vopts));
 // All-negative disjunct and first-present disjuncts (ordered).
 auto check=[&](const Watch::Outside&q,int i){
   Watch::mem.clear();if(!Watch::reply(v.b,v.w,q,v.d,dep,false))return false;
   proof.push_back({clsnum,i,Watch::rootFrom,Watch::rootTo});return true;
 };
 proof.clear();
 if(!check(no,-1))return false;
 Watch::Outside prefix=known;vopts=opts;
 while(vopts){int i=pop(vopts);if(!check(prefix.add(Foe(i,k)),i))return false;prefix=prefix.forbid(k,i);}
 return true;
}
int main(int argc,char**argv){
 if(argc<3||argc%2!=1)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 State s=event(R,1,1,R);if(!take_or_move(s,11,2))abort();
 // Optional root of the Rxc8 refinement; mode 2 lets White wait
 // once with unchanged core before the actual Kxc8 capture.
 int mode=getenv("MODE")?atoi(getenv("MODE")):0;
 if(mode){
   State v;bool hit=false;
   all_events(s,[&](int a,int j,int t,int k,bool prom,const State&x){if(a==1&&j==0&&t==2&&k==R&&!prom){v=x;hit=true;}});
   if(!hit)abort();s=v;if(!take_or_move(s,4,11))abort();
   if(mode==2&&!take_or_move(s,11,2))abort();
 }
 int id,op,j,t,k,n,e;
 while(cin>>id>>op>>j>>t>>k>>n>>e){
  State v;bool hit=false;
  all_events(s,[&](int a,int b,int target,int kind,bool prom,const State&x){if(a==op&&b==j&&target==t&&kind==k&&!prom){v=x;hit=true;}});
  if(!hit)abort();
  Watch::Outside known;
  for(int z=0;z<n;++z){int i,f;cin>>i>>f;known=known.add(Foe(i,f));}
  for(int z=0;z<e;++z){int i;cin>>i;for(int f:{N,B,R,Q})known=known.forbid(f,i);}
  if(!Watch::valid(v.w,known))abort();bool ok=false;int f=-1,to=-1;auto c0=Watch::cuts;Watch::mem.clear();
  
  // The result is a union of explicit guarded strategies.
  // Search selected complete source partitions and never accept
  // a partition without proving EVERY child. The first mask is
  // upper-adjacent exterior ranks; the second all exterior squares.
  int which=-1;U used=0;
  vector<pair<int,U>> tries;
  for(U mask:{0x0000ffff00000000ULL,0xffffffff00000000ULL}){
    for(int k:{2,3,0,1,4})tries.emplace_back(k,mask);
  }
  for(auto [k,mask]:tries)if(split_proof(v,known,dep,k,mask)){ok=true;which=k;used=mask;break;}
  if(ok){
   cout<<"split "<<id<<" "<<which<<" "<<used<<" "<<proof.size()<<" PASS"<<endl;
   for(auto r:proof)cout<<"leaf "<<id<<" "<<r.k<<" "<<r.s<<" "<<r.f<<" "<<r.t<<endl;
  }
  cout<<"direct "<<id<<" "<<op<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?f:-1)<<" "<<(ok?to:-1)<<" cuts "<<Watch::cuts-c0<<" @"<<clock()*1e-6<<endl;
 }
}
