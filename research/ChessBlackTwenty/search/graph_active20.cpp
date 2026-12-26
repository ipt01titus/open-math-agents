#include "waitgraph_active20.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 // q, White event destination (or -1 for unchanged), kind, source,
 // generic probe effort, total graph phase attempts, recursion depth.
 if(argc!=8&&argc!=11)return 2;init();int q=atoi(argv[1]),t=atoi(argv[2]),k=atoi(argv[3]),src=atoi(argv[4]);Watch::effort=atoll(argv[5]);WaitGraph::limit=atoll(argv[6]);WaitGraph::depthLimit=atoi(argv[7]);
 if(argc==11){WaitGraph::filterFrom=atoi(argv[8]);WaitGraph::filterTo=atoi(argv[9]);WaitGraph::perRoot=atoll(argv[10]);}
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 for(int c:{N,R,B,Q})v=v.forbid(c,33);
 bool seen=false;State node;
 all_events(s,[&](int a,int j,int u,int x,bool promo,const State&w){
   if(!promo&&(t<0?a==0:(a==2&&u==t&&x==k))){seen=true;node=w;}
 });
 if(!seen)return 2;
 if(t<0)v=v.clear_deny();
 else{
  U occ=Watch::observed(s.b,s.w,v);
  bool found=false;for(int i=0;i<v.n;i++)if(v.a[i].t==src){
    if(!Watch::observed_entry(v.a[i],t,k,occ,s.b))return 3;
    v=v.remove(i);found=true;break;
  }
  if(!found&&!(atk(k,t,occ)&~core&~v.occupied()&v.allowed(k,t)&bit(src)))return 3;
  for(int z:{N,R,B,Q})v=v.forbid(z,src);
 }
 cout<<"start "<<q<<" "<<t<<" "<<k<<" "<<src<<" "<<node.d<<" "<<node.w.quota<<endl;
 bool ok=WaitGraph::reply(node.b,node.w,v,node.d,false);
 cout<<"graph "<<(ok?"PASS":"OPEN")<<" nodes "<<WaitGraph::trail.size()<<" visits "<<WaitGraph::visits<<" edges "<<WaitGraph::edges<<" backedges "<<WaitGraph::cycles<<" limit "<<WaitGraph::stopped<<" cuts "<<Watch::cuts<<" first "<<WaitGraph::rootFrom<<" "<<WaitGraph::rootTo<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
