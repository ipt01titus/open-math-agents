#define LATE_OMITTED
#include "queen.hpp"
using namespace Arrive;

// Persistent observation: vertices are a Black placement and a known
// exterior white queen square, with all other exterior placements
// universally quantified. All vertices are AFTER a black reply.
// Quiet black moves preserve the observed white occupants, so the
// unchanged-placement component is finite. Integrate with the existing
// closed generic solver for every changed-placement event.
namespace Graph {
U outer=0xffffffff00000000ULL;
struct Node {
 Home b;
 U good=0,live=0;
 vector<int> edges;
};
int phaseNo=0;
long nodes=0;
int maxdepth=1,maxnodes=30;
int adaptiveDepth=0;
bool terminal(const Home&b,const White&z,int q){
 return Queen::lives(b,z,q);
}
// Universal postconditions of all changes in the observed half. This
// method does NOT claim to handle white moves staying outside it.
U changes(const Home&b,const White&z,int d){
 U mask=0;
 for(int q=32;q<64;++q)if(Queen::safe(b,z,q))mask|=bit(q);
 if(!mask)return 0;
 auto land=[&](White w,int t,bool promo,bool qm){
   Home h=b.remove(t);
   if((b.o&bit(t))&&--w.quota<0)return true;
   bool ok=false;
   if(d==1)ok=w.lives(h);
   else if(promo){
     ok=w.captures(h,[&](const Home&c,const White&k){
       U old=core;core&=~k.o;
       bool ans=Extend::hold(c,d-1,w.quota);core=old;return ans;
     });
   }else ok=Queen::generic(h,w,d-1);
   if(ok)return true;
   if(qm){
     // The queen is now recorded within core. The generic test
     // did not certify it. Exclude every exterior source consistent
     // with that particular queen landing.
     mask&=~Foe(t,Q).reach(b.o|z.o);
     return true;
   }
   if(d==1){
     U u=mask;
     while(u){int q=pop(u);if(!terminal(h,w,q))mask^=bit(q);}
   }else if(!promo&&adaptiveDepth>0){
     U u=mask;
     while(u){int q=pop(u);
       if(!Queen::reply(h,w,q,d-1,adaptiveDepth,false))mask^=bit(q);}
   }else mask=0;
   return mask!=0;
 };
 for(int i=0;i<z.n;i++)if(!z.internal(b,i,[&](const White&v,int t,bool pr){
   return land(v,t,pr,false);
 }))return 0;
 for(int i=0;i<z.n;i++){
   if(z.a[i].k==P&&!(bit(z.a[i].t-8)&~core))continue;
   White v=z.drop(i,true);
   if(!Queen::generic(b,v,d)){
     if(adaptiveDepth<=0)return 0;
     U u=mask;
     while(u){int q=pop(u);if(!Queen::reply(b,v,q,d,adaptiveDepth,false))mask^=bit(q);}
     if(!mask)return 0;
   }
 }
 U targets=core&~b.pc[K]&~z.o;
 if(d==1)targets&=ext(fst(b.pc[K]),b.o|z.o);
 U preferred=Known::priority(b);
 while(targets&&mask){
   int t=(targets&bit(20))?Known::hot(targets,bit(20)):Known::hot(targets,preferred);
   if(!(ext(t,b.o|z.o)&~core))continue;
   if(!z.n&&Extend::block(b,d,z.quota,t))continue;
   // Check non-queen arrivals first: a generic failure not rescued by
   // the refinement can invalidate the whole vertex immediately.
   bool ok=z.inbound(b,t,[&](const White&v,int s,bool promo){
     if(!promo&&!(v.s&64))return true;
     return land(v,s,promo,false);
   });
   if(!ok)return 0;
   if(!(Foe(t,Q).reach(b.o|z.o)&mask))continue;
   if(!z.inbound(b,t,[&](const White&v,int s,bool promo){
     return promo||(v.s&64)||land(v,s,false,true);
   }))return 0;
 }
 return mask;
}
bool quietEdge(const Home&b,const Home&c,U occupied){
 if(b==c)return false;
 U from=b.o&~c.o,to=c.o&~b.o;
 if(!from||!to||(from&(from-1))||(to&(to-1)))return false;
 int f=fst(from),t=fst(to);
 return (b.quiet(f,occupied)&bit(t))&&b.go(f,t)==c;
}
// Seed every possible root reply of one fixed z-occupancy group,
// then add some reversible neighbors. Restricting the graph can only
// cause failures, never invent a legal move.
U component(vector<Home> seeds,const White&z,int d){
 vector<Node> a;
 vector<int> sd;
 auto insert=[&](const Home&b,int depth){
   for(int i=0;i<(int)a.size();i++)if(a[i].b==b)return;
   if((int)a.size()>=maxnodes)return;
   a.push_back({b,0,0,{}});sd.push_back(depth);
 };
 for(auto&b:seeds)insert(b,0);
 int nroot=a.size();
 for(int i=0;i<(int)a.size();i++){
   Home b=a[i].b;
   cerr<<"vertex "<<phaseNo<<" "<<nodes++<<" "<<i<<"/"<<a.size()<<" @"<<clock()*1e-6<<endl;
   a[i].good=a[i].live=changes(b,z,d);
   cerr<<"mask "<<hex<<a[i].good<<dec<<" @"<<clock()*1e-6<<endl;
   if(core!=half)abort();
   if(a[i].good&&sd[i]<maxdepth){
     waits(b,z.o,[&](const Home&v){insert(v,sd[i]+1);return false;});
   }
 }
 for(int i=0;i<(int)a.size();i++)if(a[i].good)
   for(int j=0;j<(int)a.size();j++)if(a[j].good&&quietEdge(a[i].b,a[j].b,z.o))
     a[i].edges.push_back(j);
 // Finite greatest fixed point of the white-universal, black-existential
 // transition relation. Every removed entry is simply unavailable as
 // part of this restricted proof. At most 32*|V| strict deletions.
 int it=0,total=0;
 bool change=true;
 while(change){
   change=false;++it;
   for(auto&nd:a){
     U reply=0;
     for(int j:nd.edges)reply|=a[j].live;
     U u=nd.live;
     while(u){int q=pop(u);
       U next=(Foe(q,Q).reach(nd.b.o|z.o)&outer)|bit(q);
       if(next&~reply){nd.live^=bit(q);change=true;++total;}
     }
   }
 }
 U covered=0;
 for(int i=0;i<nroot;i++){
   covered|=a[i].live;
   if(a[i].live)cout<<"vertex "<<phaseNo<<" "<<i<<" "<<hex<<a[i].b.o<<" "<<a[i].live<<dec<<endl;
 }
 cout<<"component "<<phaseNo<<" "<<nroot<<" "<<a.size()<<" "<<it<<" "<<total<<" "<<hex<<covered<<dec<<endl;
 return covered;
}
}
int main(int argc,char**argv){
 if(argc!=5)return 2;
 init();int p=atoi(argv[1]);Graph::maxdepth=atoi(argv[2]);Graph::maxnodes=atoi(argv[3]);Graph::adaptiveDepth=atoi(argv[4]);Graph::phaseNo=p;
 if(p<0||p>1||Graph::maxdepth<0||Graph::maxnodes<1||Graph::adaptiveDepth<0)return 2;
 Home b=setup(p).go(13,20).remove(20);
 White z;z=z.add({20,R},true).drop(0);z=z.add({20,N},true);z.quota=2;
 // Group captures by which observed man disappears. Here the only
 // captured man is the intruding knight on e6. Also try retaining it.
 vector<Home> s;
 White w;
 z.captures(b,[&](const Home&c,const White&v){
   if(v.n!=0)abort();s.push_back(c);w=v;return false;
 });
 U covered=0;
 if(!s.empty())covered=Graph::component(s,w,4);
 cout<<"capture_covered "<<p<<" "<<hex<<covered<<dec<<endl;
 if(covered!=Graph::outer){
   s.clear();
   waits(b,z.o,[&](const Home&c){s.push_back(c);return false;});
   covered|=Graph::component(s,z,4);
 }
 cout<<"result "<<p<<" "<<hex<<covered<<dec<<" "<<(covered==Graph::outer?"PASS":"OPEN")<<endl;
 return covered!=Graph::outer;
}
