#include "alert3.hpp"
// Exact follow-up after a capture of the first White invader on turn 3.
// White has spent one landing and one capture and lost a queen or bishop.
// The two response counters are updated on the actual board. The local
// handoff is allowed only with no earlier unaccounted promotion.
namespace Regain{
using Reserves::White;
int goal=13,kind;
bool queenMode,secondPart;
long before=0,after=0;
long paths=0,steps=0;
vector<M> plan{{1,18,N,N},{11,19,P,P}};
White white(const Board&p,int n){
 White z; z.quota=n; z.s=0;
 U o=p.side[1];
 while(o){
   int i=pop(o),k=0;
   while(!(bit(i)&p.pc[k]))k++;
   Foe a(i,k);
   if(i<32)z=z.add(a,false);
   else z.s+=Reserves::unit(a);
 }
 return z;
}
// Exact key includes all material, remaining quota, landing count
// and each recorded upper occupant. Home identifies the black men.
// This table stores only local answers valid for any exterior placement.
unordered_map<Key,bool,H> material;
bool local(const Home&b,const White&w,int d){
 if(w.n>2)return false;
 if(core!=0xffffffff)abort();
 Key z{b,core,w.key(d,false)};
 auto it=material.find(z);
 if(it!=material.end())return it->second;
 bool ok=w.answer(b,d,true);
 if(core!=0xffffffff)abort();
 material.emplace(z,ok);
 return ok;
}
bool trial(const Board&p,int d,int n,int left);
bool search(const Board&p,int d,int n,int left){
 ++steps;
 if(!d)return !p.checked(0)||p.each<0>(0,[&](M r){return !p.moved(0,r).checked(0);});
 auto w=white(p,n);
 auto b=Home(p);
 // An ordered subset of ordinary Black moves, all checked on the actual board.
 if(queenMode && d==4 && left>0){
    for(auto [i,t]:vector<pair<int,int>>{{6,21},{14,22},{2,20},{13,4},{12,20},{3,11}}){
      if(!p.each<0>(0,[&](M z){return z.a==i&&z.b==t;}))continue;
      auto q=p.moved(0,{i,t,b.at(i),b.at(i)});
      if(q.checked(0)||q.ep>=0)continue;
      if(trial(q,d,n,left-1))return true;
    }
 }
 if(kind==Q&&!secondPart ? w.n<=2&&w.answer(b,d,true) : local(b,w,d))return true;
 if(!left)return false;
 return p.each<0>(0,[&](M m){
    if(m.b>=32)return false;
    auto q=p.moved(0,m);
    if(q.ep>=0||q.checked(0))return false;
    if(!(bit(m.b)&p.side[1])&&m.t!=K&&m.a!=2&&m.a!=6&&m.a!=14&&m.a!=3)return false;
    if(!trial(q,d,n,left-1))return false;
    return true;
 });
}
bool trial(const Board&p,int d,int n,int left){
 for(int i=1;i>=0;i--){
  if(p.each<0>(1,[&](M m){
    if((m.b<32)!=i)return false;
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    int a=!!(p.side[0]&bit(m.b));
    if(a>n)return false;
    // A White promotion before the local handoff rejects this attempt.
    if(m.u!=m.t)return true;
    return !search(q,d-i,n-a,left);
  }))return false;
 }
 return true;
}
long cnt[7][32][6],waitsCount;
int verified[7][32][6];
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(j<2&&m.b<32)return false;
   if(j==2){
     if(m.b!=goal||m.u!=kind||!(p.side[0]&bit(m.b)))return false;
     ++paths;
   }
   if(j>=3&&m.b<32){
     if(m.u!=m.t)abort();
     // Two disjoint Bf7 jobs. The Qh5 job checks the 2 + 39
     // second landings on h5 by a queen on turns four and five.
     if(kind==B && (m.b==31&&m.u==Q&&j<=4)!=queenMode)return false;
     // Split each main run immediately before 6.Nxf6+. Stop the
     // diagnostic trace and reset its counter. Keep only successful
     // local answers. Every subsequent concrete history is checked.
     if(!queenMode){
       if(!secondPart&&j==5&&m.b==21&&m.u==N){
         cerr<<"check "<<j<<" "<<m.b<<" "<<m.u<<" "<<steps<<endl;
         secondPart=true;
         steps=0;
         material.clear();
         for(auto& row:verified)for(auto& cell:row)for(int& v:cell)if(v<0)v=0;
       }
       if(secondPart)++after;else ++before;
     }
     ++cnt[j][m.b][m.u];
     int n=2-!!(p.side[0]&bit(m.b));
     // Before this second arrival White has only played outside the upper
     // half since ...Kxf7. The occupancy there, Black setup, surviving
     // exterior material by type and bishop color, and both counters
     // coincide for this stage, target and incoming type. Cache only the
     // position-independent local result, never a concrete follow-up.
     int &a=verified[j][m.b][m.u];
     if(!a){
       if(!queenMode&&!secondPart)cerr<<"check "<<j<<" "<<m.b<<" "<<m.u<<" "<<steps<<endl;
       a=search(q,4,n,0)?1:-1;
     }
     if(a<0){
       if(!queenMode&&!secondPart)cerr<<"concrete "<<j<<" "<<m.b<<" "<<m.u<<" "<<steps<<endl;
       int pairs=(queenMode&&j==3)||j==5?3:2;
       if(!search(q,4,n,pairs)){
         cerr<<"gap "<<j<<" "<<m.b<<" "<<m.u<<" "<<steps<<endl;exit(1);
       }
     }
     return false;
   }
   M z=plan.at(j);
   if(!q.each<0>(0,[&](M x){return x.a==z.a&&x.b==z.b&&x.t==z.t&&x.u==z.u;}))abort();
   q=q.moved(0,z);
   if(q.checked(0)||q.ep>=0)abort();
   if(j+1<(int)plan.size())scan(q,j+1);
   // A reached setup with no second landing has no White occupant
   // upstairs. Only the original invader is lost. The independent
   // fhold.cpp run covers all further play from this common setup.
   else ++waitsCount;
   return false;
 });
}
int run(string label,int length){
 init();
 queenMode=label=="Qh5";
 if(queenMode)label="Bf7";
 if(label!="Qf7"&&label!="Bf7")return 2;
 kind=label[0]=='B'?B:Q;
 plan.insert(plan.end(),{{4,13,K,K},{13,4,K,K},{6,21,N,N},{2,20,B,B}});
 if(length!=6)return 2;
 plan.resize(length);
 scan(start);
 if(!paths||!waitsCount||core!=0xffffffff)return 1;
 if(queenMode&&(cnt[3][31][Q]!=2||cnt[4][31][Q]!=39))return 1;
 if(!queenMode){
   if(!secondPart||!before||!after)return 1;
   cout<<before<<" "<<after<<" ";
 }
 cout<<label<<" "<<length<<" "<<paths<<" "<<waitsCount<<" "<<steps<<" PASS"<<endl;
 return 0;
}
}
int main(int argc,char**argv){if(argc!=3)return 2;return Regain::run(argv[1],atoi(argv[2]));}
