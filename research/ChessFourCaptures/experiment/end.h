// One capture left. A legal capture ends our search immediately.
// Otherwise accept only an independently certified handoff or a move
// for which all replies work. No cache hit can turn an unproved
// position into a success. Resource cutoffs always return false.
// Use the guest check only on a fresh entry from outside the region.
#include "soft_five.hpp"
namespace Tail {
using LastCaptureCheck::Grid;
using State=tuple<int,BB,string>;
set<State> permitted;
bool good(const string& s,int n,BB mask){return permitted.count({n,mask,s});}
set<State> needs;
map<string,bool> local_ok;
map<pair<BB,string>,bool> bridge;
constexpr BB core=0x7effff;
bool taken(const Board&p,M m){return (p.side[1]&bit(m.b))||(m.t==P&&p.ep==m.b);}
bool choice(const Board&p,bool must){
 return p.each<0>(0,[&](M m){return (!must||taken(p,m))&&!p.moved(0,m).checked(0);});
}
string encode(const Board&p,BB mask,bool both){
 string s(24,'.');for(int i=0;i<6;i++){
  BB u=p.pc[i]&mask;
  if(!both)u&=p.side[0];
  while(u){int x=pop(u);s[x]=((p.side[0]&bit(x))?"PNBRQK":"pnbrqk")[i];}
 }return s;
}
bool oneLocal(const Board&p){
 if(p.side[0]&~core||__builtin_popcountll(p.side[1]&core)!=1)return false;
 string s=encode(p,core,true);auto it=local_ok.find(s);if(it!=local_ok.end())return it->second;
 Grid b;b.zone=core;copy(s.begin(),s.end(),b.board.begin());
 return local_ok[s]=b.finish();
}
bool transfer(const Board&p){
 if((p.side[0]&~core)||p.ep!=-1||!(p.side[0]&p.pc[K]&core))return false;
 BB mask=core&~p.side[1];
 string s=encode(p,mask,false);
 auto res=bridge.emplace(make_pair(mask,s),false);
 if(res.second){
  bool ok=good(s,1,mask);res.first->second=ok;
  if(ok)needs.emplace(1,mask,s);
 }
 return res.first->second;
}
using Key=tuple<array<BB,8>,int,int>;
Key key(const Board&p){return {{p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5]},p.rights,p.ep};}
long long tested=0,budget=0,maxnodes=3000;
bool active(const Board&p,int depth);
bool adversary(const Board&p,int depth){
 ++tested;
 if(++budget>maxnodes)return false;
 return !p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if((p.side[0]&bit(m.b))||(m.t==P&&m.b==p.ep))return q.checked(0)&&!choice(q,false);
  return !active(q,depth-1);
 });
}
map<Key,int> cache;
bool active(const Board&p,int depth){
 if(choice(p,true))return true;
 if(depth<0||budget>maxnodes)return false;
 Key k=key(p);auto it=cache.find(k);
 if(it!=cache.end()&&(it->second>0||-it->second>=depth))return it->second>0;
 vector<pair<int,M>> options;
 bool any=p.each<0>(0,[&](M m){
  auto q=p.moved(0,m);if(q.checked(0))return false;
  if(transfer(q))return true;
  if(depth>0){
   int g=0;
   if(choice(q,true))g+=100;
   if(bit(m.b)&core)g+=10;
   if(m.t==Q)g+=3;
   if(m.t==K)g-=2;
   if(m.t==N)g+=2;
   if(m.t==P&&m.b==22)g+=5;
   options.push_back({g,m});
  }
  return false;
 });
 if(!any&&depth>0){
  stable_sort(options.begin(),options.end(),[](auto a,auto b){return a.first>b.first;});
  for(auto [g,m]:options){
   if(budget>maxnodes)break;
   if(adversary(p.moved(0,m),depth)){any=true;break;}
  }
 }
 if(any||budget<=maxnodes)cache[k]=any?1:-depth;
 return any;
}
bool finish(const Board&p,int bound){
 if(choice(p,true))return true;
 if(oneLocal(p))return true;
 for(int d=0;d<=bound;d++){budget=0;if(active(p,d))return true;}
 return false;
}
}
