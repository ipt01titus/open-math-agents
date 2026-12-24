#pragma once
// Include after rules.hpp. Defensive continuation after
// Nc3, d3, Be3 and the first capture on b2. Colors are normalized.
#ifdef NDEBUG
#error Enable assertions
#endif
namespace B2 {
constexpr BB zone=0x7effff;
bool spent(const Board&p,M m){
 return (p.side[1]&bit(m.b))||(m.t==P&&m.b==p.ep);
}

using Plan=vector<string>;
using State=tuple<int,string,BB>;

// A key stores the remaining capture budget, defender layout and
// occupied hostile cells in the local region. Each option gives a
// response and, if there are no new entries, a continuation.
const map<State,vector<Plan>> explicitPlans={
 {{1,"R.Q.KBNRP.P.PPP....PB.P.",0x40000},{{"e3d2"}}},
 {{2,"....KB.RP.P.PPPP.RNPBN..",0x4},{{"e3c1","c1d2"}}},
 {{2,"..Q.KB.RP.P.P.PP.RNPBN..",0x2000},{{"e3f2","f3d2"}}},
 {{2,".RQ.KB.RP..BPPPP..PP.N..",0x200},{{"c1b2","d2e3"}}},
 {{2,".RQ.KB.RP.P.PPPP...PBN..",0x200},{{"c1b2","c2c3"}}},
 {{2,".RQ.KB.RP.P.PPPP...PBN..",0x40000},{{"e3d2"}}},
 {{2,".RQ.KB.RP.PBPPPP...P.N..",0x0},{{"d2e3","c2c3"},{"c2c3","d2e3"}}},
 {{2,".RQ.KB.RP.PBPPPP...P.N..",0x140000},{{"d2c3"}}},
 {{2,".RQ.KB.RP.PBPPPP...P.N..",0x40200},{{"d2c3"}}},
 {{2,"R...KBNRPQP.PPPP..NPB...",0x800},{{"e3d2","g1f3"}}},
 {{2,"R.Q.KB.RP..BPPPP..PP.N..",0x200},{{"c1b2","d2e3"}}},
 {{2,"R.Q.KB.RP..BPPPP..PP.N..",0x2},{{"a1b1","d2e3"}}},
 {{2,"R.Q.KB.RP.P.PPPP...PBN..",0x200},{{"c1b2","c2c3"}}},
 {{2,"R.Q.KB.RP.P.PPPP...PBN..",0x40000},{{"e3d2"}}},
 {{2,"R.Q.KB.RP.PBPPPP...P.N..",0x0},{{"d2e3","c2c3"},{"c2c3","d2e3"}}},
 {{2,"R.Q.KB.RP.PBPPPP...P.N..",0x140000},{{"d2c3"}}},
 {{2,"R.Q.KB.RP.PBPPPP...P.N..",0x40200},{{"d2c3"}}},
 {{2,"R.Q.KBNRP..BPPPP..PP....",0x200000},{{"g1f3","d2e3"}}},
 {{2,"R.Q.KBNRP..BPPPP..PP....",0x200},{{"c1b2","d2e3"}}},
 {{2,"R.Q.KBNRP..BPPPP..PP....",0x2},{{"a1b1","d2e3"}}},
 {{2,"R.Q.KBNRP.P.P.PP..NPB...",0x2200},{{"e3f2"}}},
 {{2,"R.Q.KBNRP.P.PPPP...PB...",0x200000},{{"g1f3","c2c3"}}},
 {{2,"R.Q.KBNRP.P.PPPP...PB...",0x200},{{"c1b2","c2c3"}}},
 {{2,"R.Q.KBNRP.P.PPPP...PB...",0x40000},{{"e3d2"}}},
 {{2,"R.Q.KBNRP.P.PPPP...PB...",0x40200},{{"e3d2"}}},
 {{2,"R.Q.KBNRP.P.PPPP..NP....",0x100200},{{"f2e3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x0},{{"d2e3","c2c3"},{"c2c3","d2e3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x140000},{{"d2c3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x20000},{{"a2b3","c2c3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x200},{{"c1b2","g1f3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x20200},{{"a2b3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x240000},{{"d2c3"}}},
 {{2,"R.Q.KBNRP.PBPPPP...P....",0x40200},{{"d2c3"}}},
 {{3,"R.Q.KBNRP.P.PPPP..NPB...",0x0},{{"g1f3","a1b1","b1b3","c1d2"}}},
 {{3,"R.Q.KBNRP.P.PPPP..NPB...",0x200},{{"c1b2","g1f3"}}},
 {{3,"R.Q.KBNRP.P.PPPP..NPB...",0x400200},{{"h2g3"}}},
 {{3,"R.Q.KBNRP.P.PPPP..NPB...",0x8},{{"c1d1","g1f3"}}},
};
// Here the third field is the region, after excluding any occupied
// enemy squares. Only actual transfers are inserted into roots.
// The main checker must verify those roots using the local certificate.
const set<State> allowed={
 {1,"....KB.RP.P.PPPP.RNPQN..",0x7effff},
 {1,"....KB.RP.Q.PPPP.RNPBN..",0x7effff},
 {1,"..Q.K..RP.P.BPPP.RNPBN..",0x7effff},
 {1,"..Q.K..RP.P.PPBP.RNPBN..",0x7effff},
 {1,"..Q.KB.R..P.PPPP.PNPBN..",0x7effff},
 {1,"..Q.KB.RP...PPPP.RNPBN..",0x7effff},
 {1,"..Q.KB.RP.P.PP.P.RNPBP..",0x7effff},
 {1,"..Q.KB.RP.P.PPPP..RPBN..",0x7effff},
 {1,"..Q.KB.RPRPBPPPP...P.N..",0x7effff},
 {1,".Q..KB.RP.P.PPPP..NPBN..",0x7effff},
 {1,".R..KB.RP.P.PPPP..NPQN..",0x7effff},
 {1,".R..KB.RP.Q.PPPP..NPBN..",0x7effff},
 {1,".R..KB.RP.QBPPPP..PP.N..",0x7effff},
 {1,".R..KB.RPQ..PPPP..PPBN..",0x7effff},
 {1,".RB.KB.RP.P.PPPP..NP.N..",0x7effff},
 {1,".RQ.K..RP.P.BPPP..NPBN..",0x7effff},
 {1,".RQ.K..RP.P.PPBP..NPBN..",0x7effff},
 {1,".RQ.KB.R...BPPPP.PPP.N..",0x7effff},
 {1,".RQ.KB.R..PBPPPP.P.P.N..",0x7effff},
 {1,".RQ.KB.RP...PPPP..NPBN..",0x7effff},
 {1,".RQ.KB.RP...PPPP..PPBN..",0x7effff},
 {1,".RQ.KB.RP.P..PPP..NPBP..",0x7effff},
 {1,".RQ.KB.RP.P.PBPP..NP.N..",0x7effff},
 {1,".RQ.KB.RP.P.PPPP..BP.N..",0x3effff},
 {1,".RQ.KB.RP.P.PPPP..BP.N..",0x7cffff},
 {1,".RQ.KB.RP.P.PPPP..BP.N..",0x7effff},
 {1,".RQ.KB.RP.PBPPPP...P.N..",0x7effff},
 {1,".RQ.KB.RP.PNPPPP...PB...",0x7effff},
 {1,".RQK.B.RP.PBPPPP...P.N..",0x7effff},
 {1,"Q...KBNRP.P.PPPP..NPB...",0x7effff},
 {1,"R...KB.RP.P.PPPP..NPQN..",0x7effff},
 {1,"R...KB.RPQ..PPPP..PPBN..",0x7effff},
 {1,"R...KB.RPQPBPPPP...P.N..",0x7effff},
 {1,"R...KBNR.QP.PPPP.PNPB...",0x7effff},
 {1,"R...KBNRP.Q.PPPP..NPB...",0x7effff},
 {1,"R...KBNRPQ..PPPP..PPB...",0x7effff},
 {1,"R...KBNRPQP..PPP..NPBP..",0x7effff},
 {1,"R...KBNRPQP.PPP...NPB.P.",0x7effff},
 {1,"R.B.KB.RP.P.PPPP..NP.N..",0x7effff},
 {1,"R.B.KBNRP.P.PPPP..NP....",0x7effff},
 {1,"R.Q.K..RP.P.PPBP..NPBN..",0x7effff},
 {1,"R.Q.K.NRP.P.PPBP..NPB...",0x7efdff},
 {1,"R.Q.KB.R...BPPPP.PPP.N..",0x7effff},
 {1,"R.Q.KB.R..PBPPPP.P.P.N..",0x7effff},
 {1,"R.Q.KB.RP...PPPP..NPBN..",0x7effff},
 {1,"R.Q.KB.RP...PPPP..PPBN..",0x7effff},
 {1,"R.Q.KB.RP.P..PPP..NPBP..",0x7effff},
 {1,"R.Q.KB.RP.P.PBPP..NP.N..",0x7effff},
 {1,"R.Q.KB.RP.P.PPPP..BP.N..",0x3effff},
 {1,"R.Q.KB.RP.P.PPPP..BP.N..",0x7cffff},
 {1,"R.Q.KB.RP.P.PPPP..BP.N..",0x7effff},
 {1,"R.Q.KB.RP.PBPPPP...P.N..",0x7effff},
 {1,"R.Q.KB.RP.PNPPPP...PB...",0x7affff},
 {1,"R.Q.KB.RP.PNPPPP...PB...",0x7effff},
 {1,"R.Q.KBNR...BPPPP.PPP....",0x7effff},
 {1,"R.Q.KBNRP...PPPP..NPB...",0x7efdff},
 {1,"R.Q.KBNRP...PPPP..NPB...",0x7effff},
 {1,"R.Q.KBNRP...PPPP..PPB...",0x7effff},
 {1,"R.Q.KBNRP.P.PPPP..BP....",0x3effff},
 {1,"R.Q.KBNRP.P.PPPP..BP....",0x7cffff},
 {1,"R.Q.KBNRP.P.PPPP..BP....",0x7effff},
 {1,"R.QK.B.RP.PBPPPP...P.N..",0x7effff},
 {2,"..Q.KB.R..P.PP.P.RNPBNP.",0x7efeff},
 {2,"..Q.KB.RP.P.PP...RNPBNP.",0x7e7fff},
 {2,"..Q.KB.RP.P.PPP..RNPBNP.",0x7effff},
 {2,"..Q.KB.RP.PBPPPP.RNP.N..",0x7effff},
 {2,"..Q.KB.RPRP.PPPP..NPBN..",0x7effff},
 {2,".RQ.KB.R..P.PP.P..NPBNP.",0x7efeff},
 {2,".RQ.KB.R..P.PPPP.PNPBN..",0x7effff},
 {2,".RQ.KB.RP...PPPP..PPBN..",0x3effff},
 {2,".RQ.KB.RP...PPPP..PPBN..",0x7cffff},
 {2,".RQ.KB.RP...PPPP..PPBN..",0x7efffe},
 {2,".RQ.KB.RP...PPPP..PPBN..",0x7effff},
 {2,".RQ.KB.RP.P.P.PP..NPBNP.",0x7effff},
 {2,".RQ.KB.RP.P.PP....NPBNP.",0x7e7fff},
 {2,".RQ.KB.RP.P.PPPP..NPBN..",0x7effff},
 {2,".RQ.KB.RP.PNPPPP..NPB...",0x7effff},
 {2,".RQ.KBNRP.P.PPPP..NPB...",0x7effff},
 {2,"R...KB.RPQP.PPPP..NPBN..",0x7effff},
 {2,"R..QKB.RP.P.PPPP..NPBN..",0x7effff},
 {2,"R.Q.KB.R..P.PP.P..NPBNP.",0x7efeff},
 {2,"R.Q.KB.R..P.PPPP..NPBN..",0x7efcff},
 {2,"R.Q.KB.R..P.PPPP..NPBN..",0x7efeff},
 {2,"R.Q.KB.R..P.PPPP.PNPBN..",0x7effff},
 {2,"R.Q.KB.RP...PPPP..PPBN..",0x3effff},
 {2,"R.Q.KB.RP...PPPP..PPBN..",0x7cffff},
 {2,"R.Q.KB.RP...PPPP..PPBN..",0x7effff},
 {2,"R.Q.KB.RP.P.P.PP..NPBNP.",0x7effff},
 {2,"R.Q.KB.RP.P.PP....NPBNP.",0x7e7fff},
 {2,"R.Q.KB.RP.P.PPP...NPBN..",0x7e7dff},
 {2,"R.Q.KB.RP.P.PPP...NPBNP.",0x7efdff},
 {2,"R.Q.KB.RP.P.PPP...NPBNP.",0x7effff},
 {2,"R.Q.KB.RP.P.PPPP..NPBN..",0x7efdff},
 {2,"R.Q.KB.RP.PNPPPP..NPB...",0x7effff},
 {2,"R.Q.KBNR..P.PPPP.PNPB...",0x7effff},
 {2,"R.Q.KBNRP...PPPP..PPB...",0x3effff},
 {2,"R.Q.KBNRP...PPPP..PPB...",0x7cffff},
 {2,"R.Q.KBNRP...PPPP..PPB...",0x7effff},
 {3,"....KB.RP.PQPPPP.RNPBN..",0x7effff},
};
set<State> roots;
set<tuple<array<BB,8>,int,int,Plan>> expanded;
long long visits=0,edges=0,hands=0,ends=0;
long long calls=0;
string boardOnly(const Board&p){
 assert(!(p.side[0]&~zone));
 string b(24,'.');for(int i=0;i<6;i++){BB x=p.side[0]&p.pc[i];while(x)b[pop(x)]="PNBRQK"[i];}return b;
}
bool dealt(const Board&p,int n){
 if(!n){ends++;return true;}
 if(p.side[0]&~zone||p.ep!=-1)return false;
 string b=boardOnly(p);
 BB mask=zone&~p.side[1];
 if(!allowed.count({n,b,mask}))return false;
 roots.insert({n,b,mask});hands++;return true;
}
bool immediate(const Board&p,bool cap){
 return p.each<0>(0,[&](M m){return (!cap||(p.side[1]&bit(m.b))||(m.t==P&&m.b==p.ep))&&!p.moved(0,m).checked(0);});
}
void answer(const Board&p,int n);
void through(const Board&p,int n,Plan plan){
 if(dealt(p,n))return;
 if(plan.empty())plan={"?"};
 assert(p.ep<0&&1<=n&&n<=3);
 if(!expanded.insert({{p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5]},p.rights,n,plan}).second)return;
 ++visits;
 p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  ++edges;
  bool cap=p.side[0]&bit(m.b);int k=n-cap;
  if(!k){assert(!q.checked(0)||immediate(q,false));ends++;}
  else if(k==1&&immediate(q,true)){ends++;}
  else if(plan.front()!="?"&&!(bit(m.b)&zone)){
   bool ok=q.each<0>(0,[&](M v){
    if(v.uci()!=plan.front())return false;
    auto r=q.moved(0,v);if(r.checked(0))return false;
    through(r,k-int(spent(q,v)),Plan(plan.begin()+1,plan.end()));return true;
   });
   if(!ok)answer(q,k);
  }else answer(q,k);
  return false;
 });
}
void answer(const Board&p,int n){
 ++calls;
 State key={n,boardOnly(p),zone&p.side[1]};
 auto found=explicitPlans.find(key);
 if(found!=explicitPlans.end()){
  for(const Plan &v:found->second)
  if(p.each<0>(0,[&](M m){
   if(m.uci()!=v.front())return false;
   auto r=p.moved(0,m);if(r.checked(0))return false;
   through(r,n-int(spent(p,m)),Plan(v.begin()+1,v.end()));return true;
  }))return;
 }
 if(p.each<0>(0,[&](M m){
  if(!(bit(m.b)&zone)||(m.t==P&&abs(m.b-m.a)==16))return false;
  auto r=p.moved(0,m);if(r.checked(0))return false;
  int k=n-int(spent(p,m));
  if(!dealt(r,k))return false;
  return true;
 }))return;
 assert(false && "Uncovered response in b2 branch");
}
void handle(const Board&p){
 assert((p.side[1]&zone)==bit(9));
 assert(boardOnly(p)=="R..QKBNRP.P.PPPP..NPB...");
 assert((p.pc[Q]&bit(3))&&!(p.all()&bit(2)));

 bool done=p.each<0>(0,[&](M m){
  if(m.a!=3||m.b!=2)return false;
  Board q=p.moved(0,m);if(q.checked(0))return false;
  through(q,3,{});return true;
 });assert(done);
}
}
