#include "phase16.hpp"
using namespace B7Event;
const vector<M> opening{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
struct Concrete{Board b;int root;};
struct Group{White w;Home b;vector<Concrete> boards;};
map<array<int,3>,Group> groups;
vector<M> plan;
int turn,target,kind,finish,refFlag,depth;int roots=0;set<int>invalid;
long stagecount[10][2]{},finalcount=0;
White abstraction(const Board&p,int n){White z;z.quota=n;z.s=0;U o=p.side[1];while(o){int i=pop(o),k=0;while(!(p.pc[k]&bit(i)))++k;if(i<32)z=z.add({i,k},false);else z.s+=unit({i,k});}return z;}
Watch::Outside observe(const Board&p){Watch::Outside v;U o=p.side[1]&~half;while(o){int i=pop(o),k=0;while(!(p.pc[k]&bit(i)))++k;if(unit({i,k})||k==P&&i%8==1)v=v.add({i,k});}return v;}
optional<Board> reply(const Board&p,int f,int t){
 optional<Board> q;
 p.each<0>(0,[&](M x){if(x.a!=f||x.b!=t||x.t!=x.u)return false;Board b=p.moved(0,x);if(b.checked(0)||b.ep>=0)return false;q=b;return true;});return q;
}
void follow(const Board&p,int j,int id){
 if(j==finish){++finalcount;return;}
 p.each<0>(1,[&](M m){auto q=p.moved(1,m);if(q.checked(1))return false;
   if(m.b<32){if(m.u!=m.t)abort();int n=3-!!(p.side[0]&bit(m.b));auto w=abstraction(q,n);Home b(q);
     if(w.n!=1)abort();auto &g=groups[{j+1,m.b,m.t}];if(g.boards.empty()){g.b=b;g.w=w;}else if(!(g.b==b)||g.w.s!=w.s||g.w.quota!=n||g.w.o!=w.o)abort();g.boards.push_back({q,id});++stagecount[j][0];
   }else{++stagecount[j][1];auto v=reply(q,plan[j].a,plan[j].b);if(v)follow(*v,j+1,id);else invalid.insert(id);}return false;
 });
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){if(j<turn-1&&m.b<32)return false;if(j==turn-1&&(m.b!=target||m.t!=kind))return false;
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if(j<turn-1){auto z=reply(q,plan[j].a,plan[j].b);if(!z)abort();scan(*z,j+1);}else{
   if(!(p.side[0]&bit(m.b))||m.u!=m.t)abort();int id=roots++;auto z=reply(q,plan[j].a,plan[j].b);if(!z)invalid.insert(id);else follow(*z,j+1,id);
  }return false;
 });
}
void dump(int j,int t,int k,const Group&g){for(const auto &q:g.boards){const auto&b=q.b;cout<<"fixture "<<j<<" "<<t<<" "<<k<<" "<<q.root<<" 4 "<<g.w.quota<<" "<<b.side[0]<<" "<<b.side[1];for(U u:b.pc)cout<<" "<<u;cout<<" "<<b.ep<<" "<<b.rights<<endl;}}
int main(int argc,char**argv){
 // Turn, target, kind, refFlag, effort, mode, pairs of black f,t from recapture onward.
 if(argc<9||argc%2!=1)return 2;init();turn=atoi(argv[1]);target=atoi(argv[2]);kind=atoi(argv[3]);refFlag=atoi(argv[4]);Watch::effort=atoll(argv[5]);int mode=atoi(argv[6]);
 plan.insert(plan.end(),opening.begin(),opening.begin()+turn-1);Home final(start);for(M m:plan)final=final.go(m.a,m.b);
 final=final.remove(target);for(int i=7;i<argc;i+=2){int f=atoi(argv[i]),t=atoi(argv[i+1]),k=final.at(f);if(k<0)abort();plan.push_back({f,t,k,k});final=final.go(f,t);}finish=plan.size();if(finish>=10)abort();
 cout<<"plan "<<turn<<" "<<target<<" "<<kind<<" "<<refFlag<<" "<<finish;for(int j=turn-1;j<finish;++j)cout<<" "<<plan[j].a<<" "<<plan[j].b;cout<<endl;
 scan(start);cout<<"roots "<<roots<<" invalid "<<invalid.size()<<" final "<<finalcount<<endl;for(int j=turn;j<finish;j++)cout<<"stage "<<j+1<<" "<<stagecount[j][0]<<" "<<stagecount[j][1]<<endl;
 White stock=White{}.add({target,kind},true).drop(0);stock.quota=3;
 if(refFlag){Home expected=setup(0).go(plan[turn-1].a,target);if(!(final==expected))abort();cout<<"final REF"<<endl;}
 else if(mode!=2){
  int a=final.at(0)==R?0:final.at(2)==R?2:-1,b=a==0?2:0;
  if(a<0||!(final.quiet(a)&bit(b))||!stock.safe(final)||!stock.safe(final.go(a,b))){cout<<"final OPEN shell"<<endl;return 1;}
  int gaps=0;
  for(int p=0;p<2;++p){State s{p==0?final:final.go(a,b),stock,5,{}};int g=0,n=0;all_events(s,[&](int op,int j,int t,int k,bool prom,const State& v){if(prom)abort();bool ok=Watch::generic(v.b,v.w,v.d);cout<<"finalevent "<<p<<" "<<t<<" "<<k<<" "<<(ok?"PASS":"OPEN")<<endl;++n;g+=!ok;},false);cout<<"finalphase "<<p<<" "<<n<<" "<<g<<endl;gaps+=g;}
  cout<<"final "<<(gaps?"OPEN":"PASS")<<endl;if(gaps)return 1;
 }
 int failed=0;set<int>open=invalid;
 for(auto&[key,g]:groups){auto[j,t,k]=key;bool ok=Watch::generic(g.b,g.w,4);cout<<"group "<<j<<" "<<t<<" "<<k<<" "<<g.w.quota<<" "<<g.boards.size()<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
  if(!ok){++failed;dump(j,t,k,g);for(auto&q:g.boards)open.insert(q.root);}
 }
 cout<<"summary "<<roots<<" "<<groups.size()<<" "<<failed<<" "<<open.size()<<" @"<<clock()*1e-6<<endl;for(int r:open)cout<<"openroot "<<r<<endl;
 return !open.empty();
}
