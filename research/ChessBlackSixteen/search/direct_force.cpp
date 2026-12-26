#include "rules.hpp"
// This is only a counterexample search: White is required to land
// on ranks 5--8 at every move, Black may choose ALL legal moves.
// History/draw claims are omitted here and must be audited separately
// along every edge of any returned forcing tree.
using Key=array<BB,10>;
struct Hash{size_t operator()(const Key&k)const{BB h=12345;for(auto u:k)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);}};
unordered_map<Key,bool,Hash> mem;
long long visits=0,limit=3000000;
bool cut=false;
Key key(Board p,int c,int d,int q){
 Key k{p.side[0],p.side[1]};
 copy(p.pc,p.pc+6,k.begin()+2);
 k[8]=(p.ep+1)+65*p.rights;
 k[9]=c+2*(d+8*q);return k;
}
struct Child{M m;Board b;int cap,score;};
vector<Child> children(const Board&p,int c,int q){
 vector<Child> a;
 p.each<0>(c,[&](M m){
  if(c&&m.b>=32)return false;
  if((bit(m.b)&p.pc[K])&&(bit(m.b)&p.side[!c]))return false;
  int cap=!!(p.side[!c]&bit(m.b))||(m.t==P&&m.b==p.ep);
  if(c&&cap>q)return false;
  Board w=p.moved(c,m);
  if(w.checked(c))return false;
  a.push_back({m,w,cap, int(w.checked(!c))*20+cap*5+(m.u!=m.t)});
  return false;
 });
 sort(a.begin(),a.end(),[](auto&x,auto&y){return x.score>y.score;});
 return a;
}
bool force(const Board&p,int c,int d,int q){
 if(++visits>limit){cut=true;return false;}
 if(c&&!d)return false;
 Key k=key(p,c,d,q);
 auto i=mem.find(k);if(i!=mem.end())return i->second;
 auto a=children(p,c,q);
 bool v=false;
 if(c){for(const auto &x:a)if(force(x.b,0,d-1,q-x.cap)){v=true;break;}}
 else if(a.empty())v=p.checked(0);
 else if(d){
  v=true;
  for(const auto &x:a)if(!force(x.b,1,d,q)){v=false;break;}
 }
 if(!cut){if(mem.size()>1000000)mem.clear();mem.emplace(k,v);}
 return v;
}
string uci(M m){string a=m.uci();a[1]=char('9'-a[1]+'0');a[3]=char('9'-a[3]+'0');return a;}
void proof(const Board&p,int c,int d,int q,string trail){
 auto a=children(p,c,q);
 if(!c&&a.empty()){if(!p.checked(0))abort();cout<<"MATE"<<trail<<endl;return;}
 if(!d)abort();
 if(c){
  for(const auto &x:a)if(force(x.b,0,d-1,q-x.cap)){proof(x.b,0,d-1,q-x.cap,trail+" "+uci(x.m));return;}
  abort();
 }else for(const auto &x:a){if(!force(x.b,1,d,q))abort();proof(x.b,1,d,q,trail+" "+uci(x.m));}
}
int main(int argc,char**argv){
 init();int id;
 if(argc>1)limit=atoll(argv[1]);
 while(cin>>id){
  Board b;
  cin>>b.side[0]>>b.side[1];
  for(BB& k:b.pc)cin>>k;
  cin>>b.ep>>b.rights;
  mem.clear();visits=0;cut=false;
  bool v=force(b,0,4,2);
  cout<<"candidate "<<id<<" "<<(v?"FORCED":cut?"CUT":"OPEN")<<" nodes "<<visits<<endl;
  if(v){limit=LLONG_MAX;proof(b,0,4,2,"");return 0;}
 }
}
