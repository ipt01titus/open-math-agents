#define main exact22_main
#include "../../ChessBlackTwentyTwo/search/exact22.cpp"
#undef main
// Store an explicit positive finite-budget certificate. The independent
// Lean checker validates each edge and enumerates ALL relevant White
// moves; this producer's solver and move generator are not trusted.
struct Edge{M m,r;int child;};
struct Row{Board b;int d,q,w;vector<Edge> edges;};
struct H {size_t operator()(const array<BB,10>&k)const{BB h=0x9e3779b97f4a7c15ull;for(BB x:k)h=(h^x)*0xbf58476d1ce4e5b9ull;return h^(h>>32);}};
unordered_map<array<BB,10>,int,H> ids;vector<Row> rows;
int add(const Board&b,int d,int q,int w){
 array<BB,10> k;auto bk=key(b,1);copy(bk.begin(),bk.end(),k.begin());k[9]=d+8*q+64*w;
 auto it=ids.find(k);if(it!=ids.end())return it->second;
 int id=rows.size();ids[k]=id;rows.push_back({b,d,q,w,{}});
 if(d==0)return id;
 vector<Edge> edges;
 b.each<0>(1,[&](M m){
  int l=m.b<32,z=charge(b,m);
  if(z>q||!l&&!w)return false;
  Board a=b.moved(1,m);
  if(!legal(b,1,m,a))return false;
  if(d==l){if(a.checked(0)&&!hasMove(a,0))abort();return false;}
  if(!hasMove(a,0)){if(a.checked(0))abort();return false;}
  A v=solve(a,0,d-l,q-z,w-!l,true);
  if(v.v!=SAFE){cerr<<"cannot extract "<<id<<" "<<uci(m)<<endl;abort();}
  Board c=a.moved(0,v.m);
  if(!legal(a,0,v.m,c))abort();
  int j=add(c,d-l,q-z,w-!l);
  edges.push_back({m,v.m,j});
  return false;
 });
 rows[id].edges=move(edges);
 return id;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;init();initMasks();int w=atoi(argv[1]);int id,c,d,q;
 if(!(cin>>id>>c>>d>>q)||!c)return 2;
 Board b;cin>>b.side[0]>>b.side[1];for(BB&u:b.pc)cin>>u;cin>>b.ep>>b.rights;
 limit=LLONG_MAX/4;
 A v=solve(b,1,d,q,w,true);if(v.v!=SAFE){cerr<<"not SAFE\n";return 3;}
 int r=add(b,d,q,w);assert(r==0);
 cout<<id<<" "<<rows.size()<<" "<<d<<" "<<q<<" "<<w<<"\n";
 long long es=0;
 for(auto &a:rows){
   cout<<a.d<<" "<<a.q<<" "<<a.w<<" "<<a.b.side[0]<<" "<<a.b.side[1];
   for(BB u:a.b.pc)cout<<" "<<u;
   cout<<" "<<a.b.ep+1<<" "<<a.b.rights<<" "<<a.edges.size()<<"\n";
   for(auto e:a.edges){cout<<int(e.m.a)<<" "<<int(e.m.b)<<" "<<(e.m.t==e.m.u?0:int(e.m.u)+1)
       <<" "<<int(e.r.a)<<" "<<int(e.r.b)<<" "<<(e.r.t==e.r.u?0:int(e.r.u)+1)<<" "<<e.child<<"\n";++es;}
 }
 cerr<<"rows "<<rows.size()<<" edges "<<es<<" visits "<<visits<<" cuts "<<cut<<"\n";
}
