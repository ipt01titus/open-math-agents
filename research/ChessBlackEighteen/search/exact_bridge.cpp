#include "watch18.hpp"
using namespace Arrive;
White abstract(const Board&p,int n){
 White z;z.quota=n;z.s=0;
 U o=p.side[1];while(o){int i=pop(o),k=0;while(!(bit(i)&p.pc[k]))++k;
  if(i<32)z=z.add({i,k},false);else z.s+=unit({i,k});}
 return z;
}
Watch::Outside observe(const Board&p){Watch::Outside v;v.unknownPawns=0;
 U o=p.side[1]&~half;while(o){int i=pop(o),k=0;while(!(bit(i)&p.pc[k]))++k;if(k!=K)v=v.add({i,k});}return v;}
using Full=array<U,12>;
Full key(const Board&p,int d,int n,int left){Full a{p.side[0],p.side[1]};copy(p.pc,p.pc+6,a.begin()+2);a[8]=p.ep+1;a[9]=p.rights;a[10]=d;a[11]=5*left+n;return a;}
struct FH{size_t operator()(const Full&a)const{U h=0x9e3779b97f4a7c15ull;for(U u:a)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);}};
struct Answer {int mode; int from=-1,to=-1;}; // fail / generic / concrete / terminal / observer
unordered_map<Full,Answer,FH> mem;
long tests=0,steps=0,hard=0;int useObserver=0;bool full=false;
int charge(const Board&p,M m){return (m.b<32)&&((p.side[0]&bit(m.b))||(m.t==P&&p.ep==m.b));}
void print_board(const Board&p){cout<<" "<<p.side[0]<<" "<<p.side[1];for(U u:p.pc)cout<<" "<<u;cout<<" "<<p.ep<<" "<<p.rights;}
string uci(M m){return square(m.a)+square(m.b)+(m.t==m.u?"":string(1,"pnbrqk"[m.u]));}
bool trial(const Board&p,int d,int n,int left);
bool search(const Board&p,int d,int n,int left){
 ++steps;
 if(!d)return !p.checked(0)||p.each<0>(0,[&](M r){return !(p.side[1]&p.pc[K]&bit(r.b))&&!p.moved(0,r).checked(0);});
 if(!(p.side[0]&p.pc[K]&half)||(!full&&(p.side[0]&~half)))abort();auto k0=key(p,d,n,left);
 if(auto it=mem.find(k0);it!=mem.end())return it->second.mode!=0;
 auto w=abstract(p,n);auto b=Home(p);
 if(full){U outside=b.o&~half;while(outside)b=b.remove(pop(outside));}
 if(Watch::generic(b,w,d)){mem.emplace(k0,Answer{1});return true;}
 if(left>0){
   // Try captures, then unrestricted core moves other than a double step/castle.
   for(int pass=0;pass<2;pass++)if(p.each<0>(0,[&](M m){
     if(pass!=!(p.side[1]&bit(m.b))||(!full&&(m.b>=32||m.t==K&&abs(m.a-m.b)==2))||m.t==K&&m.b>=32||p.side[1]&p.pc[K]&bit(m.b)||m.t!=m.u)return false;
     auto q=p.moved(0,m);if((!full&&q.ep>=0)||q.checked(0))return false;
     // Keep the search finite; at non-root nodes one may omit candidate moves.
     if(!full&&left==1&&!(bit(m.b)&p.side[1])&&m.t!=K&&m.a!=0&&m.a!=2&&m.a!=3&&m.a!=6&&m.a!=14&&m.a!=11&&m.a!=19&&m.a!=20)return false;
     if(!trial(q,d,n,left-1))return false;
     mem.emplace(k0,Answer{2,m.a,m.b});return true;
   }))return true;
 }
 if(useObserver>0&&w.n<=2&&!(p.side[0]&~half)){
   ++hard;auto v=observe(p);if(!Watch::valid(w,v))abort();
   if(Watch::reply(b,w,v,d,useObserver,false)){
     mem.emplace(k0,Answer{4});return true;
   }
 }
 mem.emplace(k0,Answer{0});return false;
}
vector<M> white_moves(const Board&p){
 vector<M>a;p.each<0>(1,[&](M m){if(!(p.side[0]&p.pc[K]&bit(m.b))&&!p.moved(1,m).checked(1))a.push_back(m);return false;});
 stable_sort(a.begin(),a.end(),[&](M a,M b){
   auto score=[&](M x){return 100*p.moved(1,x).checked(0)+10*!!(p.side[0]&bit(x.b))+int(x.b<32);};
   return score(a)>score(b);
 });return a;
}
bool trial(const Board&p,int d,int n,int left){
 if((!full&&((p.side[0]&~half)||p.ep>=0))||d<1||d>6||n<0||n>4)abort();
 for(M m:white_moves(p)){
   int a=charge(p,m);if(a>n)continue;int i=m.b<32;
   if(m.u!=m.t&&d-i>0)return false;
   if(!search(p.moved(1,m),d-i,n-a,left)){
     if(left==0){} // the root candidate is printed separately
     return false;
   }
 }
 return true;
}
unordered_set<Full,FH> printed;
void certificate(const Board&p,int d,int n,int left){
 auto k=key(p,d,n,left);if(!printed.insert(k).second)return;
 if(d==0){cout<<"node "<<d<<" "<<n<<" "<<left<<" 3 -1 -1";print_board(p);cout<<endl;return;}
 auto a=mem.at(k);if(!a.mode)abort();
 cout<<"node "<<d<<" "<<n<<" "<<left<<" "<<a.mode<<" "<<a.from<<" "<<a.to;print_board(p);cout<<endl;
 if(a.mode!=2)return;
 bool found=p.each<0>(0,[&](M m){if(m.a!=a.from||m.b!=a.to||m.t!=m.u)return false;Board q=p.moved(0,m);
   for(M m:white_moves(q)){int z=charge(q,m);if(z<=n)certificate(q.moved(1,m),d-(m.b<32),n-z,left-1);}return true;});
 if(!found)abort();
}
int main(int argc,char**argv){
 if(argc<4||argc%2!=0)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);useObserver=atoi(argv[3]);full=getenv("FULL")&&atoi(getenv("FULL"));
 int id,index,d,q;while(cin>>id>>index>>d>>q){
  Board p;cin>>p.side[0]>>p.side[1];for(U &u:p.pc)cin>>u;cin>>p.ep>>p.rights;
  mem.clear();printed.clear();steps=hard=0;auto first=Watch::cuts;
  cout<<"root "<<id<<" "<<index<<" "<<d<<" "<<q<<" "<<dep<<" "<<Watch::effort<<" "<<useObserver;print_board(p);cout<<endl;
  bool ok=false;
  if(argc==4)ok=search(p,d,q,dep);
  else for(int i=4;i<argc;i+=2){
    int f=atoi(argv[i]),t=atoi(argv[i+1]);
    bool good=p.each<0>(0,[&](M m){
      if(m.a!=f||m.b!=t||(!full&&(m.b>=32||m.t==K&&abs(m.a-m.b)==2))||m.t==K&&m.b>=32||m.t!=m.u||p.side[1]&p.pc[K]&bit(m.b))return false;
      Board b=p.moved(0,m);if(b.checked(0)||(!full&&b.ep>=0))return false;
      cout<<"try "<<f<<" "<<t<<endl;
      for(M r:white_moves(b)){
       int a=charge(b,r);if(a>q)continue;int z=r.b<32;
       if(r.u!=r.t&&d-z>0)return false;
       if(!search(b.moved(1,r),d-z,q-a,dep-1)){
        cout<<"obstacle "<<f<<" "<<t<<" white "<<r.a<<" "<<r.b<<" "<<r.t<<" "<<r.u<<" "<<d-z<<" "<<q-a;
        print_board(b.moved(1,r));cout<<" steps "<<steps<<" @ "<<clock()*1e-6<<endl;return false;
       }
      }
      mem.emplace(key(p,d,q,dep),Answer{2,f,t});return true;
    });
    if(good){ok=true;break;}
  }
  cout<<"exact "<<id<<" "<<index<<" "<<d<<" "<<q<<" "<<(ok?"PASS":"OPEN")<<" steps "<<steps<<" obs "<<hard<<" cuts "<<Watch::cuts-first<<" @ "<<clock()*1e-6<<endl;
  if(ok)certificate(p,d,q,dep);
 }
}
