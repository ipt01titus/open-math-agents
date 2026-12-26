#include "b7_phase.hpp"
using namespace B7Event;

// In the special trade state one black rook is below rank five.
// It has just captured the (only) white queen or a sole blocker.
// The b-file is clear from this rook up to b8. White has no upper
// piece, apart from the one arrival being considered.
// We do NOT pretend the rook is present in any generic solver state.
Home placeR(Home b,int t){
 if(b.o&bit(t))abort();
 b.pc[R]|=bit(t);b.o|=bit(t);return b;
}
Home noRook(){return setup(0).remove(0).remove(9);}
bool leStock(int s,int upper){
 for(int u:{1,4,16,32,64})if(Watch::count(s,u)>Watch::count(upper,u))return false;
 return true;
}
// The two complete Q-dead wait phases in ChessBlackFourteen README §3.
// Monotonicity is only used for remaining budgets and outside supplies.
bool inherited(const Home&b,const White&w,int d){
 return core==half&&w.n==0&&d<=5&&w.quota<=3&&
  leStock(w.s,supply-64)&&(b==placeR(noRook(),1)||b==placeR(noRook(),9));
}
bool keep(const Home&b,const White&w,int d){
 return inherited(b,w,d)||Watch::limited([&]{return w.keep(b,d);});
}
bool returning(const State&s,int &where){
 // After a single charged arrival, the lower part of the corridor
 // is still clear. Iterate from b5 upwards, stopping at first
 // occupant of the new upper core. King arrivals on the corridor
 // cannot be legal (the rook would attack it), but we don't silently
 // skip them: use the generic fallback for these synthetic events.
 vector<pair<Home,White>> opts;vector<int> dest;
 for(int t=25;t>=1;t-=8){
   if(s.b.o&bit(t))break;
   int j=0;while(j<s.w.n&&s.w.a[j].t!=t)++j;
   if(j<s.w.n){
     if(s.w.a[j].k!=K){
       opts.emplace_back(placeR(s.b,t),s.w.drop(j));dest.push_back(t);
     }
     break;
   }
   opts.emplace_back(placeR(s.b,t),s.w);dest.push_back(t);
 }
 // Prefer immediate capture, then restoring b7 or b8.
 for(int pass=0;pass<2;pass++)for(int j=(int)opts.size()-1;j>=0;--j){
   if((opts[j].second.n<s.w.n)!=(pass==0))continue;
   if(keep(opts[j].first,opts[j].second,s.d)){where=dest[j];return true;}
 }
 where=-1;return Watch::generic(s.b,s.w,s.d);
}
int main(int argc,char**argv){
 if(argc<3)return 2;
 init();Watch::effort=atoll(argv[2]);
 string mode=argv[1];
 if(mode=="land"){
   State s{noRook(),White{},5,{}};s.w.quota=3;s.w.s-=64;
   int filter=argc>3?atoi(argv[3]):-1,kind=argc>4?atoi(argv[4]):-1;
   cout<<"return land "<<Watch::effort<<" "<<filter<<" "<<kind<<endl;
   int n=0,gap=0;
   all_events(s,[&](int op,int j,int t,int k,bool prom,const State& v){
     if(op!=2||filter>=0&&filter!=t||kind>=0&&kind!=k)return;
     if(prom)abort();long before=Watch::cuts;int dest=-2;
     bool ok=returning(v,dest);
     cout<<"land "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<dest<<" cuts "<<Watch::cuts-before<<" @ "<<clock()*1e-6<<endl;
     ++n;gap+=!ok;
   },false);
   cout<<"cover "<<n<<" "<<gap<<endl;return gap!=0;
 }
 if(mode=="lost"){
   if(argc!=7)return 2;
   int q=atoi(argv[3]),k=atoi(argv[4]),depth=atoi(argv[5]);int subtract=atoi(argv[6]);
   State s{noRook(),White{},5,{}};s.w.quota=3;s.w.s-=64;
   // Optionally a second exterior white non-pawn was captured during
   // the climb before the rook was lost. This only reduces material.
   if(subtract){if(!Watch::count(s.w.s,subtract))return 2;s.w.s-=subtract;}
   Watch::Outside w;
   if(unit(Foe(q,k))){
     if(!Watch::count(s.w.s,unit(Foe(q,k))))return 2;
     w=w.add(Foe(q,k));
   }
   cout<<"lost "<<q<<" "<<k<<" "<<depth<<" "<<subtract<<endl;
   bool ok=depth==0||!w.n?Watch::generic(s.b,s.w,s.d):
     Watch::reply(s.b,s.w,w,s.d,depth,false);
   cout<<"result "<<(ok?"PASS":"OPEN")<<" "<<Watch::rootFrom<<" "<<Watch::rootTo<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;return !ok;
 }
 return 2;
}
