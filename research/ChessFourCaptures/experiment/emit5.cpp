// Build the local, capture-bounded certificate. The separate checker
// does not import the synthesis routines. All coordinates relative to White.
#include "search5.h"
#ifdef NDEBUG
#error Enable assertions
#endif

using State=tuple<int,U,string>;
set<State> states;
vector<State> queueOfStates;
string boardText(Board const& b){return b.str().substr(0,24);}
void add(Board const& b,int n){
 if(n<=0)return;
 assert(n<=4&&b.safe()&&!(b.o&~area));
 State k={n,area,boardText(b)};
 if(states.insert(k).second)queueOfStates.push_back(k);
}

string response(Board const& b,int n,int t){
 if(!(area&bit(t))||!(extcheck(t,b.o)&~area))return ".";
 assert(!(b.pc[K]&bit(t)));
 int after=n-int(bool(b.o&bit(t)));
 if(!after&&b.evade(t))return "!";
 U src=b.atk(t);
 while(src){
  int i=pop(src);
  auto c=b.move(i,t);
  if(!c.safe()||(after>1&&!solved(c,after-1)))continue;
  add(c,after-1);
  return name(i)+name(t);
 }
 if(after==1&&soft(b,t))return "*";
 assert(after>0);
 const auto old=area;
 area&=~bit(t);
 auto c=without(b,t);
 U men=c.o;
 while(men){
  int i=pop(men);U dest=c.quiet(i);
  while(dest){
   int j=pop(dest);
   auto y=c.move(i,j);
   if(y.safe()&&solved(y,after)){
    add(y,after);area=old;
    return "-"+name(i)+name(j);
   }
  }
 }
 cerr<<"Unresolved "<<boardText(b)<<" "<<name(t)<<" "<<n<<endl;
 abort();
}

int main(int argc,char**argv){
 init();
 int n;string layout;area=0x7effff;
 if(argc==1)add(Board("R.Q.KB.RPPP.PPPP..NPBN.."),4);
 else {
  ifstream f(argv[1]);assert(f.good());
  while(f>>n>>hex>>area>>dec>>layout)add(Board(layout),n);
  assert(f.eof()&&!states.empty());
 }
 for(size_t index=0;index<queueOfStates.size();++index){
  tie(n,area,layout)=queueOfStates[index];
  Board b(layout);
  if(!solved(b,n)){cerr<<layout<<" "<<n<<endl;abort();}
  int code=memo[n].at(Key{b,area})-2;
  int i=code/64,j=code%64;
  add(b.move(i,j),n);
  cout<<n<<" "<<hex<<area<<dec<<" "<<layout<<" "<<name(i)<<name(j);
  for(int t=0;t<24;t++)cout<<" "<<response(b,n,t);
  cout<<"\n";
 }
}
