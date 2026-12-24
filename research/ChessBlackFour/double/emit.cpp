#include "search5.h"
#ifdef NDEBUG
#error Enable assertions
#endif
// Search constructor. The independent checker consumes the text table.
// Keep at least 22 of the 24 squares. Only our own captures reduce the budget.
#include <set>
using State=tuple<int,U,string>;
set<State> states;
vector<State> queueOfStates;
void add(Board const& b,int n){
 if(n<=0)return;
 assert(n<=2&&b.safe()&&!(b.o&~area));
 State k={n,area,b.str().substr(0,24)};
 if(states.insert(k).second)queueOfStates.push_back(k);
}
bool ready(Board const& b,int n);
string response(Board const& b,int n,int t,bool save){
 if(!(area&bit(t))||!(extcheck(t,b.o)&~area))return ".";
 assert(!(b.pc[K]&bit(t)));
 U src=b.atk(t);
 while(src){
  int i=pop(src);
  auto c=b.move(i,t);
  if(!c.safe()||(n>1&&!ready(c,n-1)))continue;
  if(save)add(c,n-1);
  return name(i)+name(t);
 }
 if(__builtin_popcountll(area)<=22)return "";
 const U prev=area;area&=~bit(t);
 Board reduced=without(b,t);
 U men=reduced.o;
 while(men){
  int i=pop(men);U dest=reduced.quiet(i);
  while(dest){
   int j=pop(dest);Board c=reduced.move(i,j);
   if(!c.safe()||!ready(c,n))continue;
   if(save)add(c,n);
   area=prev;
   return "-"+name(i)+name(j);
  }
 }
 area=prev;
 return "";
}
bool validOwn(Board const& b,int n){
 if(!b.safe())return false;
 for(int t=0;t<24;t++)if(response(b,n,t,false).empty())return false;
 return true;
}
map<State,pair<int,int>> waiting;
bool ready(Board const& b,int n){
 State key={n,area,b.str().substr(0,24)};
 if(waiting.count(key))return true;
 if(!validOwn(b,n))return false;
 U men=b.o&~b.pc[P];
 while(men){
  int i=pop(men);U dest=b.quiet(i);
  while(dest){
   int j=pop(dest);Board c=b.move(i,j);
   if(!validOwn(c,n))continue;
   waiting[key]={i,j};waiting[{n,area,c.str().substr(0,24)}]={j,i};
   return true;
  }
 }
 return false;
}
int main(int argc,char**argv){
 init();area=0xffffff;
 assert(argc==2);
 ifstream plan(argv[1]);int length;string layout;
 assert(plan>>length>>layout);assert(layout.size()==24);
 add(Board(layout),2);
 for(size_t index=0;index<queueOfStates.size();++index){
  auto [n,mask,layout]=queueOfStates[index];area=mask;
  Board b(layout);assert(ready(b,n));
  auto [i,j]=waiting.at({n,area,layout});
  add(b.move(i,j),n);
  cout<<n<<" "<<hex<<area<<dec<<" "<<layout<<" "<<name(i)<<name(j);
  for(int t=0;t<24;t++)cout<<" "<<response(b,n,t,true);
  cout<<"\n";
 }
 return 0;
}
