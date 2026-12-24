#define main survival_main
#include "extended.cpp"
#undef main
int main(){
 init();
 logcap=17;
 table=new Cache[1ULL<<logcap]();
 string cells;
 int depth;
 while(cin>>depth>>cells){
  assert(cells.size()==64);
  Board b{};
  cin>>b.ep>>b.rights;
  for(int i=0;i<64;i++){
   char c=cells[i];
   if(c=='.')continue;
   int t=string("PNBRQK").find(toupper(c));
   assert(0<=t&&t<=5);b.pc[t]|=bit(i);
   b.side[islower(c)?1:0]|=bit(i);
  }
  int safe=attack(b,depth);
  int local=0,skip=0;
  if(depth<=3&&b.ep<0&&!(b.side[0]&~0xffffffffULL)&&!(b.side[1]&0xffff)){
   core=0xffffffff&~b.side[1];
   local=solve(Home(b),depth);skip=pass(Home(b),depth);
  }
  cout<<safe<<" "<<local<<" "<<skip;
  b.each<0>(1,[&](M m){
    if(!b.moved(1,m).checked(1))cout<<" "<<m.uci();
    return false;
  });
  cout<<endl;
 }
}
