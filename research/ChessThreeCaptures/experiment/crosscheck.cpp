// Second opening check. Reuse just the bitboard rules from ChessReset118.
// Build with crosscheck.sh. Actual colors are used throughout the search.
#include "rules.hpp"
#ifdef NDEBUG
#error Enable assertions
#endif
using Line=vector<string>;
map<pair<string,int>,Line> book;
set<string> roots,usedRoots;
const Line normal={"b1c3","d2d3","d1d2","e2e3","g1f3"};
int D=0; // 0 for White defender, 1 for Black
int rel(int x){return x^(D?56:0);}
int cell(string s){return (s[0]-'a')+8*(s[1]-'1');}
constexpr BB area=0x7effff;
bool local(int x){return bit(rel(x))&area;}
long long edges,friendly,hostile,bridges;
using Key=tuple<array<BB,8>,int,int,int,Line>;
set<Key> seen;
Key key(const Board& p,int n,const Line& plan){
 return {{p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5]},p.ep,p.rights,n,plan};
}
string layout(const Board& p,int n){
 string s(25,'.');s[0]='0'+n;
 for(int k=0;k<6;k++){
  BB b=p.pc[k]&p.side[D];
  while(b){int x=pop(b);assert(local(x));s[1+rel(x)]="PNBRQK"[k];}
 }
 BB b=p.side[!D];while(b)assert(!local(pop(b)));
 return s;
}
bool takes(const Board& p,int c,M m){
 return (p.side[!c]&bit(m.b)) || (m.t==P&&m.b==p.ep);
}
bool choice(const Board& p,bool onlyCap){
 return p.each<0>(D,[&](M m){
  return (!onlyCap||takes(p,D,m))&&!p.moved(D,m).checked(D);
 });
}
bool reply(const Board& p,string s,Board& q,bool cap){
 return p.each<0>(D,[&](M m){
  if(rel(m.a)!=cell(s)||rel(m.b)!=cell(s.substr(2))||m.u!=m.t)return false;
  q=p.moved(D,m);
  return takes(p,D,m)==cap&&!q.checked(D);
 });
}
int f2Pressure(const Board& p){
 int target=rel(13);
 BB enemy=p.side[!D], o=p.all();
 BB attackers=(jump[target]&p.pc[N])|(king[target]&p.pc[K])|(pawn[D][target]&p.pc[P])
    |(rook(target,o)&(p.pc[R]|p.pc[Q]))|(bishop(target,o)&(p.pc[B]|p.pc[Q]));
 return __builtin_popcountll(attackers&enemy);
}
string royalMove(string s){
 if(s[5]!='K')return "f2e1";
 if(s[13]!='P')return s[4]=='Q'?"d1e2":"g2g3";
 if(s[23]=='P')return s[21]!='.'?"g1f3":s[4]=='Q'?"c1e3":"d2e3";
 return s[4]=='Q'?"d1d2":s[12]=='Q'?"d2e3":"e3f2";
}
bool endRoyal(string s){
 return s[5]=='K'&&(s[14]=='Q'||(s[23]=='P'&&(s[22]=='N'||s[13]=='Q')));
}
void walk(const Board& p,int n,const Line& plan,int fuel){
 assert(p.ep<0&&1<=n&&n<=3&&!p.checked(D));
 const string b=layout(p,n);
 const bool kingRoute=plan==Line{"return"};
 if(plan.empty()||(kingRoute&&endRoyal(b))){
  assert(roots.count(b));usedRoots.insert(b);bridges++;return;
 }
 assert(fuel>0);
 const Key id=key(p,n,plan);
 if(seen.count(id))return;
 p.each<0>(!D,[&](M m){
  Board q=p.moved(!D,m),r;
  if(q.checked(!D))return false;
  edges++;
  bool cap=takes(p,!D,m), inside=local(m.b);
  int left=n-cap;
  if(!left){assert(!q.checked(D)||choice(q,false));hostile++;return false;}
  if(kingRoute){
   assert(left==1);
   bool ok=reply(q,royalMove(b),r,false);
   if((inside||!ok)&&choice(q,true)){friendly++;return false;}
   assert(!inside);
   if(!ok)assert(reply(q,"g2g3",r,false));
   walk(r,1,plan,fuel-1);return false;
  }
  Line todo;
  if(inside){
   if(left==1&&choice(q,true)){friendly++;return false;}
   todo=book.at({b,rel(m.b)});
   if(todo.front()=="king"){
    assert(left==2&&rel(m.b)==13);
    todo={"e1f2","return"};
   }
  }else{
   assert(!cap);todo=plan;
   if(n==3&&todo==Line({"d1d2","e2e3","g1f3"})&&f2Pressure(q)>=2)
     todo={"e2e3","d1d2","g1f3"};
  }
  assert(reply(q,todo.front(),r,inside));
  todo.erase(todo.begin());
  if(left>inside)walk(r,left-inside,todo,fuel-1);
  else friendly++;
  return false;
 });
 seen.insert(id);
}
int main(){
 init();
 string code,s,line;
 while(cin>>code){
  if(code=="root"){cin>>s;roots.insert(s);continue;}
  cin>>s;int target=cell(s);getline(cin,line);
  istringstream input(line);
  Line v;while(input>>s)v.push_back(s);
  assert(!v.empty());book[{code,target}]=v;
 }
 assert(!roots.empty()&&!book.empty());
 for(D=0;D<2;D++){
  seen.clear();edges=friendly=hostile=bridges=0;
  if(D)walk(start,3,normal,20);
  else{
   Board p;assert(reply(start,normal[0],p,false));
   walk(p,3,Line(normal.begin()+1,normal.end()),20);
  }
  cout<<(D?"Black":"White")<<" states "<<seen.size()<<" legal replies "<<edges
      <<" third hostile captures "<<hostile<<" own finishes "<<friendly<<" transfers "<<bridges<<endl;
 }
 assert(usedRoots==roots);
 cout<<"Checked "<<usedRoots.size()<<" handoffs with both colors in original coordinates."<<endl;
}
