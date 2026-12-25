#define main separate
#include "early.cpp"
#undef main
// Same position after White's fourth move, with same remaining budgets.
// We ignore draw rights, as all witnesses work even if draws are ignored.
using FullKey=array<U,11>;
FullKey encode(const Board&q,int quota){
 FullKey a{q.side[0],q.side[1]};
 copy(q.pc,q.pc+6,a.begin()+2);
 a[8]=q.ep+1;a[9]=q.rights;a[10]=quota;return a;
}
void collect(int n,int u){
 first=n;stop=3;t=u;firsts=waitcount=moved=0;
 for(auto& arr:row)for(auto& r:arr)r.clear();
 scan(start);
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();
 Home b(start);b=b.go(1,18).go(11,19).go(2,20);
 set<FullKey> supplied;
 for(int u=24;u<32;++u){
   collect(3,u);
   for(int s=0;s<32;++s)for(auto& r:row[s])for(auto&q:r)
     supplied.insert(encode(q,3-!!(b.o&bit(s))));
 }
 collect(2,atoi(argv[1]));
 int n=0,trans=0;
 for(int s=0;s<32;++s)for(auto& r:row[s])for(auto&q:r){
   int quota=3-!!(b.o&bit(s));++n;
   if(supplied.count(encode(q,quota))){++trans;continue;}
   cerr<<s<<" "<<n<<" @"<<clock()*1e-6<<endl;
   if(!answer(q,quota))return 1;
 }
 if(!firsts||core!=half)return 1;
 cout<<first<<" "<<stop<<" 0 32 "<<t<<" first "<<firsts<<" second "<<n<<" waits "<<waitcount<<" of which departures "<<moved<<" PASS"<<endl;
 cout<<"transpositions "<<trans<<endl;
}
