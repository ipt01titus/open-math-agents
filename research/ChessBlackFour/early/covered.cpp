// Reuse the local synthesis functions from the two-capture certificate.
#define main make_full_table
#include "../double/emit.cpp"
#undef main

int main(int argc,char**argv){
 init();area=0xffffff;
 assert(argc==3);
 ofstream out(argv[2]); assert(out);
 ifstream plan(argv[1]);int length;string layout;
 assert(plan>>length>>layout);assert(layout.size()==24);
 Board b;
 for(int k=1;k<length;k++){
   string m;assert(plan>>m);
   b=b.move(sq(m),sq(m.substr(2)));
   if(m=="e1g1")b=b.move(7,5);
   if(b.o&~area)continue;
   assert(b.safe());
   for(int t=0;t<24;t++){
     string s=response(b,2,t,true);
     if(!s.empty()&&s!=".")out<<k<<" "<<name(t)<<" "<<s<<"\n";
   }
   out.flush();
 }
 for(size_t index=0;index<queueOfStates.size();++index){
  auto [n,mask,layout]=queueOfStates[index];area=mask;
  Board b(layout);assert(ready(b,n));
  auto [i,j]=waiting.at({n,area,layout});
  add(b.move(i,j),n);
  cout<<n<<" "<<hex<<area<<dec<<" "<<layout<<" "<<name(i)<<name(j);
  for(int t=0;t<24;t++)cout<<" "<<response(b,n,t,true);
  cout<<"\n";
 }
}
