#include "b7_phase.hpp"
using namespace B7Event;
vector<int> split(const char*s){
 vector<int> v;stringstream a(s);string x;
 while(getline(a,x,','))v.push_back(stoi(x));
 return v;
}
int main(int argc,char**argv){
 if(argc<12)return 2;
 init();int first=atoi(argv[1]),op=atoi(argv[2]),u=atoi(argv[3]),x=atoi(argv[4]),
 type=atoi(argv[5]),lo=atoi(argv[6]),hi=atoi(argv[7]),dep=atoi(argv[8]),col=atoi(argv[10]),phase=atoi(argv[11]);
 Watch::effort=atoll(argv[9]);
 State s=event(first,op,u,x);
 for(int i=12;i<argc;i++){
   vector<int> v=split(argv[i]);
   if(v.size()==2){if(!take_or_move(s,v[0],v[1]))return 2;}
   else if(v.size()==4){
     bool seen=false;State next;
     all_events(s,[&](int a,int b,int c,int d,bool promo,const State&w){
       if(!promo&&a==v[0]&&b==v[1]&&c==v[2]&&d==v[3]){if(seen)abort();seen=true;next=w;}
     });
     if(!seen)return 2;s=next;
   }else if(v.size()==3){
     int q=v[1],j=v[2];if(v[0]!=3||j<0||j>=s.w.n||q<32||q>=64)return 2;
     Foe f=s.w.a[j];if(!unit(f)||!(f.reach(s.b.o|s.w.o)&bit(q)))return 2;
     s.w=s.w.drop(j,true);s.known=s.known.add(Foe(q,f.k));
   }else return 2;
 }
 cout<<"leaf";for(int i=1;i<argc;i++)cout<<" "<<argv[i];cout<<" budget "<<s.d<<" "<<s.w.quota<<" reserve "<<s.w.s<<endl;
 if(!phase)return 2;
 int n=0,gap=0;
 all_events(s,[&](int op2,int j,int a,int k,bool prom,const State& v){
   if(type>=0&&type!=op2)return;
   if(prom)abort();long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<op2<<" "<<j<<" "<<a<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(Watch::cuts-before)<<endl;
   ++n;gap+=!ok;
 },phase==1);
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
