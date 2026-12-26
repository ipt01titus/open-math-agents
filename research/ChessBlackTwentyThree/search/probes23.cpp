#define PARTITION22_LIBRARY
#include "../../ChessBlackTwentyTwo/search/partition22.cpp"
// Investigate independent generic escape and nonwait frontiers.
// No positive result is taken from a previous log. All cutoffs are OPEN.
State root23(int mode){
 State s=event(R,1,1,R);
 if(!take_or_move(s,mode==0?18:11,mode==1?2:3))abort();
 if(mode==3||mode==4||mode==5){if(!take_or_move(s,3,1))abort();}
 if(mode==4&& !take_or_move(s,1,2))abort();
 if(mode==5&& !take_or_move(s,20,11))abort();
 if(mode==6&& !take_or_move(s,20,11))abort();
 return s;
}
void prmove(const Home&b,const Home&c){int f=fst(b.o&~c.o),t=fst(c.o&~b.o);
 if(t>=64){U changed=0;for(int z=0;z<6;z++)changed|=b.pc[z]^c.pc[z];t=fst(changed&c.o);}
 cout<<f<<" "<<t;}
int main(int argc,char**argv){
 if(argc!=4)return 2;init();int mode=atoi(argv[1]);Watch::effort=atoll(argv[2]);int op=atoi(argv[3]);State s=root23(mode);
 cout<<"root "<<mode<<" d "<<s.d<<" q "<<s.w.quota<<" n "<<s.w.n<<" stock "<<s.w.s<<endl;
 if(op==0){
   auto visit=[&](const Home&c,const White&w){
     bool safe=w.safe(c);
     bool ok=safe&&Watch::limited([&](){return w.keep(c,s.d);});
     cout<<"candidate ";prmove(s.b,c);cout<<" "<<(ok?"PASS":safe?"OPEN":"UNSAFE")<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
     return false;
   };
   s.w.captures(s.b,visit);
   waits(s.b,s.w.o,[&](const Home&c){return visit(c,s.w);});
   if(core==half&&!(s.w.o&0xff000000ULL)){U p=s.b.pc[P]&0xff00;while(p){int f=pop(p);if(!((s.b.o|s.w.o)&(bit(f+8)|bit(f+16))))visit(s.b.go(f,f+16),s.w);}}
 }else{
   // Enumerate all charged moves and departures of the completely
   // unobserved class. Every open element is a diagnostic only.
   int n=0,open=0;
   all_events(s,[&](int a,int j,int t,int k,bool prom,const State&v){
     if(!a)return;++n;
     bool ok=!prom&&(v.d==0?v.w.lives(v.b):Watch::generic(v.b,v.w,v.d));
     if(!ok){++open;cout<<"open "<<a<<" "<<j<<" "<<t<<" "<<k<<" d "<<v.d<<" q "<<v.w.quota<<" @"<<clock()*1e-6<<endl;}
   },false);
   cout<<"summary "<<n<<" open "<<open<<" cuts "<<Watch::cuts<<endl;
 }
}
