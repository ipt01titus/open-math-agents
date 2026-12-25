#define main separate
#include "early.cpp"
#undef main
// Two landings on turns two and three. When Qh5 and Ba6/Bb5
// occur in either order try ...Nf6 before the default ...Be6.
int main(){
 init();first=stop=2;
 Home b(start);b=b.go(1,18).go(11,19);
 for(int u:{16,25,31,23}){
   t=u;firsts=waitcount=moved=0;
   for(auto& arr:row)for(auto& r:arr)r.clear();
   scan(start);
   int n=0;
   int hi=t==31?28:32;
   for(int s=0;s<hi;++s)for(int x=0;x<6;++x)for(const auto&q:row[s][x]){
     cerr<<t<<" "<<s<<" "<<x<<" "<<n<<" @"<<clock()*1e-6<<endl;
     int quota=3-!!(b.o&bit(s));
     U foes=q.side[1];
     bool preferred=(foes&q.pc[Q]&bit(31))&&(foes&q.pc[B]&(bit(16)|bit(25)));
     if(t==23){if(!Exact::trial(play(q,plan.at(3)),4,quota,0))return 1;++n;continue;}
     if(preferred && Exact::trial(play(q,plan.at(3)),4,quota,(foes&bit(16))?0:1)){++n;continue;}
     if(!answer(q,quota)){cerr<<"gap"<<endl;return 1;}
     ++n;
   }
   if(!firsts||core!=half)return 1;
   cout<<first<<" "<<stop<<" 0 "<<hi<<" "<<t<<" first "<<firsts<<" second "<<n<<" waits "<<waitcount<<" of which departures "<<moved<<" PASS"<<endl;
 }
 return 0;
}
