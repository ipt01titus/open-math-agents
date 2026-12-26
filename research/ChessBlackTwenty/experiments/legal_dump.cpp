#include "rules.hpp"
// Independent comparison with python-chess of BOTH the legal move
// generator and every generated child's board, rights and e.p. square.
string square(int i){string s="a8";s[0]+=i%8;s[1]-=i/8;return s;}
int main(){
 init();int id,c,d,n;while(cin>>id>>c>>d>>n){Board b;cin>>b.side[0]>>b.side[1];for(BB &u:b.pc)cin>>u;cin>>b.ep>>b.rights;
   b.each<0>(c,[&](M m){
     if((b.pc[K]&b.side[!c]&bit(m.b))||b.moved(c,m).checked(c))return false;
     Board z=b.moved(c,m);cout<<square(m.a)<<square(m.b)<<(m.u==m.t?"":string(1,"pnbrqk"[m.u]));
     cout<<" "<<z.side[0]<<" "<<z.side[1];for(BB k:z.pc)cout<<" "<<k;cout<<" "<<z.ep<<" "<<z.rights<<"\n";
     return false;
   });cout<<"end"<<endl;
 }
}
