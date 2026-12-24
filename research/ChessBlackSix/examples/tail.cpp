// Reuse exactly the full-board solver, with one landing remaining.
#define main captureGroups
#include "../early/captures.cpp"
#undef main
int squareOf(char f,char r){return (f-'a')+8*('8'-r);}
int main(){
 init();
 for(string name:{"a8R","c8R","c8N"}){
   string line; if(!getline(cin,line))return 1;
   istringstream input(line);
   string s; if(!(input>>s)||s!=name)return 1;
   Board p=start;
   int side=1,landings=0;
   while(input>>s){
     if(s.size()!=4)return 1;
     int from=squareOf(s[0],s[1]),to=squareOf(s[2],s[3]);
     if(side==1&&to<32)landings++;
     Board q;
     if(!p.each<0>(side,[&](M m){
       if(m.a!=from||m.b!=to||m.u!=m.t)return false;
       q=p.moved(side,m);
       return !q.checked(side);
     }))return 1;
     p=q;side=!side;
   }
   if(side||landings!=4)return 1;
   bool ok=false;
   for(int depth=0;depth<=4&&!ok;depth++){
     ok=p.each<0>(0,[&](M a){
       if(a.b>=32)return false;
       auto q=p.moved(0,a);
       if(q.checked(0))return false;
       if(!qualifies(q,1)&&!lateLocal(q,1)&&!(depth&&enter(q,1,depth)))return false;
       string m=a.uci();m[1]='8'-(m[1]-'1');m[3]='8'-(m[3]-'1');
       cout<<name<<" "<<m<<" search allowance "<<depth<<" PASS"<<endl;
       return true;
     });
   }
   if(!ok)return 1;
 }
}
