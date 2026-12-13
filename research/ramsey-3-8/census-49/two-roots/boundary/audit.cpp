// Re-read the independent 20-vertex census. The proof never imports this code.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
using namespace std;
using Key=array<uint64_t,3>;
int pc(unsigned m){return __builtin_popcount(m);}
int lo(unsigned m){return __builtin_ctz(m);}
int main(int argc,char**argv) {
    if(argc!=2)return 1;
    ifstream src(argv[1],ios::binary);
    Key k;
    map<tuple<int,int,int,int>,long> count;
    int n=0,rare=0,cap=0,thin=0;
    while(src.read((char*)&k,sizeof(k))){
        ++n;
        unsigned g[20]={};
        int deg[20]={};
        int edges=0,d=7;
        for(int i=0,b=0;i<20;i++)for(int j=0;j<i;j++,b++){
            if((k[b/64]>>(b%64))&1){
                g[i]|=1u<<j;
                g[j]|=1u<<i;
                ++edges;
            }
        }
        for(int i=0;i<20;i++)d=min(d,deg[i]=pc(g[i]));
        unsigned L=0;
        int best=-1,low=20;
        for(int i=0;i<20;i++)if(deg[i]==d){
            L|=1u<<i;
            int cost=0;
            for(unsigned t=g[i];t;t&=t-1)cost+=deg[lo(t)];
            if(cost<best)continue;
            if(cost>best){best=cost;low=20;}
            for(unsigned z=0xfffffu&~(g[i]|(1u<<i));z;z&=z-1)low=min(low,pc(g[lo(z)]&~g[i]));
        }
        int e=edges-best;
        if(d==4 && e>=31){
            ++cap;
            cout<<"boundary "<<edges<<" "<<e<<" "<<pc(L)<<" "<<low;
            for(int i=0;i<20;i++)cout<<" "<<g[i];
            cout<<"\n";
            if(edges==49 && pc(L)>=6)++thin;
        }
        if(d==4 && low>=4){
            ++rare;
            if(rare<=3){
                cout<<"dense "<<edges<<" "<<e<<" "<<pc(L)<<" "<<low;
                for(int i=0;i<20;i++)cout<<" "<<g[i];
                cout<<"\n";
            }
        }
        count[{d,edges,e,low}]++;
    }
    for(auto &rec:count){
        auto [d,m,e,r]=rec.first;
        cout<<d<<" "<<m<<" "<<e<<" "<<r<<" "<<rec.second<<"\n";
    }
    cout<<"summary "<<n<<" "<<cap<<" "<<thin<<" "<<rare<<"\n";
    return n==6974064?0:2;
}
