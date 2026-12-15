// C++17. Replay with a slope modulo 16. No state bitmasks from the generator.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using Z=int64_t;
using States=vector<pair<Z,int>>;

void need(bool test) {
    if(!test) { fputs("invalid witness\n",stderr); exit(1); }
}
Z lowbit(Z n) { need(n>0); return n & -n; }

bool replay(int a,int r,int C,int K,int last) {
    need((r==3 || r==5) && 0<abs(C) && abs(C)<=7 && C%3);
    need(1<=K && K<=12 && -K<=last && last<=12000);
    Z b=8*((a+C)&1)-r;
    States cur,next;
    for(Z y=6*(r-8*K-56)+1;y<0;y++)
        for(int s=0;s<16;s++)
            if((y+b*s)%8==0) cur.emplace_back(y,s);
    for(int j=-K;j<=last && !cur.empty();j++) {
        Z t=8*j+r, i=t-8*a, M=lowbit(abs(C+3*j));
        next.clear();
        for(auto state:cur) {
            Z y=state.first;
            int s=state.second;
            if(y==0 || y<=min(6*(t-48),Z(0))-48 || y>=max(6*(t-8),Z(0))) continue;
            need(abs(y)<576000 && (y+b*s)%8==0);
            Z f=gcd(abs(y),abs(i));
            bool even=((y+b*s)%16==0);
            if(f==1 && (!even || M==1)) {
                if(y+t) next.emplace_back(y+t,(s+1)%16);
                continue;
            }
            for(Z h=1;h<=M && y%h==0;h*=2) {
                if((h>1)!=(even && M>1))continue;
                Z g=h*f, z=y/g;
                for(int u=0;u<16;u++) {
                    if((g*u-s)%16 || (z+b*u)%8)continue;
                    if(h<M && (z+b*u)%16==0)continue;
                    next.emplace_back(z,u);
                }
            }
        }
        sort(next.begin(),next.end());
        next.erase(unique(next.begin(),next.end()),next.end());
        swap(cur,next);
    }
    return cur.empty();
}

#ifndef REPLAY_LIBRARY
int main() {
    vector<bool> seen(40001,false);
    int a,r,C,K,e,count=0;
    while(scanf("%d %d %d %d %d",&a,&r,&C,&K,&e)==5) {
        need(-20000<=a && a<=20000 && a!=2 && a!=3 && !seen[a+20000]);
        need(replay(a,r,C,K,e));
        seen[a+20000]=true;
        count++;
    }
    need(feof(stdin) && count==39999);
    printf("Verified %d distinct representatives with slopes modulo 16.\n",count);
}

#endif
