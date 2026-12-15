// C++17. Replay with parity of the reduced slope instead of parity of x.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <utility>
#include <numeric>
#include <algorithm>
using namespace std;
using Z=int64_t;
using State=pair<Z,int>;
using Set=vector<State>;
void require(bool b) { if(!b) { fputs("invalid certificate\n",stderr); exit(1); } }
Z odd(Z n) { require(n!=0); while(n%2==0)n/=2; return n<0?-n:n; }

bool replay(int R, int a, Set v, int begin, int finish, bool separate, int limit) {
    Set w;
    bool postponed=false;
    for(int i=begin;i<=finish && !v.empty();i++) {
        const Z t=Z(R)+i, m=abs(a+3LL*i), k=odd(i);
        w.clear();
        for(auto [y,s]:v) {
            if(y>=max(6*(t-1),Z(0)) || y<=min(6*(t-6),Z(0))-6) continue;
            if(separate && !y && t==6) { postponed=true; continue; }
            const Z f=gcd(abs(y),k);
            const int x=(abs(y)+s)%2;
            if(m%2==1 || x==1) {
                if(f==1) w.emplace_back(y+t,1-s);
                else w.emplace_back(y/f,s);
            } else {
                for(Z h=2;m%h==0 && y%h==0;h*=2) {
                    const Z z=y/(h*f);
                    w.emplace_back(z,1-abs(z)%2);
                    if((m/h)%2) w.emplace_back(z,abs(z)%2);
                }
            }
        }
        sort(w.begin(),w.end());
        w.erase(unique(w.begin(),w.end()),w.end());
        swap(v,w);
    }
    if(!v.empty()) return false;
    if(!postponed) return true;
    int p=1;
    while(p<=(R-6)/2) p*=2;
    require(p<=R-6 && 2*p>R-6 && p>limit);
    return replay(R,a,{{0,0},{0,1}},-p,-p+limit,false,limit);
}

#ifndef WINDOW_LIBRARY
int main(int argc,char **argv) {
    require(argc==3);
    int l=atoi(argv[1]), r=atoi(argv[2]);
    require(7500001<=l && l<=r && r<=10000000);
    vector<bool> seen(r-l+1);
    int R,a,j,L,n=0,pos=0;
    while(scanf("%d %d %d %d",&R,&a,&j,&L)==4) {
        require(l<=R && R<=r && !seen[R-l]);
        require(a%2 && a%3 && abs(a)<=4*R);
        require(0<=j && j<=10000 && 0<L && L<=1000000);
        Set v;
        if(j) {
            for(Z y=-6*j-41;y<0;y++)
                for(int s:{0,1}) v.emplace_back(y,s);
            require(replay(R,a,v,-R-j,-R+L,true,L));
        } else {
            for(Z p=1;p<=6*R;p*=2)
                for(int s:{0,1}) for(Z y:{p,p+R}) v.emplace_back(y,s);
            require(replay(R,a,v,1,L,false,L));
            pos++;
        }
        seen[R-l]=true;
        n++;
    }
    require(feof(stdin) && n==r-l+1);
    printf("Verified %d distinct offsets, %d near -R and %d positive.\n",n,n-pos,pos);
}

#endif
