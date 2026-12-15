// C++17. Search certificates with d=8. R is a representative, not a cutoff on the period.
#include <cstdint>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <vector>
#include <numeric>
using namespace std;

constexpr int D=8, Kmax=200, Emax=20000, H=6*D*(Kmax+Emax+10);
struct Row {
    vector<int> keys;
    vector<unsigned char> parity;
    Row():parity(2*H+1,0) {}
    void put(int y,int bits) {
        if(!y) return; // the zero trap
        assert(-H<=y && y<=H);
        unsigned char &cell=parity[H+y];
        if(!cell) keys.push_back(y);
        cell|=bits;
    }
    void clear() {
        for(int y:keys) parity[H+y]=0;
        keys.clear();
    }
};
Row rows[2];
int searchOne(int R,int r,int C,int K,int E) {
    rows[0].clear(); rows[1].clear();
    int t=r-D*K;
    for(int y=6*(t-7*D)+1;y<0;y++) rows[0].put(y,3);
    for(int j=-K;j<=E;++j,t+=D) {
        auto &cur=rows[(j+K)%2], &next=rows[(j+K+1)%2];
        int i=abs(t-D*R), w=abs(C+3*j), M=w & -w;
        bool flip=(R+C+j)%2!=0;
        for(int y:cur.keys) {
            if(y<=6*min(t-6*D,0)-6*D || y>=6*max(t-D,0)) continue;
            int bits=cur.parity[H+y];
            int b=M==1 ? bits:bits&2;
            if(!b && y%2) continue;
            int f=gcd(i,abs(y));
            if(b) {
                if(f==1) next.put(y+t, flip && b!=3?3-b:b);
                else next.put(y/f,b);
            }
            if(M>1 && (bits&1)) {
                for(int h=2;h<=M && y%h==0;h*=2)
                    next.put(y/f/h,h<M?2:3);
            }
        }
        cur.clear();
        if(next.keys.empty())return j;
    }
    return E+1;
}

int main(int argc,char **argv) {
    assert(argc==3);
    int l=atoi(argv[1]),u=atoi(argv[2]);
    assert(-100000000<=l && l<=u && u<=100000000);
    vector<int> pending;
    for(int R=l;R<=u;R++)pending.push_back(R);
    for(auto bounds: vector<pair<int,int>>{{3,240},{8,700},{8,2200},{12,12000}}) {
        int K=bounds.first,E=bounds.second,limit=E==240?5:E==700?7:4;
        vector<int> rest;
        int worst=-K;
        for(int R:pending) {
            bool found=false;
            for(int a=1;a<=limit && !found;a++) if(a%3) {
                for(int C:{a,-a}) {
                    for(int r:{3,5}){
                        int e=searchOne(R,r,C,K,E);
                        if(e>E)continue;
                        printf("%d %d %d %d %d\n",R,r,C,K,e);
                        worst=max(e,worst);
                        found=true;
                        break;
                    }
                    if(found)break;
                }
            }
            if(!found)rest.push_back(R);
        }
        pending.swap(rest);
        fprintf(stderr,"%d..%d K=%d E=%d worst=%d remaining=%zu\n",l,u,K,E,worst,pending.size());
        if(pending.empty())break;
    }
    for(int R:pending)fprintf(stderr,"unresolved %d\n",R);
    return pending.empty()?0:1;
}
