// C++17. A finite cover by congruence classes. R is just a residue here.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int K=50, P=255255, Z=6*K+41;
struct Row {
    int val[Z+1]={}, list[Z+1], size=0;
    void put(int z,int bits) {
        if(z>Z) return; // above even the largest input bound
        if(!val[z]) list[size++]=z;
        val[z]|=bits;
    }
    void clear() {
        for(int i=0;i<size;i++) val[list[i]]=0;
        size=0;
    }
};
vector<int> factors[Z+1][Z+1];
int known[P+K];
bool empty_window(int r, int C) {
    Row rows[2];
    for(int z=1;z<=Z;z++) rows[K%2].put(z,3);
    for(int j=K;j>0;j--) {
        Row& in=rows[j%2];
        Row& out=rows[(j-1)%2];
        int m=abs(C-3*j);
        assert(m!=0);
        int M=m&-m, D=known[r%P+j];
        for(int idx=0;idx<in.size;idx++) {
            int z=in.list[idx], bits=in.val[z];
            if(z>6*j+41) continue;
            for(int f:factors[z][gcd(z,D)]) {
                int b=M==1 ? bits : bits&2;
                if(b) {
                    if(f==1) out.put(z+j,(j%2==0 && b!=3)?3-b:b);
                    else out.put(z/f,b);
                }
                if(M>1 && (bits&1))
                    for(int h=2;h<=M && z%h==0;h*=2)
                        out.put(z/(h*f),h<M?2:3);
            }
        }
        in.clear();
        if(out.size==0) return true;
    }
    return false;
}
int main() {
    for(int i=0;i<P+K;i++) known[i]=gcd(i,P);
    for(int z=1;z<=Z;z++)
        for(int f=1;f<=z;f+=2)
            if(z%f==0) factors[z][gcd(f,P)].push_back(f);
    int totals[2]={}, example=-1;
    for(int r=0;r<2*P;r++) {
        for(int C:{1,2,-1,-2,4,5,-4,-5,7,8,-7,19,13,10,-10,16}) {
            if((r+C)%2==0) continue;
            if(empty_window(r,C)) {
                if(r==3440) example=C;
                totals[r%2]++;
                cout<<r<<" "<<C<<"\n";
                break;
            }
        }
    }
    cerr<<"Excluded mod "<<2*P<<": even "<<totals[0]<<", odd "<<totals[1]
        <<", total "<<totals[0]+totals[1]<<", witness C at r=3440: "<<example<<"\n";
}
