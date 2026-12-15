// C++17. Print one certificate for every offset excluded by a signed window.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = long long;
I low(I x) { assert(x); return x & -x; }
using Row = vector<pair<int,int>>;

// Bit 0 allows even x, bit 1 allows odd x. Here 3B = a in the 2-adic test.
bool dead(int R, int a, int start, int end, int jump) {
    Row row, next;
    if (start==0) {
        for(int p=1;p<=6*R;p*=2) {
            row.emplace_back(p,3);
            row.emplace_back(p+R,3);
        }
    } else {
        for(int y=-6*start-41;y<=-1;++y) row.emplace_back(y,3);
    }
    bool zero=false, canJump=true;
    for(int i=start ? -R-start : 1, last=start ? end-R : end;;++i) {
        if (row.empty()) {
            if (!zero) return true;
            // Continue the postponed zero state at the first power of two.
            int p=1;
            while(2*p<=R-6) p*=2;
            i=-p;
            canJump=false;
            last=i+jump;
            row.emplace_back(0,3);
            zero=false;
        }
        if(i>last) return false;
        int t=R+i, k=abs(i)/low(i);
        I M=low(a+3LL*i);
        next.clear();
        for (auto [y,mask]:row) {
            if (y<6*min(t-6,0)-5 || y>=6*max(t-1,0)) continue;
            if (canJump && y==0 && t==6) { zero=true; continue; }
            int f=gcd(k,abs(y));
            int b = (M==1 ? mask : mask & 2);
            if(b) {
                if(f==1) next.emplace_back(y+t, (t%2==0 && b!=3)?3-b:b);
                else next.emplace_back(y/f,b);
            }
            if(M>1 && (mask&1)) {
                for(I h=2;h<=M && y%h==0;h*=2)
                    next.emplace_back(int(y/(h*f)), h<M?2:3);
            }
        }
        sort(next.begin(),next.end());
        row.clear();
        for (auto v:next) {
            if(row.empty() || row.back().first!=v.first) row.push_back(v);
            else row.back().second |= v.second;
        }
    }
}

#ifndef WINDOW_LIBRARY
int main(int argc, char **argv) {
    assert(argc==3);
    int l=atoi(argv[1]),r=atoi(argv[2]);
    assert(7500001<=l && l<=r && r<=10000000);
    vector<int> todo;
    for(int R=l;R<=r;++R) todo.push_back(R);
    for(auto sides: vector<pair<int,int>>{{8,120},{32,400},{0,400},{120,4000},{0,10000},{400,20000}}) {
        int start=sides.first, end=sides.second;
        vector<int> rest;
        for(int R:todo) {
            bool killed=false;
            for(int C:{1,2,-1,-2,5,4,-5,-4,7,8,-7,-8,11,10,-11,-10}) {
                int a=(start ? 3*R : 0)+C;
                if (a%2==0) continue;
                if(dead(R,a,start,end,end)) {
                    cout<<R<<" "<<a<<" "<<start<<" "<<end<<"\n";
                    killed=true;
                    break;
                }
            }
            if (!killed) rest.push_back(R);
        }
        swap(todo,rest);
        cerr<<l<<".."<<r<<" start="<<start<<" end="<<end<<" remaining "<<todo.size()<<endl;
        if(todo.empty())break;
    }
    for(int R:todo) cerr<<"missing "<<R<<'\n';
    return todo.empty()?0:1;
}

#endif
