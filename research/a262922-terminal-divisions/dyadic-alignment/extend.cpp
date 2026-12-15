// Read the first full certificate file and the additional negative witnesses.
// Check the latter independently. Write the base R and its distance c.
#define WINDOW_LIBRARY
#include "verify.cpp"
#include <fstream>
#include <iostream>
#include <set>
int main(int argc,char **argv) {
    require(argc==3);
    const int first=7500001, last=10000000;
    vector<int> type(last-first+1);
    set<int> distances;
    int count=0;
    for(int pass=0;pass<=1;pass++) {
        ifstream input(argv[1+pass]);
        require(input.good());
        int R,a,j,L;
        while(input>>R>>a>>j>>L) {
            require(first<=R && R<=last);
            auto &state=type[R-first];
            require(state==pass);
            if(!j) { require(!pass); state=1; continue; }
            require(1<=j && j<=400 && L>0 && L<=20000);
            require(a%2 && a%3 && abs(a-3*R)<=128);
            if(pass) {
                Set v;
                for(Z y=-6*j-41;y<0;y++)
                    for(int s:{0,1}) v.emplace_back(y,s);
                require(replay(R,a,v,-R-j,-R+L,true,L));
                count++;
            }
            state=2;
            int p=1;
            while(p<=(R-6)/2) p*=2;
            if(R+400>=2*p) continue;
            require(distances.insert(R-p).second);
            cout<<R<<" "<<R-p<<"\n";
        }
        require(input.eof());
    }
    for(int t:type) require(t!=0);
    cerr<<"additional checks "<<count<<", distinct c "<<distances.size()<<"\n";
}
