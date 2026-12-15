#define REPLAY_LIBRARY
#include "replay.cpp"
#include <set>
int main() {
    int a,r,C,K,e;
    std::set<int> seen;
    while(scanf("%d %d %d %d %d",&a,&r,&C,&K,&e)==5) {
        need(a>=7500001 && a<=10000000 && seen.insert(a).second);
        need(replay(a,r,C,K,e));
    }
    need(feof(stdin) && seen.size()==466);
    printf("Verified %zu additional representatives with slopes modulo 16.\n",seen.size());
}
