// External test for CleanRoot. Adapted from the earlier extensions.cpp.
// Check row pairs, then inspect every surviving family. Additionally use private neighbours.
// Input format from generate.cpp, unchanged. No graph census is trusted by Lean.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
#include <string>
#include <cassert>
#include <chrono>

using Mask=unsigned;
using Key=std::array<uint64_t,3>;
static int size(Mask m) {return __builtin_popcount(m);}
static int first(Mask m) {return __builtin_ctz(m);}
constexpr Mask full=(1u<<20)-1;
constexpr int limit=512;
using Choices=std::array<Mask,limit>;
using Counts=std::array<uint64_t,16>;

struct Search {
    Mask graph[20], deg6, deg5, deg4, deg3, deg2;
    Choices choices[8];
    int rowCount, minRow;
    std::vector<std::array<Mask,27>> exceptions;
    Mask selected[7];
    bool passes(int cutoffSize) {
        for(unsigned J=1; J<128; ++J) {
            if(size(J)!=cutoffSize) continue;
            Mask r=full;
            for(unsigned t=J;t;t&=t-1) r&=~selected[first(t)];
            if(alpha(r)>7-cutoffSize) return false;
        }
        return true;
    }
    bool codegrees() {
        Mask n[28]{};
        std::copy_n(graph,20,n);
        for(int i=0;i<7;++i) {
            n[27]|=1u<<(20+i);
            n[20+i]=selected[i]|(1u<<27);
            for(Mask t=selected[i];t;t&=t-1) n[first(t)]|=1u<<(20+i);
        }
        for(int i=0;i<28;++i)
            for(int j=0;j<i;++j) {
                if(n[i]&(1u<<j)) continue;
                if(size(n[i]&~n[j])<3 || size(n[j]&~n[i])<3 ||
                   size(n[i]|n[j])<9) return false;
            }
        return true;
    }
    bool eligible(Mask m) {
        if(size(m)<minRow) return false;
        for(Mask t=full^m;t;t&=t-1)
            if(size(m&~graph[first(t)])<2) return false;
        return true;
    }
    Counts nodes{};
    // Lazy dynamic programming. Each entry belongs to a single input graph.
    std::vector<uint32_t> memo=std::vector<uint32_t>(full+1);
    uint32_t version=0;

    int alpha(Mask set) {
        if(!set) return 0;
        if((memo[set]&~15u)==version) return memo[set]&15;
        Mask rest=set&(set-1);
        int a=1+alpha(rest&~graph[first(set)]);
        if(a<size(rest)) a=std::max(a,alpha(rest));
        memo[set]=version+a;
        return a;
    }

    void maximal(Mask chosen,Mask possible,Mask earlier) {
        if(!possible) {
            if(!earlier && eligible(chosen)) {
                if(rowCount==limit) std::abort();
                choices[0][rowCount++]=chosen;
            }
            return;
        }
        // Bron-Kerbosch on the complement, branching on a pivot
        // and its original-graph neighbours.
        int v=first(possible);
        Mask branch=possible & (graph[v]|(1u<<v));
        while(branch) {
            Mask b=branch&-branch;
            branch-=b;
            possible-=b;
            Mask adj=~graph[first(b)];
            maximal(chosen|b,possible&adj,earlier&adj);
            earlier|=b;
        }
    }

    void extend(int k,int count,Mask once,Mask twice,Mask three,Mask four,Mask five) {
        ++nodes[k];
        if(!count) return;
        auto &current=choices[k];
        auto &next=choices[k+1];
        // Branch on a vertex absent so far. The first chosen row meeting
        // that pivot is unique up to row order. Earlier non-meeting rows
        // remain available. The private-neighbour bound excludes duplicates.
        Mask missing=full^once;
        Mask pivot=0;
        if(missing) {
            for(Mask group:{deg6,deg5,deg4,deg3,deg2,full}) {
                if(group&missing) {pivot=(group&missing)&-(group&missing);break;}
            }
        }
        for(int i=0;i<count;++i) {
            Mask row=current[i];
            if(pivot && !(row&pivot)) continue;
            selected[k]=row;
            if(k==6) {
                if((once|row)!=full) continue;
                ++nodes[7];
                std::array<Mask,27> record;
                std::copy_n(graph,20,record.begin());
                std::copy_n(selected,7,record.begin()+20);
                exceptions.push_back(record);
                bool pass=codegrees();
                if(pass) ++nodes[8];
                if(passes(3)) {
                    ++nodes[9];
                    if(pass) ++nodes[10];
                    if(passes(4)) {
                        ++nodes[11];
                        if(pass) ++nodes[12];
                        if(passes(5)) {
                            ++nodes[13];
                            if(pass) ++nodes[14];
                            if(passes(6) && passes(7)) ++nodes[15];
                        }
                    }
                }
                continue;
            }
            Mask nextOnce=once|row;
            Mask nextTwice=twice|(once&row);
            Mask nextThree=three|(twice&row);
            Mask nextFour=four|(three&row);
            Mask nextFive=five|(four&row);
            Mask closed=(deg6&nextOnce)|(deg5&nextTwice)|(deg4&nextThree)
                       |(deg3&nextFour)|(deg2&nextFive);
            int nextCount=0;
            Mask possibleUnion=nextOnce;
            for(int j=0;j<count;++j) {
                Mask b=current[j];
                if(j<i && (!pivot || (pivot&b))) continue;
                if(closed&b) continue;
                if(size(row&~b)<3 || size(b&~row)<3 || size(row|b)<8) continue;
                bool ok=true;
                if(alpha(full&~row&~b)>5) ok=false;
                if(ok) {
                    next[nextCount++]=b;
                    possibleUnion|=b;
                }
            }
            if(possibleUnion!=full) continue;
            extend(k+1,nextCount,nextOnce,nextTwice,nextThree,nextFour,nextFive);
        }
    }

    bool test(const Key &key, int m) {
        minRow=m>=48?6:4;
        std::fill_n(graph,20,0);
        for(int i=0;i<20;++i) for(int j=0;j<i;++j) {
            int p=i*(i-1)/2+j;
            if((key[p/64]>>(p%64))&1) {
                graph[i]|=1u<<j;
                graph[j]|=1u<<i;
            }
        }
        deg6=deg5=deg4=deg3=deg2=0;
        for(int v=0;v<20;++v) {
            Mask b=1u<<v;
            switch(size(graph[v])) {
                case 6:deg6|=b;break;
                case 5:deg5|=b;break;
                case 4:deg4|=b;break;
                case 3:deg3|=b;break;
                case 2:deg2|=b;break;
                default:std::abort();
            }
        }
        if(deg2) return false;
        Mask pivots=deg3?deg3:deg4;
        if(!pivots) std::abort();
        int highest=0;
        for(Mask t=pivots;t;t&=t-1) {
            int w=0;
            for(Mask p=graph[first(t)];p;p&=p-1) w+=size(graph[first(p)]);
            highest=std::max(highest,w);
        }
        if(m-highest>(deg3?35:30)) return false;
        version+=16;
        if(!version) {std::fill(memo.begin(),memo.end(),0);version=16;}
        rowCount=0;
        maximal(0,full,0);
        extend(0,rowCount,0,0,0,0,0);
        return true;
    }
};

int main(int argc,char **argv) {
    if(argc!=7) return 1;
    int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]),threads=std::stoi(argv[3]);
    size_t maxCount=std::stoull(argv[4]);
    if(lo<44 || hi>49 || lo>hi || threads<1 || threads>64) return 1;
    std::ifstream input(argv[5],std::ios::binary|std::ios::ate);
    if(!input || size_t(input.tellg())%sizeof(Key)) return 2;
    size_t n=size_t(input.tellg())/sizeof(Key);
    if(maxCount) n=std::min(n,maxCount);
    std::vector<Key> keys(n);
    input.seekg(0);
    if(!input.read(reinterpret_cast<char*>(keys.data()),n*sizeof(Key))) return 3;
    std::atomic<size_t> cursor{0};
    std::vector<std::thread> pool;
    using PerSize=std::array<Counts,50>;
    std::vector<PerSize> stats(threads);
    std::vector<std::vector<std::array<Mask,27>>> out(threads);
    auto start=std::chrono::steady_clock::now();
    for(int t=0;t<threads;++t) pool.emplace_back([&,t]{
        Search search;
        while(true) {
            size_t i=cursor++;
            if(i>=n) break;
            if(i%100000==0) std::cerr << "at " << i << " after "
                << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << " s\n";
            auto &key=keys[i];
            int e=0;
            for(auto w:key) e+=__builtin_popcountll(w);
            if(e<lo || e>hi) continue;
            search.nodes.fill(0);
            search.test(key,e);
            for(int j=0;j<16;++j) stats[t][e][j]+=search.nodes[j];
        }
        out[t].swap(search.exceptions);
    });
    for(auto &th:pool) th.join();
    std::vector<std::array<Mask,27>> records;
    for(const auto &vec: out) records.insert(records.end(),vec.begin(),vec.end());
    std::sort(records.begin(),records.end());
    std::ofstream output(argv[6]);
    for(const auto &row: records) {
        for(int i=0;i<27;++i) output << (i?" ":"") << row[i];
        output << "\n";
    }
    output.close();
    if(!output) return 4;
    for(int e=lo;e<=hi;++e) {
        std::cout << e;
        for(int j=0;j<16;++j) {
            uint64_t sum=0;
            for(auto &s:stats) sum+=s[e][j];
            std::cout << " " << sum;
        }
        std::cout << "\n";
    }
    std::cerr << "finished in " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << " s\n";
}
