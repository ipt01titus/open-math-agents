// Enumerate triangle-free graphs without independent k-sets, up to 20 vertices.
// Each graph is split at a minimum-degree vertex. Only the base graphs
// (non-neighbours) at the preceding independence bound are needed.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
#include <string>

using Mask = unsigned;
using Graph = std::array<Mask,20>;
using Key = std::array<uint64_t,3>;
static int degree(Mask x) { return __builtin_popcount(x); }
static unsigned first(Mask x) { return __builtin_ctz(x); }

// Refine an ordered partition by the number of neighbours in each splitter.
// At a tie, try all individualisations of one cell. The full 190-bit edge
// string, not a hash, is the comparison key. Input size is fixed per run.
struct Canonical {
    const Graph &g;
    int order;
    Key best = {UINT64_MAX, UINT64_MAX, UINT64_MAX};

    void visit(Graph cells, int size) {
        for(int p = 0; p < size && size < order; ++p) {
            Mask splitter = cells[p];
            for(int j = 0; j < size; ++j) {
                if(!(cells[j] & (cells[j]-1))) continue;
                unsigned parts[8] = {};
                for(Mask m = cells[j]; m; m &= m-1)
                    parts[degree(g[first(m)] & splitter)] |= m & -m;
                int count = 0;
                for(auto part : parts) if(part) ++count;
                if(count < 2) continue;
                // Keep the first part in place. Append the others in order.
                bool assigned = false;
                for(auto part : parts) if(part) {
                    if(!assigned) { cells[j] = part; assigned = true; }
                    else cells[size++] = part;
                }
            }
        }
        if(size == order) {
            Key code{};
            int position[20];
            for(int j = 0; j < order; ++j) position[first(cells[j])] = j;
            for(int i = 0; i < order; ++i) {
                for(Mask row = g[first(cells[i])]; row; row &= row-1) {
                    int j = position[first(row)];
                    if(j < i) {
                        int bit = i*(i-1)/2+j;
                        code[bit/64] |= uint64_t(1) << (bit%64);
                    }
                }
            }
            best = std::min(best,code);
            return;
        }
        int tie=-1;
        for(int i=0; i<size; ++i)
            if(degree(cells[i])>1 && (tie<0 || degree(cells[i])<degree(cells[tie]))) tie=i;
        for(Mask m=cells[tie]; m; m&=m-1) {
            auto next=cells;
            next[size]=m&-m;
            next[tie]^=next[size];
            visit(next,size+1);
        }
    }

    Key key() {
        Graph cells{};
        cells[0]=(1u<<order)-1;
        visit(cells,1);
        return best;
    }
};

static Graph decode(const Key &key,int n) {
    Graph graph{};
    for(int i=0; i<n; ++i) for(int j=0; j<i; ++j) {
        int bit=i*(i-1)/2+j;
        if((key[bit/64] >> (bit%64)) & 1) {
            graph[i] |= 1u<<j;
            graph[j] |= 1u<<i;
        }
    }
    return graph;
}

struct Job {
    Graph base;
    int n;
};

struct Generator {
    int order, k, cap;
    std::vector<Key> out;
    Graph base;
    int n,d;
    std::array<Mask,6> chosen;
    std::vector<Mask> rows;
    std::vector<uint8_t> alpha;
    std::array<std::array<Mask,32>,6> outside;

    // Break ties among minimum-degree vertices by maximizing the sum of
    // neighbour degrees. This is safe because every graph has such a root.
    void emit(int cost) {
        Graph g=base;
        for(int j=0; j<d; ++j) {
            g[n+j]=chosen[j] | (1u<<(order-1));
            g[order-1] |= 1u<<(n+j);
            for(Mask m=chosen[j]; m; m&=m-1) g[first(m)] |= 1u<<(n+j);
        }
        for(int i=0; i<n; ++i)
            if(degree(g[i])<d || degree(g[i])>=k) return;
        for(int i=0; i<order-1; ++i) if(degree(g[i])==d) {
            int sum=0;
            for(Mask m=g[i]; m; m&=m-1) sum+=degree(g[first(m)]);
            if(sum>cost+d) return;
        }
        out.push_back(Canonical{g,order}.key());
    }

    void extend(int depth,int cost,int budget,unsigned start) {
        if(depth==d) { emit(cost); return; }
        auto &prev=outside[depth];
        auto &next=outside[depth+1];
        unsigned count=1u<<depth;
        std::copy_n(prev.begin(),count,next.begin());
        for(unsigned i=start; i<rows.size(); ++i) {
            Mask a=rows[i];
            int added=degree(a);
            if(added*(d-depth)>budget) break;
            bool ok=true;
            for(unsigned subset=count; subset--;) {
                Mask available=prev[subset]&~a;
                if(alpha[available]+degree(subset)+1>=k) {ok=false;break;}
                next[count+subset]=available;
            }
            if(!ok) continue;
            chosen[depth]=a;
            extend(depth+1,cost+added,budget-added,i);
        }
    }

    void run(const Job &job) {
        n=job.n;
        base=job.base;
        d=order-1-n;
        assert(1<=d && d<=5);
        int twice=0;
        for(Mask row:base) twice+=degree(row);
        int budget=cap-twice/2-d;
        if(budget<d*(d-1)) return;
        Mask full=(1u<<n)-1;
        rows.clear();
        alpha.resize(full+1);
        alpha[0]=0;
        for(Mask m=1; m<=full; ++m) {
            Mask rest=m&(m-1);
            alpha[m]=std::max<unsigned>(alpha[rest],1+alpha[rest&~base[first(m)]]);
            int s=degree(m);
            if(s==alpha[m] && s>=d-1 && s<=k-2 && s<=budget-(d-1)*(d-1))
                rows.push_back(m);
        }
        assert(alpha[full]<k-1);
        std::sort(rows.begin(),rows.end(),[](Mask a,Mask b){return degree(a)<degree(b);});
        outside[0][0]=full;
        extend(0,0,budget,0);
    }
};

static std::vector<Key> generate(int order,int k,int cap,int dmin, int threads,
                                const std::array<std::vector<Graph>,18> &bases) {
    std::vector<Job> jobs;
    for(int d=dmin; d<=2*cap/order; ++d)
        for(auto &g:bases[order-1-d]) jobs.push_back({g,order-1-d});
    std::atomic<size_t> cursor{0};
    std::vector<std::thread> pool;
    std::vector<std::vector<Key>> chunks(threads);
    for(int i=0; i<threads; ++i) pool.emplace_back([&,i]{
        Generator gen{order,k,cap};
        while(true) {
            size_t j=cursor++;
            if(j>=jobs.size()) break;
            if(order==20 && j%5000==0) std::cerr << "base " << j << "/" << jobs.size() << "\n";
            gen.run(jobs[j]);
        }
        chunks[i].swap(gen.out);
    });
    for(auto &worker:pool) worker.join();
    std::vector<Key> result;
    size_t total=0;
    for(auto &chunk:chunks) total+=chunk.size();
    result.reserve(total);
    for(auto &chunk:chunks) {
        result.insert(result.end(),chunk.begin(),chunk.end());
        std::vector<Key>().swap(chunk);
    }
    std::sort(result.begin(),result.end());
    result.erase(std::unique(result.begin(),result.end()),result.end());
    std::array<size_t,61> freq{};
    for(auto &x:result) {
        int m=0;
        for(uint64_t a:x) m+=__builtin_popcountll(a);
        ++freq.at(m);
    }
    std::cout << "n=" << order << " k=" << k << " cap=" << cap << " generated=" << total
              << " classes=" << result.size() << "\n";
    for(int m=0; m<=cap; ++m) if(freq[m]) std::cout << m << " " << freq[m] << "\n";
    std::cout.flush();
    return result;
}

int main(int argc,char **argv) {
    if(argc!=3) return 1;
    int cap=std::stoi(argv[1]), threads=std::stoi(argv[2]);
    if(cap<46 || cap>49 || threads<1 || threads>64) return 1;
    std::array<std::vector<Graph>,18> small,children;
    for(int n=9; n<=13; ++n) {
        std::ifstream src("small"+std::to_string(n)+".txt");
        if(!src) return 2;
        Graph g{};
        while(src>>g[0]) {
            for(int i=1; i<n; ++i) if(!(src>>g[i])) return 2;
            small[n].push_back(g);
        }
        if(small[n].empty()) return 2;
    }
    if(!generate(18,6,45,4,threads,small).empty()) return 3;
    for(int n=15; n<=17; ++n) {
        const int seedCap = n==15 ? 31 : (n==16 ? 37 : 42);
        auto list=generate(n,6,seedCap,n-14,threads,small);
        for(auto &key:list) children[n].push_back(decode(key,n));
    }
    auto result=generate(20,7,cap,2,threads,children);
    std::ofstream out("cores.bin",std::ios::binary);
    out.write(reinterpret_cast<const char*>(result.data()),result.size()*sizeof(Key));
    return out.good()?0:4;
}
