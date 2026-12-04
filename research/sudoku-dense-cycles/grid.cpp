// Join six independently normalized strip layouts to one candidate grid.
#include "StripLayouts.hpp"
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
using namespace strip_layouts;
using Bits = std::uint16_t;

struct Domain {
    Nine digit;                         // sorted local token -> common digit
    const std::vector<int>* layouts;
};

class Domains {
    Layouts geometry;
    std::unordered_map<std::uint64_t,std::vector<int>> cache;
public:
    const Layout& operator[](int i) const { return geometry.all[i]; }
    Domain get(const Nine& masks,int strip) {
        Nine original;
        for (int d=0; d<9; ++d) original[d]=signature(masks[d],strip%3,strip>=3);
        Domain result;
        std::iota(result.digit.begin(),result.digit.end(),0);
        std::sort(result.digit.begin(),result.digit.end(),[&](int a,int b) {
            return std::pair(original[a],a)<std::pair(original[b],b);
        });
        Nine codes;
        Three holes{};
        std::uint64_t key=0;
        for (int i=0; i<9; ++i) {
            codes[i]=original[result.digit[i]];
            key=(key<<6)|codes[i];
            for (int s=0; s<3; ++s) if (codes[i]&(1<<s)) holes[s]|=1<<i;
        }
        auto [it,inserted]=cache.try_emplace(key);
        if (inserted) for (int i=0; i<int(geometry.all.size()); ++i)
            if (viable(codes,geometry.all[i],holes)) it->second.push_back(i);
        result.layouts=&it->second;
        return result;
    }
};

// Projection to one box, using digit bitsets in the original common order.
struct Side {
    std::array<Bits,3> rows{};
    std::array<Bits,9> reachable{};
};
Side project(const Nine& masks,const Nine& digit,const Layout& layout,int strip,int box) {
    Side side;
    for (int j=0; j<9; ++j) side.rows[layout.row[j][box]] |= 1u<<digit[j];
    for (int j=0; j<9; ++j) {
        int d=digit[j];
        unsigned home_and_holes=(signature(masks[d],strip%3,strip>=3)&7)|(1u<<box);
        for (int t=0; t<3; ++t) if (home_and_holes&(1u<<t))
            side.reachable[d] |= side.rows[layout.row[j][t]];
    }
    return side;
}
bool compatible(const Side& band,const Side& stack,unsigned holes) {
    for (Bits r : band.rows) for (Bits c : stack.rows)
        if (!std::has_single_bit(unsigned(r&c))) return false;
    std::array<unsigned,9> arcs;
    for (int d=0; d<9; ++d) {
        arcs[d]=(band.reachable[d]&stack.reachable[d])&~(1u<<d);
        if (!(holes&(1u<<d)) && !(arcs[d]&holes)) return false;
    }
    return all_givens_on_cycles(holes,arcs);
}

class Grid {
    using Choices=std::array<std::vector<int>,6>;
    const Nine& masks;
    Domains& catalog;
    std::array<Domain,6> domains;
    std::array<unsigned,9> holes{};
    std::array<std::vector<std::array<Side,3>>,6> sides;

    Side side(int strip,int index,int box) const {
        const auto& d=domains[strip];
        return project(masks,d.digit,catalog[(*d.layouts)[index]],strip,box);
    }
    // A cheap first pass checks each band/stack intersection in isolation.
    bool has_pair(int b) const {
        int r=b/3, c=b%3;
        std::vector<Side> stack;
        for (int j=0; j<int(domains[3+c].layouts->size()); ++j) stack.push_back(side(3+c,j,r));
        for (int i=0; i<int(domains[r].layouts->size()); ++i) {
            auto band=side(r,i,c);
            for (const auto& other : stack) if (compatible(band,other,holes[b])) return true;
        }
        return false;
    }
    bool search(const Choices& available,unsigned unassigned) const {
        if (!unassigned) return true;
        int p=std::countr_zero(unassigned);
        for (int j=p+1; j<6; ++j) if ((unassigned&(1u<<j)) && available[j].size()<available[p].size()) p=j;
        unsigned rest=unassigned^(1u<<p);
        for (int choice : available[p]) {
            Choices next;
            bool valid=true;
            for (unsigned left=rest; left; left&=left-1) {
                int j=std::countr_zero(left);
                if ((p<3)==(j<3)) { next[j]=available[j]; continue; }
                int b=p<3 ? 3*p+(j-3) : 3*j+(p-3);
                const auto& fixed=sides[p][choice][j%3];
                for (int v : available[j])
                    if (compatible(fixed,sides[j][v][p%3],holes[b])) next[j].push_back(v);
                if (next[j].empty()) { valid=false; break; }
            }
            if (valid && search(next,rest)) return true;
        }
        return false;
    }
public:
    Grid(const Nine& m,Domains& d) : masks(m),catalog(d) {
        for (int u=0; u<6; ++u) domains[u]=catalog.get(m,u);
        for (int b=0; b<9; ++b) for (int i=0; i<9; ++i)
            if (m[i]&(1<<b)) holes[b]|=1u<<i;
    }
    bool pairwise() const {
        Nine order;
        std::iota(order.begin(),order.end(),0);
        auto cost=[&](int b) { return domains[b/3].layouts->size()*domains[3+b%3].layouts->size(); };
        std::stable_sort(order.begin(),order.end(),[&](int a,int b) { return cost(a)<cost(b); });
        for (int b : order) if (!has_pair(b)) return false;
        return true;
    }
    bool joint() {
        Choices base;
        for (int u=0; u<6; ++u) {
            int n=domains[u].layouts->size();
            base[u].resize(n);
            std::iota(base[u].begin(),base[u].end(),0);
            sides[u].resize(n);
            for (int i=0; i<n; ++i) for (int s=0; s<3; ++s) sides[u][i][s]=side(u,i,s);
        }
        return search(base,63u);
    }
};

int main(int argc,char** argv) {
    if (argc!=2) throw std::invalid_argument("usage: grid path-to-mask-tuples");
    std::ifstream in(argv[1]);
    if (!in) throw std::runtime_error("cannot open mask file");
    Domains catalog;
    int total=0,pairs=0,joint=0;
    Nine masks;
    while (in>>masks[0]) {
        for (int d=1; d<9; ++d) if (!(in>>masks[d])) throw std::runtime_error("incomplete tuple");
        for (int m : masks) if (m<0 || m>511) throw std::runtime_error("invalid mask");
        ++total;
        Grid grid(masks,catalog);
        if (!grid.pairwise()) continue;
        ++pairs;
        if (!grid.joint()) continue;
        ++joint;
        for (int m : masks) std::cout<<m<<" ";
        std::cout<<std::endl;
    }
    if (!in.eof()) throw std::runtime_error("invalid input");
    std::cerr<<"Input "<<total<<", pairwise "<<pairs<<", joint "<<joint<<std::endl;
    return 0;
}
