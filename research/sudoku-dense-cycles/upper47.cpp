// Condition on the shapes of the four sparsest digit tokens. Count all
// possible remaining shapes without enumerating their full Cartesian product.
#include "MaskShapes.hpp"
#include "StripWeights.hpp"
#include <tuple>

namespace {
constexpr int permutations=362880;
constexpr int factorial[] = {1,1,2,6,24,120,720,5040,40320,362880};
constexpr int target=47, fixed_count=4, stride=1000000, radius=81;
using Key=std::pair<int,int>;
using Distribution=std::map<Key,Wide>;
using Tail=std::array<std::array<Wide,2*radius+1>,target+1>;

std::string decimal(Wide n) {
    if (!n) return "0";
    std::string s;
    for (; n; n/=10) s.push_back(char('0'+n%10));
    std::reverse(s.begin(),s.end());
    return s;
}

class BoxWeights {
    std::vector<std::vector<int>> weights;
public:
    BoxWeights() : weights(11,std::vector<int>(stride)) {
        using namespace box_cycles;
        for (int mode=-1; mode<10; ++mode) {
            Rectangle anchor=mode<0 ? Rectangle{-1,0,0} : modes[mode];
            LayoutCounts layouts(anchor);
            for (int key=0; key<stride; ++key) if (layouts.good[key]) {
                int left=9, copy=key, repeats=1;
                std::array<int,7> counts{};
                for (int k=0; k<6; ++k) { counts[k]=copy%10; copy/=10; left-=counts[k]; }
                counts[6]=left;
                if (mode>=0) --counts[anchor.kind];
                for (int c : counts) {
                    if (c<0 || c>9) throw std::logic_error("invalid cell histogram");
                    repeats*=factorial[c];
                }
                weights[mode+1][key]=layouts.good[key]*repeats*(mode<0 ? 1 : 9);
            }
        }
    }
    int operator()(int mode,int key) const { return weights[mode+1][key]; }
};

// The second coordinate is additive. It records either a box histogram or
// supply minus demand for a particular subset of boxes.
template<class Coordinate> Distribution remainder(const Nine& profile,const ShapeGroups& groups,Coordinate coordinate) {
    Distribution states{{{0,0},1}};
    for (int i=fixed_count; i<9; ++i) {
        std::map<Key,int> options;
        for (const Shape& s : groups[profile[i]]) ++options[{s.capacity,coordinate(s)}];
        Distribution next;
        for (auto [state,count] : states) for (auto [option,multiple] : options) {
            int cap=std::min(target,state.first+option.first);
            next[{cap,state.second+option.second}]+=count*multiple;
        }
        states.swap(next);
    }
    return states;
}

class CompletionCounts {
    const BoxWeights& weights;
    Distribution histograms;
    std::map<std::tuple<int,int,int>,Wide> cache;
    std::map<int,Tail> tails;
    std::array<const Tail*,512> by_subset{};
public:
    CompletionCounts(const Nine& profile,const ShapeGroups& groups,const BoxWeights& w,
                     const std::array<int,512>& reps)
        : weights(w), histograms(remainder(profile,groups,[](const Shape& s){ return s.key[0]; })) {
        for (int set=0; set<512; ++set) {
            int rep=reps[set];
            auto [it,inserted]=tails.try_emplace(rep);
            auto& tail=it->second;
            if (inserted) {
                auto dist=remainder(profile,groups,[&](const Shape& s){ return int(s.balance[rep]); });
                for (auto [state,count] : dist)
                    tail[state.first][radius+std::clamp(state.second,-radius,radius)]+=count;
                for (int k=0; k<=target; ++k)
                    for (int j=2*radius-1; j>=0; --j) tail[k][j]+=tail[k][j+1];
                for (int k=target-1; k>=0; --k)
                    for (int j=0; j<=2*radius; ++j) tail[k][j]+=tail[k+1][j];
            }
            by_subset[set]=&tail;
        }
    }
    Wide box(int need,int key,int mode) {
        auto [it,added]=cache.try_emplace({need,key,mode},0);
        if (added) for (auto [state,count] : histograms) if (state.first>=need)
            it->second+=count*weights(mode,key+state.second);
        return it->second;
    }
    Wide subset(int need,int set,int deficit) const {
        return (*by_subset[set])[need][radius+std::clamp(deficit,-radius,radius)];
    }
};

Wide profile_bound(const Nine& p,const ShapeGroups& groups,const BoxWeights& weights,
                   const std::array<int,512>& reps) {
    CompletionCounts rest(p,groups,weights,reps);
    Wide total=0;
    for (const Shape& a : groups[p[0]]) if (a.holes==a.representative) {
        int orbit_size=std::count(reps.begin(),reps.end(),int(a.holes));
        for (const Shape& b : groups[p[1]]) for (const Shape& c : groups[p[2]])
        for (const Shape& d : groups[p[3]]) {
            int need=std::max(0,target-a.capacity-b.capacity-c.capacity-d.capacity);
            Wide best=rest.subset(need,0,0);
            for (int s=1; s<512 && best; ++s) {
                int deficit=-(a.balance[s]+b.balance[s]+c.balance[s]+d.balance[s]);
                best=std::min(best,rest.subset(need,s,deficit));
            }
            best*=permutations;
            for (int i=0; i<9 && best; ++i) {
                int key=a.key[i]+b.key[i]+c.key[i]+d.key[i];
                best=std::min(best,rest.box(need,key,-1));
                for (unsigned flags=a.modes[i]|b.modes[i]|c.modes[i]|d.modes[i]; flags && best; flags&=flags-1)
                    best=std::min(best,rest.box(need,key,std::countr_zero(flags)));
            }
            total+=best*orbit_size;
        }
    }
    int orderings=permutations;
    for (int k=0; k<=6; ++k) orderings/=factorial[std::count(p.begin(),p.end(),k)];
    return total*orderings/permutations;
}

// A complete canonical strip-enumeration file gives a second bound for
// its profile. Each tuple has at most 72 box images. Count the permissible
// digit label assignments of each image by checking one box at a time.
std::pair<Nine,Wide> weigh_file(const std::string& path,const ShapeGroups& groups,const BoxWeights& weights,const StripWeights& strips) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open mask file");
    std::array<const Shape*,512> lookup{};
    for (const auto& group : groups) for (const Shape& s : group) lookup[s.holes]=&s;
    Nine profile{};
    bool first=true;
    Wide total=0;
    Nine masks;
    while (in>>masks[0]) {
        for (int j=1; j<9; ++j) if (!(in>>masks[j])) throw std::runtime_error("incomplete mask tuple");
        std::sort(masks.begin(),masks.end());
        Nine digit_counts{}, keys{};
        std::array<unsigned,9> flags{};
        int divisor=1, repeat=0;
        for (int j=0; j<9; ++j) {
            int m=masks[j];
            if (m<0 || m>511 || !lookup[m]) throw std::runtime_error("invalid mask");
            const Shape& s=*lookup[m];
            digit_counts[j]=s.clues;
            repeat=(j && m==masks[j-1]) ? repeat+1 : 1;
            divisor*=repeat;
            for (int b=0; b<9; ++b) { keys[b]+=s.key[b]; flags[b]|=s.modes[b]; }
        }
        std::sort(digit_counts.begin(),digit_counts.end());
        if (first) { profile=digit_counts; first=false; }
        if (digit_counts!=profile || std::accumulate(profile.begin(),profile.end(),0)!=target)
            throw std::runtime_error("wrong clue profile");
        int best=strips.weight(masks);
        for (int b=0; b<9; ++b) {
            best=std::min(best,weights(-1,keys[b]));
            for (unsigned f=flags[b]; f; f&=f-1)
                best=std::min(best,weights(std::countr_zero(f),keys[b]));
        }
        total+=72*(best/divisor);
    }
    if (first || !in.eof()) throw std::runtime_error("empty or malformed mask file");
    return {profile,total};
}

}

int main(int argc,char** argv) {
    auto groups=make_shapes();
    BoxWeights weights;
    std::array<int,512> reps{};
    for (int s=0; s<512; ++s) reps[s]=representative(s);
    std::vector<std::string> paths(argv+1,argv+argc);
    StripWeights strips(groups,paths);
    std::map<Nine,Wide> full_strip_bounds;
    for (int i=1; i<argc; ++i) {
        auto [p,bound]=weigh_file(argv[i],groups,weights,strips);
        if (!full_strip_bounds.emplace(p,bound).second) throw std::runtime_error("repeated profile");
    }
    Wide total=0;
    Nine profile{};
    auto visit=[&](auto& self,int i,int smallest,int left)->void {
        if (left<smallest*(9-i) || left>6*(9-i)) return;
        if (i==9) {
            Wide n=std::count(profile.begin(),profile.end(),6)<4 ? 0 : profile_bound(profile,groups,weights,reps);
            if (auto it=full_strip_bounds.find(profile); it!=full_strip_bounds.end()) n=std::min(n,it->second);
            for (int k : profile) std::cout<<k;
            std::cout<<" "<<decimal(n)<<std::endl;
            total+=n;
            return;
        }
        for (int k=smallest; k<=6; ++k) { profile[i]=k; self(self,i+1,k,left-k); }
    };
    visit(visit,0,0,target);
    std::cout<<"Total per grid at most "<<decimal(total)<<std::endl;
}
