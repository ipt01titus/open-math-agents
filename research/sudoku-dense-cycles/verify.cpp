// Enumerate hole-mask tuples of the requested clue count, up to symmetry.
#include "StripLayouts.hpp"
#include <set>
#include <fstream>
#include <numeric>
#include "BoxCycles.hpp"
#include "SmallCapacities.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <map>
#include <utility>
#include <vector>

using Mask = unsigned;
using Wide = unsigned __int128;

constexpr Mask full = 511;
using Nine = std::array<int, 9>;


int size(Mask m) { return std::popcount(m); }
bool contains(Mask m, int i) { return (m & (1u << i)) != 0; }

Mask representative(Mask mask) {
    std::array<int, 3> bands{0, 1, 2};
    std::vector<Mask> images;
    do {
        std::array<int, 3> stacks{0, 1, 2};
        do {
            auto image = [&](Mask m, bool transpose) {
                Mask result = 0;
                for (int b = 0; b < 9; ++b) if (contains(m,b)) {
                    int r = bands[b/3], c = stacks[b%3];
                    result |= 1u << (transpose ? 3*c+r : 3*r+c);
                }
                return result;
            };
            for (bool transpose : {false,true})
                images.push_back(image(mask,transpose));
        } while (std::next_permutation(stacks.begin(), stacks.end()));
    } while (std::next_permutation(bands.begin(), bands.end()));
    return *std::min_element(images.begin(),images.end());
}

struct Shape {
    Mask holes = 0, representative = 0;
    int clues = 0, capacity = 0;
    // Nine independent byte counters. Each coordinate sum is at most 81.
    Wide rectangle_area = 0;
    Mask mobile = 0;
    Nine key{}, signature{};
    std::array<unsigned,9> modes{};
    std::array<signed char, 512> balance{};
};

using ShapeGroups = std::array<std::vector<Shape>, 7>;

ShapeGroups make_shapes() {
    std::map<Mask,int> small;
    ShapeGroups groups;
    for (Mask holes = 0; holes <= full; ++holes) {
        std::array<int, 3> rows{}, columns{};
        for (int j = 0; j < 3; ++j) {
            rows[j] = size(holes & (7u << (3*j)));
            columns[j] = size(holes & (73u << j));
        }
        if (std::ranges::min(rows) == 0 && std::ranges::min(columns) == 0) continue;
        Shape s;
        s.holes = holes;
        s.clues = 9-size(holes);
        const auto shape_rep=representative(holes);
        s.representative=shape_rep;
        Nine extra{};
        int edges = 0;
        for (int b = 0; b < 9; ++b) {
            Wide unit = Wide(1) << (8*b);
            int r = rows[b/3], c = columns[b%3];
            bool hole = contains(holes,b);
            int kind;
            using namespace box_cycles;
            if (hole) {
                if (r==1 && c==1) kind = hole_fixed;
                else if (r==1) kind = hole_row;
                else if (c==1) kind = hole_column;
                else kind = hole_any;
                if (kind != hole_fixed) s.mobile |= 1u<<b;
                s.rectangle_area += (r*c)*unit;
                extra[b] = r*c-1;
                edges += extra[b];
            } else {
                if (r==0) kind = clue_row;
                else if (c==0) kind = clue_column;
                else kind = clue_any;
            }
            s.key[b] = decimal_place[kind];
            s.modes[b] = mode_bit({kind,r+!hole,c+!hole});
        }
        for (int u=0; u<6; ++u) s.signature[u]=strip_layouts::signature(holes,u%3,u>=3);
        for (int t = 0; t <= edges; ++t) {
            int n = std::min(t, size(holes));
            int pairs = n*n-std::max(0, 2*n-size(holes));
            s.capacity = std::max(s.capacity, std::min(edges-t, pairs));
        }
        if (!small.contains(shape_rep)) small[shape_rep] = small_capacity(shape_rep);
        if (small[shape_rep]>=0) s.capacity = std::min(s.capacity,small[shape_rep]);
        // Three LRAT-verified bounds replayable from the linked prior supplement.
        if (shape_rep == 63) s.capacity = std::min(s.capacity,21);
        if (shape_rep == 127) s.capacity = std::min(s.capacity,27);
        if (shape_rep == 239) s.capacity = std::min(s.capacity,25);
        for (Mask subset = 0; subset <= full; ++subset) {
            int supply = 0;
            for (int b = 0; b < 9; ++b) if (contains(subset,b)) supply += extra[b];
            s.balance[subset] = std::min(s.capacity, supply)-size(subset & ~holes);
        }
        groups[s.clues].push_back(s);
    }
    for (auto &group : groups) {
        std::sort(group.begin(), group.end(), [](const Shape &a, const Shape &b) {
            return a.capacity != b.capacity ? a.capacity > b.capacity : a.holes < b.holes;
        });
    }
    return groups;
}

struct Symmetries {
    std::vector<std::array<unsigned short,512>> maps;
    Symmetries() {
        std::array<int,3> rows{0,1,2};
        do {
            std::array<int,3> columns{0,1,2};
            do {
                for (bool transpose : {false,true}) {
                    std::array<unsigned short,512> map{};
                    for (unsigned m=1; m<512; ++m) {
                        int b=std::countr_zero(m), r=rows[b/3], c=columns[b%3];
                        map[m]=map[m&(m-1)] | (1u<<(transpose ? 3*c+r : 3*r+c));
                    }
                    maps.push_back(map);
                }
            } while (std::next_permutation(columns.begin(),columns.end()));
        } while (std::next_permutation(rows.begin(),rows.end()));
    }
    Nine canonical(const Nine& masks) const {
        Nine best; best.fill(512);
        for (const auto& map : maps) {
            Nine image;
            for (int d=0; d<9; ++d) image[d]=map[masks[d]];
            std::sort(image.begin(),image.end());
            best=std::min(best,image);
        }
        return best;
    }
};

// Stabilizers fix each already selected mask. Precompute their action
// before enumeration, since the same short prefixes occur many times.
class Stabilizers {
    using Group=std::vector<int>;
    std::map<Group,int> ids;
    const Symmetries& symmetry;
    int index(const Group& group) {
        if (auto it=ids.find(group); it!=ids.end()) return it->second;
        int id=next.size();
        ids.emplace(group,id);
        next.emplace_back();
        for (int mask=0; mask<512; ++mask) {
            Group fixed;
            bool least=true;
            for (int i : group) {
                int image=symmetry.maps[i][mask];
                if (image<mask) { least=false; break; }
                if (image==mask) fixed.push_back(i);
            }
            int child=least ? index(fixed) : -1;
            next[id][mask]=child;
        }
        return id;
    }
public:
    std::vector<std::array<int,512>> next;
    explicit Stabilizers(const Symmetries& s) : symmetry(s) {
        Group all(s.maps.size());
        std::iota(all.begin(),all.end(),0);
        index(all);
    }
};

class Enumeration {
    int target;
    std::string requested_profile;
    const ShapeGroups &shapes;
    const box_cycles::Tables &boxes;
    strip_layouts::Layouts strips;
    Symmetries symmetry;
    Stabilizers stabilizers{symmetry};
    std::array<const Shape*,9> selected{};
    Nine profile{};
    std::array<int,10> remaining{};
    Wide byte_offset=0, high_bits=0;
    std::set<Nine> survivors;
    bool stripes_possible() const {
        // The two six-clue stripe targets in one transverse strip have
        // different original digits. Both must be mobile holes in their boxes.
        std::array<Mask,9> mobile{};
        for (int d=0; d<9; ++d) for (int b=0; b<9; ++b)
            if (contains(selected[d]->mobile,b)) mobile[b]|=1u<<d;
        for (const auto* s : selected) if (s->representative==7) {
            bool horizontal=s->holes==7 || s->holes==56 || s->holes==448;
            for (int strip=0; strip<3; ++strip) {
                unsigned candidates=0;
                for (int i=0; i<3; ++i) {
                    int b=horizontal ? 3*i+strip : 3*strip+i;
                    if (contains(s->holes,b)) continue;
                    if (!mobile[b]) return false;
                    candidates |= mobile[b];
                }
                if (size(candidates)<2) return false;
            }
        }
        return true;
    }
    void test(Wide area) {
        if (((area+byte_offset)&high_bits)!=high_bits) return;
        Nine keys{};
        std::array<unsigned,9> flags{};
        for (const auto* s : selected) for (int b=0; b<9; ++b) {
            keys[b]+=s->key[b];
            flags[b]|=s->modes[b];
        }
        for (int b=0; b<9; ++b) if (boxes.impossible[keys[b]] & (1024|flags[b])) return;
        for (int start=0; start<512; start+=32) {
            std::array<short,32> balance{};
            for (const auto* s : selected)
                for (int j=0; j<32; ++j) balance[j]+=s->balance[start+j];
            if (std::ranges::min(balance)<0) return;
        }
        if (!stripes_possible()) return;
        for (int u : {0,3,1,4,2,5}) {
            Nine codes; for (int d=0; d<9; ++d) codes[d]=selected[d]->signature[u];
            if (!strips.possible(codes)) return;
        }
        Nine masks; for (int d=0; d<9; ++d) masks[d]=selected[d]->holes;
        survivors.insert(symmetry.canonical(masks));
    }
    void select(int pos,int start,int capacity,Wide area,int group_id) {
        if (pos==9) { test(area); return; }
        const auto& group=shapes[profile[pos]];
        for (int j=start; j<int(group.size()); ++j) {
            const Shape& s=group[j];
            if (capacity+s.capacity+remaining[pos+1]<target) break;
            int child=stabilizers.next[group_id][s.holes];
            if (child<0) continue;
            selected[pos]=&s;
            bool ordered=pos<8 && profile[pos+1]==profile[pos];
            select(pos+1,ordered ? j : 0,capacity+s.capacity,area+s.rectangle_area,child);
        }
    }
    void choose(int pos,int minimum,int sum) {
        if (sum+minimum*(9-pos)>target || sum+6*(9-pos)<target) return;
        if (pos==9) {
            std::string name;
            for (int k : profile) name+=char('0'+k);
            if (!requested_profile.empty() && name!=requested_profile) return;
            for (int d=8; d>=0; --d)
                remaining[d]=remaining[d+1]+shapes[profile[d]].front().capacity;
            auto before=survivors.size();
            select(0,0,0,0,0);
            for (int k : profile) std::cerr<<k;
            std::cerr<<" "<<survivors.size()-before<<" distinct strip survivors\n";
            return;
        }
        for (int k=minimum; k<=6; ++k) {
            profile[pos]=k;
            choose(pos+1,k,sum+k);
        }
    }
public:
    Enumeration(int k,std::string profile_filter,const ShapeGroups& groups,const box_cycles::Tables& t)
        : target(k),requested_profile(std::move(profile_filter)),shapes(groups),boxes(t) {
        for (int b=0; b<9; ++b) {
            byte_offset+=Wide(119)<<(8*b);
            high_bits+=Wide(128)<<(8*b);
        }
    }
    void run() {
        choose(0,0,0);
        for (const Nine& masks : survivors) {
            for (int m : masks) std::cout<<m<<" ";
            std::cout<<"\n";
        }
        std::cerr<<"Total distinct strip survivors "<<survivors.size()<<"\n";
    }
};
int main(int argc,char** argv) {
    if ((argc!=2 && argc!=3) || (std::string(argv[1])!="48" && std::string(argv[1])!="49"))
        throw std::invalid_argument("usage: verify 48|49 [nine-digit-profile]");
    std::string filter=argc==3 ? argv[2] : "";
    if (argc==3 && (filter.size()!=9 || !std::is_sorted(filter.begin(),filter.end()) ||
        std::any_of(filter.begin(),filter.end(),[](char c){ return c<'0' || c>'6'; }) ||
        std::accumulate(filter.begin(),filter.end(),0,[](int n,char c){ return n+c-'0'; })!=std::stoi(argv[1])))
        throw std::invalid_argument("invalid clue profile");
    auto shapes=make_shapes();
    box_cycles::Tables boxes;
    Enumeration(std::stoi(argv[1]),filter,shapes,boxes).run();
}
