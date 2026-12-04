#pragma once
#include "MaskShapes.hpp"
#include <unordered_map>

// A strip has one of two types up to physical row and digit relabelling.
// A counted layout of the first type has 648 digit-labelling preimages,
// and one of the second type has 24. Unlisted signatures give no cut.
class StripWeights {
    using Code=std::uint64_t;
    using Entry=std::array<int,2>;  // extreme, mixed
    std::unordered_map<Code,Entry> entries;
    std::array<const Shape*,512> shape{};
    static constexpr int unlimited=362880;
    static constexpr unsigned limit=48000;

    Code key(const Nine& masks,int strip) const {
        Nine codes;
        for (int j=0; j<9; ++j) codes[j]=shape[masks[j]]->signature[strip];
        std::sort(codes.begin(),codes.end());
        Code result=0;
        for (int k : codes) result=(result<<6)|k;
        return result;
    }
public:
    StripWeights(const ShapeGroups& groups,const std::vector<std::string>& paths) {
        for (const auto& group : groups) for (const auto& s : group) shape[s.holes]=&s;
        if (paths.empty()) return;
        std::unordered_map<Code,unsigned> frequency;
        for (const auto& path : paths) {
            std::ifstream in(path);
            if (!in) throw std::runtime_error("cannot open mask file");
            Nine masks;
            while (in>>masks[0]) {
                for (int j=1; j<9; ++j) if (!(in>>masks[j])) throw std::runtime_error("incomplete mask tuple");
                for (int m : masks) if (m<0 || m>511 || !shape[m]) throw std::runtime_error("invalid mask");
                for (int s=0; s<6; ++s) ++frequency[key(masks,s)];
            }
            if (!in.eof()) throw std::runtime_error("malformed mask file");
        }
        using Item=std::pair<Code,unsigned>;
        std::vector<Item> ordered(frequency.begin(),frequency.end());
        auto first=[](const Item& a,const Item& b){ return a.second!=b.second ? a.second>b.second : a.first<b.first; };
        if (ordered.size()>limit) {
            std::nth_element(ordered.begin(),ordered.begin()+limit,ordered.end(),first);
            ordered.resize(limit);
        }
        strip_layouts::Layouts geometry;
        std::vector<bool> extreme;
        for (const auto& layout : geometry.all) {
            int fixed=0;
            for (const auto& p : layout.row) fixed+=(p[0]==0 && p[1]==1 && p[2]==2);
            extreme.push_back(fixed==3);
        }
        if (std::count(extreme.begin(),extreme.end(),true)!=560 || extreme.size()!=15680)
            throw std::logic_error("unexpected layout type counts");
        for (auto [code,multiplicity] : ordered) {
            Nine codes; strip_layouts::Three holes{};
            Code copy=code;
            for (int j=8; j>=0; --j) {
                codes[j]=copy&63; copy>>=6;
                for (int b=0; b<3; ++b) if (codes[j]&(1<<b)) holes[b]|=1<<j;
            }
            int a=0,b=0;
            for (std::size_t j=0; j<geometry.all.size(); ++j) if (strip_layouts::viable(codes,geometry.all[j],holes)) {
                if (extreme[j]) ++a; else ++b;
            }
            entries.emplace(code,Entry{a,b});
        }
    }
    int weight(const Nine& masks) const {
        std::array<Entry,6> count;
        for (int s=0; s<6; ++s) {
            auto it=entries.find(key(masks,s));
            count[s]=it==entries.end() ? Entry{560,15120} : it->second;
        }
        constexpr int per_layout[]={648,24};
        int best=0;
        for (int band_types=0; band_types<8; ++band_types) {
            int bound=unlimited;
            for (int r=0; r<3; ++r) {
                int type=(band_types>>r)&1;
                bound=std::min(bound,per_layout[type]*count[r][type]);
            }
            for (int s=3; s<6 && bound>best; ++s) {
                int either=0;
                for (int t=0; t<2; ++t) {
                    int limit=per_layout[t]*count[s][t];
                    for (int r=0; r<3; ++r) {
                        int u=(band_types>>r)&1;
                        // The common stabilizer acts freely on nine digits.
                        // If either strip is mixed its order divides 24 too.
                        int coefficient=(t==0 && u==0) ? 9 : 3;
                        limit=std::min(limit,coefficient*count[r][u]*count[s][t]);
                    }
                    either=std::max(either,limit);
                }
                bound=std::min(bound,either);
            }
            best=std::max(best,bound);
        }
        return best;
    }
};
