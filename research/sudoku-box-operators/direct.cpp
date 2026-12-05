#include "../sudoku-mixed-trades/Forcing.hpp"

// Independent scalar replay of selected flattened matrices in native coordinates.
int main(int argc,char **argv) {
    if(argc!=5) return 2;
    std::ifstream bands(argv[1]),masks(argv[2]),norms(argv[3]),edges(argv[4]);
    auto all=layouts();
    std::array<Model,2> models{Model(parse("123456789456789123789123456"),all),
                                Model(parse("123456789457189236698237145"),all)};
    std::string text,again;
    int count=0,orbit;
    for(int id=0;bands>>text>>orbit;++id) {
        masks>>again;
        if(text!=again) return 3;
        std::array<unsigned,1000> raw;
        for(auto &x:raw) masks>>x;
        std::array<std::array<unsigned,1000>,3> table{},loss{};
        for(int h=0;h<3;++h) for(int i=0;i<1000;++i) {
            norms>>table[h][i];edges>>loss[h][i];
        }
        if(id!=0&&id!=57&&id!=415) continue;
        Local local(text);
        auto native=parse(text);
        std::array<int,27> im;
        int t=0;
        while(t<2&&!models[t].alignment(native,im)) ++t;
        if(t==2) return 4;
        std::array<std::array<Mask,512>,3> physical{},canonical{};
        for(int h=0;h<3;++h) for(unsigned m=0;m<512;++m) for(int j=0;j<9;++j)
            if(m>>j&1) {
                unsigned k=9*(j/3)+3*h+j%3;
                physical[h][m]|=1u<<k;
                canonical[h][m]|=1u<<im[k];
            }
        auto ok=[&](Mask m){return models[t].allowed[m/64]>>(m%64)&1;};
        for(int h=0;h<3;++h) for(Three sizes:{Three{2,3,2},Three{4,5,4},Three{6,3,5}}) {
            std::array<std::vector<unsigned>,3> options;
            for(int j=0;j<3;++j) for(unsigned m=0;m<512;++m)
                if(std::popcount(m)==sizes[j]) options[j].push_back(m);
            unsigned nz=0,square=0,largest=0;
            std::vector<std::vector<unsigned>> rows;
            std::vector<unsigned> degree;
            for(unsigned m:options[0]) {
                rows.emplace_back();
                unsigned idx=0;
                for(unsigned a:options[1]) for(unsigned b:options[2]) {
                    unsigned j=idx++;
                    auto p=physical[h][m]|physical[(h+1)%3][a]|physical[(h+2)%3][b];
                    auto q=canonical[h][m]|canonical[(h+1)%3][a]|canonical[(h+2)%3][b];
                    if(!ok(q)) continue;
                    if(std::any_of(local.edges.begin(),local.edges.end(),[&](auto e){return !(p&e);})) continue;
                    rows.back().push_back(j);++nz;
                    unsigned e=0;
                    for(unsigned u=0;u<9;++u) if(!(m>>u&1)) e+=!ok(q|canonical[h][1u<<u]);
                    square+=e*e;
                }
                degree.push_back(rows.back().size());
                largest=std::max(largest,degree.back());
            }
            unsigned index=100*sizes[0]+10*sizes[1]+sizes[2];
            Three k;
            for(int i=0;i<3;++i) k[(h+i)%3]=sizes[i];
            unsigned denom=(9-sizes[0])*(9-sizes[0]);
            if(nz!=raw[100*k[0]+10*k[1]+k[2]]||(square+denom-1)/denom!=loss[h][index]) return 5;
            unsigned best=nz;
            std::vector<unsigned> w(rows.size()),z(rows.size());
            for(unsigned m=0;m<w.size();++m) if(degree[m]) w[m]=1+254*degree[m]/largest;
            for(int step=0;step<3;++step) {
                std::vector<unsigned> v(options[1].size()*options[2].size());
                for(unsigned m=0;m<w.size();++m) for(auto j:rows[m]) v[j]+=w[m];
                unsigned maxz=0,cap=0;
                for(unsigned m=0;m<w.size();++m) {
                    z[m]=0;
                    for(auto j:rows[m]) z[m]+=v[j];
                    if(w[m]) cap=std::max(cap,(z[m]+w[m]-1)/w[m]);
                    maxz=std::max(maxz,z[m]);
                }
                best=std::min(best,cap);
                for(unsigned m=0;m<w.size();++m) if(w[m]) w[m]=1+std::uint64_t(254)*z[m]/maxz;
            }
            if(best!=table[h][index]) return 6;
            ++count;
        }
    }
    if(count!=27) return 7;
    std::cout<<"scalar matrix and erasure-edge checks "<<count<<'\n';
}
