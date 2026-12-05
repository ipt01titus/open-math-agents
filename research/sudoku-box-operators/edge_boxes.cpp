#include "../sudoku-mixed-trades/Forcing.hpp"
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    auto all = layouts();
    std::array<Model, 2> models{Model(parse("123456789456789123789123456"), all),
                                Model(parse("123456789457189236698237145"), all)};
    std::array<std::uint64_t, 7> rank{};
    for (unsigned i = 0; i < 64; ++i)
        rank[std::popcount(i)] |= std::uint64_t(1) << i;
    // Encode the number of additions that destroy the downward closed
    // erasure condition. Absent bit d is tested against its upper neighbour.
    using Squares=std::array<std::array<Bits,7>,3>;
    std::array<Squares,2> loss;
    for(int t=0;t<2;++t) {
        auto &ok=models[t].allowed;
        for(auto &box:loss[t]) for(auto &plane:box) plane.resize(ok.size());
        for(unsigned w=0;w<ok.size();++w) {
            for(int h=0;h<3;++h) {
                std::array<std::uint64_t,4> count{};
                for(unsigned d=9*h;d<9*h+9;++d) {
                    std::uint64_t term=0;
                    if(d<6) {
                        unsigned jump=1u<<d;
                        auto low=~std::uint64_t(0)/((std::uint64_t(1)<<jump)+1);
                        term=~(ok[w]>>jump)&low;
                    } else {
                        unsigned jump=1u<<(d-6);
                        if(!(w&jump)) term=~ok[w|jump];
                    }
                    for(auto &plane:count) {auto carry=plane&term;plane^=term;term=carry;}
                }
                for(unsigned k=1;k<=9;++k) {
                    auto bits=~std::uint64_t(0);
                    for(unsigned j=0;j<4;++j) bits&=(k>>j&1)?count[j]:~count[j];
                    for(unsigned j=0;j<7;++j)
                        if((k*k)>>j&1) loss[t][h][j][w]|=bits;
                }
            }
        }
    }
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::string txt;
    int orbit;
    while (in >> txt >> orbit) {
        Band b = parse(txt);
        std::array<int, 27> im;
        int t = 0;
        while (t < 2 && !models[t].alignment(b, im))
            ++t;
        if (t == 2)
            throw std::logic_error("unordered layout");
        Bits ambiguous(1u << 21);
        Local local(txt);
        for (auto e : local.edges) {
            Mask changed = 0;
            for (int i = 0; i < 27; ++i)
                if (e >> i & 1)
                    changed |= 1u << im[i];
            set(ambiguous, ((1u << 27) - 1) ^ changed);
        }
        down(ambiguous);
        std::array<std::array<std::uint64_t,1000>,3> hist{};
        for(unsigned w=0;w<ambiguous.size();++w) {
            auto good=models[t].allowed[w]&~ambiguous[w];
            if(!good) continue;
            unsigned a=std::popcount(w&7),b=std::popcount((w>>3)&511),c=std::popcount(w>>12);
            unsigned base=100*a+10*b+c;
            for(unsigned h=0;h<3;++h) for(unsigned v=0;v<7;++v) {
                auto selected=good&loss[t][h][v][w];
                if(!selected) continue;
                for(unsigned j=0;j<=6;++j)
                    hist[h][base+100*j]+=std::uint64_t(std::popcount(selected&rank[j]))<<v;
            }
        }
        for(int h=0;h<3;++h) {
            for(int s=0;s<10;++s) for(int a=0;a<10;++a) for(int b=0;b<10;++b) {
                Three native{},k{};
                native[h]=s;native[(h+1)%3]=a;native[(h+2)%3]=b;
                for(int j=0;j<3;++j) k[im[3*j]/9]=native[j];
                auto v=hist[im[3*h]/9][100*k[0]+10*k[1]+k[2]];
                unsigned divisor=std::max(1,(9-s)*(9-s));
                out<<(v+divisor-1)/divisor<<' ';
            }
            out<<'\n';
        }
    }
}
