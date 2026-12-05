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
    std::array<std::array<Bits,5>,2> loss;
    for(int t=0;t<2;++t) {
        auto &ok=models[t].allowed;
        for(auto &plane:loss[t]) plane.resize(ok.size());
        for(unsigned w=0;w<ok.size();++w) {
            std::array<std::uint64_t,5> sum{};
            for(unsigned d=0;d<27;++d) {
                std::uint64_t term=0;
                if(d<6) {
                    unsigned jump=1u<<d;
                    auto low=~std::uint64_t(0)/((std::uint64_t(1)<<jump)+1);
                    term=~(ok[w]>>jump)&low;
                } else {
                    unsigned jump=1u<<(d-6);
                    if(!(w&jump)) term=~ok[w|jump];
                }
                for(auto &plane:sum) {auto carry=plane&term;plane^=term;term=carry;}
            }
            for(int j=0;j<5;++j) loss[t][j][w]=sum[j];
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
        std::array<std::uint64_t,28> hist{};
        for(unsigned w=0;w<ambiguous.size();++w) {
            auto good=models[t].allowed[w]&~ambiguous[w];
            if(!good) continue;
            unsigned n=std::popcount(w);
            for(unsigned b=0;b<5;++b) {
                auto selected=good&loss[t][b][w];
                if(!selected) continue;
                for(unsigned j=0;j<=6;++j)
                    hist[n+j]+=std::uint64_t(std::popcount(selected&rank[j]))<<b;
            }
        }
        out << txt;
        for (auto n : hist)
            out << ' ' << n;
        out << '\n';
    }
}
