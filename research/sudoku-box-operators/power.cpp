#include "../sudoku-mixed-trades/Forcing.hpp"

// After conditioning on the nine clue bits of one box, retain the two remaining
// box ranks. All statistics below are invariant under permutations within a box.
using Histogram = std::array<std::array<unsigned,100>,512>;
constexpr Mask all27 = (1u<<27)-1;

int rotate(int index, int held) { return 9*((index/9+2-held+3)%3)+index%9; }

Bits rotate_cube(const Bits &old, int held) {
    if (held==2) return old;
    Bits out(1u<<21);
    for (unsigned w=0;w<old.size();++w) {
        auto word=old[w];
        while (word) {
            unsigned mask=w*64+std::countr_zero(word);
            word&=word-1;
            unsigned rotated=0;
            for (int box=0;box<3;++box)
                rotated |= ((mask>>(9*box))&511u)<<rotate(9*box,held);
            set(out,rotated);
        }
    }
    return out;
}

// Apply the Gram matrix to positive test vectors, independently for every
// exterior rank pair. The 16 masks in each machine-word chunk
// differ only on four exterior cells.
#ifdef __AVX512F__
#include <immintrin.h>
#endif
using Lane=std::array<unsigned,16>;
using Bounds=std::array<unsigned,1000>;

void forward(Lane &dest,const Lane &weight,unsigned short bits) {
#ifdef __AVX512F__
    auto d=_mm512_loadu_si512(dest.data()),w=_mm512_loadu_si512(weight.data());
    _mm512_storeu_si512(dest.data(),_mm512_mask_add_epi32(d,bits,d,w));
#else
    for(unsigned j=0;j<16;++j) if(bits>>j&1) dest[j]+=weight[j];
#endif
}

Bounds certify(const Bits &good,const Histogram &degree) {
    constexpr unsigned blocks=1u<<14;
    std::array<unsigned,blocks> key{};
    for(unsigned q=0;q<blocks;++q)
        key[q]=10*std::popcount(q&31)+std::popcount(q>>5);
    std::vector<Lane> col(blocks);
    Histogram weight{},product{};
    Bounds bounds{};
    for(int s=0;s<10;++s) {
        std::vector<unsigned> masks;
        std::array<unsigned,100> largest{};
        for(unsigned m=0;m<512;++m) if(std::popcount(m)==s) {
            masks.push_back(m);
            for(int t=0;t<100;++t) {
                bounds[100*s+t]+=degree[m][t];
                largest[t]=std::max(largest[t],degree[m][t]);
            }
        }
        for(unsigned m:masks) for(int t=0;t<100;++t)
            weight[m][t]=degree[m][t]?1+254*degree[m][t]/largest[t]:0;
        for(int iter=0;iter<3;++iter) {
            std::fill(col.begin(),col.end(),Lane{});
            for(unsigned m:masks) {
                std::array<Lane,60> coefficients;
                for(unsigned t=0;t<60;++t) for(unsigned j=0;j<16;++j)
                    coefficients[t][j]=weight[m][t+10*std::popcount(j)];
                for(unsigned i=0;i<blocks/4;++i) {
                    auto bits=good[4096*m+i];
                    if(!bits) continue;
                    for(unsigned j=0;j<4;++j) {
                        auto b=static_cast<unsigned short>(bits>>(16*j));
                        if(b) forward(col[4*i+j],coefficients[key[4*i+j]],b);
                    }
                }
            }
            std::array<unsigned,100> highest{},top_ratio{};
            for(unsigned m:masks) {
                std::array<Lane,60> sums{};
                for(unsigned i=0;i<blocks/4;++i) {
                    auto bits=good[4096*m+i];
                    if(!bits) continue;
                    for(unsigned j=0;j<4;++j) {
                        auto b=static_cast<unsigned short>(bits>>(16*j));
                        if(b) forward(sums[key[4*i+j]],col[4*i+j],b);
                    }
                }
                auto &z=product[m];z.fill(0);
                for(unsigned t=0;t<60;++t) for(unsigned j=0;j<16;++j)
                    z[t+10*std::popcount(j)]+=sums[t][j];
                for(int t=0;t<100;++t) if(weight[m][t]) {
                    highest[t]=std::max(highest[t],z[t]);
                    unsigned u=weight[m][t];
                    top_ratio[t]=std::max(top_ratio[t],(z[t]+u-1)/u);
                }
            }
            for(int t=0;t<100;++t)
                bounds[100*s+t]=std::min(bounds[100*s+t],top_ratio[t]);
            for(unsigned m:masks) for(int t=0;t<100;++t) if(weight[m][t])
                weight[m][t]=1+std::uint64_t(254)*product[m][t]/highest[t];
        }
    }
    return bounds;
}
int main(int argc,char **argv) {
    if(argc!=3) return 2;
    auto all=layouts();
    std::array<Model,2> models{Model(parse("123456789456789123789123456"),all),
                                Model(parse("123456789457189236698237145"),all)};
    std::array<std::array<Bits,3>,2> allowed;
    for(int t=0;t<2;++t) for(int h=0;h<3;++h)
        allowed[t][h]=rotate_cube(models[t].allowed,h);
    std::array<std::uint64_t,7> rank{};
    for(unsigned b=0;b<64;++b) rank[std::popcount(b)] |= std::uint64_t(1)<<b;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    std::string text;
    int orbit;
    while(in>>text>>orbit) {
        Band native=parse(text);
        Local local(text);
        std::array<int,27> im;
        int t=0;
        while(t<2&&!models[t].alignment(native,im)) ++t;
        if(t==2) throw std::logic_error("alignment");

        for(int h=0;h<3;++h) {
            int held=im[3*h]/9;
            Bits ambiguous(1u<<21);
            for(Mask edge:local.edges) {
                unsigned diff=0;
                for(int j=0;j<27;++j)
                    if(edge>>j&1) diff|=1u<<rotate(im[j],held);
                set(ambiguous,all27^diff);
            }
            down(ambiguous);
            Histogram f{};
            for(unsigned w=0;w<ambiguous.size();++w) {
                auto word=allowed[t][held][w]&~ambiguous[w];
                ambiguous[w]=word;
                if(!word) continue;
                unsigned shared=w>>12;
                int a=std::popcount(w&7), b=std::popcount((w>>3)&511);
                for(int j=0;j<=6;++j) f[shared][10*(a+j)+b]+=std::popcount(word&rank[j]);
            }
            const auto upper=certify(ambiguous,f);
            bool reverse=rotate(im[3*((h+1)%3)],held)/9!=0;
            for(int s=0;s<10;++s) for(int a=0;a<10;++a) for(int b=0;b<10;++b)
                out<<upper[100*s+(reverse?10*b+a:10*a+b)]<<' ';
            out<<'\n';
        }
    }
}
