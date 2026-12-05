#include "../sudoku-mixed-trades/Orbit.hpp"
#include <cmath>
#include <fstream>
#include <numeric>
using Wide=unsigned __int128;
using Profile=std::array<int,3>;
using BoxTable=std::array<unsigned,1000>;
constexpr int C=44;
constexpr std::uint64_t normalizer=1531935201724416ULL;
int rank3(int x,int y,int z) {
    if(x>y) std::swap(x,y);
    if(y>z) std::swap(y,z);
    if(x>y) std::swap(x,y);
    return z*(z+1)*(z+2)/6+y*(y+1)/2+x;
}
int code(Profile a) { return 100*a[0]+10*a[1]+a[2]; }
Profile digits(int i) { return {i/100,i/10%10,i%10}; }
std::string decimal(Wide n) {
    std::string s;
    do { s+=char('0'+n%10); } while(n/=10);
    std::reverse(s.begin(),s.end());
    return s;
}
struct Factor {
    using Row=std::array<unsigned,C>;
    std::array<Row,6> f{};
};
using LocalCounts=std::array<BoxTable,4>; // slot three is the unflattened count
using Tensor=std::array<std::array<std::array<std::uint64_t,C>,C>,C>;
struct Tables {
    int simple[1000],pointed[1000][3];
    std::vector<Factor> plain,cut;
    Tables(Classes &classes,std::istream &masks,std::istream &norms) {
        Catalogue cat;
        std::vector<Lookup> names(2612736);
        std::vector<LocalCounts> hist;
        std::string text;
        while(masks>>text) {
            Band g;
            for(int j=0;j<27;++j) g[j]=text.at(j)-'1';
            mark(g,cat,hist.size(),names);
            hist.emplace_back();
            auto &record=hist.back();
            for(auto &x:record[3]) masks>>x;
            for(int h=0;h<3;++h) for(int s=0;s<10;++s)
                for(int a=0;a<10;++a) for(int b=0;b<10;++b) {
                    Profile k;
                    k[h]=s; k[(h+1)%3]=a; k[(h+2)%3]=b;
                    auto &v=record[h][code(k)];
                    if(!(norms>>v)||v>record[3][code(k)]) throw std::logic_error("norm table");
                }
        }
        if(hist.size()!=416) throw std::logic_error("band catalogue");
        std::map<Profile,int> simple_names,cut_names;
        auto id=[](auto &map,const Profile &key) {
            auto [it,inserted]=map.emplace(key,map.size());
            return it->second;
        };
        for(int i=0;i<1000;++i) {
            auto v=digits(i);
            auto sorted=v;
            std::sort(sorted.begin(),sorted.end());
            bool active=false;
            for(const auto &h:hist) if(h[3][code(sorted)]) active=true;
            // Stack permutations transport the set of band types, but the
            // chosen representatives need not display a sorted active profile.
            if(!active) for(auto p:orders) {
                Profile im{v[p[0]],v[p[1]],v[p[2]]};
                for(const auto &h:hist) if(h[3][code(im)]) active=true;
            }
            simple[i]=active?id(simple_names,sorted):-1;
            for(int h=0;h<3;++h) {
                int a=v[(h+1)%3],b=v[(h+2)%3];
                pointed[i][h]=active?id(cut_names,{v[h],std::min(a,b),std::max(a,b)}):-1;
            }
        }
        plain.resize(simple_names.size());
        cut.resize(cut_names.size());
        for(int c=0;c<C;++c) {
            std::array<std::array<std::uint64_t,1000>,4> sum{};
            for(const auto &g:fillings(classes.representatives[c])) {
                Digits rename;
                for(int j=0;j<9;++j) rename[g[j]]=j;
                Band native;
                for(int j=0;j<27;++j) native[j]=rename[g[j]];
                auto frame=names[cat.rank(native)];
                for(int i=0;i<1000;++i) {
                    Profile k=digits(i),t;
                    for(int j=0;j<3;++j) t[frame.stack[j]]=k[j];
                    int dest=code(t);
                    sum[3][i]+=hist[frame.id][3][dest];
                    for(int h=0;h<3;++h)
                        sum[h][i]+=hist[frame.id][frame.stack[h]][dest];
                }
            }
            auto assign=[&](Factor &factor,Profile v,bool split) {
                std::array<std::uint64_t,6> values;
                int n=0;
                for(auto p:orders) {
                    Profile t;
                    for(int j=0;j<3;++j) t[p[j]]=v[j];
                    values[n++]=sum[split?p[0]:3][code(t)];
                }
                std::sort(values.begin(),values.end());
                for(int l=0;l<6;++l) {
                    if(values[l]%6||values[l]/6>UINT32_MAX) throw std::logic_error("row permutation orbit");
                    factor.f[l][c]=values[l]/6;
                }
            };
            for(const auto &[v,n]:simple_names) assign(plain[n],v,false);
            for(const auto &[v,n]:cut_names) assign(cut[n],v,true);
        }
    }
};
// Tensor symmetric in its three class indices. Only the two split profiles
// need be ordered. The result is a ceiling on the average per labelled grid.
struct Product {
    int n;
    std::vector<std::uint64_t> caps;
    std::size_t index(int e,int x,int y) const {
        if(x>y) std::swap(x,y);
        return (std::size_t(e)*n*(n+1))/2+y*(y+1)/2+x;
    }
    std::uint64_t get(int e,int x,int y) const {return caps[index(e,x,y)];}
    Product(const Tensor &T,const std::vector<Factor> &end,const std::vector<Factor> &split):n(split.size()) {
        std::vector<Wide> work(end.size()*n*(n+1)/2);
        for(int l=0;l<6;++l) for(int e=0;e<int(end.size());++e) {
            std::array<std::array<std::uint64_t,C>,C> first{};
            for(int a=0;a<C;++a) for(int b=0;b<C;++b) {
                Wide v=0;
                for(int c=0;c<C;++c) v+=Wide(T[a][b][c])*end[e].f[l][c];
                if(v>UINT64_MAX) throw std::overflow_error("first contraction");
                first[a][b]=v;
            }
            for(int y=0;y<n;++y) {
                std::array<Wide,C> second{};
                for(int a=0;a<C;++a) for(int b=0;b<C;++b)
                    second[a]+=Wide(first[a][b])*split[y].f[l][b];
                for(int x=0;x<=y;++x) {
                    Wide v=0;
                    for(int a=0;a<C;++a) v+=second[a]*split[x].f[l][a];
                    work[index(e,x,y)]+=v;
                }
            }
        }
        caps.reserve(work.size());
        for(Wide v:work) caps.push_back((v+normalizer-1)/normalizer);
    }
};
std::uint64_t ceil_root(Wide v) {
    auto x=std::uint64_t(std::sqrt(static_cast<long double>(v)));
    while(Wide(x)*x<v) ++x;
    while(x&&Wide(x-1)*(x-1)>=v) --x;
    return x;
}
#ifndef SUDOKU_BOX_OPERATORS_NO_MAIN
int main(int argc,char **argv) {
    if(argc!=7) return 2;
    std::ifstream bands(argv[1]),masks(argv[2]),tri(argv[3]),norms(argv[4]);
    std::ofstream out(argv[6]);
    std::ifstream masks2(argv[2]),edges(argv[5]);
    Classes classes(bands);
    Tables tab(classes,masks,norms), edge_tab(classes,masks2,edges);
    Tensor T{};
    int a,b,c,n;
    std::array<int,C> fillings_count{};
    for(int i=0;i<C;++i) fillings_count[i]=fillings(classes.representatives[i]).size();
    while(tri>>a>>b>>c>>n) {
        auto weight=std::uint64_t(n)*(classes.orbit[a]*362880/fillings_count[a]);
        if(weight%120960) throw std::logic_error("tensor divisor");
        T[a][b][c]=weight/120960;
    }
    for(int a=0;a<C;++a) for(int b=0;b<C;++b) for(int c=0;c<C;++c)
        if(T[a][b][c]!=T[c][a][b]||T[a][b][c]!=T[b][a][c]) throw std::logic_error("tensor symmetry");
    Product plain(T,tab.plain,tab.plain),split(T,tab.plain,tab.cut),edge(T,edge_tab.cut,tab.cut);
    std::array<int,1000> sizes;
    std::array<std::array<int,6>,1000> perm;
    std::vector<int> active;
    for(int i=0;i<1000;++i) {
        auto x=digits(i);
        sizes[i]=x[0]+x[1]+x[2];
        if(tab.simple[i]>=0) active.push_back(i);
        for(int j=0;j<6;++j) {auto p=orders[j];perm[i][j]=code({x[p[0]],x[p[1]],x[p[2]]});}
    }
    static Wide joint[4060][142]{}, baseline[4060][142]{}; // actual maximum checked below
    std::array<int,4060> idx{};
    std::array<std::vector<int>,82> groups;
    for(int c=0;c<=27;++c) for(int b=0;b<=c;++b) for(int a=0;a<=b;++a) {
        auto &g=groups[a+b+c]; int id=rank3(a,b,c);
        idx[id]=g.size();g.push_back(id);
        if(g.size()>142) throw std::logic_error("rank group size");
    }
    static Wide edge_bounds[28][28][28]{};
    for(int c:active) for(int b:active) {
        if(b>c) break;
        for(int a:active) {
            if(a>b) break;
            Profile row{a,b,c};
            Profile col{100*(a/100)+10*(b/100)+c/100,
                        100*(a/10%10)+10*(b/10%10)+c/10%10,100*(a%10)+10*(b%10)+c%10};
            if(tab.simple[col[0]]<0||tab.simple[col[1]]<0||tab.simple[col[2]]<0) continue;
            bool canonical=true;
            int stabilizer=1;
            for(int p=1;p<6;++p) {
                Profile v{perm[a][p],perm[b][p],perm[c][p]};
                std::sort(v.begin(),v.end());
                if(v<row) {canonical=false;break;}
                stabilizer+=(v==row);
            }
            if(!canonical) continue;
            auto bound=[&](const Profile &v){return plain.get(tab.simple[v[0]],tab.simple[v[1]],tab.simple[v[2]]);};
            auto old=std::min(bound(row),bound(col));
            Wide best=Wide(old)*old;
            std::array<std::array<Wide,3>,3> horizontal{},vertical{};
            for(auto &line:horizontal) line.fill(best);
            for(auto &line:vertical) line.fill(best);
            for(auto h:orders) for(auto v:orders) {
                int r=h[0],s=v[2];
                int x=tab.pointed[row[h[1]]][v[0]],y=tab.pointed[row[h[2]]][s];
                int u=tab.pointed[col[v[0]]][r],z=tab.pointed[col[v[1]]][h[2]];
                auto H=split.get(tab.simple[row[r]],x,y);
                auto V=split.get(tab.simple[col[s]],u,z);
                best=std::min(best,Wide(H)*V);
                auto EH=edge.get(tab.pointed[row[r]][s],x,y);
                auto EV=edge.get(tab.pointed[col[s]][r],u,z);
                horizontal[r][s]=std::min(horizontal[r][s],Wide(EH)*V);
                vertical[r][s]=std::min(vertical[r][s],Wide(H)*EV);
            }
            // The other interleaving with one horizontal source and one
            // vertical sink is H,V,V,H,H,V. Each interior strip is flattened
            // against its unique adjacent endpoint.
            for(int r=0;r<3;++r) for(int s=0;s<3;++s) {
                int x=tab.pointed[row[(r+1)%3]][s],y=tab.pointed[row[(r+2)%3]][s];
                int u=tab.pointed[col[(s+1)%3]][r],z=tab.pointed[col[(s+2)%3]][r];
                auto H=split.get(tab.simple[row[r]],x,y);
                auto V=split.get(tab.simple[col[s]],u,z);
                best=std::min(best,Wide(H)*V);
                horizontal[r][s]=std::min(horizontal[r][s],Wide(edge.get(tab.pointed[row[r]][s],x,y))*V);
                vertical[r][s]=std::min(vertical[r][s],Wide(H)*edge.get(tab.pointed[col[s]][r],u,z));
            }
            int multi=(a==c?1:((a==b||b==c)?3:6))*(6/stabilizer);
            int i=rank3(sizes[a],sizes[b],sizes[c]),j=rank3(sizes[col[0]],sizes[col[1]],sizes[col[2]]);
            auto cap=ceil_root(best);
            joint[i][idx[j]]+=Wide(multi)*cap;
            baseline[i][idx[j]]+=Wide(multi)*old;
            for(int r=0;r<3;++r) {
                int i=sizes[row[(r+1)%3]],j=sizes[row[(r+2)%3]];
                if(i>j) std::swap(i,j);
                for(int s=0;s<3;++s) {
                    Wide loss=Wide(ceil_root(horizontal[r][s]))+ceil_root(vertical[r][s]);
                    loss=std::min<Wide>(loss,cap);
                    edge_bounds[i][j][sizes[row[r]]]+=loss*multi*(9-digits(row[r])[s]);
                }
            }
        }
    }
    std::ofstream base_out(std::string(argv[6])+".plain");
    for(const auto &g:groups) for(int a:g) for(int b:g) {
        if(baseline[a][idx[b]]) base_out<<a<<' '<<b<<' '<<decimal(baseline[a][idx[b]])<<'\n';
        auto mass=joint[a][idx[b]];
        if(mass!=joint[b][idx[a]]) throw std::logic_error("transpose check");
        if(mass) out<<a<<' '<<b<<' '<<decimal(mass)<<'\n';
    }
    std::ofstream edges_out(std::string(argv[6])+".edges");
    for(int i=0;i<28;++i) for(int j=i;j<28;++j) for(int n=0;n<28;++n)
        edges_out<<i<<' '<<j<<' '<<n<<' '<<decimal(edge_bounds[i][j][n])<<'\n';
}
#endif
