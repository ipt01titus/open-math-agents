// Two captures left. Search quiet moves to an allowed handoff.
// On either player's capture switch to the one-capture proof.
// Negative cache entries may prune a search, positive entries are
// stored only after the whole resulting obligation has succeeded.
namespace Tail{
long long nodes2=0,limit2=10000;
bool defend2(const Board&p,int depth);
map<Key,int> success2,half;
bool after1(const Board&p,int depth){
 if(transfer(p))return true;
 if(depth<0)return false;
 auto k=key(p);auto x=half.find(k);
 if(x!=half.end()&&(x->second>0||-x->second>=depth))return x->second>0;
 budget=0;
 bool ok=adversary(p,depth+1);
 if(ok||budget<=maxnodes)half[k]=ok?1:-depth;
 return ok;
}
bool after2(const Board&p,int depth){
 if(depth<0||++nodes2>limit2)return false;
 return !p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);if(q.checked(1))return false;
  if((p.side[0]&bit(m.b))||(m.t==P&&m.b==p.ep)){
   budget=0;return !active(q,2);
  }
  return !defend2(q,depth);
 });
}
map<pair<string,BB>,bool> d2map;
bool final2(const Board&p){
 if((p.side[0]&~core)||p.ep>=0)return false;
 BB m=core&~p.side[1];
 auto s=encode(p,m,false);
 auto [it,new0]=d2map.emplace(make_pair(s,m),false);
 if(new0&&good(s,2,m)){
    needs.emplace(2,m,s);it->second=true;
 }
 return it->second;
}
bool defend2(const Board&p,int depth){
 if(depth<0||nodes2>limit2)return false;
 Key k=key(p);auto it=success2.find(k);
 if(it!=success2.end()&&(it->second>0||-it->second>=depth))return it->second>0;
 vector<pair<int,M>> options;
 bool any=p.each<0>(0,[&](M m){
  auto q=p.moved(0,m);if(q.checked(0))return false;
  if(taken(p,m))return after1(q,2);
  if(final2(q))return true;
  if(depth>0){
   int g=0;
   if(choice(q,true))g+=100;
   if(bit(m.b)&core)g+=10;
   if(m.t==Q)g+=3;
   if(m.t==K)g-=2;
   if(m.t==N)g+=2;
   if(m.t==P&&m.b==22)g+=5;
   options.push_back({g,m});
  }
  return false;
 });
 if(!any&&depth>0){
  stable_sort(options.begin(),options.end(),[](auto a,auto b){return a.first>b.first;});
  for(auto [g,m]:options){
   if(nodes2>limit2)break;
   if(after2(p.moved(0,m),depth-1)){any=true;break;}
  }
 }
 if(any||nodes2<=limit2)success2[k]=any?1:-depth;
 return any;
}
bool two(const Board&p,int bound){for(int i=0;i<=bound;i++){nodes2=0;if(defend2(p,i))return true;}return false;}}
