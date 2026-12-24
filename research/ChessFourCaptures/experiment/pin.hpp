// The f-pawn is pinned after the bishop enters e3. Play Qd2.
// Verify every capture and every possible retreat on the full board.
// A fresh entry to an empty square can be met by our own capture.
// With the bishop still on e3 we can take it. After its withdrawal,
// play e3, Nf3, Rc1, Qe2 unless the next entry changes the plan.
void pin(const Board& p){
 bool ok=p.each<0>(0,[&](M ownMove){
  if(ownMove.uci()!="d1d2")return false;
  Board w=p.moved(0,ownMove);assert(!w.checked(0)&&!Tail::taken(p,ownMove));path.push_back("d1d2");
  w.each<0>(1,[&](M m){
   auto q=w.moved(1,m);if(q.checked(1))return false;
   path.push_back(m.uci());
   bool acted=false;
   if(w.side[0]&bit(m.b))acted=Tail::two(q,3);
   else if(bit(m.b)&zone){
    acted=q.each<0>(0,[&](M v){
     if(!Tail::taken(q,v))return false;
     auto r=q.moved(0,v);if(r.checked(0))return false;
     Tail::nodes2=0;return Tail::after2(r,3);
    });
   }else if(q.side[1]&bit(20)){
    acted=reply(q,3,{"d2e3","g1f3"},true);
   }else acted=reply(q,3,{"e2e3","g1f3","a1c1","d2e2"},false);
   assert(acted);
   path.pop_back();
   return false;
  });
  path.pop_back();
  return true;
 });
 assert(ok);
}
