"use strict";
// Exact three-ply verifier for THIS endpoint. Fail if excluded special moves become possible.
function requireThat(condition, message) {
  if (!condition) throw new Error(message);
}
const files = "abcdefgh";
const knight = [[1,2],[2,1],[2,-1],[1,-2],[-1,-2],[-2,-1],[-2,1],[-1,2]];
const straight = [[1,0],[0,1],[-1,0],[0,-1]];
const diagonal = [[1,1],[1,-1],[-1,1],[-1,-1]];
const compass = [...straight, ...diagonal];
function at(f,r) { return (f < 0 || r < 0 || f > 7 || r > 7) ? -1 : 8*r+f; }
function shift(s,dx,dy) { return at(s%8+dx,Math.floor(s/8)+dy); }
function coord(s) { return files[s%8] + (1+Math.floor(s/8)); }
function index(c) { return files.indexOf(c[0])+8*(Number(c[1])-1); }
function flipMove(m) { return coord(index(m.slice(0,2))^56) + coord(index(m.slice(2))^56); }
function lower(piece) { return piece.toLowerCase(); }
function white(piece) { return piece!=="." && piece!==lower(piece); }
const root = { board: Array.from("RNBQKBNR........PPPPPPPP................pppppppp........rnbqkbnr"), w:true, rights:15, clock:0 };
function movements(st, source, attacksOnly) {
  const b=st.board, p=b[source], w=white(p), k=lower(p), to=[];
  if (k==="p") {
    const d=w?1:-1, rank=Math.floor(source/8);
    requireThat(w ? rank>=2 && rank<=4 : rank>=3 && rank<=5, "pawn outside verified range");
    for(const x of [-1,1]){
      const s=shift(source,x,d);
      if(s>=0 && (attacksOnly || (b[s]!=="." && white(b[s])!==w))) to.push(s);
    }
    const a=shift(source,0,d);
    if(!attacksOnly && a>=0 && b[a]===".") to.push(a);
    return to;
  }
  const directions = k==="n" ? knight : k==="b" ? diagonal : k==="r" ? straight : compass;
  requireThat("nbrqk".includes(k),"unknown piece");
  if(!attacksOnly && k==="k") {
    const r=w?0:7;
    for(const [mask,ff] of (w?[[1,[5,6]],[2,[1,2,3]]]:[[4,[5,6]],[8,[1,2,3]]])){
      requireThat(!(st.rights & mask) || ff.some(f=>b[at(f,r)]!=="."),"castling requires full generation");
    }
  }
  for(const [dx,dy] of directions){
    let s=source;
    do {
      s=shift(s,dx,dy);
      if(s<0) break;
      if(attacksOnly || b[s]==="." || white(b[s])!==w) to.push(s);
      if(b[s]!=="." || k==="n" || k==="k") break;
    } while(true);
  }
  return to;
}
function make(st,m) {
  const a=index(m.slice(0,2)), z=index(m.slice(2)), b=st.board.slice(), p=b[a], cap=b[z];
  let rights=st.rights;
  for(const [sq,clear] of [[4,3],[60,12],[0,2],[7,1],[56,8],[63,4]]) {
    if(a===sq || z===sq) rights &= ~clear;
  }
  b[z]=p;b[a]=".";
  return {board:b,w:!st.w,rights,clock:(lower(p)==="p" || cap!==".")?0:st.clock+1};
}
function legal(st) {
  const out=[];
  for(let a=0;a<64;a++){
    const piece=st.board[a];
    if(piece==="." || white(piece)!==st.w)continue;
    for(const z of movements(st,a,false)){
      const m=coord(a)+coord(z), b=make(st,m), king=b.board.indexOf(st.w?"K":"k");
      requireThat(king>=0,"missing king");
      let safe=true;
      for(let i=0;i<64 && safe;i++){
        const p=b.board[i];
        if(p!=="." && white(p)!==st.w && movements(b,i,true).includes(king)) safe=false;
      }
      if(safe)out.push(m);
    }
  }
  return out.sort();
}
function mirrored(st) {
  return {board:st.board.map((_,i)=>{
    const p=st.board[i^56];return white(p)?p.toLowerCase():p.toUpperCase();
  }),w:!st.w,rights:((st.rights&3)<<2)|((st.rights&12)>>2),clock:st.clock};
}
function key(st) { return st.board.join("")+" "+st.w+" "+st.rights; }
const moves=legal(root), names=new Map(moves.map((m,i)=>[m,i]));
requireThat(moves.length===22,"endpoint count");
const expectedBlack=moves.map(flipMove).sort().join(" ");
const after=new Map(), cell=new Map();
for(const u of moves){
  const st=make(root,u), reply=legal(st);
  requireThat(reply.join(" ")===expectedBlack,"different legal replies");
  after.set(u,st);
  for(const v of reply)cell.set(u+v,make(st,v));
}
requireThat(new Set([...cell.values()].map(key)).size===484,"duplicate boards");
const routes=[], edges=new Set();
for(const first of moves)for(const fast of moves){
  if(first===fast || first.slice(0,2)!==fast.slice(0,2))continue;
  const finish=first.slice(2)+fast.slice(2);
  let valid=true;
  for(const u of moves){
    const opposed=flipMove(u), staged=cell.get(first+opposed);
    if(!legal(staged).includes(finish)){valid=false;break;}
    const end=make(staged,finish), direct=cell.get(u+flipMove(fast)), reflection=mirrored(direct);
    if(key(end)!==key(reflection) || end.clock<direct.clock){valid=false;break;}
  }
  if(!valid)continue;
  routes.push([first,fast]);
  for(const u of moves) {
    const a=22*names.get(first)+names.get(u),b=22*names.get(u)+names.get(fast);
    edges.add([Math.min(a,b),Math.max(a,b)].join("-"));
  }
}
requireThat(routes.length===10 && edges.size===220,"route or edge count");
const neighbours=Array.from({length:484},()=>new Set());
for(const edge of edges){const [a,b]=edge.split("-").map(Number);neighbours[a].add(b);neighbours[b].add(a);}
const seen=new Set(),components=[], witness=[];
for(let v=0;v<484;v++){
  if(!neighbours[v].size || seen.has(v))continue;
  const vertices=[v];seen.add(v);
  for(let i=0;i<vertices.length;i++)for(const w of neighbours[vertices[i]])if(!seen.has(w)){seen.add(w);vertices.push(w);}
  const constraints=[];
  for(const a of vertices)for(const b of neighbours[a])if(a<b)constraints.push((1<<vertices.indexOf(a))|(1<<vertices.indexOf(b)));
  let best=vertices.length+1,chosen=0;
  for(let mask=0;mask<(1<<vertices.length);mask++){
    if(!constraints.every(edge=>(mask&edge)!==0))continue;
    let size=0;for(let x=mask;x;x&=x-1)size++;
    if(size<best){best=size;chosen=mask;}
  }
  for(let i=0;i<vertices.length;i++)if(chosen & (1<<i))witness.push(vertices[i]);
  components.push([vertices.length,best]);
}
requireThat(witness.length===99,"minimum cover");
requireThat([...edges].every(e=>e.split("-").some(v=>witness.includes(Number(v)))),"bad witness");
// Abstract full-score tables. Values are from White's perspective. A White loss after the
// slow start requires a White win at the direct end of the corresponding comparison.
function tableCheck(value) {
  for(const [s,f] of routes)for(const u of moves){
    requireThat(value(s,u)>=0 || value(u,f)>0, "invalid comparison");
  }
  return Math.max(...moves.map(s=>Math.min(...moves.map(u=>value(s,u)))));
}
const exampleRoots=[tableCheck((s,u)=>u==="a3a4"?-1:1),tableCheck(()=>0),tableCheck(()=>1)];
requireThat(exampleRoots.join()==="-1,0,1","abstract roots");
const result={legalWhite:moves,legalMovePairs:cell.size,completeRoutes:routes,relations:edges.size,minimumWhiteNonloss:witness.length,componentSizes:components,abstractRootExamples:exampleRoots};

console.log(JSON.stringify(result,null,2));
