/* Run with Node.js 18 or later. Each graph row is a 32-bit adjacency mask.
   Graph orders in this file are at most 22. No catalogue is an input. */
"use strict";

function vertices(mask) {
  const values = [];
  while (mask) {
    const bit = mask & -mask;
    values.push(31 - Math.clz32(bit));
    mask ^= bit;
  }
  return values;
}

function popcount(value) {
  let total = 0;
  while (value) { value &= value - 1; total++; }
  return total;
}

function independent(g, mask) {
  return vertices(mask).every(i => (g[i] & mask) === 0);
}

function stableSets(g, maximum) {
  const bySize = Array.from({length: maximum + 1}, () => []);
  for (let mask = 0; mask < 2 ** g.length; mask++) {
    const size = popcount(mask);
    if (size <= maximum && independent(g, mask)) bySize[size].push(mask);
  }
  return bySize;
}

function colors(g) {
  let c = g.map(popcount);
  while (true) {
    const labels = g.map((row,i) => JSON.stringify([c[i], vertices(row).map(j => c[j]).sort((a,b)=>a-b)]));
    const unique = Array.from(new Set(labels)).sort();
    const ranks = new Map(unique.map((x,i) => [x,i]));
    const refined = labels.map(x => ranks.get(x));
    if (new Set(c).size === unique.length) {
      return [JSON.stringify(labels.slice().sort()), refined];
    }
    c = refined;
  }
}

function permutation(source, target, fromColors, toColors) {
  const n=source.length, all=(1<<n)-1, result=Array(n).fill(-1);
  const candidates = fromColors.map(color => toColors.reduce((m,c,i)=>c===color ? m|(1<<i) : m,0));
  function visit(todo, free, choices) {
    if (!todo) return result.slice();
    const remaining = vertices(todo);
    let i = remaining[0];
    for (const k of remaining) {
      if (popcount(choices[k]&free) < popcount(choices[i]&free)) i=k;
    }
    const next=todo^(1<<i);
    for (const j of vertices(choices[i]&free)) {
      const updated=choices.slice();
      for (const k of vertices(next)) {
        updated[k] &= (source[i]&(1<<k)) ? target[j] : ~target[j];
      }
      result[i]=j;
      const answer=visit(next,free^(1<<j),updated);
      if (answer) return answer;
    }
    return null;
  }
  return visit(all,all,candidates);
}

function insertClass(family, buckets, g) {
  const [key,c]=colors(g);
  let entries=buckets.get(key);
  if (!entries) { entries=[]; buckets.set(key,entries); }
  for (const [j,d] of entries) {
    const p = permutation(g,family[j],c,d);
    if (p) {
      if (new Set(p).size!==g.length || g.some((r,i)=>g.some((_,k)=>((r>>k)&1)!==((family[j][p[i]]>>p[k])&1)))) {
        throw Error("Invalid isomorphism");
      }
      return j;
    }
  }
  const j=family.length;
  family.push(g); entries.push([j,c]);
  return j;
}

function buildSmall(t, stop) {
  const layers=[[[]]];
  for (let n=0;n<stop;n++) {
    const next=[], buckets=new Map();
    for (const g of layers[n]) {
      const forbidden = stableSets(g,t-1)[t-1];
      for (let mask=0;mask<2**n;mask++) {
        if (!independent(g,mask) || forbidden.some(s=>(s&mask)===0)) continue;
        const extended=g.map((r,i)=>r|(((mask>>i)&1)<<n));
        extended.push(mask); insertClass(next,buckets,extended);
      }
    }
    layers.push(next);
  }
  return layers;
}

/* Choose a minimum-degree vertex z with d independent neighbours.
   A trace is the set of old seed vertices joined to one neighbour of z.
   k marked neighbours form an independent t-set with t-k seed vertices
   exactly when their trace union misses a stable set of that size. */
function glue(seeds,n,t,degrees) {
  const family=[], buckets=new Map(), counts={}, certificates=[];
  for (const d of degrees) {
    const q=n-d-1;
    let completions=0;
    for (const [seedIndex,g] of seeds[q].entries()) {
      const stable=stableSets(g,t-1), traces=[];
      for(let k=d-1;k<=t-2;k++) traces.push(...stable[k]);
      const degreesNow=g.map(popcount);
      // A bit records one stable seed set missed by a candidate trace.
      const missed=traces.map(mask=>stable.map(sets=>sets.reduce((bits,s,j)=>
        (s&mask)===0 ? bits|(1n<<BigInt(j)) : bits,0n)));
      function visit(first,selected,subsets) {
        if (selected.length===d) {
          if (degreesNow.some(v=>v<d || v>=t)) return;
          const marks=selected.map(i=>traces[i]);
          const h=g.map((r,i)=>r|marks.reduce((v,s,j)=>v|(((s>>i)&1)<<(q+j)),0));
          h.push(...marks.map(s=>s|(1<<(n-1))),((1<<d)-1)<<q);
          const target=insertClass(family,buckets,h);
          certificates.push({d,seedIndex,traces:marks,target});
          completions++; return;
        }
        for(let i=first;i<traces.length;i++) {
          const points=vertices(traces[i]);
          if (points.some(x=>degreesNow[x]>=t-1)) continue;
          const added=[[1,missed[i]]];
          let good=true;
          for(const [k,old] of subsets) {
            const m=old.map((v,j)=>v&missed[i][j]);
            if (m[t-(k+1)]!==0n) { good=false; break; }
            added.push([k+1,m]);
          }
          if (!good) continue;
          for(const x of points) degreesNow[x]++;
          visit(i,[...selected,i],[...subsets,...added]);
          for(const x of points) degreesNow[x]--;
        }
      }
      visit(0,[],[]); 
    }
    counts[d]=completions;
  }
  return {family,counts,certificates};
}

function graph6(g) {
  const values=[]; let value=0, size=0;
  for(let j=1;j<g.length;j++) for(let i=0;i<j;i++) {
    value=(value<<1)|((g[i]>>j)&1); size++;
    if (size===6) {values.push(value+63); value=0; size=0;}
  }
  if(size) values.push((value<<(6-size))+63);
  return String.fromCharCode(g.length+63,...values);
}

function checkExamples(graphs,t) {
  for(const g of graphs) {
    const all=(1<<g.length)-1;
    g.forEach((row,i)=>{
      if ((row&~all)!==0 || (row&(1<<i)) || vertices(row).some(j=>!(g[j]&(1<<i)) || (row&g[j]))) {
        throw Error("Invalid simple triangle-free graph");
      }
    });
    function hasStable(k,mask) {
      if (k===0) return true;
      while(popcount(mask)>=k) {
        const bit=mask&-mask,i=31-Math.clz32(bit);
        mask^=bit;
        if(hasStable(k-1,mask & ~g[i])) return true;
      }
      return false;
    }
    if(hasStable(t,all)) throw Error("Independent set too large");
  }
}

function runCensus() {
  const four=buildSmall(4,9), five=buildSmall(5,14);
  const r17=glue(five,17,6,[3,4]);
  const extensions18=r17.family.map(g=>{
    const stable=stableSets(g,5);
    return stable.flat().filter(mask=>stable[5].every(s=>(s&mask)!==0)).length;
  });
  if(extensions18.some(Boolean))throw Error('An 18-vertex extension survived');
  const r22=glue({17:r17.family},22,7,[4]);
  checkExamples(r17.family,6); checkExamples(r22.family,7);
  const result={
    orderCounts34:four.map(x=>x.length), orderCounts35:five.map(x=>x.length),
    degree17Completions:r17.counts, extensions18, graph6Order17:r17.family.map(graph6),
    degree4Order22Completions:r22.counts[4], graph6Degree4Order22:r22.family.map(graph6)
  };
  if(JSON.stringify(result.orderCounts34)!=="[1,1,2,3,6,9,15,9,3,0]" ||
     JSON.stringify(result.orderCounts35)!=="[1,1,2,3,7,13,32,71,179,290,313,105,12,1,0]" ||
     r17.counts[3]!==0 || r17.counts[4]!==33 || r17.family.length!==7 ||
     r22.counts[4]!==6 || r22.family.length!==3) throw Error("Unexpected census");
  return result;
}

function makeCertificates(save) {
  function put(name, imports, body) {
    save(name+".lean",imports.map(s=>"import "+s+"\n").join("")+
      "\nnamespace RamseyCensus\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n"+
      body+"\nend RamseyCensus\n");
  }
  const arr = values=>"#["+values.join(",")+"]";
  const list = values=>"["+values.join(",")+"]";
  const hex = x=>"0x"+x.toString(16);
  function range(a,b,stem) {
    if(b===a+1) return "(single "+a+" s"+stem+a+")";
    const m=Math.floor((a+b)/2);
    return "(join "+a+" "+(m-a)+" "+(b-m)+" "+range(a,m,stem)+" "+range(m,b,stem)+")";
  }
  for(let n=0;n<14;n++) {
    const top=(1n<<(1n<<BigInt(n)))-1n, pos=[], neg=[];
    for(let i=0;i<n;i++) {
      let plane=0n;
      for(let m=0;m<2**n;m++) if(m&(1<<i)) plane |= 1n<<BigInt(m);
      pos.push(hex(plane)); neg.push(hex(top^plane));
    }
    const proof=n ? "by apply liftBasis basis"+(n-1)+" <;> decide +kernel" : "by unfold Basis; decide +kernel";
    put("RCA"+n,n ? ["RCAxis","RCA"+(n-1)] : ["RCAxis"],
      "def pos"+n+" : Array Nat := "+arr(pos)+"\ndef neg"+n+" : Array Nat := "+arr(neg)+
      "\ntheorem basis"+n+" : Basis "+n+" pos"+n+" neg"+n+" := "+proof);
  }
  for(const [t,last] of [[4,9],[5,14]]) {
    const layers=buildSmall(t,last);
    put("RCD"+t,["RCChecker"],layers.map((g,n)=>
      "def c"+t+"_"+n+" : Array Code := "+arr(g.map(arr))).join("\n"));
    for(let n=0;n<last;n++) {
      const current=layers[n], next=layers[n+1], buckets=new Map(), imports=[];
      next.forEach((g,id)=>{
        const [key,c]=colors(g);
        if(!buckets.has(key)) buckets.set(key,[]);
        buckets.get(key).push([id,c]);
      });
      const stem=t+"_"+n+"_", src="c"+t+"_"+n, dest="c"+t+"_"+(n+1);
      let chunk=[];
      for(let id=0;id<current.length;id++) {
        const g=current[id], edges=[];
        for(let i=0;i<n;i++) for(const j of vertices(g[i])) if(j<i) edges.push("("+j+","+i+")");
        const stable=stableSets(g,t-1)[t-1], images=[];
        for(let m=0;m<2**n;m++) {
          if(!independent(g,m)||stable.some(s=>(s&m)===0)) continue;
          const h=g.map((row,i)=>row|(((m>>i)&1)<<n)); h.push(m);
          const [key,c]=colors(h);
          let found=false;
          for(const [target,d] of buckets.get(key)||[]) {
            const p=permutation(h,next[target],c,d);
            if(!p) continue;
            const packed=p.reduce((v,j,i)=>v|(BigInt(j)<<BigInt(5*i)),0n);
            images.push("⟨"+m+","+target+","+hex(packed)+"⟩"); found=true; break;
          }
          if(!found) throw Error("No image for extension "+[t,n,id,m]);
        }
        chunk.push("theorem s"+stem+id+" : StepAt "+t+" "+n+" "+src+" "+dest+" "+id+
          " := by\n  apply certificate basis"+n+"\n    "+list(edges)+"\n    "+
          list(stable.map(s=>list(vertices(s))))+"\n    "+list(images)+" <;> decide +kernel");
        if(chunk.length===12 || id+1===current.length) {
          const mod="RCB"+stem+imports.length;
          put(mod,["RCA"+n,"RCD"+t],chunk.join("\n\n")); imports.push(mod); chunk=[];
        }
      }
      const prev=n ? "complete"+t+"_"+n : "start _";
      if(n) imports.push("RCL"+t+"_"+n);
      const theorem="complete"+t+"_"+(n+1);
      put("RCL"+t+"_"+(n+1),imports,"theorem "+theorem+" : Complete "+t+" "+(n+1)+" "+dest+
          " :=\n  growRange (src := "+src+") ("+prev+") "+range(0,current.length,stem)+"\n#print axioms "+theorem);
    }
  }
}

function makeRootCertificates(save) {
  function put(name,imports,body) {
    save(name+".lean",imports.map(s=>"import "+s+"\n").join("")+
      "\nnamespace RamseyCensus\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n"+
      body+"\nend RamseyCensus\n");
  }
  const arr = values=>"#["+values.join(",")+"]";
  const list = values=>"["+values.join(",")+"]";
  const code=p=>"0x"+p.reduce((v,j,i)=>v|(BigInt(j)<<BigInt(5*i)),0n).toString(16);
  function range(a,b,make) {
    if(b===a+1) return "(single "+a+" "+make(a)+")";
    const m=Math.floor((b+a)/2);
    return "(join "+a+" "+(m-a)+" "+(b-m)+" "+range(a,m,make)+" "+range(m,b,make)+")";
  }
  function stables(g,k) {
    const sets=[];
    function search(needed,mask,chosen) {
      if(!needed) {sets.push(chosen);return;}
      while(popcount(mask)>=needed) {
        const bit=mask&-mask,i=31-Math.clz32(bit);mask^=bit;
        search(needed-1,mask&~g[i],chosen|bit);
      }
    }
    search(k,(1<<g.length)-1,0);return sets;
  }
  const edgeList=g=>g.flatMap((r,j)=>vertices(r).filter(i=>i<j).map(i=>"("+i+","+j+")"));
  const small=buildSmall(5,14), seven=glue(small,17,6,[3,4]).family;
  for(let n=14;n<=17;n++){
    const width=1n<<BigInt(n),top=(1n<<width)-1n,pos=[],neg=[];
    for(let i=0;i<n;i++) {
      const block=1n<<BigInt(i);
      const plane=(top/((1n<<(2n*block))-1n))*(((1n<<block)-1n)<<block);
      pos.push("0x"+plane.toString(16));neg.push("0x"+(top^plane).toString(16));
    }
    put("RCA"+n,["RCAxis","RCA"+(n-1)],"def pos"+n+" : Array Nat := "+arr(pos)+
      "\ndef neg"+n+" : Array Nat := "+arr(neg)+"\ntheorem basis"+n+" : Basis "+n+" pos"+n+" neg"+n+
      " := by apply liftBasis basis"+(n-1)+" <;> decide +kernel");
  }
  for(const d of [3,4]){
    const q=16-d;
    const layers=[small[q].map(g=>[0,...g.map(r=>r<<1)])];
    const expected=d===3?[1,8,23,0]:[12,518,4264,1333,15];
    for(let r=0;r<d;r++){
      const n=q+1+r, current=layers[r], next=[], lookup=new Map(), imports=[];
      const stem=d+"_"+r, src="rc"+stem,dst="rc"+d+"_"+(r+1);
      const traceCache=new Map();
      let statements=[];
      for(let j=0;j<current.length;j++){
        const g=current[j], stable=stables(g,5), images=[], original=g.slice(1,1+q).map(x=>(x>>1)&((1<<q)-1));
        const keySeed=original.join(",");
        if(!traceCache.has(keySeed)){
          const traces=[];
          for(let tr=0;tr<1<<q;tr++) if(independent(original,tr)) traces.push(1|(tr<<1));
          traceCache.set(keySeed,traces);
        }
        for(const m of traceCache.get(keySeed)){
          if(stable.some(s=>!(s&m)))continue;
          const h=g.map((v,i)=>v|(((m>>i)&1)<<n));h.push(m);
          const [baseKey,initial]=colors(h), c=initial.map((v,i)=>2*v+(i===0?1:0));
          const key=baseKey+"#"+c[0];
          if(!lookup.has(key))lookup.set(key,[]);
          let target,perm;
          for(const [k,old] of lookup.get(key)){
            perm=permutation(h,next[k],c,old);
            if(perm){target=k;break;}
          }
          if(target===undefined){
            target=next.length;next.push(h);lookup.get(key).push([target,c]);
            perm=h.map((_,i)=>i);
          }
          if(perm[0]!==0)throw Error("Root moved");
          images.push("⟨"+m+","+target+","+code(perm)+"⟩");
        }
        statements.push("theorem rs"+stem+"_"+j+" : RootStep 6 "+n+" ("+src+"["+j+"]?.getD #[]) "+dst+
          " := by\n  apply rootCertificate (by decide) basis"+n+"\n    "+list(edgeList(g))+"\n    "+
          list(stable.map(s=>list(vertices(s))))+"\n    "+list(images)+" <;> decide +kernel");
        if(statements.length===(d===3?8:40)||j+1===current.length){
          const name="RCRB"+stem+"_"+imports.length;imports.push(name);
          put(name,["RCA"+n,"RCRD"+d],statements.join("\n\n"));statements=[];
        }
      }
      layers.push(next);
      if(next.length!==expected[r+1])throw Error("Rooted count "+d+","+r+" was "+next.length);
      put("RCRL"+stem,imports,"theorem roots"+stem+" : Window (fun j => RootStep 6 "+n+" ("+src+
        "[j]?.getD #[]) "+dst+") 0 "+src+".size :=\n  "+range(0,current.length,i=>"rs"+stem+"_"+i));
    }
    put("RCRD"+d,["RCRoot"],layers.map((layer,r)=>"def rc"+d+"_"+r+" : Array Code := "+arr(layer.map(arr))).join("\n"));
    if(d===4){
      const orders=layers[4].map(g=>{
        const [key,c]=colors(g);
        for(let j=0;j<seven.length;j++){
          const [k,other]=colors(seven[j]);if(k!==key)continue;
          const p=permutation(g,seven[j],c,other);if(p)return "("+j+","+code(p)+")";
        }
        throw Error("No unrooted representative");
      });
      put("RCCollapse",["RCRD4"],"def collapse : Array (Nat × Nat) := "+arr(orders));
    }
  }
  const terms=seven.map((g,i)=>"theorem terminal"+i+" : StepAt 6 17 seven #[] "+i+
    " := by\n  apply certificate basis17 "+list(edgeList(g))+" "+list(stables(g,5).map(s=>list(vertices(s))))+" [] <;> decide +kernel");
  terms.push("theorem terminal17 : Window (StepAt 6 17 seven #[]) 0 seven.size := "+
    range(0,seven.length,i=>"terminal"+i));
  terms.push("theorem complete6_18 : Complete 6 18 #[] := growRange complete6_17 terminal17\n#print axioms complete6_18");
  put("RCTerminal",["RCSeven","RCA17"],terms.join("\n"));
}

/* Every Boolean variable gives one adjacency from a marked neighbour to the 17-vertex seed.
   No symmetry-breaking clauses are needed. All labelled completions are blocked individually. */
function makeSAT(save) {
  function subsets(n,k) {
    const out=[];
    function visit(first,selected){
      if(selected.length===k){out.push(selected);return;}
      for(let x=first;x<=n-(k-selected.length);x++)visit(x+1,[...selected,x]);
    }
    visit(0,[]);return out;
  }
  function permutationsOf(xs) {
    if(!xs.length)return [[]];
    return xs.flatMap((x,k)=>permutationsOf(xs.filter((_,i)=>i!==k)).map(t=>[x,...t]));
  }
  const small=buildSmall(5,14), r17=glue(small,17,6,[3,4]);
  const r22=glue({17:r17.family},22,7,[4]), report=[];
  for(const [n,t,d,seeds,result] of [
    [17,6,3,small[13],r17], [17,6,4,small[12],r17], [22,7,4,r17.family,r22]
  ]) {
    const q=n-d-1,variable=(i,x)=>1+q*i+x;
    for(const [seed,g] of seeds.entries()){
      const clauses=[];
      for(let x=0;x<q;x++){
        for(let y=0;y<x;y++) if(g[x]&(1<<y)){
          for(let i=0;i<d;i++)clauses.push([-variable(i,x),-variable(i,y)]);
        }
        for(const I of subsets(d,t-popcount(g[x])))clauses.push(I.map(i=>-variable(i,x)));
      }
      for(let k=1;k<=d;k++){
        const marked=subsets(d,k);
        for(const S of subsets(q,t-k)){
          const mask=S.reduce((m,x)=>m|(1<<x),0);
          if(!independent(g,mask))continue;
          for(const I of marked)clauses.push(I.flatMap(i=>S.map(x=>variable(i,x))));
        }
      }
      for(let i=0;i<d;i++) for(const S of subsets(q,q-(d-2)))clauses.push(S.map(x=>variable(i,x)));
      const assignments=new Map();
      for(const entry of result.certificates.filter(r=>r.seedIndex===seed && r.d===d))
        for(const tuple of permutationsOf(entry.traces))assignments.set(tuple.join(","),tuple);
      const sorted=[...assignments.values()].sort((a,b)=>{
        for(let i=0;i<d;i++)if(a[i]!==b[i])return a[i]-b[i];
        return 0;
      });
      for(const tuple of sorted) {
        const row=[];
        tuple.forEach((mask,i)=>{for(let x=0;x<q;x++)row.push((mask&(1<<x)?-1:1)*variable(i,x));});
        clauses.push(row);
      }
      const filename="n"+n+"-d"+d+"-seed"+seed;
      save(filename,"p cnf "+(d*q)+" "+clauses.length+"\n"+clauses.map(c=>c.join(" ")+" 0\n").join(""));
      report.push({name:filename,clauses:clauses.length,blockedLabelledAssignments:sorted.length});
    }
  }
  return report;
}

/* Compact resolution proof producer. Each record (left,right,pivot) describes one binary resolution
   step. The checker below independently reconstructs all clauses and requires the empty clause. */
function resolutionProof(original, variableCount) {
  const values=new Int8Array(variableCount+1), levels=new Int32Array(variableCount+1);
  const reasons=new Int32Array(variableCount+1).fill(-1), activity=new Float64Array(variableCount+1);
  const saved=new Int8Array(variableCount+1).fill(-1);
  const trail=[], active=[], watches=Array.from({length:2*(variableCount+1)},()=>[]), steps=[];
  let queue=0,level=0,bump=1;
  const key=l=>2*Math.abs(l)+(l<0?1:0);
  const litValue=l=>values[Math.abs(l)]*(l>0?1:-1);
  function put(lits,id) {
    const clause={lits,id,first:0,second:lits.length>1?1:0};
    const k=active.length;active.push(clause);
    if(lits.length)watches[key(lits[0])].push(k);
    if(lits.length>1)watches[key(lits[1])].push(k);
    return k;
  }
  function assign(l,r) {
    const v=Math.abs(l), val=l>0?1:-1;
    if(values[v])return values[v]===val;
    values[v]=val; levels[v]=level;reasons[v]=r; saved[v]=val;trail.push(l);return true;
  }
  function propagate() {
    while(queue<trail.length){
      const negated=-trail[queue++], list=watches[key(negated)];
      for(let index=0;index<list.length;){
        const id=list[index], c=active[id], lits=c.lits;
        const left=lits[c.first]===negated, other=left?c.second:c.first;
        if(litValue(lits[other])===1){index++;continue;}
        let replacement=-1;
        for(let j=0;j<lits.length;j++) if(j!==c.first && j!==c.second && litValue(lits[j])!==-1){
          replacement=j;break;
        }
        if(replacement!==-1) {
          if(left)c.first=replacement;else c.second=replacement;
          list[index]=list[list.length-1];list.pop();watches[key(lits[replacement])].push(id);
        } else {
          if(!assign(lits[other],id)) return id;
          index++;
        }
      }
    }
    return -1;
  }
  original.forEach((c,i)=>put(c,i));
  for(let i=0;i<original.length;i++) if(original[i].length<=1) throw Error("Input expects clauses of width at least two");
  while(true){
    const conflict=propagate();
    if(conflict>=0){
      let learned=new Set(active[conflict].lits), proofId=active[conflict].id;
      for(let ti=trail.length-1;ti>=0;ti--){
        let nCurrent=0;
        for(const x of learned)if(levels[Math.abs(x)]===level)nCurrent++;
        if(level>0 && nCurrent===1)break;
        const p=trail[ti];
        if(!learned.has(-p))continue;
        const reason=reasons[Math.abs(p)];
        if(reason<0)throw Error("Missing propagation reason");
        steps.push([proofId,active[reason].id,Math.abs(p)]);
        proofId=original.length+steps.length-1;
        learned.delete(-p);
        for(const x of active[reason].lits)if(x!==p)learned.add(x);
      }
      if(learned.size===0) return {steps,empty:proofId};
      const literals=[...learned];
      const unit=literals.find(l=>levels[Math.abs(l)]===level);
      if(!unit)throw Error("Learned clause lacks asserting literal");
      let back=0;
      for(const x of literals){
        activity[Math.abs(x)]+=bump;
        if(x!==unit)back=Math.max(back,levels[Math.abs(x)]);
      }
      bump*=1.025;
      if(bump>1e90){for(let i=1;i<=variableCount;i++)activity[i]*=1e-90;bump*=1e-90;}
      while(trail.length && levels[Math.abs(trail[trail.length-1])]>back){
        const v=Math.abs(trail.pop());values[v]=0;reasons[v]=-1;levels[v]=0;
      }
      queue=trail.length;level=back;
      literals.sort((a,b)=>(a===unit?-1:b===unit?1:levels[Math.abs(b)]-levels[Math.abs(a)]));
      const id=put(literals,proofId);
      if(!assign(unit,id))throw Error("Asserting literal inconsistent after backjump");
    } else {
      let best=0;
      for(let i=1;i<=variableCount;i++)if(!values[i] && (!best||activity[i]>activity[best]))best=i;
      if(!best)throw Error("Found a satisfying assignment");
      level++;assign(saved[best]*best,-1);
    }
  }
}

function checkResolution(original, proof) {
  const clauses=original.map(c=>new Set(c));
  for(const [a,b,v] of proof.steps) {
    if(!Number.isInteger(a)||!Number.isInteger(b)||!Number.isInteger(v)||v<1||
       a<0||b<0||a>=clauses.length||b>=clauses.length)throw Error("Bad resolution reference");
    const left=clauses[a],right=clauses[b];
    if(!((left.has(v)&&right.has(-v))||(left.has(-v)&&right.has(v))))throw Error("Resolution pivot missing");
    if((left.has(v)&&left.has(-v))||(right.has(v)&&right.has(-v)))throw Error("Ambiguous pivot");
    const result=new Set();
    for(const parent of [left,right])for(const x of parent)if(Math.abs(x)!==v)result.add(x);
    for(const x of result)if(result.has(-x))throw Error("Unexpected tautological resolvent");
    clauses.push(result);
  }
  if(!clauses[proof.empty]||clauses[proof.empty].size!==0)throw Error("Missing empty clause");
  return true;
}

function readDimacs(text) {
  const lines=text.trim().split("\n");
  const header=lines.shift().split(" ");
  const clauses=lines.map(line=>{
    const lits=line.split(" ").map(Number);
    if(lits.pop()!==0)throw Error("Unterminated DIMACS clause");
    return lits;
  });
  const n=Number(header[2]);
  if(header[0]!=="p" || header[1]!=="cnf" || clauses.length!==Number(header[3]) ||
     clauses.some(c=>c.some(l=>!Number.isInteger(l)||l===0||Math.abs(l)>n)))throw Error("Invalid DIMACS input");
  return [clauses,n];
}

function readProofBundle(bytes) {
  let offset=0;
  for(const code of [82,51,56,82,1])if(bytes[offset++]!==code)throw Error("Invalid R38R header");
  function next() {
    let v=0,base=1;
    for(let i=0;i<5;i++){
      if(offset>=bytes.length)throw Error("Truncated proof bundle");
      const b=bytes[offset++];v+=(b&127)*base;
      if(!(b&128))return v;
      base*=128;
    }
    throw Error("Oversized proof field");
  }
  const count=next(),proofs=[];
  if(count!==20)throw Error("Expected twenty CNF instances");
  for(let i=0;i<count;i++){
    const length=next(),empty=next(),steps=[];
    if(length>Math.floor((bytes.length-offset)/3))throw Error("Truncated resolution sequence");
    for(let k=0;k<length;k++)steps.push([next(),next(),next()]);
    proofs.push({steps,empty});
  }
  if(offset!==bytes.length)throw Error("Unexpected trailing proof bytes");
  return proofs;
}
function encodeProofBundle(proofs) {
  const bytes=[82,51,56,82,1];
  function write(v) {
    if(!Number.isSafeInteger(v)||v<0)throw Error("Invalid proof field");
    while(v>=128){bytes.push((v%128)+128);v=Math.floor(v/128);}bytes.push(v);
  }
  write(proofs.length);
  for(const p of proofs){write(p.steps.length);write(p.empty);for(const row of p.steps)for(const v of row)write(v);}
  return Uint8Array.from(bytes);
}

import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join as joinPath} from "node:path";
import {fileURLToPath} from "node:url";
const [mode,dir]=process.argv.slice(2);
if(mode==="--lean-dir" || mode==="--rooted-lean-dir") {
  if(!dir)throw Error("Supply a certificate directory");
  mkdirSync(dir,{recursive:true});
  const save=(name,body)=>writeFileSync(joinPath(dir,name),body);
  makeCertificates(save);
  if(mode==="--rooted-lean-dir")makeRootCertificates(save);
} else if(mode==="--check-proofs" || mode==="--make-proofs" || mode==="--dimacs-dir") {
  const bundlePath=fileURLToPath(new URL("./resolutions.bin",import.meta.url));
  const supplied=mode==="--check-proofs"?readProofBundle(readFileSync(dir||bundlePath)):[];
  let at=0,total=0;
  if(mode==="--dimacs-dir"){if(!dir)throw Error("Supply a directory");mkdirSync(dir,{recursive:true});}
  const report=makeSAT((name,txt)=>{
    if(mode==="--dimacs-dir"){writeFileSync(joinPath(dir,name+".cnf"),txt);return;}
    const [clauses,n]=readDimacs(txt);
    const proof=mode==="--check-proofs"?supplied[at]:resolutionProof(clauses,n);
    checkResolution(clauses,proof);
    if(mode==="--make-proofs")supplied.push(proof);
    at++;total+=proof.steps.length;
  });
  if(mode==="--make-proofs"){
    if(!dir)throw Error("Supply an output file path");writeFileSync(dir,encodeProofBundle(supplied));
  }
  if(mode==="--dimacs-dir")console.log(JSON.stringify(report,null,2));
  else {if(at!==supplied.length)throw Error("Unexpected proof count");console.log("Verified "+at+" refutations, "+total+" binary resolution steps");}
} else if(mode===undefined) {
  console.log(JSON.stringify(runCensus(),null,2));
} else throw Error("Unknown option "+mode);
