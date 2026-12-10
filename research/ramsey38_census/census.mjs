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
  const family=[], buckets=new Map(), counts={};
  for (const d of degrees) {
    const q=n-d-1;
    let completions=0;
    for (const g of seeds[q]) {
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
          insertClass(family,buckets,h);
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
  return {family,counts};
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
  const r22=glue({17:r17.family},22,7,[4]);
  checkExamples(r17.family,6); checkExamples(r22.family,7);
  const result={
    orderCounts34:four.map(x=>x.length), orderCounts35:five.map(x=>x.length),
    degree17Completions:r17.counts, graph6Order17:r17.family.map(graph6),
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

import {writeFileSync} from "node:fs";
import {join as joinPath} from "node:path";
const leanDirIndex = process.argv.indexOf("--lean-dir");
if (leanDirIndex >= 0) {
  makeCertificates((name,body)=>writeFileSync(joinPath(process.argv[leanDirIndex+1],name),body));
} else {
  console.log(JSON.stringify(runCensus(),null,2));
}
