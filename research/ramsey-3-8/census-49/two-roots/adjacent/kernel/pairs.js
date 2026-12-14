// Pair-only audit for the 48-edge core with 36 edges after the second root.
// Apache-2.0. Run with node pairs.js. No external inputs.
// The graph generator and row-search recurrence are from ../verify.js.
// The row search below uses only size-six rows.
"use strict";
function check(ok, message) { if (!ok) throw new Error(message); }
const bit = i => 1 << i;
const idx = s => 31 - Math.clz32(s & -s);
const pc = s => { let n = 0; while (s) { ++n; s &= s - 1; } return n; };
const full = g => bit(g.length)-1;
const edges = g => g.reduce((s,r) => s+pc(r), 0)/2;
function stable(g) {
    const out = [0];
    for (let i=0; i<g.length; ++i) {
        for (let k=out.length-1; k>=0; --k) {
            if (!(g[i] & out[k])) out.push(out[k] | bit(i));
        }
    }
    return out;
}
function add(g, neighbours) {
    const h=g.slice();
    for (let t=neighbours; t; t&=t-1) h[idx(t)] |= bit(g.length);
    h.push(neighbours);
    return h;
}
function validate(g, alpha) {
    for (let i=0; i<g.length; ++i) {
        check(!(g[i] & bit(i)) && !(g[i] & ~full(g)), "loop or bad label");
        for (let t=g[i]; t; t&=t-1) {
            const j=idx(t);
            check((g[j] & bit(i)) && !(g[i] & g[j]), "asymmetry or triangle");
        }
    }
    check(stable(g).every(m => pc(m)<=alpha), "independence number");
}
// Bucketing only accelerates look-up. A candidate is dropped only on
// exhibiting a bijection preserving adjacency and nonadjacency.
function colors(g) {
    return g.map(r => {
        let value=0;
        for (let t=r; t; t&=t-1) value += 8 ** pc(g[idx(t)]);
        return 1000000*pc(r)+value;
    });
}
function iso(a, b, ca, cb) {
    const n=a.length, p=Array(n).fill(-1);
    const possible=ca.map(c=>cb.reduce((m,d,i)=>c===d?m|bit(i):m,0));
    function go(left,used) {
        if (!left) return true;
        let i=-1, best=0, length=n+1;
        for (let s=left; s; s&=s-1) {
            const u=idx(s);
            let m=possible[u]&~used;
            for (let t=full(a)^left; t && m; t&=t-1) {
                const v=idx(t);
                m &= (a[u]&bit(v)) ? b[p[v]] : ~b[p[v]];
            }
            if (!m) return false;
            if (pc(m)<length) { length=pc(m); best=m; i=u; }
        }
        for (let s=best; s; s&=s-1) {
            p[i]=idx(s);
            if (go(left^bit(i),used|bit(p[i]))) return true;
        }
        return false;
    }
    return go(full(a),0);
}
function representatives() {
    const buckets=new Map(), graphs=[];
    function insert(g) {
        const c=colors(g), key=c.slice().sort((a,b)=>a-b).join(",");
        if (!buckets.has(key)) buckets.set(key,[]);
        const bin=buckets.get(key);
        for (const [h,d] of bin) if (iso(g,h,c,d)) return;
        bin.push([g,c]);
        graphs.push(g);
    }
    return {insert,graphs};
}
// Vertex deletion preserves both forbidden-subgraph conditions.
function small() {
    const out=[[[]]];
    for (let n=1; n<=8; ++n) {
        const b=representatives();
        for (const g of out[n-1]) {
            const sets=stable(g), triples=sets.filter(s=>pc(s)===3);
            for (const s of sets) {
                if (triples.every(t=>s&t)) b.insert(add(g,s));
            }
        }
        out.push(b.graphs);
    }
    return out;
}
// Root and d neighbours. The d rows may be equal. At each prefix,
// check every subset of rows containing the latest row.
function extend(g,d,alpha,minDeg,lo,hi,accept) {
    const sets=stable(g), e=edges(g);
    const rows=sets.filter(s=>minDeg-1<=pc(s) && pc(s)<=alpha-1);
    const test=[];
    for (let k=1;k<=d;++k) test[k]=sets.filter(s=>pc(s)===alpha+1-k);
    const selected=[], unions=[0];
    function go(start,m) {
        const k=selected.length;
        if (m+(d-k)*(alpha-1)<lo || m+(d-k)*(minDeg-1)>hi) return;
        if (k===d) {
            let h=g;
            for (const r of selected) h=add(h,r);
            h=add(h, (bit(d)-1)<<g.length);
            if (h.every(r=>pc(r)>=minDeg && pc(r)<=alpha)) accept(h);
            return;
        }
        outer: for (let j=start;j<rows.length;++j) {
            const r=rows[j];
            for (let subset=0;subset<bit(k);++subset) {
                const u=unions[subset]|r;
                unions[subset|bit(k)]=u;
                for (const s of test[pc(subset)+1]) if (!(s&u)) continue outer;
            }
            selected.push(r);
            go(j,m+pc(r));
            selected.pop();
        }
    }
    go(0,e+d);
}
function seeds36() {
    const b=small(), out=representatives(),counts=[];
    for (const d of [2,3,4]) {
        const a=representatives(), n=15-d;
        for (let r=n-9; r<=4; ++r) for (const g of b[n-1-r]) {
            extend(g,r,4,r,36-5*d,2*n,a.insert);
        }
        for (const g of a.graphs) {
            validate(g,4);
            extend(g,d,5,d,36,36,out.insert);
        }
        counts.push([d,a.graphs.length,out.graphs.length]);
    }
    for (const g of out.graphs) validate(g,5);
    return [counts,out.graphs];
}

// m=48, three rows. Select them in (size, list index) order. The sizes
// add to 9 and each is at least 2. The pattern 2,2,5 would give
// two degree-three vertices sharing y and is excluded by no_sharing.
function cores(g,accept) {
    const sets=stable(g), groups=[];
    for (let k=2;k<=5;++k) groups[k]=sets.filter(t=>pc(t)===k);
    const full5=g.reduce((s,r,i)=>pc(r)===5?s|bit(i):s,0);
    const low=g.reduce((s,r,i)=>pc(r)<=3?s|bit(i):s,0);
    function compatible(a,b) {
        if (a&b&full5) return false;
        for (const t of groups[5]) if (!(t&(a|b))) return false;
        return true;
    }
    const r=groups[3], u=groups[4];
    const same=r.map(a=>r.map(b=>compatible(a,b)));
    const cross=r.map(a=>u.map(b=>compatible(a,b)));
    function test(a,b,c) {
        const union=a|b|c;
        for (const t of groups[4]) if (!(t&union)) return;
        for (let s=low; s; s&=s-1) {
            const i=idx(s);
            const delta=+!!(a&bit(i)) + +!!(b&bit(i)) + +!!(c&bit(i));
            // A vertex of degree 3 in K gaining no contacts must have
            // weight <=12. A degree 2 in K must gain at least two.
            if (pc(g[i])===2 && delta<2) return;
            if (!delta) {
                let weight=0;
                for (let t=g[i]; t; t&=t-1) weight+=pc(g[idx(t)]);
                if (weight+pc(a&g[i])+pc(b&g[i])+pc(c&g[i])>12) return;
            }
        }
        const h=add(add(add(add(g,a),b),c),bit(16)|bit(17)|bit(18));
        for (const row of h) {
            if (pc(row)<3 || pc(row)>6) return;
            if (pc(row)===3) {
                let weight=0;
                for (let s=row; s; s&=s-1) weight+=pc(h[idx(s)]);
                if (weight>12) return;
            }
        }
        accept(h);
    }
    for (let i=0; i<r.length; ++i) for (let j=i; j<r.length; ++j) {
        if (!same[i][j]) continue;
        for (let k=j; k<r.length; ++k) {
            if (same[i][k] && same[j][k]) test(r[i],r[j],r[k]);
        }
    }
    for (const a of groups[2]) {
        const allowed=u.map(c=>compatible(a,c));
        for (let j=0; j<r.length; ++j) {
            if (!compatible(a,r[j])) continue;
            for (let k=0; k<u.length; ++k) {
                if (allowed[k]&&cross[j][k]) test(a,r[j],u[k]);
            }
        }
    }
}


function searcher() {
    const memo=new Int32Array(bit(20));
    let version=0;
    const visits=Array(8).fill(0);
    function possible(g) {
        const all=full(g);
        check(g.length===20 && edges(g)===48,"unexpected core");
        version+=16;
        function alpha(m) {
            if (!m) return 0;
            if (memo[m]>=version) return memo[m]-version;
            const u=idx(m), v=m&(m-1);
            const z=Math.max(alpha(v),1+alpha(v&~g[u]));
            memo[m]=version+z;
            return z;
        }
        const rows=stable(g).filter(m=>{
            if (pc(m)!==6) return false;
            let s=m;
            for (let t=m;t;t&=t-1) s|=g[idx(t)];
            return s===all;
        });
        function grow(d,choices,rest) {
            ++visits[d];
            if (d===7) return true;
            let want=rest[bit(d)-1],pivot=0,few=Infinity;
            for (let t=want; t; t&=t-1) {
                const b=t&-t;
                let count=0;
                for (const r of choices) if (r&b) ++count;
                if (!count) return false;
                if (count<few) { pivot=b; few=count; }
            }
            for (let i=0; i<choices.length; ++i) {
                const a=choices[i];
                if (pivot && !(a&pivot)) continue;
                if (d===6) { ++visits[7]; return true; }
                const nextRest=rest.concat(rest.map(s=>s&~a)), next=[];
                candidate: for (let j=0; j<choices.length; ++j) {
                    const b=choices[j];
                    if (j<i && (!pivot || (b&pivot))) continue;
                    // Older subsets passed when b entered choices.
                    for (let s=rest.length-1; s>=0; --s) {
                        if (alpha(rest[s]&~a&~b)>5-pc(s)) continue candidate;
                    }
                    next.push(b);
                }
                if (next.length && grow(d+1,next,nextRest)) return true;
            }
            return false;
        }
        return grow(0,rows,[all]);
    }
    return {visits,possible};
}


// Test if seven size-six rows can pass just the two-row tests.
// level 0 imposes no column bound. Level t > 0 imposes every column
// bound 7 - degree(x) which is at most t.
function compatibleRows(g) {
    validate(g,6);
    const rows=stable(g).filter(r=>pc(r)===6);
    const n=rows.length, words=Math.ceil(n/32);
    const avoids=rows.map(a=>{
        const missing=new Uint32Array(words);
        for(let i=0;i<n;i++) if(!(a&rows[i])) missing[i>>>5]|=bit(i&31);
        return missing;
    });
    const next=rows.map(()=>new Uint8Array(n));
    let links=0, loops=0;
    for(let i=0;i<n;i++) {
        pair: for(let j=i;j<n;j++) {
            for(let k=0;k<words;k++) if(avoids[i][k]&avoids[j][k]) continue pair;
            next[i][j]=1;
            ++links;
            if(i===j) ++loops;
        }
    }
    const ids=rows.map((_,i)=>i);
    function find(level) {
        const left=g.map(x=>7-pc(x)).map(v=>v<=level?v:7);
        const chosen=[];
        function visit(candidates,free) {
            if(chosen.length===7) return true;
            if(!loops && chosen.length+candidates.length<7) return false;
            for(let p=0;p<candidates.length;p++) {
                const i=candidates[p], a=rows[i];
                let mask=free;
                for(let t=a;t;t&=t-1) if(--left[idx(t)]===0) mask&=~(t&-t);
                const tail=[];
                for(let q=p;q<candidates.length;q++) {
                    const j=candidates[q];
                    if(next[i][j] && !(rows[j]&~mask)) tail.push(j);
                }
                chosen.push(a);
                if(visit(tail,mask)) return true;
                chosen.pop();
                for(let t=a;t;t&=t-1) ++left[idx(t)];
            }
            return false;
        }
        return visit(ids,full(g))?chosen:null;
    }
    let level=0;
    while(level<=4 && find(level)) ++level;
    check(level<=4,"unresolved seven-row family");
    return {n,links,loops,level};
}
function pairsReport(graphs) {
    let rows=0,pairs=0;
    const firstBlocked=[0,0,0,0,0], reflexive=[0,0,0];
    const hard=[];
    for(let k=0;k<graphs.length;k++) {
        const r=compatibleRows(graphs[k]);
        rows+=r.n;
        pairs+=r.links;
        ++firstBlocked[r.level];
        ++reflexive[r.loops];
        if(r.level) hard.push(k);
    }
    return {rows,pairs,firstBlocked,reflexive,hard};
}
function audit() {
    const [levels,seeds]=seeds36();
    check(seeds.length===803,"wrong seed count");
    const pool=representatives();
    let raw=0;
    for (const g of seeds) cores(g,h=>{ ++raw; pool.insert(h); });
    check(raw===4147 && pool.graphs.length===3775,"unexpected family");
    const s=searcher();
    for (const g of pool.graphs) check(!s.possible(g),"a seven-row extension survives");
    const report=pairsReport(pool.graphs);
    return {levels,raw,classes:pool.graphs.length,visits:s.visits,...report};
}
console.log(JSON.stringify(audit()));
