from emit import put, planes, arr, seq, code, indices, w
from thin import shrink
import json

def emit(d):
    levels,schemas=json.loads((w/f'root{d}.json').read_text())
    put(f'RCRD{d}',['RCRoot'],'\n'.join(f'def rc{d}_{n} : Array Code := '+arr(arr(g) for g in gs) for n,gs in enumerate(levels)))
    for n in range(13,17):planes(n)
    for r,rows in enumerate(schemas):
        n=17-d+r
        suffix=f'{d}_{r}'
        names=[]
        chunk=40 if d==4 else 8
        for start in range(0,len(rows),chunk):
            name=f'RCRB{suffix}_{start//chunk}';names.append(name)
            body=[]
            for j in range(start,min(start+chunk,len(rows))):
                sparse = d == 4 and r >= 2
                E,S,I=shrink(n,16-d,*rows[j]) if sparse else rows[j]
                hit=sorted(set(k for _,k,_ in I))
                dest=arr(arr(levels[r+1][k]) for k in hit)
                E=seq('('+','.join(map(str,indices(m)))+')' for m in E)
                S=seq(seq(indices(m)) for m in S)
                I=seq('⟨'+str(m)+','+str(hit.index(k) if sparse else k)+','+hex(code(p))+'⟩' for m,k,p in I)
                link=f'  apply rootSparse {arr(levels[r][j])} {dest} {arr(hit)} (by decide +kernel) (by decide +kernel)\n' if sparse else ''
                body.append(f'theorem rs{suffix}_{j} : RootStep 6 {n} (rc{suffix}[{j}]?.getD #[]) rc{d}_{r+1} := by\n{link}  apply rootCertificate (by decide) basis{n}\n    {E}\n    {S}\n    {I} <;> decide +kernel\n')
            put(name,['RCSparse',f'RCA{n}',f'RCRD{d}'],'\n'.join(body))
        def tree(a,b):
            if a+1==b:return f'(single {a} rs{suffix}_{a})'
            mid=(a+b)//2
            return f'(join {a} {mid-a} {b-mid} {tree(a,mid)} {tree(mid,b)})'
        put('RCRL'+suffix,names,f'theorem roots{suffix} : Window (fun j => RootStep 6 {n} (rc{suffix}[j]?.getD #[]) rc{d}_{r+1}) 0 rc{suffix}.size :=\n  '+tree(0,len(rows)))
if __name__=='__main__':
    for d in (3,4):emit(d)
