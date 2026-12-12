from pathlib import Path
import json
w=Path(__file__).resolve().parent
def arr(xs):return '#['+','.join(map(str,xs))+']'
def seq(xs):return '['+','.join(map(str,xs))+']'
def posmask(n,i):return sum(1<<m for m in range(1<<n) if m&(1<<i))
def indices(m):return [i for i in range(m.bit_length()) if m&(1<<i)]
def code(p):return sum(j<<(5*i) for i,j in enumerate(p))
def put(mod, imports, body):
    (w/(mod+'.lean')).write_text(''.join('import '+x+'\n' for x in imports)+'\nnamespace RamseyCensus\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'+body+'\nend RamseyCensus\n')
def tree(t,n,left,right):
    if right-left==1:return '(single '+str(left)+' s'+str(t)+'_'+str(n)+'_'+str(left)+')'
    mid=(left+right)//2
    return '(join '+str(left)+' '+str(mid-left)+' '+str(right-mid)+' '+tree(t,n,left,mid)+' '+tree(t,n,mid,right)+')'
def planes(n):
    pos=[posmask(n,i) for i in range(n)]
    neg=[((1<<(1<<n))-1)^p for p in pos]
    proof='by unfold Basis; decide +kernel' if n==0 else f'by apply liftBasis basis{n-1} <;> decide +kernel'
    parents=['RCAxis'] if n==0 else ['RCAxis',f'RCA{n-1}']
    put('RCA'+str(n),parents,f'def pos{n} : Array Nat := '+arr(hex(x) for x in pos)+f'\ndef neg{n} : Array Nat := '+arr(hex(x) for x in neg)+f'\ntheorem basis{n} : Basis {n} pos{n} neg{n} := '+proof+'\n')
def gen(t):
    levels,schemas=json.loads((w/f'census{t}.json').read_text())
    put(f'RCD{t}',['RCBase'],'\n'.join('def c'+str(t)+'_'+str(n)+' : Array Code := '+arr(arr(g) for g in gs) for n,gs in enumerate(levels)))
    for n,rows in enumerate(schemas):
        planes(n)
        stem=f'{t}_{n}_'; chunks=[]; limit=12
        for start in range(0,len(rows),limit):
            body=[]
            for j in range(start,min(start+limit,len(rows))):
                E,S,I=rows[j]
                E=seq('('+','.join(map(str,indices(m)))+')' for m in E)
                S=seq(seq(indices(m)) for m in S)
                I=seq('⟨'+str(m)+','+str(k)+','+hex(code(p))+'⟩' for m,k,p in I)
                body.append(f'theorem s{stem}{j} : StepAt {t} {n} c{t}_{n} c{t}_{n+1} {j} := by\n  apply certificate basis{n}\n    {E}\n    {S}\n    {I} <;> decide +kernel\n')
            name=f'RCB{stem}{start//limit}';chunks.append(name)
            put(name,[f'RCA{n}',f'RCD{t}'],'\n'.join(body))
        prev='start _' if n==0 else f'complete{t}_{n}'
        if n>0:chunks.append(f'RCL{t}_{n}')
        put(f'RCL{t}_{n+1}',chunks,f'theorem complete{t}_{n+1} : Complete {t} {n+1} c{t}_{n+1} :=\n  growRange (src := c{t}_{n}) ({prev}) '+tree(t,n,0,len(rows))+f'\n#print axioms complete{t}_{n+1}')
if __name__=='__main__':
    for t in (4,5):gen(t)
