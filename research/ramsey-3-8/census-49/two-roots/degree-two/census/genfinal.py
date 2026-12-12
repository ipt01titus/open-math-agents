from gen import colors,mapping
from emit import put,arr,code,w
import json
roots=json.loads((w/'root4.json').read_text())[0][-1]
classes=json.loads((w/'glue17.json').read_text())[0]
orders=[]
for h in roots:
    k,c=colors(h)
    for i,g in enumerate(classes):
        l,e=colors(g)
        if k!=l: continue
        p=mapping(h,g,c,e)
        if p is not None:break
    else: raise ValueError('unmatched')
    orders.append((i,code(p)))
body='def seven : Array Code := '+arr(arr(g) for g in classes)+'\n'
body+='def collapse : Array (Nat × Nat) := '+arr('('+str(i)+','+hex(p)+')' for i,p in orders)
put('RCSevenData',['RCBase'],body)
