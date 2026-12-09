"""Find a White fifth move with the required material guarantee against every Black reply."""
from pathlib import Path
import json
import chess
from TwoPly import position,material
here=Path(__file__).resolve().parent
def run():
 roots=json.loads((here/'material.json').read_text())
 result=[]
 for r in roots[:3]:
  b=position(r['history']+' '+r['optimal'][0]);before=b.copy()
  for m in list(b.legal_moves):
   san=b.san(m);b.push(m)
   opts=[]
   for w in b.legal_moves:
    sw=b.san(w);b.push(w);children=[]
    for z in b.legal_moves:
     sz=b.san(z);b.push(z);v=material(b);children.append((v,sz,z.uci()));b.pop()
    b.pop()
    if not children:continue
    worst=min(children)
    opts.append(dict(w=w.uci(),san=sw,v=worst[0],counter=worst[2]))
   assert len(opts)==b.legal_moves.count()
   best=max(x['v'] for x in opts);bestMoves=[x for x in opts if x['v']==best]
   chosen=next((x for x in bestMoves if x['san'] in ['Qg3','Nf3','Nc3','d3','e5','Bb5','f3']),bestMoves[0])
   target=r['value']
   if best<target:print(r['choice'],san,'best',best,'choice',chosen['san'],flush=True)
   result.append(dict(group=r['choice'],fourth=san,black=m.uci(),fen=b.fen(),value=best,chosen=chosen['w'],fifth=chosen['san'],allWhite=opts))
   b.pop()
 (here/'fifth.json').write_text(json.dumps(result,ensure_ascii=False,separators=(',',':'))+'\n')
if __name__=='__main__':run()
