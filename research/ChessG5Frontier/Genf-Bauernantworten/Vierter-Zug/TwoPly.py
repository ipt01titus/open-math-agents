"""Calculate exact short-horizon material values for each legal white and black move."""
from pathlib import Path
import json
import chess
p=Path(__file__).resolve().parent
config=[('c', 'e4 e5 Qh5 c5 Qxe5+', 'Ne7 Be7 Qe7'),('g','e4 e5 Bc4 g5 Qh5','Nh6 Qe7 Qf6 d5')]
def material(b):
 return sum((len(b.pieces(k,chess.WHITE))-len(b.pieces(k,chess.BLACK)))*v for k,v in [(chess.PAWN,1),(chess.KNIGHT,3),(chess.BISHOP,3),(chess.ROOK,5),(chess.QUEEN,9)])
def position(moves):
 b=chess.Board()
 for w in moves.split():b.push_san(w)
 return b
def eval_leaf(b):
 result=b.outcome(claim_draw=True)
 if result:return 1000 if result.winner==chess.WHITE else -1000 if result.winner==chess.BLACK else 0
 return material(b)
def run():
 data=[]
 for tag,prefix,choices in config:
  for choice in choices.split():
   b=position(prefix+' '+choice);opts=[]
   for w in b.legal_moves:
    san=b.san(w);b.push(w);children=[]
    for black in b.legal_moves:
     reply=b.san(black);b.push(black);v=eval_leaf(b);children.append([reply,v]);b.pop()
    lower=min([v for _,v in children],default=eval_leaf(b))
    opts.append(dict(white=san,uci=w.uci(),minimum=lower,replies=children))
    b.pop()
   best=max(x['minimum'] for x in opts);optimal=[x['white'] for x in opts if x['minimum']==best]
   data.append(dict(tag=tag,history=prefix+' '+choice,choice=choice,fen=b.fen(),value=best,optimal=optimal,white=opts))
   print(tag,choice,best,optimal,len(opts),flush=True)
 (p/'material.json').write_text(json.dumps(data,ensure_ascii=False,separators=(',',':'))+'\n')
if __name__=='__main__':run()
