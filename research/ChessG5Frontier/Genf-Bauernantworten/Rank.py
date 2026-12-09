"""Screen every allowed root separately so one opening never benefits from another's hash entries."""
import shlex
import argparse, concurrent.futures, json, os, pathlib
import chess, chess.engine
p=argparse.ArgumentParser()
p.add_argument('nodes',type=int);p.add_argument('--from-rank',type=pathlib.Path);p.add_argument('--top',type=int);p.add_argument('--width',type=int,default=1)
args=p.parse_args()
here=pathlib.Path(__file__).resolve().parent
root=chess.Board();root.push_san('e4');root.push_san('e5')
cases=[(m.uci(),a) for m in root.legal_moves for a in ('c7c5','g7g5')]
if args.from_rank:
 rows=json.loads(args.from_rank.read_text())
 cases=[(r['white'],r['black']) for a in ('c7c5','g7g5') for r in sorted([r for r in rows if r['black']==a],key=lambda r:-r['pvs'][0]['score'])[:args.top]]
def chunk(cases):
 out=[]
 with chess.engine.SimpleEngine.popen_uci(shlex.split(os.environ['STOCKFISH_CMD']),timeout=90) as e:
  e.configure({'Hash':32,'Threads':1})
  for w,a in cases:
   b=root.copy();b.push_uci(w);b.push_uci(a)
   entries=e.analyse(b,chess.engine.Limit(nodes=args.nodes),multipv=args.width,game=object())
   pv=[dict(score=i['score'].white().score(mate_score=100000),mate=i['score'].white().mate(),depth=i['depth'],nodes=i['nodes'],line=[m.uci() for m in i['pv']],san=b.variation_san(i['pv'][:12])) for i in entries]
   out.append(dict(white=w,black=a,fen=b.fen(),pvs=pv))
 return out
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 rows=sorted([x for batch in ex.map(chunk,[cases[i::4] for i in range(4)]) for x in batch],key=lambda r:(r['black'],r['white']))
(here/f'rank-{args.nodes}.json').write_text(json.dumps(rows,indent=1)+'\n')
for a in ('c7c5','g7g5'):
 for r in sorted([r for r in rows if r['black']==a],key=lambda r:-r['pvs'][0]['score'])[:6]:
  print(a,r['white'],r['pvs'][0]['score'],r['pvs'][0]['san'],flush=True)
