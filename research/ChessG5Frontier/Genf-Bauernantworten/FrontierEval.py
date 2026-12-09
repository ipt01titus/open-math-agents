import os, shlex
import chess,chess.engine,concurrent.futures,json,pathlib
here=pathlib.Path(__file__).resolve().parent
rows=[r for r in map(json.loads,(here/'replies.jsonl').read_text().splitlines()) if r['tag'] in ['g-bishop','c-queen'] and not r.get('mate')]
def score(r):
 b=chess.Board(r['fen'])
 with chess.engine.SimpleEngine.popen_uci(shlex.split(os.environ['STOCKFISH_CMD']),timeout=90) as en:
  en.configure({'Hash':40,'Threads':1})
  x=en.analyse(b,chess.engine.Limit(nodes=14000000))
  return dict(tag=r['tag'],san=r['san'],fen=b.fen(),score=x['score'].white().score(mate_score=100000),mate=x['score'].white().mate(),depth=x['depth'],nodes=x['nodes'],pv=b.variation_san(x['pv'][:14]))
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 results=list(ex.map(score,rows))
(here/'frontier-scores.json').write_text(json.dumps(results,indent=1)+'\n')
for r in results:print(r['tag'],r['san'],r['score'],r['pv'],flush=True)
