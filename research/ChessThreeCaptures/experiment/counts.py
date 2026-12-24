"""Recompute the finite opening statistics by color without sharing the cache."""
import chess as C
import opening as o
import f2

if __name__ == '__main__':
    for color in ('White','Black'):
        o.stats.clear()
        o.royal.clear()
        o.seen.clear()
        f2.STATS.clear()
        f2._verified.clear()
        if color == 'White':
            o.defend(C.Board(),3,o.MAIN)
        else:
            o.visit(C.Board().mirror(),3,o.MAIN)
        for p in o.royal.values():
            o.roots.update(f2.handle(p))
        a,b = o.stats,f2.STATS
        print(color,'states',len(o.seen)+b['positions'],
              'legal replies',a['legal opponent moves']+b['opponent_moves'],
              'third hostile captures',a['third hostile captures']+b['enemy_third'],
              'own finishes',a['finishing captures']+b['own_third'],
              'transfers',a['transfers']+b['transfers'],flush=True)
