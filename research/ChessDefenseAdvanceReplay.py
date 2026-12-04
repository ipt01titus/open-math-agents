"""Independent procedure for the finite policy; this is not a Lean proof.

Uses python-chess 1.11.2. The Lean files independently check their own
orthodox move rules and include all legal replies via a proved generator.
"""
import collections
import json
import time
import chess

start=time.monotonic()
b=chess.Board()
counts=collections.Counter()

def move(uci): return chess.Move.from_uci(uci)

def response(board):
    for square,piece,uci in [
        ('c7','N','d8c7'),('d6','N','e7d6'),('f6','N','g7f6')]:
        p=board.piece_at(chess.parse_square(square))
        if p and p.symbol()==piece: return move(uci)
    for square,uci in [('d7','e8d7'),('f7','e8f7')]:
        p=board.piece_at(chess.parse_square(square))
        if p and p.color==chess.WHITE: return move(uci)
    if board.piece_at(chess.H5)==chess.Piece.from_symbol('Q') and board.piece_at(chess.C4)==chess.Piece.from_symbol('B'):
        return move('f6h5')
    return move('h8g8')

for a in list(b.legal_moves):
    b.push(a); assert move('b8c6') in b.legal_moves
    b.push(move('b8c6')); counts['white_first']+=1
    for w2 in list(b.legal_moves):
        b.push(w2); assert move('g8f6') in b.legal_moves
        b.push(move('g8f6')); counts['white_second']+=1
        for w3 in list(b.legal_moves):
            b.push(w3); counts['white_third']+=1
            r=response(b); assert r in b.legal_moves, (b.fen(),r)
            b.push(r); counts['reply_'+r.uci()]+=1
            for w4 in list(b.legal_moves):
                b.push(w4); counts['white_fourth']+=1
                assert not b.is_checkmate(), (b.fen(),[m.uci() for m in b.move_stack])
                b.pop()
            b.pop(); b.pop()
        b.pop(); b.pop()
    b.pop(); b.pop()
print(json.dumps({'counts':counts,'seconds':round(time.monotonic()-start,2),'chess_version':chess.__version__},sort_keys=True))
