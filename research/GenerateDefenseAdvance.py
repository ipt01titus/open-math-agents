import sys, pathlib
import chess
ROOT=pathlib.Path(__file__).parent
N1=chess.Move.from_uci('b8c6'); N2=chess.Move.from_uci('g8f6')
OPEN=['a2a3','a2a4','b2b3','b2b4','c2c3','c2c4','d2d3','d2d4','e2e3','e2e4','f2f3','f2f4','g2g3','g2g4','h2h3','h2h4','b1a3','b1c3','g1f3','g1h3']
def move(m):
 return '⟨(%d,%d),(%d,%d),none⟩'%(chess.square_file(m.from_square),chess.square_rank(m.from_square),chess.square_file(m.to_square),chess.square_rank(m.to_square))
def snap(b):
 codes={'K':1,'Q':2,'R':3,'B':4,'N':5,'P':6,'k':7,'q':8,'r':9,'b':10,'n':11,'p':12}
 word=sum(codes[p.symbol()] << (4*s) for s,p in b.piece_map().items())
 rights=[b.has_kingside_castling_rights(chess.WHITE),b.has_kingside_castling_rights(chess.BLACK),b.has_queenside_castling_rights(chess.WHITE),b.has_queenside_castling_rights(chess.BLACK)]
 ep='none' if b.ep_square is None else 'some (%d,%d)'%(chess.square_file(b.ep_square),chess.square_rank(b.ep_square))
 return 'packed '+hex(word)+' .'+('white' if b.turn else 'black')+' '+' '.join(str(x).lower() for x in rights)+' ('+ep+')'
for ai in [int(a) for a in sys.argv[1:]] or range(20):
 b=chess.Board(); b.push_uci(OPEN[ai]); b.push(N1)
 lines=['import ChessDefenseAdvance',f'namespace ChessDefenseAdvance{ai:02d}', 'open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance', 'set_option maxHeartbeats 3200000','set_option maxRecDepth 8192',f'def p2 : Position := {snap(b)}']
 replies=list(b.legal_moves)
 for j,m in enumerate(replies):
  b.push(m); b.push(N2)
  lines += [f'def p{j:02d} : Position := {snap(b)}', f'theorem c{j:02d} : third p{j:02d} = true := by decide',f'#print axioms c{j:02d}']
  b.pop(); b.pop()
 (ROOT/f'ChessDefenseAdvanceData{ai:02d}.lean').write_text('\n'.join(lines+[f'end ChessDefenseAdvance{ai:02d}'])+'\n')
 lines=[f'import ChessDefenseAdvanceData{ai:02d}',f'namespace ChessDefenseAdvance{ai:02d}', 'open OMA.S_wp_first_move_advantage_in_chess ChessDefenseAdvance', 'set_option maxHeartbeats 3200000','set_option maxRecDepth 8192']
 lines += [f'def secondMove : Fin {len(replies)} → Move']
 lines += [f'  | {j if j < len(replies)-1 else "_"} => {move(m)}' for j,m in enumerate(replies)]
 for j,m in enumerate(replies):
  lines += [f'theorem e{j:02d} : Legal (play p2 (secondMove {j})) nf6 ∧',f'    play (play p2 (secondMove {j})) nf6 = p{j:02d} := by', '  refine ⟨by decide,?_⟩', '  apply ChessGuardedLine.eqPosition <;> decide']
 lines += [f'theorem covers {{m : Move}} (hm : Legal p2 m) : ∃ i, m = secondMove i := by',f'  have check : (ChessSparseCandidates.candidates p2).all (fun m => !decide (PseudoLegal p2 m) ||',f'    (List.finRange {len(replies)}).any (fun i => sameMove m (secondMove i))) = true := by decide', '  have passed := List.all_eq_true.mp check m (ChessSparseCandidates.covers hm)', '  simp only [hm.1,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true] at passed', '  obtain ⟨i,_,hi⟩ := passed', '  exact ⟨i,sameMove_eq hi⟩']
 lines += [f'theorem entry : Legal (play initial.pos (ChessBlackOpeningPolicy.opener {ai})) ChessBlackOpeningPolicy.knightOut ∧',f'    play (play initial.pos (ChessBlackOpeningPolicy.opener {ai})) ChessBlackOpeningPolicy.knightOut = p2 := by', '  refine ⟨by decide,?_⟩', '  apply ChessGuardedLine.eqPosition <;> decide']
 lines += ['theorem after_second {m : Move} (hm : Legal p2 m) :', '    Legal (play p2 m) nf6 ∧ third (play (play p2 m) nf6) = true := by', '  obtain ⟨i,rfl⟩ := covers hm', '  fin_cases i']
 lines += [f'  · exact ⟨e{j:02d}.1,(congrArg third e{j:02d}.2).trans c{j:02d}⟩' for j in range(len(replies))]
 lines += [f'theorem branch : Prefix {ai} := by', '  refine ⟨entry.1,?_⟩', '  rw [entry.2]', '  exact fun _ hm => after_second hm', '#print axioms branch',f'end ChessDefenseAdvance{ai:02d}']
 (ROOT/f'ChessDefenseAdvance{ai:02d}.lean').write_text('\n'.join(lines)+'\n')
 print(ai, len(replies))
