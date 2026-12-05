import ChessMasterNakaBoards

namespace ChessMasterOpening
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

abbrev start := ChessMasterNaka.p5

structure Row where
  black : Move
  white : Move
  board : Position
  exposed : Bool
  clean : Bool
  observed : Bool

def Takes (p : Position) (m : Move) : Prop := Legal p m ∧ p.board m.dst = some ⟨.black,.queen⟩
def Clean (p : Position) (m : Move) : Prop := Takes p m ∧ ∀ r, Legal (play p m) r → r.dst ≠ m.dst

def canTake (p : Position) (protectedOnly : Bool) : Bool :=
  (ChessSparseCandidates.candidates p).any fun m =>
    decide (p.board m.dst = some ⟨.black,.queen⟩) && decide (Legal p m) &&
    (!protectedOnly || ChessSparseCandidates.allLegal (play p m) (fun r => decide (r.dst ≠ m.dst)))

private theorem all_spec {p : Position} {f : Move → Bool} :
    ChessSparseCandidates.allLegal p f = true ↔ ∀ m, Legal p m → f m = true := by
  exact ChessSparseCandidates.allLegal_spec p f

theorem takes_spec (p : Position) : canTake p false = true ↔ ∃ m, Takes p m := by
  simp only [canTake,Bool.not_false,Bool.true_or,Bool.and_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Takes]
  exact ⟨fun ⟨m,_,d,l⟩ => ⟨m,l,d⟩,fun ⟨m,l,d⟩ => ⟨m,ChessSparseCandidates.covers l,d,l⟩⟩

theorem clean_spec (p : Position) : canTake p true = true ↔ ∃ m, Clean p m := by
  simp only [canTake,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,all_spec,Clean,Takes]
  exact ⟨fun ⟨m,_,⟨d,l⟩,a⟩ => ⟨m,⟨l,d⟩,a⟩,fun ⟨m,⟨l,d⟩,a⟩ => ⟨m,ChessSparseCandidates.covers l,⟨d,l⟩,a⟩⟩

def valid (r : Row) : Bool :=
  decide (Legal start r.black) && ChessSafetyGraph.posEq (play start r.black) r.board &&
  decide (Legal r.board r.white) && (canTake r.board false == r.exposed) &&
  (canTake r.board true == r.clean) &&
  (!r.exposed || decide (r.board.board r.white.dst = some ⟨.black,.queen⟩)) &&
  (!r.clean || ChessSparseCandidates.allLegal (play r.board r.white) (fun m => decide (m.dst ≠ r.white.dst)))

def row0 : Row := ⟨⟨(0,6),(0,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc0000000000000800c00000000000005006660666635412403 .white true true true true (some (0,5)), true, true, false⟩
def row1 : Row := ⟨⟨(0,6),(0,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0cc00000000c0000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row2 : Row := ⟨⟨(1,6),(1,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c00000000000080c000000000000005006660666635412403 .white true true true true (some (1,5)), true, true, false⟩
def row3 : Row := ⟨⟨(1,6),(1,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0c0c000000c00000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row4 : Row := ⟨⟨(1,7),(0,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70a09cccc0ccc0000000b0000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row5 : Row := ⟨⟨(1,7),(2,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70a09cccc0ccc00000b000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row6 : Row := ⟨⟨(1,7),(3,6),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70a09ccccbccc000000000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row7 : Row := ⟨⟨(2,6),(2,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc0000000000008c0000000000000005006660666635412403 .white true true true true (some (2,5)), true, true, false⟩
def row8 : Row := ⟨⟨(2,6),(2,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc00cc00000c000000800000000000000005006660666635412403 .white true true true true none, true, false, false⟩
def row9 : Row := ⟨⟨(2,7),(3,6),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba700b9ccccaccc000000000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row10 : Row := ⟨⟨(2,7),(4,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc000a00000000800000000000000005006660666635412403 .white true true true true none, true, false, false⟩
def row11 : Row := ⟨⟨(2,7),(5,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc0000000000a0800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row12 : Row := ⟨⟨(2,7),(6,3),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc00000000000080000a000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row13 : Row := ⟨⟨(2,7),(7,2),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba700b9cccc0ccc000000000000800000000000a00005006660666635412403 .white true true true true none, true, true, false⟩
def row14 : Row := ⟨⟨(3,4),(0,1),none⟩, ⟨(2,2),(0,1),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006660666835412403 .white true true true true none, true, true, false⟩
def row15 : Row := ⟨⟨(3,4),(0,4),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000800000000000005006660666635412403 .white true true true true none, false, false, true⟩
def row16 : Row := ⟨⟨(3,4),(1,2),none⟩, ⟨(2,1),(1,2),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005806660666635412403 .white true true true true none, true, true, false⟩
def row17 : Row := ⟨⟨(3,4),(1,4),none⟩, ⟨(2,2),(1,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000008000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row18 : Row := ⟨⟨(3,4),(2,3),none⟩, ⟨(5,0),(2,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000800000005006660666635412403 .white true true true true none, true, true, false⟩
def row19 : Row := ⟨⟨(3,4),(2,4),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000080000000000000005006660666635412403 .white true true true true none, false, false, false⟩
def row20 : Row := ⟨⟨(3,4),(2,5),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000008000000000000000000000005006660666635412403 .white true true true true none, false, false, false⟩
def row21 : Row := ⟨⟨(3,4),(3,1),none⟩, ⟨(4,0),(3,1),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006660866635412403 .white true true true true none, true, true, false⟩
def row22 : Row := ⟨⟨(3,4),(3,2),none⟩, ⟨(5,0),(3,2),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000085006660666635412403 .white true true true true none, true, true, false⟩
def row23 : Row := ⟨⟨(3,4),(3,3),none⟩, ⟨(6,0),(5,2),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000008000000005006660666635412403 .white true true true true none, false, false, false⟩
def row24 : Row := ⟨⟨(3,4),(3,5),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000080000000000000000000000005006660666635412403 .white true true true true none, false, false, true⟩
def row25 : Row := ⟨⟨(3,4),(3,6),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc8ccc000000000000000000000000000005006660666635412403 .white true true true true none, false, false, false⟩
def row26 : Row := ⟨⟨(3,4),(3,7),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba78ab9cccc0ccc000000000000000000000000000005006660666635412403 .white true true true true none, false, false, true⟩
def row27 : Row := ⟨⟨(3,4),(4,3),none⟩, ⟨(2,2),(4,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000080000000005006660666635412403 .white true true true true none, true, true, false⟩
def row28 : Row := ⟨⟨(3,4),(4,4),none⟩, ⟨(5,0),(4,1),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000008000000000000000005006660666635412403 .white true true true true none, false, false, true⟩
def row29 : Row := ⟨⟨(3,4),(4,5),none⟩, ⟨(5,0),(4,1),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000800000000000000000000000005006660666635412403 .white true true true true none, false, false, true⟩
def row30 : Row := ⟨⟨(3,4),(5,2),none⟩, ⟨(6,0),(5,2),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000008005006660666635412403 .white true true true true none, true, true, false⟩
def row31 : Row := ⟨⟨(3,4),(5,4),none⟩, ⟨(3,1),(3,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000080000000000000000005006660666635412403 .white true true true true none, false, false, false⟩
def row32 : Row := ⟨⟨(3,4),(6,1),none⟩, ⟨(5,0),(6,1),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000000000000000000000005006860666635412403 .white true true true true none, true, true, false⟩
def row33 : Row := ⟨⟨(3,4),(6,4),none⟩, ⟨(5,0),(2,3),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000000800000000000000000005006660666635412403 .white true true true true none, false, false, true⟩
def row34 : Row := ⟨⟨(3,4),(7,4),none⟩, ⟨(3,0),(7,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cccc0ccc000000008000000000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row35 : Row := ⟨⟨(4,6),(4,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc00000000000c800000000000000005006660666635412403 .white true true true true (some (4,5)), true, true, false⟩
def row36 : Row := ⟨⟨(4,6),(4,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9ccc00ccc000c00000000800000000000000005006660666635412403 .white true true true true none, true, false, false⟩
def row37 : Row := ⟨⟨(4,7),(3,6),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba00ab9cccc7ccc000000000000800000000000000005006660666635412403 .white true false true false none, true, true, false⟩
def row38 : Row := ⟨⟨(4,7),(3,7),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba07ab9cccc0ccc000000000000800000000000000005006660666635412403 .white true false true false none, true, true, false⟩
def row39 : Row := ⟨⟨(5,6),(5,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc0000000000c0800000000000000005006660666635412403 .white true true true true (some (5,5)), true, true, false⟩
def row40 : Row := ⟨⟨(5,6),(5,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9cc0c0ccc00c000000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row41 : Row := ⟨⟨(6,6),(6,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc000000000c00800000000000000005006660666635412403 .white true true true true (some (6,5)), true, true, false⟩
def row42 : Row := ⟨⟨(6,6),(6,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab9c0cc0ccc0c0000000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row43 : Row := ⟨⟨(6,7),(5,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x90a70ab9cccc0ccc00b000000000800000000000000005006660666635412403 .white true true true true none, true, false, false⟩
def row44 : Row := ⟨⟨(6,7),(7,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x90a70ab9cccc0cccb00000000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def row45 : Row := ⟨⟨(7,6),(7,4),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab90ccc0ccc00000000c000800000000000000005006660666635412403 .white true true true true (some (7,5)), true, true, false⟩
def row46 : Row := ⟨⟨(7,6),(7,5),none⟩, ⟨(2,2),(3,4),none⟩, ChessDefenseAdvance.packed 0x9ba70ab90ccc0cccc00000000000800000000000000005006660666635412403 .white true true true true none, true, true, false⟩
def rows := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46]

theorem complete {m : Move} (hm : Legal start m) : ∃ r ∈ rows, r.black = m :=
  List.mem_map.mp (ChessFifthMoveBranches.covers (ms := rows.map Row.black) (by decide) hm)

private theorem block0 : [row0,row1,row2,row3,row4].all valid = true := by decide +kernel
private theorem block5 : [row5,row6,row7,row8,row9].all valid = true := by decide +kernel
private theorem block10 : [row10,row11,row12,row13,row14].all valid = true := by decide +kernel
private theorem block15 : [row15,row16,row17,row18,row19].all valid = true := by decide +kernel
private theorem block20 : [row20,row21,row22,row23,row24].all valid = true := by decide +kernel
private theorem block25 : [row25,row26,row27,row28,row29].all valid = true := by decide +kernel
private theorem block30 : [row30,row31,row32,row33,row34].all valid = true := by decide +kernel
private theorem block35 : [row35,row36,row37,row38,row39].all valid = true := by decide +kernel
private theorem block40 : [row40,row41,row42,row43,row44].all valid = true := by decide +kernel
private theorem block45 : [row45,row46].all valid = true := by decide +kernel
theorem verified : rows.all valid = true := by
  have agg := And.intro block0 (And.intro block5 (And.intro block10 (And.intro block15 (And.intro block20 (And.intro block25 (And.intro block30 (And.intro block35 (And.intro block40 (block45)))))))))
  simpa only [rows,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,and_assoc] using agg

theorem classification {r : Row} (hr : r ∈ rows) :
    Legal start r.black ∧ play start r.black = r.board ∧ Legal r.board r.white ∧
    ((∃ m, Takes r.board m) ↔ r.exposed = true) ∧ ((∃ m, Clean r.board m) ↔ r.clean = true) ∧
    (r.exposed = true → Takes r.board r.white) ∧ (r.clean = true → Clean r.board r.white) := by
  have v := List.all_eq_true.mp verified r hr
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.or_eq_true,
    Bool.not_eq_true',all_spec] at v
  obtain ⟨⟨⟨⟨⟨⟨legal,pos⟩,response⟩,take⟩,clean⟩,a⟩,b⟩ := v
  have both : r.clean = true → r.exposed = true := by
    intro yes
    obtain ⟨m,hm,_⟩ := (clean_spec r.board).mp (clean.trans yes)
    exact take.symm.trans ((takes_spec r.board).mpr ⟨m,hm⟩)
  have pick : r.exposed = true → Takes r.board r.white := by
    intro flag
    exact ⟨response,a.resolve_left (by simp [flag])⟩
  refine ⟨legal,ChessSafetyGraph.posEq_sound pos,response,?_,?_,pick,?_⟩
  · rw [← takes_spec,take]
  · rw [← clean_spec,clean]
  · intro flag
    exact ⟨pick (both flag),b.resolve_left (by simp [flag])⟩

theorem counts : rows.length = 47 ∧ (rows.map Row.black).Nodup ∧
    (rows.filter Row.exposed).length = 36 ∧ (rows.filter Row.clean).length = 32 ∧
    (rows.filter Row.observed).length = 6 ∧
    (rows.filter (fun r => !r.exposed && !r.observed)).length = 5 ∧
    (rows.filter Row.observed).all (fun r => !r.exposed) = true := by decide

#print axioms classification
#print axioms counts
end ChessMasterOpening
