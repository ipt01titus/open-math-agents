import ChessTradeRights
namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates ChessGenevaCover
set_option maxRecDepth 22000
set_option maxHeartbeats 160000000

def r0 : Row := ⟨⟨(0,1),(0,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000066660666035410453 .white true false true false none⟩
def r1 : Row := ⟨⟨(0,1),(0,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060006000000006660666035410453 .white true false true false none⟩
def r2 : Row := ⟨⟨(1,0),(0,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000056660666635410403 .white true false true false none⟩
def r3 : Row := ⟨⟨(1,0),(2,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000005006660666635410403 .white true false true false none⟩
def r4 : Row := ⟨⟨(1,1),(1,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000606660660635410453 .white true false true false none⟩
def r5 : Row := ⟨⟨(1,1),(1,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060060000000006660660635410453 .white true false true false none⟩
def r6 : Row := ⟨⟨(2,1),(2,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000006006660606635410453 .white true false true false none⟩
def r7 : Row := ⟨⟨(2,1),(2,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060600000000006660606635410453 .white true false true false none⟩
def r8 : Row := ⟨⟨(3,1),(3,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000060006660066635410453 .white true false true false none⟩
def r9 : Row := ⟨⟨(3,1),(3,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000066000000000006660066635410453 .white true false true false none⟩
def r10 : Row := ⟨⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000006660666635401453 .white false false false false none⟩
def r11 : Row := ⟨⟨(4,0),(4,1),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000006661666635400453 .white false false false false none⟩
def r12 : Row := ⟨⟨(4,3),(4,4),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000060c0000000000000000006660666635410453 .white true false true false none⟩
def r13 : Row := ⟨⟨(5,0),(0,5),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000400000c0000060000000000006660666635010453 .white true false true false none⟩
def r14 : Row := ⟨⟨(5,0),(1,4),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c4000060000000000006660666635010453 .white true false true false none⟩
def r15 : Row := ⟨⟨(5,0),(2,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060400000000006660666635010453 .white true false true false none⟩
def r16 : Row := ⟨⟨(5,0),(3,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000040006660666635010453 .white true false true false none⟩
def r17 : Row := ⟨⟨(5,0),(4,1),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000006664666635010453 .white true false true false none⟩
def r18 : Row := ⟨⟨(5,1),(5,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000006000006600666635410453 .white true false true false none⟩
def r19 : Row := ⟨⟨(5,1),(5,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000660000000000006600666635410453 .white true false true false none⟩
def r20 : Row := ⟨⟨(6,0),(4,1),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000000000006665666630410453 .white true false true false none⟩
def r21 : Row := ⟨⟨(6,0),(5,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000005000006660666630410453 .white true false true false none⟩
def r22 : Row := ⟨⟨(6,0),(7,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000500000006660666630410453 .white true false true false none⟩
def r23 : Row := ⟨⟨(6,1),(6,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000060000006060666635410453 .white true false true false none⟩
def r24 : Row := ⟨⟨(6,1),(6,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0006060000000000006060666635410453 .white true false true false none⟩
def r25 : Row := ⟨⟨(7,1),(7,2),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0000060000600000000660666635410453 .white true false true false none⟩
def r26 : Row := ⟨⟨(7,1),(7,3),none⟩,ChessDefenseAdvance.packed 0x9ba70ab9ccc0c0cc0000000000000c0060060000000000000660666635410453 .white true false true false none⟩
def rows : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26]
def board60 := ChessDefenseAdvance.packed 0x9ba00ab9ccc7c0cc0000000000000c0000060000000000006660666635410453 .white true false true false none
theorem eq60 : (trade.next ⟨(4,7),(4,6),none⟩).pos = board60 :=
  ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem first60 : testFirst board60 ⟨(4,7),(4,6),none⟩ rows = true := by decide +kernel

def board61 := ChessDefenseAdvance.packed 0x9b070ab9cccac0cc0000000000000c0000060000000000006660666635410453 .white true true true true none
theorem eq61 : (trade.next ⟨(5,7),(4,6),none⟩).pos = board61 :=
  ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem first61 : testFirst board61 ⟨(5,7),(4,6),none⟩ rows = true := by decide +kernel

def board62 := ChessDefenseAdvance.packed 0x90a70ab9cccbc0cc0000000000000c0000060000000000006660666635410453 .white true true true true none
theorem eq62 : (trade.next ⟨(6,7),(4,6),none⟩).pos = board62 :=
  ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem first62 : testFirst board62 ⟨(6,7),(4,6),none⟩ rows = true := by decide +kernel

theorem start (b : Move) (l : Legal trade.pos b) : testFirst (trade.next b).pos b rows = true := by
  have h := (recaptures b).mp l
  simp only [captures,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [eq62]; exact first62
  · rw [eq61]; exact first61
  · rw [eq60]; exact first60
#print axioms start
end ChessTrade
