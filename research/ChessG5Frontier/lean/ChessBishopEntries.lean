import ChessEarlyCertificates
import ChessPawnRepairs
import ChessRepetitionClock
namespace ChessBishopReplies
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessMoveDecisions ChessTacticalTree ChessSparseCandidates
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def bishop : Move := ⟨(5,0),(3,2),none⟩
def parent := (cell 10 12).next bishop
structure Entry where
  reply : Move
  length : Nat
  plan : Plan
def ok (e : Entry) : Bool :=
  let g := parent.next e.reply
  check .white e.length g.pos e.plan &&
    ChessTacticalClaims.rights ChessExecutable.squares .white e.length g.pos
      (g.earlier.map (ChessTacticalClaims.tag ChessExecutable.squares)) e.plan &&
    decide (g.clock+e.length < 99)
def pending : List Move := [⟨(4,7),(5,6),none⟩,⟨(5,5),(5,4),none⟩,⟨(3,6),(3,5),none⟩,⟨(4,6),(4,5),none⟩,⟨(6,6),(6,5),none⟩,⟨(3,6),(3,4),none⟩,⟨(4,6),(4,4),none⟩,⟨(6,7),(7,5),none⟩]
def e0 : Entry := ⟨⟨(0,6),(0,5),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0cccc000c0000c2000000000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cccc00cc0000c2000000000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cccc004c0000c2000000000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cccc00cc0000c2000000000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cccc002c0000c0000000000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass0 : ok e0 = true := by decide +kernel
def e1 : Entry := ⟨⟨(1,6),(1,5),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0ccc0c00c000c02000000000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00ccc0c0cc000c02000000000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00ccc0c04c000c02000000000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000ccc0c0cc000c02000000000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000ccc0c02c000c00000000000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass1 : ok e1 = true := by decide +kernel
def e2 : Entry := ⟨⟨(2,6),(2,5),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0cc0cc00c00c002000000000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cc0cc0cc00c002000000000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cc0cc04c00c002000000000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cc0cc0cc00c002000000000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cc0cc02c00c000000000000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass2 : ok e2 = true := by decide +kernel
def e3 : Entry := ⟨⟨(7,6),(7,5),none⟩, 1, (Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab90c0cccccc4c000000000000000000000000600006660666635012453 .black true true true true none,Plan.mate)])⟩
private theorem pass3 : ok e3 = true := by decide +kernel
def e4 : Entry := ⟨⟨(0,6),(0,4),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0cccc000c000002000000c00000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cccc00cc000002000000c00000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cccc004c000002000000c00000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cccc00cc000002000000c00000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cccc002c000000000000c00000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass4 : ok e4 = true := by decide +kernel
def e5 : Entry := ⟨⟨(1,6),(1,4),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0ccc0c00c00000200000c000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00ccc0c0cc00000200000c000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00ccc0c04c00000200000c000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000ccc0c0cc00000200000c000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000ccc0c02c00000000000c000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass5 : ok e5 = true := by decide +kernel
def e6 : Entry := ⟨⟨(2,6),(2,4),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9cc0cc0cc00c0000020000c0000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cc0cc0cc0000020000c0000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00cc0cc04c0000020000c0000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cc0cc0cc0000020000c0000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9000cc0cc02c0000000000c0000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass6 : ok e6 = true := by decide +kernel
def e7 : Entry := ⟨⟨(6,6),(6,4),none⟩, 1, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78ab9c00ccccc00c000002c00000000000000000640006660666635010453 .black true true true true none,Plan.mate)])⟩
private theorem pass7 : ok e7 = true := by decide +kernel
def e8 : Entry := ⟨⟨(7,6),(7,4),none⟩, 1, (Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78ab90c0ccccc04c00000c000000000000000000600006660666635012453 .black true true true true none,Plan.mate)])⟩
private theorem pass8 : ok e8 = true := by decide +kernel
def e9 : Entry := ⟨⟨(1,7),(0,5),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78a09cc0ccccc00c0000b2000000000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09c00ccccc0cc0000b2000000000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09c00ccccc04c0000b2000000000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09000ccccc0cc0000b2000000000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09000ccccc02c0000b0000000000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass9 : ok e9 = true := by decide +kernel
def e10 : Entry := ⟨⟨(1,7),(2,5),none⟩, 5, (Plan.row [(⟨(3,0),(7,4),none⟩,ChessDefenseAdvance.packed 0x9ba78a09cc0ccccc00c00b002000000000000000000640006660666635010453 .black true true true true none,(Plan.row [(⟨(6,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09c00ccccc0cc00b002000000000000000000640006660666635010453 .white true true true true none,(Plan.row [(⟨(3,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09c00ccccc04c00b002000000000000000000600006660666635010453 .black true true true true none,(Plan.row [(⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09000ccccc0cc00b002000000000000000000600006660666635010453 .white true true true true none,(Plan.row [(⟨(7,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x9ba78a09000ccccc02c00b000000000000000000000600006660666635010453 .black true true true true none,Plan.mate)]))]))]))]))])⟩
private theorem pass10 : ok e10 = true := by decide +kernel
def solved : List Entry := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10]
private theorem allOk : solved.all ok = true := by simp [solved,pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10]
theorem winning {e : Entry} (yes : e ∈ solved) : Guarantees .white (fun o => o = .whiteWins) (parent.next e.reply) := by
  obtain ⟨⟨board,claims⟩,early⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp allOk e yes) |>.imp_left Bool.and_eq_true_iff.mp
  exact ChessTacticalClaims.win _ _ _ board claims (of_decide_eq_true early)

theorem listCheck : allLegal parent.pos (fun m => decide (m ∈ pending ∨ m ∈ solved.map Entry.reply)) = true ∧
    pending.length = 8 ∧ pending.Nodup ∧ pending.all (fun m => decide (Legal parent.pos m)) = true ∧
    solved.length = 11 ∧ (solved.map Entry.reply).Nodup ∧
    solved.all (fun e => decide (Legal parent.pos e.reply ∧ e.reply ∉ pending)) = true := by decide +kernel

theorem pending_eight : pending.length = 8 ∧ pending.Nodup := ⟨listCheck.2.1,listCheck.2.2.1⟩

#print axioms winning
end ChessBishopReplies
