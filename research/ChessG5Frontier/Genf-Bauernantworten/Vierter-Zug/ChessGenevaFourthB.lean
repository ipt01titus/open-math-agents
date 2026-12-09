import ChessGenevaMaterial
namespace ChessGenevaFourthB
open OMA.S_wp_first_move_advantage_in_chess ChessGenevaMaterial ChessMoveDecisions ChessSparseCandidates
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
def actual := ChessGenevaPawnFrontier.nodeC.next ⟨(5,7),(4,6),none⟩
def board := (ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000006660666635410453 .white true true true true none)
def chosen : Move := ⟨(4,4),(6,6),none⟩
def mid := (ChessDefenseAdvance.packed 0x9b078ab9c2cac0cc0000000000000c0000060000000000006660666635410453 .black true true true true none)
theorem boardEq : actual.pos = board := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem stepEq : play board chosen = mid := ChessSafetyGraph.posEq_sound (by decide +kernel)
def rows : List Row := [
  ⟨⟨(4,4),(1,7),none⟩,(ChessDefenseAdvance.packed 0x9b078a29cccac0cc0000000000000c0000060000000000006660666635410453 .black true true true true none),⟨(0,7),(1,7),none⟩⟩,
  ⟨⟨(4,4),(6,6),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2cac0cc0000000000000c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,4),(4,6),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9ccc2c0cc0000000000000c0000060000000000006660666635410453 .black true true true true none),⟨(4,7),(4,6),none⟩⟩,
  ⟨⟨(4,4),(2,6),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac2cc0000000000000c0000060000000000006660666635410453 .black true true true true none),⟨(3,7),(2,6),none⟩⟩,
  ⟨⟨(4,4),(5,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0020000000000c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(5,5),none⟩⟩,
  ⟨⟨(4,4),(4,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0002000000000c0000060000000000006660666635410453 .black true true true true none),⟨(5,6),(4,5),none⟩⟩,
  ⟨⟨(4,4),(3,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000200000000c0000060000000000006660666635410453 .black true true true true none),⟨(4,6),(3,5),none⟩⟩,
  ⟨⟨(4,4),(7,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000020000c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,4),(6,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000002000c0000060000000000006660666635410453 .black true true true true none),⟨(4,6),(6,4),none⟩⟩,
  ⟨⟨(4,4),(5,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000200c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,4),(3,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000002c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,4),(2,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc000000000000020000060000000000006660666635410453 .black true true true true none),⟨(4,6),(2,4),none⟩⟩,
  ⟨⟨(4,4),(5,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000000c0000260000000000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,4),(3,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000000c0000062000000000006660666635410453 .black true true true true none),⟨(2,4),(3,3),none⟩⟩,
  ⟨⟨(4,4),(6,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000000c0000060000020000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,4),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000000c0000060000000002006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(6,0),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000500000006660666630410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(6,0),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000005000006660666630410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(6,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000006665666630410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(5,0),(0,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000400020c0000060000000000006660666635010453 .black true true true true none),⟨(1,7),(0,5),none⟩⟩,
  ⟨⟨(5,0),(1,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c4000060000000000006660666635010453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(5,0),(2,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060400000000006660666635010453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(5,0),(3,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000040006660666635010453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(5,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000006664666635010453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000006661666635400453 .black false true false true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(4,0),(3,0),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000006660666635401453 .black false true false true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(1,0),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000005006660666635410403 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(1,0),(0,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000056660666635410403 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(7,1),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000600000000660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(6,1),(6,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000060000006060666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(5,1),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000006000006600666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(3,1),(3,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000060006660066635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(2,1),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000006006660606635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(1,1),(1,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000606660660635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(0,1),(0,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060000000000066660666035410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(7,1),(7,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0060060000000000000660666635410453 .black true true true true (some (7,2))),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(6,1),(6,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0006060000000000006060666635410453 .black true true true true (some (6,2))),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(5,1),(5,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000660000000000006600666635410453 .black true true true true (some (5,2))),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(3,1),(3,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000066000000000006660066635410453 .black true true true true (some (3,2))),⟨(2,4),(3,3),none⟩⟩,
  ⟨⟨(2,1),(2,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060600000000006660606635410453 .black true true true true (some (2,2))),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(1,1),(1,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060060000000006660660635410453 .black true true true true (some (1,2))),⟨(2,4),(1,3),none⟩⟩,
  ⟨⟨(0,1),(0,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9cccac0cc0000000000020c0000060006000000006660666035410453 .black true true true true (some (0,2))),⟨(6,7),(7,5),none⟩⟩]
theorem cover : allLegal board (fun w => rows.any (fun r => decide (r.w = w))) = true := by decide +kernel
theorem optimal : Optimal actual.pos chosen 2 := by
  rw [boardEq]
  exact ⟨lower (by decide +kernel) stepEq (by decide +kernel),
    upper (rows := rows) cover (by decide +kernel)⟩
#print axioms optimal
theorem uniqueChoice (w : Move) (h : Reaches actual.pos w 2) : w = chosen := by
  rw [boardEq] at h
  exact only (rows := rows) cover (by decide +kernel) w h
theorem inventory (b : Move) (l : Legal (play actual.pos chosen) b) :
    shape false (play (play actual.pos chosen) b) = true := by
  rw [boardEq] at l ⊢
  exact afterShape stepEq (by decide +kernel) b l
#print axioms uniqueChoice
#print axioms inventory
end ChessGenevaFourthB
