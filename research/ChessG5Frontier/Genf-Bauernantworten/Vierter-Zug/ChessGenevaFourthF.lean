import ChessGenevaMaterial
namespace ChessGenevaFourthF
open OMA.S_wp_first_move_advantage_in_chess ChessGenevaMaterial ChessMoveDecisions ChessSparseCandidates
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000
def actual := ChessGenevaPawnFrontier.nodeG.next ⟨(3,7),(5,5),none⟩
def board := (ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000006660666635010453 .white true true true true none)
def chosen : Move := ⟨(7,4),(6,3),none⟩
def mid := (ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000002060400000000006660666635010453 .black true true true true none)
theorem boardEq : actual.pos = board := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem stepEq : play board chosen = mid := ChessSafetyGraph.posEq_sound (by decide +kernel)
def rows : List Row := [
  ⟨⟨(7,4),(7,6),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab920c0cccc008000000c0c000000060400000000006660666635010453 .black true true true true none),⟨(7,7),(7,6),none⟩⟩,
  ⟨⟨(7,4),(5,6),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c020cccc008000000c0c000000060400000000006660666635010453 .black true true true true none),⟨(5,5),(5,6),none⟩⟩,
  ⟨⟨(7,4),(7,5),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc208000000c0c000000060400000000006660666635010453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(7,4),(6,5),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc028000000c0c000000060400000000006660666635010453 .black true true true true none),⟨(5,5),(6,5),none⟩⟩,
  ⟨⟨(7,4),(6,4),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc00800000020c000000060400000000006660666635010453 .black true true true true none),⟨(5,5),(6,4),none⟩⟩,
  ⟨⟨(7,4),(7,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000020060400000000006660666635010453 .black true true true true none),⟨(6,4),(7,3),none⟩⟩,
  ⟨⟨(7,4),(6,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000002060400000000006660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(7,4),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000000060400200000006660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(7,4),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000000060400002000006660666635010453 .black true true true true none),⟨(5,5),(5,2),none⟩⟩,
  ⟨⟨(7,4),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000000060400000000006662666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(7,4),(3,0),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000000c0c000000060400000000006660666635012453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,3),(5,6),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c040cccc008000002c0c000000060000000000006660666635010453 .black true true true true none),⟨(5,5),(5,6),none⟩⟩,
  ⟨⟨(2,3),(4,5),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008400002c0c000000060000000000006660666635010453 .black true true true true none),⟨(5,5),(4,5),none⟩⟩,
  ⟨⟨(2,3),(0,5),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000042c0c000000060000000000006660666635010453 .black true true true true none),⟨(1,7),(0,5),none⟩⟩,
  ⟨⟨(2,3),(3,4),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c400000060000000000006660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,3),(1,4),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c004000060000000000006660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,3),(3,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060000000040006660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,3),(1,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060000000000406660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,3),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060000000000006664666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,3),(5,0),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060000000000006660666635410453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(6,0),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400500000006660666630010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(6,0),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400005000006660666630010453 .black true true true true none),⟨(5,5),(5,2),none⟩⟩,
  ⟨⟨(6,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000006665666630010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(4,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000006661666635000453 .black false true false true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(4,0),(5,0),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000006660666635100453 .black false true false true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(4,0),(3,0),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000006660666635001453 .black false true false true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(1,0),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000005006660666635010403 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(1,0),(0,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000056660666635010403 .black true true true true none),⟨(5,7),(0,2),none⟩⟩,
  ⟨⟨(7,1),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400600000000660666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(6,1),(6,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400060000006060666635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(5,1),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400006000006600666635010453 .black true true true true none),⟨(5,5),(5,2),none⟩⟩,
  ⟨⟨(3,1),(3,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000060006660066635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(2,1),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000006006660606635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(1,1),(1,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000606660660635010453 .black true true true true none),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(0,1),(0,2),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060400000000066660666035010453 .black true true true true none),⟨(5,7),(0,2),none⟩⟩,
  ⟨⟨(7,1),(7,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000060060400000000000660666635010453 .black true true true true (some (7,2))),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(6,1),(6,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000006060400000000006060666635010453 .black true true true true (some (6,2))),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(5,1),(5,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000660400000000006600666635010453 .black true true true true (some (5,2))),⟨(5,5),(5,3),none⟩⟩,
  ⟨⟨(3,1),(3,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000066400000000006660066635010453 .black true true true true (some (3,2))),⟨(5,5),(5,1),none⟩⟩,
  ⟨⟨(1,1),(1,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060460000000006660660635010453 .black true true true true (some (1,2))),⟨(5,7),(1,3),none⟩⟩,
  ⟨⟨(0,1),(0,3),none⟩,(ChessDefenseAdvance.packed 0x9ba70ab9c0c0cccc008000002c0c000000060406000000006660666035010453 .black true true true true (some (0,2))),⟨(5,5),(5,1),none⟩⟩]
theorem cover : allLegal board (fun w => rows.any (fun r => decide (r.w = w))) = true := by decide +kernel
theorem optimal : Optimal actual.pos chosen (-1) := by
  rw [boardEq]
  exact ⟨lower (by decide +kernel) stepEq (by decide +kernel),
    upper (rows := rows) cover (by decide +kernel)⟩
#print axioms optimal
end ChessGenevaFourthF
