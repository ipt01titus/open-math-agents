import ChessPletnevLastClaim

namespace ChessPletnevLast
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessPletnev ChessRepetitionClock
def Counter (m : Move) := ∃ b, Legal (g86.next m).pos b ∧ ((g86.next m).next b).clock = 0 ∧
  Played g86 2 ((g86.next m).next b) ∧ (∀ n h, Played ((g86.next m).next b) n h → CanClaimDraw h → 7 ≤ n)
private theorem certify {m b : Move} {a s : Square} {p q : Position} (hm : Legal g86.pos m)
    (pm : play g86.pos m = p) (hb : Legal p b) (pb : play p b = q) (reach : CanMate q)
    (reset : ((g86.next m).next b).clock = 0)
    (few : (((g86.next m).pos :: (g86.next m).earlier).filter (similar (g86.next m).pos a s)).length < 5) : Counter m := by
  have pm' : (g86.next m).pos = p := pm
  have legal : Legal (g86.next m).pos b := pm'.symm ▸ hb
  have can : CanMate (g86.next m).pos := pm'.symm ▸ step_mate hb pb reach
  have rootCan := step_mate hm pm (pm' ▸ can)
  have old : ((g86.pos :: g86.earlier).filter (similar g86.pos (0,0) (5,1))).length < 5 := by decide +kernel
  have live := ChessGuardedLine.live_of hm (fun h => h rootCan) (no_five old) (by decide)
  have early : (g86.next m).clock < 150 := by
    change (if _ then 0 else g86.clock+1) < 150
    split <;> decide
  have middle := ChessGuardedLine.live_of legal (fun h => h can) (no_five few) early
  have path : Played g86 2 ((g86.next m).next b) := .move m live hm (.move b middle legal (.stop _))
  have ok := afterPlay path (afterPlay reached86 (fresh initial.pos))
  exact ⟨b,legal,reset,path,fun _ _ follow => (quietWindow ok reset follow).1⟩
private def mid0 := ChessDefenseAdvance.packed 0x90007c00000c00c002000800b0c003006c00046000000010000000000000 .black false false false false none
private def end0 := ChessDefenseAdvance.packed 0x90007c00000c00c002000000b0c008006c00046000000010000000000000 .white false false false false none
private theorem row0 : Counter ⟨(4,5),(2,5),none⟩ := by
  apply certify (p := mid0) (q := end0) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c002000000b0c008006c00046000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00200000000c008006c0004600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00200000000c008006c0004610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00200000000c000008c0004610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid1 := ChessDefenseAdvance.packed 0x92007c00000c00c00c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end1 := ChessDefenseAdvance.packed 0x9007c00000c00c00c000800b0c003006c00046000000010000000000000 .white false false false false none
private theorem row1 : Counter ⟨(4,5),(2,7),none⟩ := by
  apply certify (p := mid1) (q := end1) (b := ⟨(3,7),(2,7),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x9007c00000c00c00c000800b0c003006c00046000000000000000010000 .black false false false false none), (⟨(2,3),(2,2),none⟩,ChessDefenseAdvance.packed 0x9007c00000c00c00c000800b0c00300600004600c000000000000010000 .white false false false false none), (⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x9007c00000c00c00c000800b0c00300600004600c000000000000001000 .black false false false false none), (⟨(6,4),(3,1),none⟩,ChessDefenseAdvance.packed 0x9007c00000c00c00c000000b0c00300600004600c000000800000001000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid2 := ChessDefenseAdvance.packed 0x90007c00000c00c00c00080020c003006c00046000000010000000000000 .black false false false false none
private def end2 := ChessDefenseAdvance.packed 0x90007c00000c00c00c00000080c003006c00046000000010000000000000 .white false false false false none
private theorem row2 : Counter ⟨(4,5),(3,4),none⟩ := by
  apply certify (p := mid2) (q := end2) (b := ⟨(6,4),(3,4),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000080c003006c00046100000000000000000000 .black false false false false none), (⟨(3,4),(4,5),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c80c00000000c003006c00046100000000000000000000 .white false false false false none), (⟨(4,2),(5,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c80c00000000c003106c00046000000000000000000000 .black false false false false none), (⟨(3,7),(3,3),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c80c00000000c003109c00046000000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid3 := ChessDefenseAdvance.packed 0x90007c00000c00c02c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end3 := ChessDefenseAdvance.packed 0x7c00000c00c09c000800b0c003006c00046000000010000000000000 .white false false false false none
private theorem row3 : Counter ⟨(4,5),(3,5),none⟩ := by
  apply certify (p := mid3) (q := end3) (b := ⟨(3,7),(3,5),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c09c000800b0c003006c00046000000000000000010000 .black false false false false none), (⟨(2,3),(2,2),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c09c000800b0c00300600004600c000000000000010000 .white false false false false none), (⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c09c000800b0c00300600004600c000000000000001000 .black false false false false none), (⟨(6,4),(3,1),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c09c000000b0c00300600004600c000000800000001000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid4 := ChessDefenseAdvance.packed 0x90007c00200c00c00c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end4 := ChessDefenseAdvance.packed 0x7c00900c00c00c000800b0c003006c00046000000010000000000000 .white false false false false none
private theorem row4 : Counter ⟨(4,5),(3,6),none⟩ := by
  apply certify (p := mid4) (q := end4) (b := ⟨(3,7),(3,6),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x7c00900c00c00c000800b0c003006c00046000000000000000010000 .black false false false false none), (⟨(2,3),(2,2),none⟩,ChessDefenseAdvance.packed 0x7c00900c00c00c000800b0c00300600004600c000000000000010000 .white false false false false none), (⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x7c00900c00c00c000800b0c00300600004600c000000000000001000 .black false false false false none), (⟨(6,4),(3,1),none⟩,ChessDefenseAdvance.packed 0x7c00900c00c00c000000b0c00300600004600c000000800000001000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid5 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000800b0c003006c00046000000010000000020000 .black false false false false none
private def end5 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000000b0c008006c00046000000010000000020000 .white false false false false none
private theorem row5 : Counter ⟨(4,5),(4,0),none⟩ := by
  apply certify (p := mid5) (q := end5) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (4,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c000000b0c008006c00046000000001000000020000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000000c008006c0004600b000001000000020000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000000c008006c0004610b000000000000020000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000000c000008c0004610b000000000000020000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid6 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000800b0c003006c00046000000012000000000000 .black false false false false none
private def end6 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000000b0c008006c00046000000012000000000000 .white false false false false none
private theorem row6 : Counter ⟨(4,5),(4,1),none⟩ := by
  apply certify (p := mid6) (q := end6) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (4,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c000000b0c008006c00046000000002000000010000 .black false false false false none), (⟨(3,7),(6,7),none⟩,ChessDefenseAdvance.packed 0x90000007c00000c00c00c000000b0c008006c00046000000002000000010000 .white false false false false none), (⟨(4,1),(7,1),none⟩,ChessDefenseAdvance.packed 0x90000007c00000c00c00c000000b0c008006c00046000002000000000010000 .black false false false false none), (⟨(6,3),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000007c00000c00c00c008000b0c000006c00046000002000000000010000 .white false false false false none), (⟨(7,1),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000007c00000c00c00c002000b0c000006c00046000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid7 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000800b0c003006c00046200000010000000000000 .black false false false false none
private def end7 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000000b0c003006c00046800000010000000000000 .white false false false false none
private theorem row7 : Counter ⟨(4,5),(4,2),none⟩ := by
  apply certify (p := mid7) (q := end7) (b := ⟨(6,4),(4,2),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(5,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c000000b0c003006c00046800000000000000100000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c000000b0c003006c00046800000000000000100000 .white false false false false none), (⟨(6,2),(5,1),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c000000b0c003006c00006800000040000000100000 .black false false false false none), (⟨(4,2),(2,0),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c000000b0c003006c00006000000040000000100800 .white false false false false none), (⟨(5,0),(4,1),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c000000b0c003006c00006000000041000000000800 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c00000000c003006c0000600b000041000000000800 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid8 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000800b0c003026c00046000000010000000000000 .black false false false false none
private def end8 := ChessDefenseAdvance.packed 0x90007000000c0cc00c000800b0c003026c00046000000010000000000000 .white false false false false none
private theorem row8 : Counter ⟨(4,5),(4,3),none⟩ := by
  apply certify (p := mid8) (q := end8) (b := ⟨(6,6),(6,5),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007000000c0cc00c000800b0c003026c00046000000000000000010000 .black false false false false none), (⟨(6,4),(5,3),none⟩,ChessDefenseAdvance.packed 0x90007000000c0cc00c000000b0c003826c00046000000000000000010000 .white false false false false none), (⟨(4,3),(6,5),none⟩,ChessDefenseAdvance.packed 0x90007000000c02c00c000000b0c003806c00046000000000000000010000 .black false false false false none), (⟨(7,6),(7,7),none⟩,ChessDefenseAdvance.packed 0x700090000000000c02c00c000000b0c003806c00046000000000000000010000 .white false false false false none), (⟨(6,5),(6,6),none⟩,ChessDefenseAdvance.packed 0x700090000200000c00c00c000000b0c003806c00046000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid9 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000802b0c003006c00046000000010000000000000 .black false false false false none
private def end9 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000008b0c003006c00046000000010000000000000 .white false false false false none
private theorem row9 : Counter ⟨(4,5),(4,4),none⟩ := by
  apply certify (p := mid9) (q := end9) (b := ⟨(6,4),(4,4),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(6,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c000008b0c003006c00046000000000000001000000 .black false false false false none), (⟨(3,4),(5,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000800c003b06c00046000000000000001000000 .white false false false false none), (⟨(6,2),(7,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000800c003b06c00006000004000000001000000 .black false false false false none), (⟨(4,4),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000000c003b06c00006000004000000001080000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid10 := ChessDefenseAdvance.packed 0x90007c02000c00c00c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end10 := ChessDefenseAdvance.packed 0x90007c0b000c00c00c00080000c003006c00046000000010000000000000 .white false false false false none
private theorem row10 : Counter ⟨(4,5),(4,6),none⟩ := by
  apply certify (p := mid10) (q := end10) (b := ⟨(3,4),(4,6),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,2),(5,3),none⟩,ChessDefenseAdvance.packed 0x90007c0b000c00c00c00080000c003406c00006000000010000000000000 .black false false false false none), (⟨(6,4),(7,3),none⟩,ChessDefenseAdvance.packed 0x90007c0b000c00c00c00000000c083406c00006000000010000000000000 .white false false false false none), (⟨(5,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c0b000c00c00c00000000c083406c00006100000000000000000000 .black false false false false none), (⟨(7,3),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c0b000c00c00c00000000c003406c00006100000000000000080000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid11 := ChessDefenseAdvance.packed 0x290007c00000c00c00c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end11 := ChessDefenseAdvance.packed 0x900007c00000c00c00c000800b0c003006c00046000000010000000000000 .white false false false false none
private theorem row11 : Counter ⟨(4,5),(4,7),none⟩ := by
  apply certify (p := mid11) (q := end11) (b := ⟨(3,7),(4,7),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(5,0),none⟩,ChessDefenseAdvance.packed 0x900007c00000c00c00c000800b0c003006c00046000000000000000100000 .black false false false false none), (⟨(4,7),(4,0),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c00c000800b0c003006c00046000000000000000190000 .white false false false false none), (⟨(5,0),(5,1),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c00c000800b0c003006c00046000000010000000090000 .black false false false false none), (⟨(6,4),(3,1),none⟩,ChessDefenseAdvance.packed 0x7c00000c00c00c000000b0c003006c00046000000010800000090000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid12 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000820b0c003006c00046000000010000000000000 .black false false false false none
private def end12 := ChessDefenseAdvance.packed 0x90007c00000c00c00c000080b0c003006c00046000000010000000000000 .white false false false false none
private theorem row12 : Counter ⟨(4,5),(5,4),none⟩ := by
  apply certify (p := mid12) (q := end12) (b := ⟨(6,4),(5,4),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c000080b0c003006c00046000000000000000010000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c000080b0c003006c00046000000000000000010000 .white false false false false none), (⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c000080b0c003006c00046000000000000000001000 .black false false false false none), (⟨(3,4),(4,2),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c00008000c003006c00046b00000000000000001000 .white false false false false none), (⟨(3,0),(2,0),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c00008000c003006c00046b00000000000000000100 .black false false false false none), (⟨(5,4),(2,1),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c00c00000000c003006c00046b00000000080000000100 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid13 := ChessDefenseAdvance.packed 0x90007c00000c00200c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end13 := ChessDefenseAdvance.packed 0x90007000000c00c00c000800b0c003006c00046000000010000000000000 .white false false false false none
private theorem row13 : Counter ⟨(4,5),(5,5),none⟩ := by
  apply certify (p := mid13) (q := end13) (b := ⟨(6,6),(5,5),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007000000c00c00c000800b0c003006c00046000000000000000010000 .black false false false false none), (⟨(2,3),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007000000c00c00c000800b0c00300600004600c000000000000010000 .white false false false false none), (⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x90007000000c00c00c000800b0c00300600004600c000000000000001000 .black false false false false none), (⟨(6,4),(3,1),none⟩,ChessDefenseAdvance.packed 0x90007000000c00c00c000000b0c00300600004600c000000800000001000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid14 := ChessDefenseAdvance.packed 0x90007c20000c00c00c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end14 := ChessDefenseAdvance.packed 0x90007c20000c00c00c000000b0c008006c00046000000010000000000000 .white false false false false none
private theorem row14 : Counter ⟨(4,5),(5,6),none⟩ := by
  apply certify (p := mid14) (q := end14) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c20000c00c00c000000b0c008006c00046000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c20000c00c00c00000000c008006c0004600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c20000c00c00c00000000c008006c0004610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c20000c00c00c00000000c000008c0004610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid15 := ChessDefenseAdvance.packed 0x20090007c00000c00c00c000800b0c003006c00046000000010000000000000 .black false false false false none
private def end15 := ChessDefenseAdvance.packed 0x70090000c00000c00c00c000800b0c003006c00046000000010000000000000 .white false false false false none
private theorem row15 : Counter ⟨(4,5),(6,7),none⟩ := by
  apply certify (p := mid15) (q := end15) (b := ⟨(7,6),(6,7),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70090000c00000c00c00c000800b0c003006c00046000000000000000010000 .black false false false false none), (⟨(2,3),(2,2),none⟩,ChessDefenseAdvance.packed 0x70090000c00000c00c00c000800b0c00300600004600c000000000000010000 .white false false false false none), (⟨(4,0),(3,0),none⟩,ChessDefenseAdvance.packed 0x70090000c00000c00c00c000800b0c00300600004600c000000000000001000 .black false false false false none), (⟨(6,4),(3,1),none⟩,ChessDefenseAdvance.packed 0x70090000c00000c00c00c000000b0c00300600004600c000000800000001000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid16 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00046000000000000000010000 .black false false false false none
private def end16 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000000000000010000 .white false false false false none
private theorem row16 : Counter ⟨(5,1),(4,0),none⟩ := by
  apply certify (p := mid16) (q := end16) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (4,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(4,0),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0004600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0004610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c000008c0004610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid17 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00046000000001000000000000 .black false false false false none
private def end17 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000001000000000000 .white false false false false none
private theorem row17 : Counter ⟨(5,1),(4,1),none⟩ := by
  apply certify (p := mid17) (q := end17) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (4,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,2),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00006000000001000000040000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0000600b000001000000040000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0000610b000000000000040000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c000008c0000610b000000000000040000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid18 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00046000000000000000100000 .black false false false false none
private def end18 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000000000000100000 .white false false false false none
private theorem row18 : Counter ⟨(5,1),(5,0),none⟩ := by
  apply certify (p := mid18) (q := end18) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,0),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0004600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0004610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c000008c0004610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid19 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00046000000000000001000000 .black false false false false none
private def end19 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000000000001000000 .white false false false false none
private theorem row19 : Counter ⟨(5,1),(6,0),none⟩ := by
  apply certify (p := mid19) (q := end19) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (6,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000000000000100000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c008006c00046000000000000000100000 .white false false false false none), (⟨(6,2),(5,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c008406c00006000000000000000100000 .black false false false false none), (⟨(7,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c20c007000b0c008406c00006000000000000000100000 .white false false false false none), (⟨(4,5),(6,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007000b0c002406c00006000000000000000100000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid20 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00046000000100000000000000 .black false false false false none
private def end20 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000100000000000000 .white false false false false none
private theorem row20 : Counter ⟨(5,1),(6,1),none⟩ := by
  apply certify (p := mid20) (q := end20) (b := ⟨(6,4),(6,3),none⟩) (a := (5,1)) (s := (6,3)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,1),(5,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00046000000000000000100000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c008006c00046000000000000000100000 .white false false false false none), (⟨(6,2),(5,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c008406c00006000000000000000100000 .black false false false false none), (⟨(7,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c20c007000b0c008406c00006000000000000000100000 .white false false false false none), (⟨(4,5),(6,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007000b0c002406c00006000000000000000100000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid21 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003606c00040000000010000000000000 .black false false false false none
private def end21 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008606c00040000000010000000000000 .white false false false false none
private theorem row21 : Counter ⟨(5,2),(5,3),none⟩ := by
  apply certify (p := mid21) (q := end21) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008606c00040000000000000000010000 .black false false false false none), (⟨(7,6),(6,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c07c20c000000b0c008606c00040000000000000000010000 .white false false false false none), (⟨(4,5),(4,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c07c00c000000b0c008626c00040000000000000000010000 .black false false false false none), (⟨(6,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007000b0c008626c00040000000000000000010000 .white false false false false none), (⟨(4,3),(7,6),none⟩,ChessDefenseAdvance.packed 0x90002c00000c00c00c007000b0c008606c00040000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid22 := ChessDefenseAdvance.packed 0x90407c00000c00c20c000800b0c003006c00006000000010000000000000 .black false false false false none
private def end22 := ChessDefenseAdvance.packed 0x90407c00000c00c20c000000b0c008006c00006000000010000000000000 .white false false false false none
private theorem row22 : Counter ⟨(6,2),(1,7),none⟩ := by
  apply certify (p := mid22) (q := end22) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90407c00000c00c20c000000b0c008006c00006000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90407c00000c00c20c00000000c008006c0000600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90407c00000c00c20c00000000c008006c0000610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90407c00000c00c20c00000000c000008c0000610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid23 := ChessDefenseAdvance.packed 0x90007c00040c00c20c000800b0c003006c00006000000010000000000000 .black false false false false none
private def end23 := ChessDefenseAdvance.packed 0x90007c00040c00c20c000000b0c008006c00006000000010000000000000 .white false false false false none
private theorem row23 : Counter ⟨(6,2),(2,6),none⟩ := by
  apply certify (p := mid23) (q := end23) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00040c00c20c000000b0c008006c00006000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00040c00c20c00000000c008006c0000600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00040c00c20c00000000c008006c0000610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00040c00c20c00000000c000008c0000610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid24 := ChessDefenseAdvance.packed 0x90007c00000c00c24c000800b0c003006c00006000000010000000000000 .black false false false false none
private def end24 := ChessDefenseAdvance.packed 0x90007c00000c00c24c000000b0c008006c00006000000010000000000000 .white false false false false none
private theorem row24 : Counter ⟨(6,2),(3,5),none⟩ := by
  apply certify (p := mid24) (q := end24) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c24c000000b0c008006c00006000000000000000010000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c24c000000b0c008006c00006000000000000000010000 .white false false false false none), (⟨(3,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c008406c00006000000000000000010000 .black false false false false none), (⟨(7,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c20c007000b0c008406c00006000000000000000010000 .white false false false false none), (⟨(4,5),(6,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007000b0c002406c00006000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid25 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000804b0c003006c00006000000010000000000000 .black false false false false none
private def end25 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000004b0c008006c00006000000010000000000000 .white false false false false none
private theorem row25 : Counter ⟨(6,2),(4,4),none⟩ := by
  apply certify (p := mid25) (q := end25) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000004b0c008006c00006000000000000000010000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000004b0c008006c00006000000000000000010000 .white false false false false none), (⟨(4,4),(5,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c008406c00006000000000000000010000 .black false false false false none), (⟨(7,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c20c007000b0c008406c00006000000000000000010000 .white false false false false none), (⟨(4,5),(6,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007000b0c002406c00006000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid26 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003406c00006000000010000000000000 .black false false false false none
private def end26 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008406c00006000000010000000000000 .white false false false false none
private theorem row26 : Counter ⟨(6,2),(5,3),none⟩ := by
  apply certify (p := mid26) (q := end26) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(4,5),(3,4),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000020c008406c00006000000010000000000000 .black false false false false none), (⟨(6,3),(6,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000020c000406c00086000000010000000000000 .white false false false false none), (⟨(5,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000020c000406c00086100000000000000000000 .black false false false false none), (⟨(6,2),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c00c00000020c000406c00006100000000000000080000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid27 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c003006c00006000004010000000000000 .black false false false false none
private def end27 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00006000004010000000000000 .white false false false false none
private theorem row27 : Counter ⟨(6,2),(7,1),none⟩ := by
  apply certify (p := mid27) (q := end27) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c008006c00006000004001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0000600b004001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c008006c0000610b004000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c000008c0000610b004000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid28 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c043006c00006000000010000000000000 .black false false false false none
private def end28 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c048006c00006000000010000000000000 .white false false false false none
private theorem row28 : Counter ⟨(6,2),(7,3),none⟩ := by
  apply certify (p := mid28) (q := end28) (b := ⟨(6,4),(6,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c048006c00006000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c048006c0000600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c048006c0000610b000000000000000000 .black false false false false none), (⟨(6,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c040008c0000610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid29 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c000036c00046000000010000000000000 .black false false false false none
private def end29 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c000036c00086000000010000000000000 .white false false false false none
private theorem row29 : Counter ⟨(6,3),(4,3),none⟩ := by
  apply certify (p := mid29) (q := end29) (b := ⟨(6,4),(6,2),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(5,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c000036c00086000000000000000100000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c000036c00086000000000000000100000 .white false false false false none), (⟨(4,5),(5,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70200c000000b0c000036c00086000000000000000100000 .black false false false false none), (⟨(6,2),(6,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c78200c000000b0c000036c00006000000000000000100000 .white false false false false none), (⟨(4,3),(7,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c78200c000000b0c030006c00006000000000000000100000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid30 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c000306c00046000000010000000000000 .black false false false false none
private def end30 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c000806c00046000000010000000000000 .white false false false false none
private theorem row30 : Counter ⟨(6,3),(5,3),none⟩ := by
  apply certify (p := mid30) (q := end30) (b := ⟨(6,4),(5,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c000806c00046000000000000000010000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c000806c00046000000000000000010000 .white false false false false none), (⟨(6,2),(5,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c70c20c000000b0c000406c00006000000000000000010000 .black false false false false none), (⟨(7,5),(7,4),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c20c007000b0c000406c00006000000000000000010000 .white false false false false none), (⟨(4,5),(6,3),none⟩,ChessDefenseAdvance.packed 0x90000c00000c00c00c007000b0c002406c00006000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid31 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000300b0c000006c00046000000010000000000000 .black false false false false none
private def end31 := ChessDefenseAdvance.packed 0x90007c00000c00020c000c00b0c000006c00046000000010000000000000 .white false false false false none
private theorem row31 : Counter ⟨(6,3),(6,4),none⟩ := by
  apply certify (p := mid31) (q := end31) (b := ⟨(5,5),(6,4),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00020c000c00b0c000006c00046000000000000000010000 .black false false false false none), (⟨(3,7),(6,7),none⟩,ChessDefenseAdvance.packed 0x90000007c00000c00020c000c00b0c000006c00046000000000000000010000 .white false false false false none), (⟨(4,5),(5,4),none⟩,ChessDefenseAdvance.packed 0x90000007c00000c00000c000c20b0c000006c00046000000000000000010000 .black false false false false none), (⟨(7,6),(7,7),none⟩,ChessDefenseAdvance.packed 0x790000000c00000c00000c000c20b0c000006c00046000000000000000010000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x790000000c00000c00000c000c00b0c000006c00246000000000000000010000 .black false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
private def mid32 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000800b0c030006c00046000000010000000000000 .black false false false false none
private def end32 := ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c080006c00046000000010000000000000 .white false false false false none
private theorem row32 : Counter ⟨(6,3),(7,3),none⟩ := by
  apply certify (p := mid32) (q := end32) (b := ⟨(6,4),(7,3),none⟩) (a := (0,0)) (s := (5,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(4,1),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c000000b0c080006c00046000000001000000000000 .black false false false false none), (⟨(3,4),(2,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c080006c0004600b000001000000000000 .white false false false false none), (⟨(4,1),(4,2),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c080006c0004610b000000000000000000 .black false false false false none), (⟨(7,3),(3,3),none⟩,ChessDefenseAdvance.packed 0x90007c00000c00c20c00000000c000008c0004610b000000000000000000 .white false false false false none)]) (by decide +kernel)
  · decide
  · decide +kernel
def whiteMoves : List Move := [⟨(4,5),(2,5),none⟩, ⟨(4,5),(2,7),none⟩, ⟨(4,5),(3,4),none⟩, ⟨(4,5),(3,5),none⟩, ⟨(4,5),(3,6),none⟩, ⟨(4,5),(4,0),none⟩, ⟨(4,5),(4,1),none⟩, ⟨(4,5),(4,2),none⟩, ⟨(4,5),(4,3),none⟩, ⟨(4,5),(4,4),none⟩, ⟨(4,5),(4,6),none⟩, ⟨(4,5),(4,7),none⟩, ⟨(4,5),(5,4),none⟩, ⟨(4,5),(5,5),none⟩, ⟨(4,5),(5,6),none⟩, ⟨(4,5),(6,7),none⟩, ⟨(5,1),(4,0),none⟩, ⟨(5,1),(4,1),none⟩, ⟨(5,1),(5,0),none⟩, ⟨(5,1),(6,0),none⟩, ⟨(5,1),(6,1),none⟩, ⟨(5,2),(5,3),none⟩, ⟨(6,2),(1,7),none⟩, ⟨(6,2),(2,6),none⟩, ⟨(6,2),(3,5),none⟩, ⟨(6,2),(4,4),none⟩, ⟨(6,2),(5,3),none⟩, ⟨(6,2),(7,1),none⟩, ⟨(6,2),(7,3),none⟩, ⟨(6,3),(4,3),none⟩, ⟨(6,3),(5,3),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,3),none⟩]
theorem allReplies (m : Move) (hm : Legal g86.pos m) : Counter m := by
  have ok : ChessSparseCandidates.allLegal g86.pos (fun x => whiteMoves.contains x) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp ((ChessSparseCandidates.allLegal_spec ..).mp ok m hm)
  simp only [whiteMoves,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
theorem countChoices : whiteMoves.Nodup ∧ whiteMoves.length = 33 := by decide
#print axioms allReplies
#print axioms countChoices
end ChessPletnevLast
