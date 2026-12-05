import ChessTalKristiansenDraw

namespace ChessTalKristiansen
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessRepetitionClock
def checkOnE6 : Move := ⟨(5,4),(4,5),none⟩
def AllowsClaimNext (m : Move) := ∀ b, Legal (g58.next m).pos b → CanClaimDraw ((g58.next m).next b)
def Escape (m : Move) := ∃ b, Legal (g58.next m).pos b ∧ Played g58 2 ((g58.next m).next b) ∧ ¬ CanClaimDraw ((g58.next m).next b)

private theorem playedReply {m b : Move} {a s : Square} {p q : Position} (hm : Legal g58.pos m)
    (pm : play g58.pos m = p) (hb : Legal p b) (pb : play p b = q) (reach : CanMate q)
    (few : (((g58.next m).pos :: (g58.next m).earlier).filter (similar (g58.next m).pos a s)).length < 5) :
    Legal (g58.next m).pos b ∧ Played g58 2 ((g58.next m).next b) := by
  have pm' : (g58.next m).pos = p := pm
  have legal : Legal (g58.next m).pos b := pm'.symm ▸ hb
  have can : CanMate (g58.next m).pos := pm'.symm ▸ step_mate hb pb reach
  have rootCan := step_mate hm pm (pm' ▸ can)
  have old : ((g58.pos :: g58.earlier).filter (similar g58.pos (0,0) (5,4))).length < 5 := by decide +kernel
  have live := ChessGuardedLine.live_of hm (fun h => h rootCan) (no_five old) (by decide)
  have early : (g58.next m).clock < 150 := by
    change (if _ then 0 else g58.clock+1) < 150
    split <;> decide
  have middle := ChessGuardedLine.live_of legal (fun h => h can) (no_five few) early
  exact ⟨legal,.move m live hm (.move b middle legal (.stop _))⟩
private theorem cold {m b : Move} (ok : Legal (g58.next m).pos b ∧ Played g58 2 ((g58.next m).next b))
    (reset : ((g58.next m).next b).clock = 0) : Escape m := by
  have ready := afterPlay ok.2 (afterPlay reached58 (fresh initial.pos))
  exact ⟨b,ok.1,ok.2,fun hit => by have := ChessRepetitionClock.claim ready hit; omega⟩
private def mid0 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0050000066630060001000000 .black false false false false none
private def end0 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050000066680060001000000 .white false false false false none
private theorem play0 : Legal (g58.next ⟨(0,1),(0,2),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(0,1),(0,2),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid0) (q := end0) (a := (0,0)) (s := (0,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050000066680060010000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0050000066680060010000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0050000066680060010000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0050000066680060010000000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c00b000005000c0250000066680060010000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss0 : Escape ⟨(0,1),(0,2),none⟩ := cold play0 (by decide)
private def mid1 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c6050000006630060001000000 .black false false false false (some (0,2))
private def end1 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c6050000006680060001000000 .white false false false false none
private theorem play1 : Legal (g58.next ⟨(0,1),(0,3),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(0,1),(0,3),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid1) (q := end1) (a := (0,0)) (s := (0,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c6050000006680060010000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c6050000006680060010000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c6050000006680060010000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c6050000006680060010000000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c00b000005000c6250000006680060010000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss1 : Escape ⟨(0,1),(0,3),none⟩ := cold play1 (by decide)
private def mid2 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0050006006630000601000000 .black false false false false none
private def end2 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050006006680000601000000 .white false false false false none
private theorem play2 : Legal (g58.next ⟨(2,1),(2,2),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(2,1),(2,2),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid2) (q := end2) (a := (0,0)) (s := (2,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050006006680000610000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0050006006680000610000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0050006006680000610000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0050006006680000610000000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c00b000005000c0250006006680000610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss2 : Escape ⟨(2,1),(2,2),none⟩ := cold play2 (by decide)
private def mid3 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000086c0050000006630000601000000 .black false false false false (some (2,2))
private def end3 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000006c0050000006680000601000000 .white false false false false none
private theorem play3 : Legal (g58.next ⟨(2,1),(2,3),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(2,1),(2,3),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid3) (q := end3) (a := (0,0)) (s := (2,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000006c0050000006680000610000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000006c0050000006680000610000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005006c0050000006680000610000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005006c0050000006680000610000000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c00b000005006c0250000006680000610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss3 : Escape ⟨(2,1),(2,3),none⟩ := cold play3 (by decide)
private def mid4 := ChessDefenseAdvance.packed 0x70002090a0c00ac050000000c00b000000080c0050000006630060601000000 .black false false false false none
private def end4 := ChessDefenseAdvance.packed 0x7000a090a0c000c050000000c00b000000080c0050000006630060601000000 .white false false false false none
private theorem play4 : Legal (g58.next ⟨(5,4),(2,7),none⟩).pos ⟨(1,6),(2,7),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(2,7),none⟩).next ⟨(1,6),(2,7),none⟩) := by
  apply playedReply (p := mid4) (q := end4) (a := (0,0)) (s := (2,7)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x7000a090a0c000c050000000c00b000000080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x7000a090a0c000c050000000c00b000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss4 : Escape ⟨(5,4),(2,7),none⟩ := cold play4 (by decide)
private def mid5 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000080c0050020006630060601000000 .black false false false false none
private def end5 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0050080006630060601000000 .white false false false false none
private theorem play5 : Legal (g58.next ⟨(5,4),(3,2),none⟩).pos ⟨(3,3),(3,2),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(3,2),none⟩).next ⟨(3,3),(3,2),none⟩) := by
  apply playedReply (p := mid5) (q := end5) (a := (0,0)) (s := (3,2)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,1),(5,4),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c30b000000000c0050080006600060601000000 .black false false false false none), (⟨(3,2),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c30b000000000c0050000006600060601008000 .white false false false false none), (⟨(6,0),(5,1),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c30b000000000c0050000006610060600008000 .black false false false false none), (⟨(6,6),(3,3),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac050000000c30b0000000a0c0050000006610060600008000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss5 : Escape ⟨(5,4),(3,2),none⟩ := cold play5 (by decide)
private def mid6 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c002000000080c0050000006630060601000000 .black false false false false none
private def end6 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c008000000000c0050000006630060601000000 .white false false false false none
private theorem play6 : Legal (g58.next ⟨(5,4),(3,4),none⟩).pos ⟨(3,3),(3,4),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(3,4),none⟩).next ⟨(3,3),(3,4),none⟩) := by
  apply playedReply (p := mid6) (q := end6) (a := (0,0)) (s := (3,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c008000000000c0050000006630060600100000 .black false false false false none), (⟨(3,4),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c000000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss6 : Escape ⟨(5,4),(3,4),none⟩ := cold play6 (by decide)
private def mid7 := ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000080c0050000006630060601000000 .black false false false false none
private def end7 := ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000000c0050000006680060601000000 .white false false false false none
private theorem play7 : Legal (g58.next ⟨(5,4),(3,6),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(3,6),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid7) (q := end7) (a := (0,0)) (s := (3,6)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000000c0050000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000000c0050000006600060610080000 .white false false false false none), (⟨(6,2),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000000c0000000006600060610580000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c20ac050000000c00b000000000c0000000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss7 : Escape ⟨(5,4),(3,6),none⟩ := cold play7 (by decide)
private def mid8 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000280c0050000006630060601000000 .black false false false false none
private def end8 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000800c0050000006630060601000000 .white false false false false none
private theorem play8 : Legal (g58.next ⟨(5,4),(4,3),none⟩).pos ⟨(3,3),(4,3),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(4,3),none⟩).next ⟨(3,3),(4,3),none⟩) := by
  apply playedReply (p := mid8) (q := end8) (a := (0,0)) (s := (4,3)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000800c0050000006630060600100000 .black false false false false none), (⟨(4,3),(3,2),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0050080006630060600100000 .white false false false false none), (⟨(6,2),(4,1),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0000080006635060600100000 .black false false false false none), (⟨(3,2),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0000000006635060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss8 : Escape ⟨(5,4),(4,3),none⟩ := cold play8 (by decide)
private def mid9 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c02b000000080c0050000006630060601000000 .black false false false false none
private def end9 := ChessDefenseAdvance.packed 0x7000009000c00ac050000000c0ab000000080c0050000006630060601000000 .white false false false false none
private theorem play9 : Legal (g58.next ⟨(5,4),(4,4),none⟩).pos ⟨(6,6),(4,4),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(4,4),none⟩).next ⟨(6,6),(4,4),none⟩) := by
  apply playedReply (p := mid9) (q := end9) (a := (0,0)) (s := (4,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac050000000c0ab000000080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac050000000c0ab000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss9 : Escape ⟨(5,4),(4,4),none⟩ := cold play9 (by decide)
private def mid10 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000080c0052000006630060601000000 .black false false false false none
private def end10 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0052000006680060601000000 .white false false false false none
private theorem play10 : Legal (g58.next ⟨(5,4),(5,2),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(5,2),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid10) (q := end10) (a := (0,0)) (s := (5,2)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0052000006680060610000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c00b000000000c0052000006680060610000000 .white false false false false none), (⟨(6,5),(5,7),none⟩,ChessDefenseAdvance.packed 0x5000097a0c00ac000000000c00b000000000c0052000006680060610000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x5000090a0c00ac700000000c00b000000000c0052000006680060610000000 .white false false false false none), (⟨(6,2),(5,4),none⟩,ChessDefenseAdvance.packed 0x5000090a0c00ac700000000c50b000000000c0002000006680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss10 : Escape ⟨(5,4),(5,2),none⟩ := cold play10 (by decide)
private def mid11 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000002080c0050000006630060601000000 .black false false false false none
private def end11 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000000b00000c080c0050000006630060601000000 .white false false false false none
private theorem play11 : Legal (g58.next ⟨(5,4),(5,3),none⟩).pos ⟨(6,4),(5,3),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(5,3),none⟩).next ⟨(6,4),(5,3),none⟩) := by
  apply playedReply (p := mid11) (q := end11) (a := (0,0)) (s := (5,3)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000000b00000c080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000000b00000c000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss11 : Escape ⟨(5,4),(5,3),none⟩ := cold play11 (by decide)
private def mid12 := ChessDefenseAdvance.packed 0x70000090a0c00ac052000000c00b000000080c0050000006630060601000000 .black false false false false none
private def end12 := ChessDefenseAdvance.packed 0x7000009000c00ac05a000000c00b000000080c0050000006630060601000000 .white false false false false none
private theorem play12 : Legal (g58.next ⟨(5,4),(5,5),none⟩).pos ⟨(6,6),(5,5),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(5,5),none⟩).next ⟨(6,6),(5,5),none⟩) := by
  apply playedReply (p := mid12) (q := end12) (a := (0,0)) (s := (5,5)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac05a000000c00b000000080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x7000009000c00ac05a000000c00b000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss12 : Escape ⟨(5,4),(5,5),none⟩ := cold play12 (by decide)
private def mid13 := ChessDefenseAdvance.packed 0x70000090a2c00ac050000000c00b000000080c0050000006630060601000000 .black false false false false none
private def end13 := ChessDefenseAdvance.packed 0x97a2c00ac050000000c00b000000080c0050000006630060601000000 .white false false false false none
private theorem play13 : Legal (g58.next ⟨(5,4),(5,6),none⟩).pos ⟨(6,7),(7,6),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(5,6),none⟩).next ⟨(6,7),(7,6),none⟩) := by
  apply playedReply (p := mid13) (q := end13) (a := (0,0)) (s := (5,6)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x97a2c00ac050000000c00b000000080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x97a2c00ac050000000c00b000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss13 : Escape ⟨(5,4),(5,6),none⟩ := ⟨⟨(6,7),(7,6),none⟩,play13.1,play13.2,by decide +kernel⟩
private def mid14 := ChessDefenseAdvance.packed 0x72000090a0c00ac050000000c00b000000080c0050000006630060601000000 .black false false false false none
private def end14 := ChessDefenseAdvance.packed 0x7a00009000c00ac050000000c00b000000080c0050000006630060601000000 .white false false false false none
private theorem play14 : Legal (g58.next ⟨(5,4),(5,7),none⟩).pos ⟨(6,6),(5,7),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(5,7),none⟩).next ⟨(6,6),(5,7),none⟩) := by
  apply playedReply (p := mid14) (q := end14) (a := (0,0)) (s := (5,7)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x7a00009000c00ac050000000c00b000000080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x7a00009000c00ac050000000c00b000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss14 : Escape ⟨(5,4),(5,7),none⟩ := cold play14 (by decide)
private def mid15 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000020080c0050000006630060601000000 .black false false false false none
private def end15 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000080000c0050000006630060601000000 .white false false false false none
private theorem play15 : Legal (g58.next ⟨(5,4),(6,3),none⟩).pos ⟨(3,3),(6,3),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(6,3),none⟩).next ⟨(3,3),(6,3),none⟩) := by
  apply playedReply (p := mid15) (q := end15) (a := (0,0)) (s := (6,3)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000080000c0050000006630060600100000 .black false false false false none), (⟨(6,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss15 : Escape ⟨(5,4),(6,3),none⟩ := cold play15 (by decide)
private def mid16 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000080c0050000006630060601000000 .black false false false false none
private def end16 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000000c0050000006680060601000000 .white false false false false none
private theorem play16 : Legal (g58.next ⟨(5,4),(6,4),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(6,4),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid16) (q := end16) (a := (0,0)) (s := (6,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000000c0050000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000000c0050000006600060610080000 .white false false false false none), (⟨(6,2),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000000c0000000006600060610580000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000200b000000000c0000000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss16 : Escape ⟨(5,4),(6,4),none⟩ := cold play16 (by decide)
private def mid17 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000080c0250000006630060601000000 .black false false false false none
private def end17 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0250000006680060601000000 .white false false false false none
private theorem play17 : Legal (g58.next ⟨(5,4),(7,2),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(5,4),(7,2),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid17) (q := end17) (a := (0,0)) (s := (7,2)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0250000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0250000006600060610080000 .white false false false false none), (⟨(6,2),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0200000006600060610580000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000000c0200000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss17 : Escape ⟨(5,4),(7,2),none⟩ := cold play17 (by decide)
private def mid18 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0050000006630060600100000 .black false false false false none
private def end18 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050000006680060600100000 .white false false false false none
private theorem play18 : Legal (g58.next ⟨(6,0),(5,0),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,0),(5,0),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid18) (q := end18) (a := (0,0)) (s := (5,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(5,0),(5,1),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050000006610060600000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0050000006610060600000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0050000006610060600000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0050000006610060600000000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c00b000005000c0250000006610060600000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss18 : Escape ⟨(6,0),(5,0),none⟩ := cold play18 (by decide)
private def mid19 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0050000006630060610000000 .black false false false false none
private def end19 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0050000006680060610000000 .white false false false false none
private theorem play19 : Legal (g58.next ⟨(6,0),(7,0),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,0),(7,0),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid19) (q := end19) (a := (0,0)) (s := (6,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,2),(4,3),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000500c0000000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000500c0000000006600060610080000 .white false false false false none), (⟨(5,4),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000500c0000000006600060610280000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000500c0000000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss19 : Escape ⟨(6,0),(7,0),none⟩ := cold play19 (by decide)
private def mid20 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0000000006635060601000000 .black false false false false none
private def end20 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006685060601000000 .white false false false false none
private theorem play20 : Legal (g58.next ⟨(6,2),(4,1),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,2),(4,1),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid20) (q := end20) (a := (0,0)) (s := (4,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006685060610000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0000000006685060610000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0000000006685060610000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0000000006685060610000000 .white false false false false none), (⟨(5,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac720000000c00b000005000c0000000006685060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss20 : Escape ⟨(6,2),(4,1),none⟩ := cold play20 (by decide)
private def mid21 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000580c0000000006630060601000000 .black false false false false none
private def end21 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000500c0000000006680060601000000 .white false false false false none
private theorem play21 : Legal (g58.next ⟨(6,2),(4,3),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,2),(4,3),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid21) (q := end21) (a := (0,0)) (s := (6,2)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000500c0000000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000500c0000000006600060610080000 .white false false false false none), (⟨(5,4),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000500c0000000006600060610280000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c00b000000500c0000000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss21 : Escape ⟨(6,2),(4,3),none⟩ := cold play21 (by decide)
private def mid22 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0000000006630060601500000 .black false false false false none
private def end22 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006680060601500000 .white false false false false none
private theorem play22 : Legal (g58.next ⟨(6,2),(5,0),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,2),(5,0),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid22) (q := end22) (a := (0,0)) (s := (5,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006680060610500000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0000000006680060610500000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0000000006680060610500000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0000000006680060610500000 .white false false false false none), (⟨(5,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac720000000c00b000005000c0000000006680060610500000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss22 : Escape ⟨(6,2),(5,0),none⟩ := cold play22 (by decide)
private def mid23 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0000000006630060651000000 .black false false false false none
private def end23 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006680060651000000 .white false false false false none
private theorem play23 : Legal (g58.next ⟨(6,2),(7,0),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,2),(7,0),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid23) (q := end23) (a := (0,0)) (s := (7,0)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,1),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0000000006610060650000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0000000006610060650000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0000000006610060650000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0000000006610060650000000 .white false false false false none), (⟨(5,4),(7,2),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c00b000005000c0200000006610060650000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss23 : Escape ⟨(6,2),(7,0),none⟩ := cold play23 (by decide)
private def mid24 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20b000000080c0000000006630060601000000 .black false false false false none
private def end24 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20b000000000c0000000006680060601000000 .white false false false false none
private theorem play24 : Legal (g58.next ⟨(6,2),(7,4),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,2),(7,4),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid24) (q := end24) (a := (0,0)) (s := (6,2)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20b000000000c0000000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c20b000000000c0000000006600060610080000 .white false false false false none), (⟨(5,4),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c00b000000000c0000000006600060610280000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000005c00b000000000c0000000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss24 : Escape ⟨(6,2),(7,4),none⟩ := cold play24 (by decide)
private def mid25 := ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c25b000000080c0050000006630060601000000 .black false false false false none
private def end25 := ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c25b000000000c0050000006680060601000000 .white false false false false none
private theorem play25 : Legal (g58.next ⟨(6,5),(4,4),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,5),(4,4),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid25) (q := end25) (a := (0,0)) (s := (5,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c25b000000000c0050000006680060610000000 .black false false false false none), (⟨(4,6),(4,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0000ac000c00000c25b000000000c0050000006680060610000000 .white false false false false none), (⟨(5,4),(4,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0000ac000200000c05b000000000c0050000006680060610000000 .black false false false false none), (⟨(6,7),(5,7),none⟩,ChessDefenseAdvance.packed 0x7000090a0000ac000200000c05b000000000c0050000006680060610000000 .white false false false false none), (⟨(4,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x7000090a0000ac050200000c00b000000000c0050000006680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss25 : Escape ⟨(6,5),(4,4),none⟩ := cold play25 (by decide)
private def mid26 := ChessDefenseAdvance.packed 0x70000090a0500ac000000000c20b000000080c0050000006630060601000000 .black false false false false none
private def end26 := ChessDefenseAdvance.packed 0x70000090a0b00ac000000000c200000000080c0050000006630060601000000 .white false false false false none
private theorem play26 : Legal (g58.next ⟨(6,5),(4,6),none⟩).pos ⟨(3,4),(4,6),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,5),(4,6),none⟩).next ⟨(3,4),(4,6),none⟩) := by
  apply playedReply (p := mid26) (q := end26) (a := (0,0)) (s := (5,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0b00ac000000000c200000000080c0050000006630060600100000 .black false false false false none), (⟨(3,3),(3,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0b00ac000000000c200000000000c0050000006630060600108000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss26 : Escape ⟨(6,5),(4,6),none⟩ := cold play26 (by decide)
private def mid27 := ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005080c0050000006630060601000000 .black false false false false none
private def end27 := ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005000c0050000006680060601000000 .white false false false false none
private theorem play27 : Legal (g58.next ⟨(6,5),(5,3),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,5),(5,3),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid27) (q := end27) (a := (0,0)) (s := (5,3)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005000c0050000006680060610000000 .black false false false false none), (⟨(5,1),(4,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005000c0050000006600060610080000 .white false false false false none), (⟨(6,2),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005000c0000000006600060610580000 .black false false false false none), (⟨(4,0),(5,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000005000c0000000006600060610800000 .white false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss27 : Escape ⟨(6,5),(5,3),none⟩ := cold play27 (by decide)
private def mid28 := ChessDefenseAdvance.packed 0x75000090a0c00ac000000000c20b000000080c0050000006630060601000000 .black false false false false none
private def end28 := ChessDefenseAdvance.packed 0x75000090a0c00ac000000000c20b000000000c0050000006680060601000000 .white false false false false none
private theorem play28 : Legal (g58.next ⟨(6,5),(5,7),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,5),(5,7),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid28) (q := end28) (a := (0,0)) (s := (5,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x75000090a0c00ac000000000c20b000000000c0050000006680060610000000 .black false false false false none), (⟨(6,7),(7,7),none⟩,ChessDefenseAdvance.packed 0x705000090a0c00ac000000000c20b000000000c0050000006680060610000000 .white false false false false none), (⟨(5,4),(7,6),none⟩,ChessDefenseAdvance.packed 0x705000092a0c00ac000000000c00b000000000c0050000006680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss28 : Escape ⟨(6,5),(5,7),none⟩ := cold play28 (by decide)
private def mid29 := ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000500080c0050000006630060601000000 .black false false false false none
private def end29 := ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000500000c0050000006680060601000000 .white false false false false none
private theorem play29 : Legal (g58.next ⟨(6,5),(7,3),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,5),(7,3),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid29) (q := end29) (a := (0,0)) (s := (7,3)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac000000000c20b000500000c0050000006680060610000000 .black false false false false none), (⟨(4,6),(4,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0000ac000c00000c20b000500000c0050000006680060610000000 .white false false false false none), (⟨(5,4),(4,5),none⟩,ChessDefenseAdvance.packed 0x70000090a0000ac000200000c00b000500000c0050000006680060610000000 .black false false false false none), (⟨(6,7),(5,7),none⟩,ChessDefenseAdvance.packed 0x7000090a0000ac000200000c00b000500000c0050000006680060610000000 .white false false false false none), (⟨(7,3),(6,5),none⟩,ChessDefenseAdvance.packed 0x7000090a0000ac050200000c00b000000000c0050000006680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss29 : Escape ⟨(6,5),(7,3),none⟩ := cold play29 (by decide)
private def mid30 := ChessDefenseAdvance.packed 0x570000090a0c00ac000000000c20b000000080c0050000006630060601000000 .black false false false false none
private def end30 := ChessDefenseAdvance.packed 0x570000090a0c00ac000000000c20b000000000c0050000006680060601000000 .white false false false false none
private theorem play30 : Legal (g58.next ⟨(6,5),(7,7),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(6,5),(7,7),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid30) (q := end30) (a := (0,0)) (s := (5,4)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x570000090a0c00ac000000000c20b000000000c0050000006680060610000000 .black false false false false none), (⟨(4,6),(4,5),none⟩,ChessDefenseAdvance.packed 0x570000090a0000ac000c00000c20b000000000c0050000006680060610000000 .white false false false false none), (⟨(5,4),(4,5),none⟩,ChessDefenseAdvance.packed 0x570000090a0000ac000200000c00b000000000c0050000006680060610000000 .black false false false false none), (⟨(6,7),(5,7),none⟩,ChessDefenseAdvance.packed 0x507000090a0000ac000200000c00b000000000c0050000006680060610000000 .white false false false false none), (⟨(7,7),(6,5),none⟩,ChessDefenseAdvance.packed 0x7000090a0000ac050200000c00b000000000c0050000006680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss30 : Escape ⟨(6,5),(7,7),none⟩ := cold play30 (by decide)
private def mid31 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000080c0650000000630060601000000 .black false false false false none
private def end31 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0650000000680060601000000 .white false false false false none
private theorem play31 : Legal (g58.next ⟨(7,1),(7,2),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(7,1),(7,2),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid31) (q := end31) (a := (0,0)) (s := (7,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000000000c0650000000680060610000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000000000c0650000000680060610000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000005000c0650000000680060610000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000005000c0650000000680060610000000 .white false false false false none), (⟨(5,4),(6,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac720000000c00b000005000c0650000000680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss31 : Escape ⟨(7,1),(7,2),none⟩ := cold play31 (by decide)
private def mid32 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000600080c0050000000630060601000000 .black false false false false (some (7,2))
private def end32 := ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000600000c0050000000680060601000000 .white false false false false none
private theorem play32 : Legal (g58.next ⟨(7,1),(7,3),none⟩).pos ⟨(3,3),(5,1),none⟩ ∧ Played g58 2 ((g58.next ⟨(7,1),(7,3),none⟩).next ⟨(3,3),(5,1),none⟩) := by
  apply playedReply (p := mid32) (q := end32) (a := (0,0)) (s := (7,1)) (by decide) (ChessSafetyGraph.posEq_sound (by decide)) (by decide) (ChessSafetyGraph.posEq_sound (by decide))
  · exact ChessE5Line.matePath_sound (xs := [(⟨(6,0),(7,0),none⟩,ChessDefenseAdvance.packed 0x70000090a0c00ac050000000c20b000600000c0050000000680060610000000 .black false false false false none), (⟨(6,7),(7,6),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac050000000c20b000600000c0050000000680060610000000 .white false false false false none), (⟨(6,5),(5,3),none⟩,ChessDefenseAdvance.packed 0x97a0c00ac000000000c20b000605000c0050000000680060610000000 .black false false false false none), (⟨(7,6),(7,5),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000c20b000605000c0050000000680060610000000 .white false false false false none), (⟨(7,3),(6,4),none⟩,ChessDefenseAdvance.packed 0x90a0c00ac700000000620b000005000c0050000000680060610000000 .black false false false false none)]) (by decide +kernel)
  · decide +kernel
private theorem miss32 : Escape ⟨(7,1),(7,3),none⟩ := cold play32 (by decide)
def alternatives : List Move := [⟨(0,1),(0,2),none⟩, ⟨(0,1),(0,3),none⟩, ⟨(2,1),(2,2),none⟩, ⟨(2,1),(2,3),none⟩, ⟨(5,4),(2,7),none⟩, ⟨(5,4),(3,2),none⟩, ⟨(5,4),(3,4),none⟩, ⟨(5,4),(3,6),none⟩, ⟨(5,4),(4,3),none⟩, ⟨(5,4),(4,4),none⟩, ⟨(5,4),(5,2),none⟩, ⟨(5,4),(5,3),none⟩, ⟨(5,4),(5,5),none⟩, ⟨(5,4),(5,6),none⟩, ⟨(5,4),(5,7),none⟩, ⟨(5,4),(6,3),none⟩, ⟨(5,4),(6,4),none⟩, ⟨(5,4),(7,2),none⟩, ⟨(6,0),(5,0),none⟩, ⟨(6,0),(7,0),none⟩, ⟨(6,2),(4,1),none⟩, ⟨(6,2),(4,3),none⟩, ⟨(6,2),(5,0),none⟩, ⟨(6,2),(7,0),none⟩, ⟨(6,2),(7,4),none⟩, ⟨(6,5),(4,4),none⟩, ⟨(6,5),(4,6),none⟩, ⟨(6,5),(5,3),none⟩, ⟨(6,5),(5,7),none⟩, ⟨(6,5),(7,3),none⟩, ⟨(6,5),(7,7),none⟩, ⟨(7,1),(7,2),none⟩, ⟨(7,1),(7,3),none⟩]
theorem classify (m : Move) (hm : Legal g58.pos m) : m = checkOnE6 ∨ Escape m := by
  have ok : ChessSparseCandidates.allLegal g58.pos (fun x => (checkOnE6::alternatives).contains x) = true := by decide +kernel
  have mem := List.contains_iff_mem.mp ((ChessSparseCandidates.allLegal_spec ..).mp ok m hm)
  rcases List.mem_cons.mp mem with eq | other
  · exact .inl eq
  · right
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact miss0
    · exact miss1
    · exact miss2
    · exact miss3
    · exact miss4
    · exact miss5
    · exact miss6
    · exact miss7
    · exact miss8
    · exact miss9
    · exact miss10
    · exact miss11
    · exact miss12
    · exact miss13
    · exact miss14
    · exact miss15
    · exact miss16
    · exact miss17
    · exact miss18
    · exact miss19
    · exact miss20
    · exact miss21
    · exact miss22
    · exact miss23
    · exact miss24
    · exact miss25
    · exact miss26
    · exact miss27
    · exact miss28
    · exact miss29
    · exact miss30
    · exact miss31
    · exact miss32
private theorem advance : g58.next checkOnE6 = g59 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
theorem uniqueNext (m : Move) (hm : Legal g58.pos m) : AllowsClaimNext m ↔ m = checkOnE6 := by
  constructor
  · intro all
    rcases classify m hm with eq | ⟨b,hb,_,miss⟩
    · exact eq
    · exact (miss (all b hb)).elim
  · rintro rfl
    intro b hb
    rw [advance] at hb ⊢
    rw [onlyMove b hb,landing]
    exact .inl (by decide +kernel)
theorem countChoices : (checkOnE6::alternatives).Nodup ∧ (checkOnE6::alternatives).length = 34 := by decide
theorem forcedMateAfterKf1 : Guarantees .black (fun o => o = .blackWins) (g58.next ⟨(6,0),(5,0),none⟩) := by
  let g := g58.next ⟨(6,0),(5,0),none⟩
  let b : Move := ⟨(3,3),(3,0),none⟩
  have hb : Legal g.pos b := by decide
  have mat : Checkmate (g.next b).pos := by decide +kernel
  have can : CanMate g.pos := step_mate hb rfl ⟨_,.refl,mat⟩
  have few : ((g.pos::g.earlier).filter (similar g.pos (0,0) (5,0))).length < 5 := by decide +kernel
  have live := ChessGuardedLine.live_of hb (fun dead => dead can) (no_five few) (by decide)
  exact .move b live rfl hb (.ended (.inl ⟨mat,rfl⟩) rfl)
#print axioms uniqueNext
#print axioms forcedMateAfterKf1
#print axioms countChoices
end ChessTalKristiansen
