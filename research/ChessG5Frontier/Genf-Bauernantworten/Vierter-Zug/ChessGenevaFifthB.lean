import ChessGenevaFourthB
import ChessGenevaFifthCore
namespace ChessGenevaFifthB
open OMA.S_wp_first_move_advantage_in_chess ChessGenevaMaterial ChessGenevaFifthCore ChessSparseCandidates ChessMoveDecisions
set_option maxHeartbeats 220000000
set_option maxRecDepth 22000
def start := ChessGenevaFourthB.mid
def entries : List Entry := [
  ⟨⟨(6,7),(7,5),none⟩,(ChessDefenseAdvance.packed 0x90078ab9c2cac0ccb000000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x20078ab9c0cac0ccb000000000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(6,7),(5,5),none⟩,(ChessDefenseAdvance.packed 0x90078ab9c2cac0cc00b0000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x20078ab9c0cac0cc00b0000000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(3,7),(2,6),none⟩,(ChessDefenseAdvance.packed 0x9b070ab9c2cac8cc0000000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b070ab9c0cac8cc0000000000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(3,7),(1,5),none⟩,(ChessDefenseAdvance.packed 0x9b070ab9c2cac0cc0000008000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b070ab9c0cac0cc0000008000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(3,7),(0,4),none⟩,(ChessDefenseAdvance.packed 0x9b070ab9c2cac0cc0000000000000c0800060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b070ab9c0cac0cc0000000000000c0800060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(1,7),(2,5),none⟩,(ChessDefenseAdvance.packed 0x9b078a09c2cac0cc00000b0000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078a09c0cac0cc00000b0000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(1,7),(0,5),none⟩,(ChessDefenseAdvance.packed 0x9b078a09c2cac0cc0000000b00000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078a09c0cac0cc0000000b00000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(4,6),(5,7),none⟩,(ChessDefenseAdvance.packed 0x9ba78ab9c2c0c0cc0000000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2ba78ab9c0c0c0cc0000000000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(4,6),(5,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(6,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc00a0000000000c0000060000020000006660666635410453 .black true true true true none)⟩,
  ⟨⟨(4,6),(3,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc0000a00000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0c0c0cc0000a00000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(4,6),(6,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc000000000a000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0c0c0cc000000000a000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(4,6),(7,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc0000000000000c00a0060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0c0c0cc0000000000000c00a0060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(7,6),(7,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab902cac0ccc000000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab900cac0ccc000000000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(5,6),(5,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c20ac0cc00c0000000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c00ac0cc00c0000000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(3,6),(3,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2ca00cc0000c00000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0ca00cc0000c00000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(1,6),(1,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2cac00c000000c000000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0cac00c000000c000000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(0,6),(0,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2cac0c00000000c00000c0000060000000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0cac0c00000000c00000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(2,4),(2,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2cac0cc000000000000000000060c00000000006660666635410453 .white true true true true none),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0cac0cc000000000000000000060c00000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(7,6),(7,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab902cac0cc00000000c0000c0000060000000000006660666635410453 .white true true true true (some (7,5))),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab900cac0cc00000000c0000c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(5,6),(5,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c20ac0cc0000000000c00c0000060000000000006660666635410453 .white true true true true (some (5,5))),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c00ac0cc0000000000c00c0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(3,6),(3,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2ca00cc000000000000cc0000060000000000006660666635410453 .white true true true true (some (3,5))),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0ca00cc000000000000cc0000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(1,6),(1,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2cac00c0000000000000cc000060000000000006660666635410453 .white true true true true (some (1,5))),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0cac00c0000000000000cc000060000000000006660666635410453 .black true false true true none)⟩,
  ⟨⟨(0,6),(0,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2cac0c00000000000000c0c00060000000000006660666635410453 .white true true true true (some (0,5))),⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0cac0c00000000000000c0c00060000000000006660666635410453 .black true false true true none)⟩]
def bf : Move := ⟨(4,6),(5,5),none⟩
def bound (m : Move) : Int := if m = bf then 1 else 6
theorem cover : allLegal start (fun m => entries.any (fun e => decide (e.black = m))) = true := by decide +kernel
theorem tests : entries.all (test start bound) = true := by decide +kernel
theorem floorAfter (b : Move) (l : Legal start b) : ∃ w, Reaches (play start b) w (bound b) :=
  holds (entries := entries) cover tests b l
#print axioms floorAfter
def forkBoard := (ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000006660666635410453 .white true true true true none)
theorem bfEq : play start bf = forkBoard := ChessSafetyGraph.posEq_sound (by decide +kernel)
def counters : List Row := [
  ⟨⟨(6,6),(7,7),none⟩,(ChessDefenseAdvance.packed 0x2b078ab9c0c0c0cc00a0000000000c0000060000000000006660666635410453 .black true false true true none),⟨(5,5),(7,7),none⟩⟩,
  ⟨⟨(6,6),(6,7),none⟩,(ChessDefenseAdvance.packed 0x92078ab9c0c0c0cc00a0000000000c0000060000000000006660666635410453 .black true true true true none),⟨(7,7),(6,7),none⟩⟩,
  ⟨⟨(6,6),(5,7),none⟩,(ChessDefenseAdvance.packed 0x9b278ab9c0c0c0cc00a0000000000c0000060000000000006660666635410453 .black true true true true none),⟨(4,7),(5,7),none⟩⟩,
  ⟨⟨(6,6),(7,6),none⟩,(ChessDefenseAdvance.packed 0x9b078ab920c0c0cc00a0000000000c0000060000000000006660666635410453 .black true true true true none),⟨(7,7),(7,6),none⟩⟩,
  ⟨⟨(6,6),(5,6),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c020c0cc00a0000000000c0000060000000000006660666635410453 .black true true true true none),⟨(4,7),(5,6),none⟩⟩,
  ⟨⟨(6,6),(7,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc20a0000000000c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(7,5),none⟩⟩,
  ⟨⟨(6,6),(6,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc02a0000000000c0000060000000000006660666635410453 .black true true true true none),⟨(5,6),(6,5),none⟩⟩,
  ⟨⟨(6,6),(5,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc0020000000000c0000060000000000006660666635410453 .black true true true true none),⟨(6,7),(5,5),none⟩⟩,
  ⟨⟨(6,6),(6,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc00a0000002000c0000060000000000006660666635410453 .black true true true true none),⟨(5,5),(6,4),none⟩⟩,
  ⟨⟨(6,6),(6,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc00a0000000000c0002060000000000006660666635410453 .black true true true true none),⟨(5,5),(1,1),none⟩⟩,
  ⟨⟨(6,6),(6,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c0c0c0cc00a0000000000c0000060000020000006660666635410453 .black true true true true none),⟨(5,5),(1,1),none⟩⟩,
  ⟨⟨(6,0),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000500000006660666630410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(6,0),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000005000006660666630410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(6,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000006665666630410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,0),(0,5),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000400000c0000060000000000006660666635010453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,0),(1,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c4000060000000000006660666635010453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,0),(2,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060400000000006660666635010453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,0),(3,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000040006660666635010453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000006664666635010453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(4,0),(4,1),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000006661666635400453 .black false true false true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(4,0),(3,0),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000006660666635401453 .black false true false true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(1,0),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000005006660666635410403 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(1,0),(0,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000056660666635410403 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(4,3),(4,4),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000060c0000000000000000006660666635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(7,1),(7,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000600000000660666635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(6,1),(6,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000060000006060666635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,1),(5,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000006000006600666635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(3,1),(3,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000060006660066635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(2,1),(2,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000006006660606635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(1,1),(1,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000606660660635410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(0,1),(0,2),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060000000000066660666035410453 .black true true true true none),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(7,1),(7,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0060060000000000000660666635410453 .black true true true true (some (7,2))),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(6,1),(6,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0006060000000000006060666635410453 .black true true true true (some (6,2))),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(5,1),(5,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000660000000000006600666635410453 .black true true true true (some (5,2))),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(3,1),(3,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000066000000000006660066635410453 .black true true true true (some (3,2))),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(2,1),(2,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060600000000006660606635410453 .black true true true true (some (2,2))),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(1,1),(1,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060060000000006660660635410453 .black true true true true (some (1,2))),⟨(5,5),(6,6),none⟩⟩,
  ⟨⟨(0,1),(0,3),none⟩,(ChessDefenseAdvance.packed 0x9b078ab9c2c0c0cc00a0000000000c0000060006000000006660666035410453 .black true true true true (some (0,2))),⟨(5,5),(6,6),none⟩⟩]
theorem onlyDefence (b : Move) (l : Legal start b) :
    (¬ ∃ w, Reaches (play start b) w 6) ↔ b = bf := by
  constructor
  · intro no
    by_contra h
    obtain ⟨w, hw⟩ := floorAfter b l
    exact no ⟨w,by simpa [bound,h] using hw⟩
  · rintro rfl ⟨w,hw⟩
    rw [bfEq] at hw
    have cap : ∀ a, Legal forkBoard a → ∃ z, Legal (play forkBoard a) z ∧ score (play (play forkBoard a) z) ≤ 1 :=
      upper (rows := counters) (by decide +kernel) (by decide +kernel)
    obtain ⟨z,lz,small⟩ := cap w hw.1
    have big := hw.2 z lz
    omega
#print axioms onlyDefence
def qxh8 : Move := ⟨(6,6),(7,7),none⟩
theorem rookCapture (b : Move) (l : Legal start b) (other : b ≠ bf) :
    Reaches (play start b) qxh8 6 := by
  have targets : entries.all (fun e => decide (e.black = bf ∨ e.white = qxh8)) = true := by decide +kernel
  obtain ⟨e,he,hb⟩ := List.any_eq_true.mp ((allLegal_spec ..).mp cover b l)
  have eq := of_decide_eq_true hb
  subst b
  have choice := (of_decide_eq_true (List.all_eq_true.mp targets e he)).resolve_left other
  have ok := List.all_eq_true.mp tests e he
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [ChessSafetyGraph.posEq_sound ok.1.1.1, ← choice]
  have result := lower ok.1.1.2 (ChessSafetyGraph.posEq_sound ok.1.2) ok.2
  simpa [bound,other] using result
#print axioms rookCapture
end ChessGenevaFifthB
