import ChessHistoryTrim
import ChessOrderProof

namespace ChessFiveKnightLoops
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable ChessOrderProof
open ChessHistoryTrim ChessHistorySignature
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def outward : List Move := [⟨(1,0),(0,2),none⟩, ⟨(1,0),(2,2),none⟩, ⟨(6,0),(5,2),none⟩, ⟨(6,0),(7,2),none⟩]
def replies : List Move := [⟨(1,7),(0,5),none⟩, ⟨(1,7),(2,5),none⟩, ⟨(6,7),(5,5),none⟩, ⟨(6,7),(7,5),none⟩]
def back (m : Move) : Move := ⟨m.dst,m.src,none⟩
def path (a b k : Move) := [k,back b,back a,b,a]
def actual (a b k : Move) := game (path a b k)
def representative (k : Move) : Game := ⟨(initial.next k).pos,5,[initial.pos,initial.pos]⟩

def legal : List Move → Bool
  | [] => true
  | m::ms => legal ms && decide (Legal (game ms).pos m)

theorem realPast {ms : List Move} (ok : legal ms = true) : PlayedPast (game ms) := by
  induction ms with
  | nil => exact fun _ h => by cases h
  | cons m ms ih =>
    obtain ⟨earlier,moveOK⟩ := Bool.and_eq_true_iff.mp ok
    exact (ih earlier).next (of_decide_eq_true moveOK)

def matchRoot : List Position → Bool
  | [p,q] => ChessSafetyGraph.posEq p initial.pos && ChessSafetyGraph.posEq q initial.pos
  | _ => false

private theorem roots {ps : List Position} (h : matchRoot ps = true) : ps = [initial.pos,initial.pos] := by
  match ps with
  | [p,q] =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [ChessSafetyGraph.posEq_sound a,ChessSafetyGraph.posEq_sound b]
  | [] | [_] | _::_::_::_ => contradiction

def test (a b k : Move) :=
  let g := actual a b k
  legal (path a b k) && ChessSafetyGraph.posEq g.pos (representative k).pos &&
    decide (g.clock = 5) && matchRoot (compact g).earlier

theorem sound {a b k} (h : test a b k = true) (c : Color) :
    ChessRestart.Safe c (actual a b k) ↔ ChessRestart.Safe c (representative k) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨legalOK,p⟩,clock⟩,past⟩ := h
  have eq : compact (actual a b k) = representative k :=
    ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound p) clock (roots past)
  exact (preserves _ (realPast legalOK) c).trans (eq ▸ Iff.rfl)

private theorem block00 : outward.all (test ⟨(1,0),(0,2),none⟩ ⟨(1,7),(0,5),none⟩) = true := by decide +kernel
private theorem block01 : outward.all (test ⟨(1,0),(0,2),none⟩ ⟨(1,7),(2,5),none⟩) = true := by decide +kernel
private theorem block02 : outward.all (test ⟨(1,0),(0,2),none⟩ ⟨(6,7),(5,5),none⟩) = true := by decide +kernel
private theorem block03 : outward.all (test ⟨(1,0),(0,2),none⟩ ⟨(6,7),(7,5),none⟩) = true := by decide +kernel
private theorem block10 : outward.all (test ⟨(1,0),(2,2),none⟩ ⟨(1,7),(0,5),none⟩) = true := by decide +kernel
private theorem block11 : outward.all (test ⟨(1,0),(2,2),none⟩ ⟨(1,7),(2,5),none⟩) = true := by decide +kernel
private theorem block12 : outward.all (test ⟨(1,0),(2,2),none⟩ ⟨(6,7),(5,5),none⟩) = true := by decide +kernel
private theorem block13 : outward.all (test ⟨(1,0),(2,2),none⟩ ⟨(6,7),(7,5),none⟩) = true := by decide +kernel
private theorem block20 : outward.all (test ⟨(6,0),(5,2),none⟩ ⟨(1,7),(0,5),none⟩) = true := by decide +kernel
private theorem block21 : outward.all (test ⟨(6,0),(5,2),none⟩ ⟨(1,7),(2,5),none⟩) = true := by decide +kernel
private theorem block22 : outward.all (test ⟨(6,0),(5,2),none⟩ ⟨(6,7),(5,5),none⟩) = true := by decide +kernel
private theorem block23 : outward.all (test ⟨(6,0),(5,2),none⟩ ⟨(6,7),(7,5),none⟩) = true := by decide +kernel
private theorem block30 : outward.all (test ⟨(6,0),(7,2),none⟩ ⟨(1,7),(0,5),none⟩) = true := by decide +kernel
private theorem block31 : outward.all (test ⟨(6,0),(7,2),none⟩ ⟨(1,7),(2,5),none⟩) = true := by decide +kernel
private theorem block32 : outward.all (test ⟨(6,0),(7,2),none⟩ ⟨(6,7),(5,5),none⟩) = true := by decide +kernel
private theorem block33 : outward.all (test ⟨(6,0),(7,2),none⟩ ⟨(6,7),(7,5),none⟩) = true := by decide +kernel

theorem all64 {a b k : Move} (aMem : a ∈ outward) (bMem : b ∈ replies) (kMem : k ∈ outward) (c : Color) :
    ChessRestart.Safe c (actual a b k) ↔ ChessRestart.Safe c (representative k) := by
  apply sound
  have ok : outward.all (test a b) = true := by
    simp only [outward,List.mem_cons,List.not_mem_nil,or_false] at aMem
    simp only [replies,List.mem_cons,List.not_mem_nil,or_false] at bMem
    rcases aMem with rfl | rfl | rfl | rfl <;> rcases bMem with rfl | rfl | rfl | rfl
    · exact block00
    · exact block01
    · exact block02
    · exact block03
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block20
    · exact block21
    · exact block22
    · exact block23
    · exact block30
    · exact block31
    · exact block32
    · exact block33
  exact List.all_eq_true.mp ok k kMem

#print axioms all64
end ChessFiveKnightLoops
