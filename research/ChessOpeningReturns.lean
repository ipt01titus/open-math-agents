import ChessDefenseAdvance
import ChessSafetyGraph
import ChessFifthMoveBranches

/-! Classify the 400 legal opening pairs according to whether the original
position can ever recur. The sixteen positive pairs have explicit legal
two-ply returns. Pawn-weight descent rules out every later return otherwise. -/
namespace ChessOpeningReturns
open OMA.S_wp_first_move_advantage_in_chess ChessBlackOpeningPolicy ChessExecutable ChessMoveDecisions
open ChessIrreversible ChessReachableHistory
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def flip (s : Square) : Square := (s.1,⟨7-s.2.val,by omega⟩)
def answer (j : Fin 20) : Move := ⟨flip (opener j).src,flip (opener j).dst,none⟩
def back (m : Move) : Move := ⟨m.dst,m.src,none⟩
def first (i : Fin 20) := play initial.pos (opener i)
def pair (i j : Fin 20) := play (first i) (answer j)
def blackMoves := (List.finRange 20).map answer

theorem indexed (i j : Fin 20) : Legal initial.pos (opener i) ∧ Legal (first i) (answer j) := by
  have ok : ∀ i j : Fin 20, Legal initial.pos (opener i) ∧ Legal (first i) (answer j) := by decide +kernel
  exact ok i j

theorem black_complete {i : Fin 20} {m : Move} (hm : Legal (first i) m) : ∃ j, m = answer j := by
  have ok : ∀ i : Fin 20, ChessSparseCandidates.allLegal (first i) (fun m => decide (m ∈ blackMoves)) = true := by decide +kernel
  have mem := ChessFifthMoveBranches.covers (ok i) hm
  obtain ⟨j,_,hj⟩ := List.mem_map.mp mem
  exact ⟨j,hj.symm⟩

theorem every_pair {a b : Move} (ha : Legal initial.pos a) (hb : Legal (play initial.pos a) b) :
    ∃ i j, a = opener i ∧ b = answer j := by
  obtain ⟨i,rfl⟩ := every_opener ha
  obtain ⟨j,rfl⟩ := black_complete (i := i) hb
  exact ⟨i,j,rfl,rfl⟩

theorem distinct : ((List.finRange 20).map opener).Nodup ∧ blackMoves.Nodup := by decide

private theorem quiet_test : ∀ i j : Fin 20, 16 ≤ i.val → 16 ≤ j.val →
    Legal (pair i j) (back (opener i)) ∧
    Legal (play (pair i j) (back (opener i))) (back (answer j)) ∧
    ChessSafetyGraph.posEq (play (play (pair i j) (back (opener i))) (back (answer j))) initial.pos = true := by
  decide +kernel

theorem restore {i j : Fin 20} (wi : 16 ≤ i.val) (bj : 16 ≤ j.val) :
    Legal (pair i j) (back (opener i)) ∧
    Legal (play (pair i j) (back (opener i))) (back (answer j)) ∧
    play (play (pair i j) (back (opener i))) (back (answer j)) = initial.pos := by
  obtain ⟨a,b,c⟩ := quiet_test i j wi bj
  exact ⟨a,b,ChessSafetyGraph.posEq_sound c⟩

theorem return_iff (i j : Fin 20) : Reach (pair i j) initial.pos ↔ 16 ≤ i.val ∧ 16 ≤ j.val := by
  obtain ⟨legal₁,legal₂⟩ := indexed i j
  constructor
  · intro path
    constructor
    · by_contra! pawn
      have white : ∀ k : Fin 20, k.val < 16 →
          initial.pos.board (opener k).src = some ⟨.white,.pawn⟩ := by decide
      have strict := pawn_weight_strict legal₁ (white i pawn)
      have noninc := pawn_weight_le legal₂ .white
      have future := along_path path .white
      change pawnWeight .white (first i) < _ at strict
      change pawnWeight .white (pair i j) ≤ _ at noninc
      omega
    · by_contra! pawn
      have black : ∀ k l : Fin 20, l.val < 16 →
          (first k).board (answer l).src = some ⟨.black,.pawn⟩ := by decide +kernel
      have strict := pawn_weight_strict legal₂ (black i j pawn)
      have noninc := pawn_weight_le legal₁ .black
      have future := along_path path .black
      change pawnWeight .black (pair i j) < _ at strict
      change pawnWeight .black (first i) ≤ _ at noninc
      omega
  · rintro ⟨wi,bj⟩
    obtain ⟨a,b,eq⟩ := restore wi bj
    exact (Relation.ReflTransGen.single (r := Next) ⟨_,a,rfl⟩).tail ⟨_,b,eq⟩

def pairs := (List.finRange 20).flatMap fun i => (List.finRange 20).map fun j => (i,j)
theorem census : pairs.Nodup ∧ pairs.length = 400 ∧
    (pairs.filter (fun ij => decide (16 ≤ ij.1.val ∧ 16 ≤ ij.2.val))).length = 16 ∧
    (pairs.filter (fun ij => decide (ij.1.val < 16 ∨ ij.2.val < 16))).length = 384 := by decide
#print axioms return_iff
#print axioms every_pair
#print axioms census
end ChessOpeningReturns
