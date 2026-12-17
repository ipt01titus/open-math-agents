import DualCount
import DualBook
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Count complete winning first-reply tables for the actual two-ply games.
    Near indexes the twelve first moves landing on White's third rank. -/
namespace ChessReplyRows
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessReturnTempo ChessRankSwap
open ChessCastleTrade ChessDualValue ChessRestart ChessSparseCandidates ChessMoveDecisions

set_option maxHeartbeats 45000000
set_option maxRecDepth 30000

abbrev Near := Fin 8 ⊕ Fin 4
abbrev Start := Near ⊕ Fin 8

def nearby : Near → Move
  | .inl f => single f
  | .inr i => wn.get ⟨i.val,i.isLt⟩

def step : Start → Move
  | .inl i => nearby i
  | .inr f => mv (doubleReply f)

def reply (j : Start) := mv (step j)

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

theorem counts : Fintype.card Near = 12 ∧ Fintype.card Start = 20 := by
  simp only [Near,Start,Fintype.card_sum,Fintype.card_fin]
  decide

theorem encode : (∀ i : Start, step i ∈ openings) ∧
    (∀ i j : Start, step i = step j → i = j) ∧
    (∀ u ∈ openings, ∃ i : Start, step i = u) := by decide +kernel

theorem firstLegal (i : Start) : Legal initial.pos (step i) :=
  (exactList_spec verified.1 _).mpr (encode.1 i)

theorem allFirst (u : Move) : Legal initial.pos u ↔ ∃ i, step i = u := by
  refine ⟨fun l => encode.2.2 u ((exactList_spec verified.1 _).mp l),?_⟩
  rintro ⟨i,rfl⟩
  exact firstLegal i

theorem allSecond (i : Start) (v : Move) : Legal (first (step i)) v ↔ ∃ j, reply j = v := by
  rw [numbers.2.2.2.2 _ (encode.1 i),List.mem_map]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨j,rfl⟩ := encode.2.2 u h
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨step j,encode.1 j,rfl⟩

theorem uniqueSecond (i j : Start) (h : reply i = reply j) : i = j :=
  encode.2.1 i j (by simpa only [reply,mv2] using congrArg mv h)

def game (i j : Start) := line (step i) (reply j)
def good (i j : Start) := BlackWins (game i j)

open scoped Classical
noncomputable def mark (i j : Start) : Nat := if good i j then 1 else 0
noncomputable def winsIn (i : Start) : Nat := ∑ j : Start, mark i j

theorem atMostOne (i j : Start) : mark i j ≤ 1 := by unfold mark; split <;> decide

theorem pairCap (f : Fin 8) (i : Near) :
    mark (.inl i) (.inr f) + mark (.inl (.inl f)) (.inl i) ≤ 1 := by
  have excl : good (.inl i) (.inr f) → ¬ good (.inl (.inl f)) (.inl i) := by
    intro w
    have h : BlackWins (fast f (nearby i)) := by
      simpa only [good,game,line,step,reply,mv2,fast] using w
    exact conflict (counter f (firstLegal (.inl i)) h)
  unfold mark
  split <;> split <;> first | decide | exact (excl (by assumption) (by assumption)).elim

theorem perRow (i : Start) : winsIn i ≤ 20 := by
  calc
    _ ≤ ∑ _j : Start, (1 : Nat) := Finset.sum_le_sum fun j _ => atMostOne i j
    _ = 20 := by simp [counts.2]

theorem upper : (∑ i : Near, winsIn (.inl i)) ≤ 144 := by
  have h : (∑ f : Fin 8, ∑ i : Near,
      (mark (.inl i) (.inr f) + mark (.inl (.inl f)) (.inl i))) ≤ 96 := by
    calc
      _ ≤ ∑ _f : Fin 8, ∑ _i : Near, (1 : Nat) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ => pairCap f i
      _ = 96 := by simp [counts.1]
  have r : (∑ k : Fin 4, ∑ j : Near, mark (.inl (.inr k)) (.inl j)) ≤ 48 := by
    calc
      _ ≤ ∑ _k : Fin 4, ∑ _j : Near, (1 : Nat) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => atMostOne _ _
      _ = 48 := by simp [counts.1]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm] at h
  unfold winsIn
  simp_rw [Fintype.sum_sum_type (fun j : Start => mark _ j)]
  rw [Finset.sum_add_distrib,Fintype.sum_sum_type (fun i : Near => ∑ j : Near, mark (.inl i) (.inl j))]
  omega

theorem someRow : ∃ i : Near, winsIn (.inl i) ≤ 12 := by
  have h : (∑ i : Near, winsIn (.inl i)) ≤ ∑ _ : Near, (12 : Nat) := by
    simpa [counts.1] using upper
  obtain ⟨i,_,le⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i,le⟩

#print axioms encode
#print axioms allFirst
#print axioms allSecond
#print axioms uniqueSecond
#print axioms pairCap
#print axioms upper
#print axioms someRow
end ChessReplyRows
