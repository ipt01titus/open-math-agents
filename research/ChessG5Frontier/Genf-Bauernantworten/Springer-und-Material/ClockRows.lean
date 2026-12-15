import Rochaderecht

/-! Initial-position classification with a shifted halfmove clock. -/
namespace ChessClockRows
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions

set_option maxHeartbeats 130000000
set_option maxRecDepth 24000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

def wp : List Move := (List.finRange 8).flatMap fun f =>
  [⟨(f,1),(f,2),none⟩,⟨(f,1),(f,3),none⟩]
def bp : List Move := (List.finRange 8).flatMap fun f =>
  [⟨(f,6),(f,5),none⟩,⟨(f,6),(f,4),none⟩]
def wn : List Move := [
  ⟨(1,0),(0,2),none⟩,⟨(1,0),(2,2),none⟩,⟨(6,0),(5,2),none⟩,⟨(6,0),(7,2),none⟩]
def bn : List Move := [
  ⟨(1,7),(0,5),none⟩,⟨(1,7),(2,5),none⟩,⟨(6,7),(5,5),none⟩,⟨(6,7),(7,5),none⟩]

def first (u : Move) := play initial.pos u
def cell (u v : Move) := play (first u) v
def wWait : Move := ⟨(1,0),(0,2),none⟩
def bWait : Move := ⟨(1,7),(0,5),none⟩

def rowCheck (u : Move) : Bool :=
  exactList (first u) (bp ++ bn) &&
  bp.all (fun v => decide (nextClock (first u) v 0 = 0)) &&
  bn.all (fun v => decide (nextClock (first u) v 0 = 1 ∧
    Legal (cell u v) (⟨u.dst,u.src,none⟩ : Move) ∧
    nextClock (cell u v) (⟨u.dst,u.src,none⟩ : Move) 0 = 1))

theorem verified : exactList initial.pos (wp ++ wn) = true ∧
    wp.all (fun u => decide (nextClock initial.pos u 0 = 0)) = true ∧
    wn.all (fun u => decide (nextClock initial.pos u 0 = 1)) = true ∧
    wn.all rowCheck = true ∧
    wp.length = 16 ∧ wn.length = 4 ∧ bp.length = 16 ∧ bn.length = 4 ∧
    (wp ++ wn).Nodup ∧ (bp ++ bn).Nodup := by decide +kernel

theorem white (u : Move) : Legal initial.pos u ↔ u ∈ wp ∨ u ∈ wn :=
  (exactList_spec verified.1 u).trans List.mem_append

theorem black {u : Move} (a : u ∈ wn) (v : Move) :
    Legal (first u) v ↔ v ∈ bp ∨ v ∈ bn := by
  have ok := List.all_eq_true.mp verified.2.2.2.1 u a
  have ex := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact (exactList_spec ex v).trans List.mem_append

private theorem zero {p : Position} {m : Move} (h : nextClock p m 0 = 0) (k) :
    nextClock p m k = 0 := by unfold nextClock at *; split <;> simp_all
private theorem quiet {p : Position} {m : Move} (h : nextClock p m 0 = 1) (k) :
    nextClock p m k = k+1 := by unfold nextClock at *; split <;> simp_all

theorem wpClock {u : Move} (a : u ∈ wp) (k) : nextClock initial.pos u k = 0 :=
  zero (of_decide_eq_true (List.all_eq_true.mp verified.2.1 u a)) k

theorem wnClock {u : Move} (a : u ∈ wn) (k) : nextClock initial.pos u k = k+1 :=
  quiet (of_decide_eq_true (List.all_eq_true.mp verified.2.2.1 u a)) k

theorem bpClock {u v : Move} (a : u ∈ wn) (b : v ∈ bp) (k) :
    nextClock (first u) v k = 0 := by
  have ok := List.all_eq_true.mp verified.2.2.2.1 u a
  have q := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact zero (of_decide_eq_true (List.all_eq_true.mp q v b)) k

theorem bnClock {u v : Move} (a : u ∈ wn) (b : v ∈ bn) (k) :
    nextClock (first u) v k = k+1 ∧
    Legal (cell u v) (⟨u.dst,u.src,none⟩ : Move) ∧
    nextClock (cell u v) (⟨u.dst,u.src,none⟩ : Move) k = k+1 := by
  have ok := List.all_eq_true.mp verified.2.2.2.1 u a
  obtain ⟨_,q⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v1,l,v2⟩ := of_decide_eq_true (List.all_eq_true.mp q v b)
  exact ⟨quiet v1 k,l,quiet v2 k⟩

theorem waiting : wWait ∈ wn ∧ bWait ∈ bn := by decide
#print axioms verified
#print axioms bnClock
end ChessClockRows
