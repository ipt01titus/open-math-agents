import ChessSingleVisits

/-! A clock game with a fixed set of positions that a forcing strategy must avoid on its next move. -/
namespace ChessRepeatGuard
open OMA.S_wp_first_move_advantage_in_chess ChessFiniteHorizon
open ChessClockAttack (nextClock next_mono)

inductive Attack (B : Position → Prop) (c : Color) : Position → Nat → Prop where
  | mate {p k} (turn : p.turn = c) (mat : Checkmate p) : Attack B c p k
  | own {p k} (m : Move) (turn : p.turn ≠ c) (clk : k < 150) (hm : Legal p m)
      (clear : ¬ B (play p m)) (child : Attack B c (play p m) (nextClock p m k)) : Attack B c p k
  | reply {p k} (turn : p.turn = c) (haveMove : ∃ m, Legal p m) (clk : k < 100)
      (early : ∀ m, Legal p m → nextClock p m k < 100)
      (clear : ∀ m, Legal p m → ¬ B (play p m))
      (children : ∀ m, Legal p m → Attack B c (play p m) (nextClock p m k)) : Attack B c p k

variable {B : Position → Prop}

theorem Attack.mono {c p k} (a : Attack B c p k) : ∀ j ≤ k, Attack B c p j := by
  induction a with
  | mate t mat => exact fun _ _ => .mate t mat
  | own m t lim hm clear _ ih => exact fun _ le => .own m t (by omega) hm clear (ih _ (next_mono _ _ le))
  | reply t has lim soon clear _ ih =>
    exact fun _ le => .reply t has (by omega)
      (fun m hm => lt_of_le_of_lt (next_mono _ _ le) (soon m hm))
      clear (fun m hm => ih m hm _ (next_mono _ _ le))

theorem Attack.canMate {c p k} (a : Attack B c p k) : ¬ Dead p := by
  classical
  unfold Dead
  rw [not_not]
  induction a with
  | mate t mat => exact ⟨_,.refl,mat⟩
  | own m t lim hm clear _ ih =>
    obtain ⟨q,path,mat⟩ := ih
    exact ⟨q,path.head ⟨m,hm,rfl⟩,mat⟩
  | reply t has lim soon clear _ ih =>
    obtain ⟨m,hm⟩ := has
    obtain ⟨q,path,mat⟩ := ih m hm
    exact ⟨q,path.head ⟨m,hm,rfl⟩,mat⟩

noncomputable def credit (B : Position → Prop) (c : Color) (p : Position) : Nat := by
  classical
  exact Nat.findGreatest (Attack B c p) 150

theorem credit_le (c : Color) (p : Position) : credit B c p ≤ 150 := by
  classical
  exact Nat.findGreatest_le (P := Attack B c p) 150

theorem le_credit {c p k} (a : Attack B c p k) (under : k ≤ 150) : k ≤ credit B c p := by
  classical
  exact Nat.le_findGreatest under a

theorem at_credit {c p k} (a : Attack B c p k) : Attack B c p (credit B c p) := by
  classical
  exact Nat.findGreatest_spec (P := Attack B c p) (m := 0) (by decide : 0 ≤ 150) (a.mono 0 (Nat.zero_le _))

noncomputable def rank (B : Position → Prop) (c : Color) (p : Position) := 151 * (budget p).toNat + (150 - credit B c p)

theorem descent {c : Color} {p : Position} {m : Move} (hm : Legal p m)
    (under : credit B c p < 150) (child : Attack B c (play p m) (nextClock p m (credit B c p))) :
    rank B c (play p m) < rank B c p ∧ nextClock p m (credit B c p) ≤ credit B c (play p m) := by
  have maxNext : nextClock p m (credit B c p) ≤ 150 := by unfold nextClock; split <;> omega
  have more := le_credit child maxNext
  refine ⟨?_,more⟩
  have low := budget_nonnegative (play p m)
  have old := budget_nonnegative p
  have resource := budget_le hm
  have bound := credit_le (B := B) c p
  have nextBound := credit_le (B := B) c (play p m)
  unfold rank
  unfold nextClock at more
  split at more
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

private theorem forward {p q : Position} (h : Same p q) {c : Color} {k : Nat}
    (a : Attack B c p k) : Attack B c q k := by
  cases a with
  | mate turn mat => exact .mate (h.2.1.symm.trans turn) ((ChessClockSame.checkmate_iff h).mp mat)
  | own m turn clk legal clear sub =>
    refine .own m (fun t => turn (h.2.1.trans t)) clk ((ChessSameMoves.moves h m).1.mp legal) ?_ ?_
    · rwa [← ChessSameMoves.play_eq h m]
    rwa [← ChessSameMoves.play_eq h m, ← ChessClockSame.clock_eq h]
  | reply turn has clk early clear all =>
    refine .reply (h.2.1.symm.trans turn) ((exists_congr (fun m => (ChessSameMoves.moves h m).1)).mp has) clk ?_ ?_ ?_
    · intro m leg
      rw [← ChessClockSame.clock_eq h]
      exact early m ((ChessSameMoves.moves h m).1.mpr leg)
    · intro m leg
      rw [← ChessSameMoves.play_eq h m]
      exact clear m ((ChessSameMoves.moves h m).1.mpr leg)
    · intro m leg
      rw [← ChessSameMoves.play_eq h m, ← ChessClockSame.clock_eq h]
      exact all m ((ChessSameMoves.moves h m).1.mpr leg)

theorem attack_iff {p q : Position} {c : Color} {k : Nat} (h : Same p q) :
    Attack B c p k ↔ Attack B c q k := ⟨forward h,forward (⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,fun i => (h.2.2.2.2 i).symm⟩)⟩

theorem credit_eq {p q : Position} {c : Color} (h : Same p q) : credit B c p = credit B c q := by
  classical
  have pred : Attack B c p = Attack B c q := funext (fun _ => propext (attack_iff h))
  unfold credit
  rw [pred]

theorem rank_eq {p q : Position} {c : Color} (h : Same p q) : rank B c p = rank B c q := by
  have header : {p with enPassant := q.enPassant} = q := by
    obtain ⟨board,turn,short,long,_⟩ := h
    cases p; cases q; congr
  have budget : ChessFiniteHorizon.budget p = ChessFiniteHorizon.budget q := by
    calc ChessFiniteHorizon.budget p = ChessFiniteHorizon.budget {p with enPassant := q.enPassant} := rfl
         _ = _ := congrArg ChessFiniteHorizon.budget header
  rw [rank,rank,budget,credit_eq h]

#print axioms descent
#print axioms rank_eq
end ChessRepeatGuard
