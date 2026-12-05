import ChessRepeatValue
import ChessClockSearch

namespace ChessCyclePruned
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessPrunedSearch ChessCompactSearch
open ChessClockAttack (nextClock next_mono)
open ChessRepeatGuard ChessFiniteHorizon

/-- Fail a branch of the mating attack on the first return to an ancestor or entry into a forbidden board. -/
def test (blocked : Position → Bool) (c : Color) : Nat → List Position → Position → Nat → Bool
  | 0, _, _, _ => false
  | n+1, old, p, k =>
    let next := fun m =>
      let q := snapshot (play p m)
      !blocked q && !((p :: old).any (fun r => decide (Same q r))) &&
        test blocked c n (p :: old) q (nextClock p m k)
    if p.turn = c then
      decide (Checkmate p) || (decide (k < 100) && decide (∃ m, Legal p m) &&
        allMoves p (fun m => decide (nextClock p m k < 100) && next m))
    else decide (k < 150) && someMove p next

private def Child (blocked : Position → Bool) (c : Color) (n : Nat) (old : List Position)
    (p : Position) (k : Nat) (m : Move) :=
  blocked (play p m) = false ∧ (∀ r ∈ p :: old, ¬ Same (play p m) r) ∧
    test blocked c n (p::old) (play p m) (nextClock p m k) = true

private theorem defender {b c n old p k} (t : p.turn = c) :
    test b c (n+1) old p k = true ↔ Checkmate p ∨ ((k < 100 ∧ ∃ m, Legal p m) ∧
      ∀ m, Legal p m → nextClock p m k < 100 ∧ Child b c n old p k m) := by
  simp [test,Child,t,all_spec,mem_moves,snapshot_eq,and_assoc]

private theorem attacker {b c n old p k} (t : p.turn ≠ c) :
    test b c (n+1) old p k = true ↔ k < 150 ∧ ∃ m, Legal p m ∧ Child b c n old p k m := by
  simp [test,Child,t,some_spec,mem_moves,snapshot_eq,and_assoc]

theorem sound {b c n old p k} (yes : test b c n old p k = true) :
    Attack (fun q => b q = true) c p k := by
  induction n generalizing p k old with
  | zero => contradiction
  | succ n ih =>
    by_cases turn : p.turn = c
    · rcases (defender turn).mp yes with mate | ⟨⟨lim,has⟩,all⟩
      · exact .mate turn mate
      · exact .reply turn has lim (fun m hm => (all m hm).1)
          (fun m hm => by simp [(all m hm).2.1]) (fun m hm => ih (all m hm).2.2.2)
    · obtain ⟨lim,m,hm,choice⟩ := (attacker turn).mp yes
      exact .own m turn lim hm (by simp [choice.1]) (ih choice.2.2)

private theorem falls {p k m} (hm : Legal p m) (lim : k < 150) :
    ChessClockSearch.height (play p m) (nextClock p m k) < ChessClockSearch.height p k := by
  have monotone := budget_le hm
  have low := budget_nonnegative (play p m)
  unfold ChessClockSearch.height nextClock
  split
  · rename_i reset
    have := reset_strict hm reset
    omega
  · omega

theorem complete {b : Position → Bool} {c n old p k}
    (a : Attack (fun q => b q = true) c p k) (fits : k ≤ credit (fun q => b q = true) c p)
    (past : ∀ q ∈ old, rank (fun u => b u = true) c p < rank (fun u => b u = true) c q)
    (fuel : ChessClockSearch.height p k < n) : test b c n old p k = true := by
  induction n generalizing p k old with
  | zero => omega
  | succ n ih =>
    let B := fun q => b q = true
    have step {m : Move} (hm : Legal p m) (lim : credit B c p < 150)
        (clear : ¬ B (play p m)) (next : Attack B c (play p m) (nextClock p m (credit B c p))) :
        Child b c n old p k m := by
      obtain ⟨lower,nextLimit⟩ := descent hm lim next
      have higher : ∀ r ∈ p :: old, rank B c (play p m) < rank B c r := by
        intro r mem
        rcases List.mem_cons.mp mem with rfl | earlier
        · exact lower
        · exact lt_trans lower (past r earlier)
      have clock := next_mono p m fits
      refine ⟨Bool.eq_false_iff.mpr clear,fun r h eq => (Nat.ne_of_lt (higher r h)) (rank_eq eq),?_⟩
      exact ih (next.mono _ clock) (clock.trans nextLimit) higher
        (Nat.lt_of_lt_of_le (falls hm (lt_of_le_of_lt fits lim)) (Nat.le_of_lt_succ fuel))
    cases at_credit a with
    | mate turn mat => exact (defender turn).mpr (.inl mat)
    | own m turn lim hm clear next =>
      exact (attacker turn).mpr ⟨lt_of_le_of_lt fits lim,m,hm,step hm lim clear next⟩
    | reply turn has lim early clear children =>
      apply (defender turn).mpr
      exact .inr ⟨⟨lt_of_le_of_lt fits lim,has⟩,fun m hm =>
        ⟨lt_of_le_of_lt (next_mono p m fits) (early m hm),
          step hm (lt_trans lim (by decide : 100 < 150)) (clear m hm) (children m hm)⟩⟩

theorem exact_at (b : Position → Bool) (c : Color) (p : Position) (k : Nat) :
    Attack (fun q => b q = true) c p k ↔ test b c (ChessClockSearch.height p k + 1) [] p k = true := by
  refine ⟨fun a => ?_,sound⟩
  by_cases small : k ≤ 150
  · exact complete a (le_credit a small) (by simp) (by omega)
  · cases a with
    | mate t mate => exact (defender t).mpr (.inl mate)
    | own _ _ limit _ _ _ => omega
    | reply _ _ limit _ _ _ => omega

def root (c : Color) := test (fun _ => false) c 21751 [] initial.pos 0

theorem root_iff (c : Color) : ChessRestart.Safe c initial ↔ root c = false := by
  let B := fun _ : Position => false = true
  have e := ChessRepeatValue.outcome (B := B) c initial
    (by intro p _ _ _; change 0 ≤ 1; decide)
    (by intro p h; exact (Bool.noConfusion h))
    (by intro p h; exact (Bool.noConfusion h)) (by decide)
  have height : ChessClockSearch.height initial.pos 0 = 21750 := by
    rw [ChessClockSearch.height,budget_initial]; decide
  rw [e,exact_at (fun _ => false)]
  change (¬ test (fun _ => false) c (ChessClockSearch.height initial.pos 0 + 1) [] initial.pos 0 = true) ↔ root c = false
  rw [height]
  unfold root
  cases test (fun _ => false) c 21751 [] initial.pos 0 <;> decide

#print axioms exact_at
#print axioms root_iff
end ChessCyclePruned
