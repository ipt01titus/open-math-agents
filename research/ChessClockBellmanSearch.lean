import ChessClockBellman
import ChessClockSearchTight

/-! One integer per board and side represents all 151 clock tests at a finite
search depth. The sharply bounded original problem is the zero-label test. -/
namespace ChessClockBellmanSearch
open OMA.S_wp_first_move_advantage_in_chess ChessClockBellman ChessClockAttack
open ChessClockThreshold ChessClockSearch ChessCompactSearch ChessPrunedSearch ChessMoveDecisions

/-- The initial optimistic label is zero on every board. Each layer checks one
more position of the finite attack tree. -/
def labels (c : Color) : Nat → Position → Nat
  | 0, _ => 0
  | n+1, p => update c (labels c n) p

private theorem is_true {b : Bool} (h : ¬ b = false) : b = true := by cases b <;> simp_all

/-- For every fuel and every clock 0..150 the scalar table is equivalent to the
Boolean minimax search that explicitly includes that clock in its state. -/
theorem cut (c : Color) (n : Nat) (p : Position) (k : Nat) (small : k ≤ 150) :
    labels c n p ≤ k ↔ test c n p k = false := by
  induction n generalizing p k with
  | zero => simp [labels,test]
  | succ n ih =>
    rw [labels,update]
    by_cases turn : p.turn = c
    · rw [if_pos turn]
      by_cases mat : Checkmate p
      · have tooHigh : ¬ 151 ≤ k := by omega
        simp [mat,test,turn,tooHigh]
      · rw [if_neg mat]
        by_cases empty : (moves p).isEmpty = true
        · have absent : ¬ ∃ m,Legal p m := by
            rintro ⟨m,hm⟩
            have mem := (mem_moves p m).mpr hm
            simp [List.isEmpty_iff.mp empty] at mem
          simp [empty,test,mat,turn,absent]
        · have has : ∃ m,Legal p m := by
            cases h : moves p with
            | nil => simp [h] at empty
            | cons m ms => exact ⟨m,(mem_moves _ _).mp (by simp [h])⟩
          have bad : test c (n+1) p k = true ↔ k < 100 ∧ ∀ m, Legal p m →
              nextClock p m k < 100 ∧ test c n (play p m) (nextClock p m k) = true := by
            simp only [test,if_pos turn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
              all_spec,List.all_eq_true,mem_moves,snapshot_eq,mat,false_or,has,and_true]
          rw [if_neg empty,best_iff,Bool.eq_false_iff,ne_eq,bad]
          simp only [mem_moves,defense_cost_iff]
          by_cases now : 100 ≤ k
          · have late : ¬ k < 100 := by omega
            simp [now,late]
          · simp only [now,false_or,show k < 100 by omega,true_and]
            constructor
            · rintro ⟨m,hm,h|h⟩ all
              · exact (Nat.not_le.mpr (all m hm).1) h
              · have no := (ih _ _ (next_bound p m (by omega : k < 150))).mp h
                have yes := (all m hm).2
                simp [no] at yes
            · intro no
              by_contra absent
              apply no
              intro m hm
              have low := Nat.lt_of_not_ge (fun h => absent ⟨m,hm,Or.inl h⟩)
              have loses : ¬ labels c n (play p m) ≤ nextClock p m k := fun h => absent ⟨m,hm,Or.inr h⟩
              exact ⟨low,is_true (fun good => loses ((ih _ _ (next_bound p m (by omega : k < 150))).mpr good))⟩
    · have bad : test c (n+1) p k = true ↔ k < 150 ∧
          ∃ m, Legal p m ∧ test c n (play p m) (nextClock p m k) = true := by
        simp only [test,if_neg turn,Bool.and_eq_true,decide_eq_true_eq,some_spec,List.any_eq_true,mem_moves,snapshot_eq]
      rw [if_neg turn,worst_iff,Bool.eq_false_iff,ne_eq,bad]
      simp only [mem_moves,attack_cost_iff]
      by_cases late : 150 ≤ k
      · have stop : ¬ k < 150 := by omega
        simp [late,stop]
      · have lim := Nat.lt_of_not_ge late
        simp only [late,false_or,lim,true_and]
        constructor
        · rintro all ⟨m,hm,yes⟩
          have no := (ih _ _ (next_bound p m lim)).mp (all m hm)
          simp [no] at yes
        · intro no m hm
          apply (ih _ _ (next_bound p m lim)).mpr
          exact Bool.eq_false_iff.mpr (fun yes => no ⟨m,hm,yes⟩)

/-- For every board, the independently established finite resource bound makes
the computed label's cut exact at the requested clock. -/
theorem exact_cut (c : Color) (p : Position) (k : Nat) (small : k ≤ 150) :
    labels c (ChessClockSearch.height p k + 1) p ≤ k ↔ lower c p ≤ k := by
  rw [cut c _ p k small,lower_spec small,ChessClockSearch.exact_at]
  exact Bool.eq_false_iff

/-- A board-only integer update suffices at the sharper 11,801-layer root bound. -/
theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    labels .white 11801 initial.pos = 0 ∧ labels .black 11801 initial.pos = 0 := by
  have w := cut .white 11801 initial.pos 0 (by decide)
  have b := cut .black 11801 initial.pos 0 (by decide)
  simpa using ChessClockSearchTight.root_iff.trans (and_congr w.symm b.symm)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem mate_controls : labels .black 1 (play ChessSearchControls.start.pos ChessSearchControls.matingMove) = 151 ∧
    labels .black 2 ChessSearchControls.start.pos = 150 := by decide

#print axioms cut
#print axioms exact_root
#print axioms mate_controls
end ChessClockBellmanSearch
