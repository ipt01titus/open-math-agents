import ChessFacingRoot

/-! Equivalence of the separate finite-region problems to the executable finite safety tests. -/
namespace ChessFiniteRegions
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessPawnRoomEndgameSearch ChessIrreversible

/-- At the leaf no assertion about more distant play is required. -/
def RegionAt (c : Color) (fuel : Nat) (start : Game) : Prop :=
  ∃ S : Nat → Game → Prop, S fuel start ∧ ∀ n g, S (n+1) g →
    (Checkmate g.pos → g.pos.turn ≠ c) ∧ ((∀ o, ¬ Ended g o) →
      if g.pos.turn = c then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
      else ∀ m, Legal g.pos m → S n (g.next m))

private theorem live_not_dead_active {g : Game} (live : ∀ o, ¬ Ended g o) : Active g := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (.inl ⟨h,rfl⟩)
  have noDraw : ¬ (Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun h => live .draw (.inr ⟨nm,rfl,h⟩)
  exact ⟨nm,fun h => noDraw (.inl h),fun h => noDraw (.inr (.inr (.inl h))),
    Nat.lt_of_not_ge (fun h => noDraw (.inr (.inr (.inr h))))⟩

private theorem live_of_active {g : Game} (a : Active g) (d : ¬ Dead g.pos) :
    ∀ o, ¬ Ended g o := by
  intro o h
  rcases h with ⟨mat,_⟩ | ⟨_,_,st|dead|five|time⟩
  · exact a.1 mat
  · exact a.2.1 st
  · exact d dead
  · exact a.2.2.1 five
  · exact (Nat.not_le.mpr a.2.2.2) time

theorem finite_region_iff (c : Color) (fuel : Nat) (start : Game) :
    RegionAt c fuel start ↔ Held c fuel start := by
  constructor
  · rintro ⟨S,root,step⟩
    have sound (n : Nat) (g : Game) (inside : S n g) : Held c n g := by
      induction n generalizing g with
      | zero => trivial
      | succ n ih =>
        by_cases dead : Dead g.pos
        · exact dead_held c _ dead
        obtain ⟨safe,cont⟩ := step n g inside
        refine ⟨safe,fun a => ?_⟩
        have moves := cont (live_of_active a dead)
        by_cases t : g.pos.turn = c
        · rw [if_pos t] at moves ⊢
          rcases moves with claim | ⟨m,hm,next⟩
          · exact .inl claim
          · exact .inr ⟨m,hm,ih _ next⟩
        · rw [if_neg t] at moves ⊢
          exact fun m hm => ih _ (moves m hm)
    exact sound _ _ root
  · intro held
    refine ⟨Held c, held, fun _ _ h => ⟨h.1,fun live => h.2 (live_not_dead_active live)⟩⟩

theorem finite_test (c : Color) (n : Nat) (g : Game) (past : Past g) :
    RegionAt c n g ↔ evaluate c n g = true := by
  rw [finite_region_iff, evaluate_eq _ _ _ past, ChessPrunedSearch.solve_eq,
    ChessCompactSearch.search_spec _ _ _ past]

/-- These two conjuncts are definitionally the first and second hypotheses of reduction R2. -/
theorem finite_obligations : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    RegionAt .white 11801 initial ∧ RegionAt .black 11801 initial := by
  rw [finite_region_iff, finite_region_iff, ChessFacingRoot.reduced_root]
  apply and_congr_right
  intro _
  apply Iff.symm
  apply ChessHorizonParity.skip_last
  change ChessHorizonParity.turnAfter (2*5900) .white ≠ .black
  rw [ChessClaimRoot.even_turn]
  decide

#print axioms finite_region_iff
#print axioms finite_test
#print axioms finite_obligations
end ChessFiniteRegions
