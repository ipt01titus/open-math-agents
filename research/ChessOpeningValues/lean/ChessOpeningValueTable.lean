import ChessPawnRepairs
import ChessRepetitionClock

/-! Minimax for the first two plies, with a precise link to the game's full draw rules. -/
namespace ChessOpeningValueTable
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessPawnRepairs ChessPawnScores
abbrev Table := Opening → Opening → Nat
noncomputable def actual : Table := fun u v => points (cell u v)
def DrawTable (a : Table) := (∃ u, ∀ v, 1 ≤ a u v) ∧ (∀ u, ∃ v, a u v ≤ 1)

private theorem parentEnd {g : Game} {m : Move} (hm : Legal g.pos m) (short : g.earlier.length < 4)
    (clk : g.clock < 150) {o : Outcome} (h : Ended g o) (c : Color) : Safe c (g.next m) := by
  rcases h with ⟨mate,_⟩ | ⟨_,_,stale | dead | repeats | late⟩
  · exact (mate.2 ⟨m,hm⟩).elim
  · exact (stale.2 ⟨m,hm⟩).elim
  · have child := ((ChessBishopRetro.dead_iff _).mp dead).2 m hm
    exact ChessDrawSearch.goal_mono (ChessBishopRetro.dead_draw c (g := g.next m) child) (by rintro o rfl; exact draw_ok c)
  · obtain ⟨xs,sub,len,_⟩ := repeats
    have bound := sub.length_le
    simp only [List.length_cons] at bound
    omega
  · omega

private theorem ownChoice {g : Game} (c : Color) (t : g.pos.turn = c) (short : g.earlier.length < 4)
    (clk : g.clock < 150) (no : ¬CanClaimDraw g) (lm : ∃ m, Legal g.pos m) (h : Safe c g) :
    ∃ m, Legal g.pos m ∧ Safe c (g.next m) := by
  cases h with
  | ended fin _ => obtain ⟨m,hm⟩ := lm; exact ⟨m,hm,parentEnd hm short clk fin c⟩
  | claim _ _ can _ => exact (no can).elim
  | move m _ _ hm hc => exact ⟨m,hm,hc⟩
  | reply _ ne _ _ => exact (ne t).elim

private theorem everyReply {g : Game} (c : Color) (t : g.pos.turn ≠ c) (short : g.earlier.length < 4)
    (clk : g.clock < 150) (h : Safe c g) (m : Move) (l : Legal g.pos m) : Safe c (g.next m) := by
  cases h with
  | ended fin _ => exact parentEnd l short clk fin c
  | claim _ eq _ _ => exact (t eq).elim
  | move _ _ eq _ _ => exact (t eq).elim
  | reply _ _ _ all => exact all m l

private theorem scores (g : Game) : (1 ≤ points g ↔ Safe .white g) ∧ (points g ≤ 1 ↔ Safe .black g) := by
  classical
  have atleast : Safe .white g ∨ Safe .black g := by
    by_cases w : Safe .white g
    · exact .inl w
    · have h := (@ChessOutcomeDuality.win_iff .white g).mpr w
      exact .inr (ChessDrawSearch.goal_mono h (by rintro o rfl; simp [ChessBoundedSearch.nonloss,winOf,Color.other]))
  by_cases w : Safe .white g <;> by_cases b : Safe .black g <;> simp_all [points]

private theorem ready : ChessRepetitionClock.Ready initial := ChessRepetitionClock.fresh initial.pos
private theorem noClaim : ¬ CanClaimDraw initial := fun h => by have := ChessRepetitionClock.claim ready h; change 7 ≤ 0 at this; omega
private theorem firstClock (u : Opening) : (initial.next (whiteMove u)).clock ≤ 1 := by
  simp only [Game.next]; split <;> decide
private theorem firstNoClaim (u : Opening) : ¬ CanClaimDraw (initial.next (whiteMove u)) := by
  intro h
  have := ChessRepetitionClock.claim (ChessRepetitionClock.nextReady ready (legal u 0).1) h
  have := firstClock u
  omega

theorem exactRoot : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔ DrawTable actual := by
  constructor
  · rintro ⟨w,b⟩
    constructor
    · obtain ⟨m,l,h⟩ := ownChoice .white rfl (by decide) (by decide) noClaim ⟨_,(legal 0 0).1⟩ w
      obtain ⟨u,rfl⟩ := whiteCovered m l
      refine ⟨u,fun v => (scores _).1.mpr ?_⟩
      exact everyReply .white (by intro eq; cases eq) (by change 1 < 4; decide) (by have := firstClock u; omega) h _ (legal u v).2
    · intro u
      have h := everyReply .black (by intro eq; cases eq) (by decide) (by decide) b _ (legal u 0).1
      obtain ⟨m,l,child⟩ := ownChoice .black rfl (by change 1 < 4; decide) (by have := firstClock u; omega) (firstNoClaim u) ⟨_,(legal u 0).2⟩ h
      obtain ⟨v,rfl⟩ := blackCovered u m l
      exact ⟨v,(scores _).2.mpr child⟩
  · rintro ⟨⟨u,white⟩,black⟩
    constructor
    · apply pick (m := whiteMove u) rfl (legal u 0).1
      apply face (m := blackMove 0) (by intro h; cases h) (legal u 0).2
      intro m l
      obtain ⟨v,rfl⟩ := blackCovered u m l
      exact (scores _).1.mp (white v)
    · apply face (m := whiteMove 0) (by intro h; cases h) (legal 0 0).1
      intro m l
      obtain ⟨a,rfl⟩ := whiteCovered m l
      obtain ⟨v,hv⟩ := black a
      exact pick rfl (legal a v).2 ((scores _).2.mp hv)

#print axioms exactRoot
end ChessOpeningValueTable
