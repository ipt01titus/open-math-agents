import OMAReductions.R_wp_first_move_advantage_in_chess_R2
import ChessBlockBudget
import ChessClockRoot

/-! Audit of the Black half of R2. H2 is never assumed for the converse.
The rank proof below is the final section of @ipt01titus's accepted R2.H3
(blob 045688ba9a9f3835ec927790c7627c31feaa0818), wrapped and renamed.
The certification induction is specialized from R2.main. -/
namespace BlockCount
namespace ChessFiftyMoveRank
open OMA.S_wp_first_move_advantage_in_chess ChessKingsPersist
open _root_.BlockCount.ChessCaptureHistory (material)

def countdown (c turn : Color) (clock : Nat) : Nat :=
  max (100 - clock) (if turn = c then 0 else 1)

def value (p : Position) : Nat := (ChessFacingBudget.budget p - 3).toNat

def rank (c : Color) (g : Game) : Nat := 100 * value g.pos + countdown c g.pos.turn g.clock

theorem initial_bound (c : Color) : rank c initial ≤ 11800 := by
  change 100 * (ChessFacingBudget.budget initial.pos - 3).toNat + countdown c .white 0 ≤ _
  rw [ChessFacingBudget.budget_initial]
  cases c <;> decide

theorem decreases {c : Color} {g : Game} {m : Move}
    (mem : Valid g.pos) (hm : Legal g.pos m)
    (live : ¬ Dead (g.next m).pos) (pass : g.pos.turn = c → ¬ CanClaimDraw g) :
    rank c (g.next m) < rank c g := by
  have monotone : value (play g.pos m) ≤ value g.pos := by
    have := ChessFacingBudget.budget_le mem hm
    unfold value
    omega
  have flip : (g.next m).pos.turn = g.pos.turn.other := rfl
  have pos : (g.next m).pos = play g.pos m := rfl
  unfold rank countdown
  rw [flip, pos]
  by_cases reset : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none
  · have drop : value (play g.pos m) < value g.pos := by
      have nc : ¬ material ((g.next m).pos.board) ≤ 2 :=
        fun few => live (dead_of_material_le_two (next_valid mem hm) few)
      change ¬ material (play g.pos m).board ≤ 2 at nc
      have := ChessFacingBudget.material_le_budget (play g.pos m)
      have := ChessFacingBudget.reset_strict mem hm reset
      unfold value
      omega
    have hc : (g.next m).clock = 0 := by simp [Game.next, reset]
    rw [hc]
    by_cases turn : g.pos.turn = c
    · have small : g.clock < 100 := Nat.lt_of_not_ge (fun h => pass turn (.inr (.inl h)))
      simp only [turn, if_true]
      split <;> omega
    · simp only [if_neg turn]
      split <;> omega
  · have hc : (g.next m).clock = g.clock + 1 := by simp [Game.next, reset]
    rw [hc]
    by_cases turn : g.pos.turn = c
    · have small : (g.next m).clock < 100 :=
        Nat.lt_of_not_ge (fun h => pass turn (.inr (.inr ⟨m, hm, .inr h⟩)))
      rw [hc] at small
      simp only [if_pos turn]
      split <;> omega
    · have other : g.pos.turn.other = c := by
        cases t : g.pos.turn <;> cases c <;> simp_all [Color.other]
      simp only [other, if_true, if_neg turn]
      omega

end ChessFiftyMoveRank

theorem rank_cert : OMA.R_wp_first_move_advantage_in_chess_R2.H3 := by
  refine ⟨ChessKingsPersist.Valid, ChessFiftyMoveRank.rank, ChessKingsPersist.initial_valid,
    ChessFiftyMoveRank.initial_bound, ?_⟩
  intro c g m valid legal
  exact ⟨ChessKingsPersist.next_valid valid legal, ChessFiftyMoveRank.decreases valid legal⟩

end BlockCount

namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2
open ChessBoundedSearch ChessHorizonParity ChessClockAttack

theorem sufficient (h : H2) : Guarantees .black (nonloss .black) initial := by
  classical
  obtain ⟨B,startB,black⟩ := h
  obtain ⟨D,rank,initialD,initialRank,descend⟩ := BlockCount.rank_cert
  have certify (c : Color) (S : ℕ → Game → Prop)
      (step : ∀ n g, S (n+1) g →
        (Checkmate g.pos → g.pos.turn ≠ c) ∧
        ((∀ o, ¬ Ended g o) →
          if g.pos.turn = c then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
          else ∀ m, Legal g.pos m → S n (g.next m))) :
      ∀ n g, rank c g < n → D g.pos → S n g → Guarantees c (fun o => o ≠ winOf c.other) g := by
    have draw_ok : Outcome.draw ≠ winOf c.other := by cases c <;> simp [Color.other,winOf]
    intro n
    induction n with
    | zero => intro g less; omega
    | succ n ih =>
      intro g bound inside region
      obtain ⟨safe,transition⟩ := step n g region
      by_cases endgame : ∃ o, Ended g o
      · obtain ⟨o,finished⟩ := endgame
        apply Guarantees.ended finished
        rcases finished with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
        · have distinct := safe mate
          cases turn : g.pos.turn <;> cases c <;> simp_all [Color.other,winOf]
        · exact draw_ok
      have live : ∀ o, ¬ Ended g o := fun o done => endgame ⟨o,done⟩
      have continueMove (m : Move) (legal : Legal g.pos m) (nextRegion : S n (g.next m))
          (noClaim : g.pos.turn = c → ¬ CanClaimDraw g) :
          Guarantees c (fun o => o ≠ winOf c.other) (g.next m) := by
        by_cases dead : Dead (g.next m).pos
        · have noMate : ¬ Checkmate (g.next m).pos := fun mate => dead ⟨_,.refl,mate⟩
          exact Guarantees.ended (o := .draw)
            (Or.inr ⟨noMate,rfl,Or.inr (Or.inl dead)⟩) draw_ok
        · obtain ⟨nextD,lower⟩ := descend c g m inside legal
          have lt := lower dead noClaim
          exact ih _ (by omega) nextD nextRegion
      have moves := transition live
      by_cases turn : g.pos.turn = c
      · by_cases claim : CanClaimDraw g
        · exact Guarantees.claim live turn claim draw_ok
        · rw [if_pos turn] at moves
          obtain ⟨m,legal,nextRegion⟩ := moves.resolve_left claim
          exact Guarantees.move m live turn legal (continueMove m legal nextRegion (fun _ => claim))
      · rw [if_neg turn] at moves
        exact Guarantees.reply live turn (fun _ => draw_ok)
          (fun m legal => continueMove m legal (moves m legal) (fun own => (turn own).elim))
  exact certify .black B black 11801 initial (Nat.lt_succ_of_le (initialRank .black)) initialD startB

theorem of_held (h : Held .black 11801 initial) : H2 := by
  refine ⟨Held .black,h,?_⟩
  intro n g mem
  rw [Held] at mem
  refine ⟨mem.1,fun live => mem.2 ?_⟩
  have nm : ¬ Checkmate g.pos := fun mat => live _ (Or.inl ⟨mat,rfl⟩)
  have noDraw : ¬(Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun d => live .draw (Or.inr ⟨nm,rfl,d⟩)
  exact ⟨nm,fun st => noDraw (.inl st),fun rp => noDraw (.inr (.inr (.inl rp))),
    Nat.lt_of_not_ge (fun clk => noDraw (.inr (.inr (.inr clk))))⟩

theorem exact_nonloss : H2 ↔ Guarantees .black (nonloss .black) initial :=
  ⟨sufficient,fun h => of_held (necessary _ _ h)⟩

private theorem turn_even (n : Nat) (c : Color) : turnAfter (2*n) c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,turnAfter,turnAfter]
    cases c <;> exact ih

theorem exact_horizon : H2 ↔ Held .black 11800 initial := by
  have endpoint : turnAfter 11800 initial.pos.turn ≠ .black := by
    change turnAfter (2*5900) .white ≠ .black
    rw [turn_even]
    decide
  exact ⟨fun h => necessary _ _ (sufficient h),
    fun h => of_held ((skip_last _ _ _ endpoint).mpr h)⟩

theorem exact_attack : H2 ↔ ¬ Attack .black initial.pos 0 :=
  exact_nonloss.trans (ChessClockRoot.fresh .black initial.pos 0)

theorem exact_counterexample : ¬ H2 ↔ Guarantees .white (fun o => o = .whiteWins) initial := by
  classical
  rw [exact_attack,not_not]
  exact ⟨ChessClockRepetition.fresh_win .black initial.pos,
    fun h => ChessClockDefense.attack_of_forced_loss (c := .black) h⟩

#print axioms exact_nonloss
#print axioms exact_horizon
#print axioms exact_counterexample
end BlackH2
