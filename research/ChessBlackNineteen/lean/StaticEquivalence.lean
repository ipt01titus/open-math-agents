import StaticThreshold
import Irreversible
import ForgetHistory

/-! This proves the equivalence to the original bounded H2, conditional
    ONLY on the accepted sibling R2.H3. That sibling is already proved in
    upstream proofs/wp-first-move-advantage-in-chess.R2.H3.lean.
    The standalone copy does not re-prove its 53 kB rank argument. -/
namespace ChessStaticThreshold
open ChessB7Rules

def H3 : Prop := ∃ D : Position → Prop, ∃ rank : Color → Game → Nat,
    D initial.pos ∧ (∀ c, rank c initial ≤ 11800) ∧
    ∀ c g m, D g.pos → Legal g.pos m →
      D (g.next m).pos ∧ (¬ Dead (g.next m).pos →
        (g.pos.turn = c → ¬ CanClaimDraw g) → rank c (g.next m) < rank c g)

def goal (o : Outcome) : Prop := o ≠ .whiteWins
abbrev Nonloss (g : Game) := Guarantees .black goal g

-- Black's part of the proof of the accepted R2, independent of White's H1.
theorem guarantee_of_H2 (bounds : H3) (region : H2) : Nonloss initial := by
  classical
  obtain ⟨D,rank,start,initialRank,descend⟩ := bounds
  obtain ⟨S,root,step⟩ := region
  have certify (n : Nat) (g : Game) (less : rank .black g < n) (inside : D g.pos)
      (mem : S n g) : Nonloss g := by
    induction n generalizing g with
    | zero => omega
    | succ n ih =>
      obtain ⟨safe,transition⟩ := step n g mem
      by_cases endgame : ∃ o, Ended g o
      · obtain ⟨o,finished⟩ := endgame
        apply Guarantees.ended finished
        rcases finished with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
        · have distinct := safe mate
          cases ht : g.pos.turn <;> simp_all [Color.other,winOf,goal]
        · intro h; cases h
      have live : ∀ o, ¬ Ended g o := fun o done => endgame ⟨o,done⟩
      have go (m : Move) (legal : Legal g.pos m) (nextRegion : S n (g.next m))
          (noClaim : g.pos.turn = .black → ¬ CanClaimDraw g) : Nonloss (g.next m) := by
        by_cases dead : Dead (g.next m).pos
        · have noMate : ¬ Checkmate (g.next m).pos := fun mate => dead ⟨_,.refl _,mate⟩
          apply Guarantees.ended (o := .draw) (Or.inr ⟨noMate,rfl,Or.inr (Or.inl dead)⟩)
          intro h; cases h
        · obtain ⟨nextD,lower⟩ := descend .black g m inside legal
          have lt := lower dead noClaim
          exact ih _ (by omega) nextD nextRegion
      have moves := transition live
      by_cases turn : g.pos.turn = .black
      · by_cases claim : CanClaimDraw g
        · exact Guarantees.claim live turn claim (by intro h; cases h)
        · rw [if_pos turn] at moves
          obtain ⟨m,legal,nextRegion⟩ := moves.resolve_left claim
          exact Guarantees.move m live turn legal (go m legal nextRegion (fun _ => claim))
      · rw [if_neg turn] at moves
        exact Guarantees.reply live turn (fun _ h => by cases h)
          (fun m legal => go m legal (moves m legal) (fun own => (turn own).elim))
  exact certify 11801 initial (Nat.lt_succ_of_le (initialRank .black)) start root

-- A genuine guarantee is a single region that works at EVERY horizon.
theorem guarantee_step (g : Game) (h : Nonloss g) :
    (Checkmate g.pos → g.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended g o) → if g.pos.turn = .black then
      CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ Nonloss (g.next m)
    else ∀ m, Legal g.pos m → Nonloss (g.next m)) := by
  have notMate (live : ∀ o, ¬ Ended g o) : NotLost g.pos := by
    intro mate turn
    exact live .whiteWins (.inl ⟨mate,by simp [turn,Color.other,winOf]⟩)
  cases h with
  | ended done ok =>
    refine ⟨?_,fun live => (live _ done).elim⟩
    intro mate turn
    rcases done with ⟨_,win⟩ | ⟨noMate,_,_⟩
    · exact ok (by simpa [turn,Color.other,winOf] using win)
    · exact noMate mate
  | claim live turn claim _ => exact ⟨notMate live,fun _ => by rw [if_pos turn]; exact .inl claim⟩
  | move m live turn legal child => exact ⟨notMate live,fun _ => by rw [if_pos turn]; exact .inr ⟨m,legal,child⟩⟩
  | reply live turn _ all => exact ⟨notMate live,fun _ => by rw [if_neg turn]; exact all⟩

-- All-length history-free safety, not just safety at one chosen depth.
theorem safe_of_guarantee (h : Nonloss initial) : Safe initial.pos 0 := by
  obtain ⟨B,desc⟩ := board_descent
  intro n
  have playS (k : Nat) (g : Game) (good : (fun (_ : Nat) (g : Game) => Nonloss g) (k+1) g) :
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) → if g.pos.turn = .black then
        CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ (fun (_ : Nat) (g : Game) => Nonloss g) k (g.next m)
      else ∀ m, Legal g.pos m → (fun (_ : Nat) (g : Game) => Nonloss g) k (g.next m)) := guarantee_step g good
  exact forget_history SafeN safeN_zero safeN_step B desc (fun (_ : Nat) (g : Game) => Nonloss g) playS
    n n initial (Nat.le_refl _) h List.Pairwise.nil (by simp [initial])

theorem exact_H2 (bounds : H3) : H2 ↔ ∃ T : Position → Nat, Label T ∧ T initial.pos = 0 := by
  constructor
  · intro h
    have ok := safe_of_guarantee (guarantee_of_H2 bounds h)
    obtain ⟨T,cert,root⟩ := (all_depths_iff initial.pos 0 (by decide)).mp ok
    exact ⟨T,cert,Nat.eq_zero_of_le_zero root⟩
  · rintro ⟨T,cert,root⟩
    exact sufficient T cert root

#print axioms guarantee_of_H2
#print axioms guarantee_step
#print axioms safe_of_guarantee
#print axioms exact_H2
end ChessStaticThreshold
