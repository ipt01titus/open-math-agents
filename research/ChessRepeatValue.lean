import ChessRepeatGuard

namespace ChessRepeatValue
open OMA.S_wp_first_move_advantage_in_chess ChessRepeatGuard ChessReachableHistory ChessExecutable
open ChessClockAttack (nextClock next_mono)
open ChessBoundedSearch (nonloss)
variable {B : Position → Prop}

/-- Only legal future positions at ranks still available to the decreasing mating strategy matter. -/
def Sparse (B : Position → Prop) (c : Color) (g : Game) := ∀ p, ¬ B p → Reach g.pos p → rank B c p ≤ rank B c g.pos → visits p g.earlier ≤ 1

theorem Sparse.extend {c : Color} {g : Game} (s : Sparse B c g) {m : Move} (hm : Legal g.pos m)
    (lt : rank B c (play g.pos m) < rank B c g.pos) : Sparse B c (g.next m) := by
  intro p free reach low
  have bound : rank B c p < rank B c g.pos := lt_of_le_of_lt low lt
  have different : ¬ Same p g.pos := fun e => (Nat.ne_of_lt bound) (ChessRepeatGuard.rank_eq (c := c) (B := B) e)
  change visits p (g.pos::g.earlier) ≤ 1
  rw [visits_cons,if_neg different,zero_add]
  exact s p free (reach.head ⟨m,hm,rfl⟩) bound.le

theorem Sparse.no_repeat {c : Color} {g : Game} (s : Sparse B c g) {n : Nat}
    (free : ¬ B g.pos) (three : 2 < n) : ¬ Repeated n g := by
  have once := s g.pos free .refl (Nat.le_refl _)
  rw [repeated_count,visits_cons]
  split <;> omega
private theorem live {g : Game} (noFive : ¬ Repeated 5 g) (nondead : ¬ Dead g.pos)
    (has : ∃ m,Legal g.pos m) (early : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|five|limit⟩)
  · exact mate.2 has
  · exact st.2 has
  · exact nondead d
  · exact noFive five
  · omega

/-- If the relevant earlier positions have each occurred at most once, the opponent
of the defender can force a genuine win, with all FIDE draw rules in force. -/
theorem wins_general (c : Color) (g : Game) (a : Attack B c g.pos g.clock)
    (fits : g.clock ≤ credit B c g.pos) (past : Sparse B c g) (noFive : ¬ Repeated 5 g) (defFree : g.pos.turn = c → ¬ B g.pos) :
    Guarantees c.other (fun o => o = winOf c.other) g := by
  generalize he : rank B c g.pos = r
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    have step {m : Move} (hm : Legal g.pos m) (under : credit B c g.pos < 150)
        (clear : ¬ B (play g.pos m)) (ch : Attack B c (play g.pos m) (nextClock g.pos m (credit B c g.pos))) :
        Guarantees c.other (fun o => o = winOf c.other) (g.next m) ∧ ¬ Repeated 3 (g.next m) := by
      obtain ⟨lower,nextLimit⟩ := descent hm under ch
      have sep := past.extend hm lower
      have le := next_mono g.pos m fits
      have win := ih (rank B c (play g.pos m)) (he ▸ lower) (g.next m)
        (ch.mono _ le) (le.trans nextLimit) sep (sep.no_repeat clear (by decide)) (fun _ => clear) rfl
      exact ⟨win,sep.no_repeat clear (by decide)⟩
    cases at_credit a with
    | mate t mate =>
      exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
    | own m turn clk hm clear child =>
      have t : g.pos.turn = c.other := by cases h : g.pos.turn <;> cases c <;> simp_all [Color.other]
      exact .move m (live noFive a.canMate ⟨m,hm⟩ (by omega)) t hm (step hm clk clear child).1
    | reply t has clk early clear children =>
      have t' : g.pos.turn ≠ c.other := by rw [t]; cases c <;> decide
      have cont (m : Move) (hm : Legal g.pos m) := step hm (by omega) (clear m hm) (children m hm)
      apply Guarantees.reply (live noFive a.canMate has (by omega)) t' _ (fun m hm => (cont m hm).1)
      rintro (repNow | clock | ⟨m,hm,rep|limit⟩)
      · exact (past.no_repeat (defFree t) (by decide) repNow).elim
      · omega
      · exact ((cont m hm).2 rep).elim
      · have nc := lt_of_le_of_lt (next_mono g.pos m fits) (early m hm)
        change 100 ≤ nextClock g.pos m g.clock at limit
        omega


theorem wins (c : Color) (g : Game) (a : Attack B c g.pos g.clock)
    (fits : g.clock ≤ credit B c g.pos) (past : Sparse B c g) (free : ¬ B g.pos) :
    Guarantees c.other (fun o => o = winOf c.other) g :=
  wins_general c g a fits past (past.no_repeat free (by decide)) (fun _ => free)

def Heavy (B : Position → Prop) (g : Game) := ∀ p, B p → 2 ≤ visits p g.earlier

theorem Heavy.next {g : Game} (old : Heavy B g) (m : Move) : Heavy B (g.next m) := by
  intro p h
  change 2 ≤ visits p (g.pos::g.earlier)
  rw [visits_cons]
  exact Nat.le_add_left_of_le (old p h)

private theorem already {g : Game} (old : Heavy B g) (hit : B g.pos) : Repeated 3 g := by
  have n := old _ hit
  have eq : Same g.pos g.pos := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
  rw [repeated_count,visits_cons,if_pos eq]
  omega

private theorem draw_ok (c : Color) : nonloss c .draw := by
  cases c <;> simp [nonloss,winOf,Color.other]

private theorem can_move {g : Game} (live : ∀ o, ¬ Ended g o) : ∃ m, Legal g.pos m := by
  by_contra absent
  by_cases ck : InCheck g.pos.board g.pos.turn
  · exact live _ (Or.inl ⟨⟨ck,absent⟩,rfl⟩)
  · have nm : ¬ Checkmate g.pos := fun h => ck h.1
    exact live .draw (Or.inr ⟨nm,rfl,Or.inl ⟨ck,absent⟩⟩)

private theorem before_automatic {g : Game} (live : ∀ o, ¬ Ended g o) : g.clock < 150 := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  exact Nat.lt_of_not_ge (fun late => live .draw
    (Or.inr ⟨nm,rfl,Or.inr (Or.inr (Or.inr late))⟩))

/-- If an already repeated board is reached, the defender can claim on arrival or before
playing there. Both opportunities matter because either colour may be the defender. -/
theorem safe_of_not_attack (c : Color) (g : Game) (old : Heavy B g) (nonmate : ∀ p, B p → ¬ Checkmate p) (no : ¬ Attack B c g.pos g.clock) :
    Guarantees c (nonloss c) g := by
  induction g using (measure ChessFiniteHorizon.horizon).wf.induction with
  | h g ih =>
    by_cases terminal : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := terminal
      apply Guarantees.ended he
      rcases he with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
      · have turn : g.pos.turn ≠ c := fun ht => no (.mate ht mate)
        cases ht : g.pos.turn <;> cases c <;> simp_all [nonloss,winOf,Color.other]
      · exact draw_ok c
    · have live : ∀ o, ¬ Ended g o := fun o he => terminal ⟨o,he⟩
      by_cases turn : g.pos.turn = c
      · by_cases claim : CanClaimDraw g
        · exact .claim live turn claim (draw_ok c)
        · have clock : g.clock < 100 := Nat.lt_of_not_ge (fun hc => claim (Or.inr (Or.inl hc)))
          have early (m : Move) (hm : Legal g.pos m) : nextClock g.pos m g.clock < 100 :=
            Nat.lt_of_not_ge (fun hc => claim (Or.inr (Or.inr ⟨m,hm,Or.inr hc⟩)))
          have choice : ∃ m, Legal g.pos m ∧ ¬ Attack B c (g.next m).pos (g.next m).clock := by
            by_contra all
            apply no (.reply turn (can_move live) clock early (fun m hm blocked => claim (Or.inr (Or.inr ⟨m,hm,Or.inl (already (old.next m) blocked)⟩))) ?_)
            intro m hm
            exact Classical.byContradiction (fun absent => all ⟨m,hm,absent⟩)
          obtain ⟨m,hm,child⟩ := choice
          exact .move m live turn hm
            (ih _ (ChessFiniteHorizon.horizon_decreases live hm) (old.next m) child)
      · apply Guarantees.reply live turn (fun _ => draw_ok c)
        intro m hm
        by_cases blocked : B (play g.pos m)
        · have defender : (g.next m).pos.turn = c := by
            change g.pos.turn.other = c
            cases ht : g.pos.turn <;> cases c <;> simp_all [Color.other]
          by_cases doneHere : ∃ o, Ended (g.next m) o
          · obtain ⟨o,he⟩ := doneHere
            apply Guarantees.ended he
            rcases he with ⟨mate,_⟩ | ⟨_,rfl,_⟩
            · exact (nonmate _ blocked mate).elim
            · exact draw_ok c
          · exact .claim (fun o he => doneHere ⟨o,he⟩) defender (Or.inl (already (old.next m) blocked)) (draw_ok c)
        · apply ih _ (ChessFiniteHorizon.horizon_decreases live hm) (old.next m)
          exact fun child => no (.own m turn (before_automatic live) hm blocked child)


/-- Exact nonloss using only the fixed forbidden positions, the board and its halfmove clock. -/
theorem outcome (c : Color) (g : Game) (s : Sparse B c g) (old : Heavy B g)
    (nonmate : ∀ p, B p → ¬ Checkmate p) (free : ¬ B g.pos) :
    ChessRestart.Safe c g ↔ ¬ Attack B c g.pos g.clock := by
  constructor
  · intro safe a
    apply ChessClockDefense.loss_incompatible _ safe
    by_cases small : g.clock ≤ 150
    · exact wins c g a (le_credit a small) s free
    · cases a with
      | mate t mate => exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
      | own _ _ limit _ _ _ => omega
      | reply _ _ limit _ _ _ => omega
  · exact safe_of_not_attack c g old nonmate


/-- A board that occurs four times in the past ends the game on the next occurrence.
A board that occurs twice in the past gives the player on move a draw claim. -/
theorem full (c : Color) (g : Game) (s : Sparse B c g) (old : Heavy B g)
    (nonmate : ∀ p, B p → ¬ Checkmate p) :
    ChessRestart.Safe c g ↔ ¬ Attack B c g.pos g.clock ∨ Repeated 5 g ∨ (g.pos.turn = c ∧ B g.pos) := by
  constructor
  · intro safe
    by_cases five : Repeated 5 g
    · exact .inr (.inl five)
    by_cases claim : g.pos.turn = c ∧ B g.pos
    · exact .inr (.inr claim)
    apply Or.inl
    intro attack
    apply ChessClockDefense.loss_incompatible _ safe
    by_cases small : g.clock ≤ 150
    · exact wins_general c g attack (le_credit attack small) s five (fun t h => claim ⟨t,h⟩)
    · cases attack with
      | mate t mate => exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
      | own _ _ limit _ _ _ => omega
      | reply _ _ limit _ _ _ => omega
  · rintro (no | five | ⟨turn,hit⟩)
    · exact safe_of_not_attack c g old nonmate no
    · have blocked : B g.pos := Classical.byContradiction (fun clear => s.no_repeat clear (by decide) five)
      exact .ended (.inr ⟨nonmate _ blocked,rfl,Or.inr (Or.inr (Or.inl five))⟩) (draw_ok c)
    · by_cases ended : ∃ o, Ended g o
      · obtain ⟨o,he⟩ := ended
        apply Guarantees.ended he
        rcases he with ⟨mat,_⟩ | ⟨_,rfl,_⟩
        · exact (nonmate _ hit mat).elim
        · exact draw_ok c
      · exact .claim (fun o he => ended ⟨o,he⟩) turn (Or.inl (already old hit)) (draw_ok c)

#print axioms outcome
#print axioms full
end ChessRepeatValue
