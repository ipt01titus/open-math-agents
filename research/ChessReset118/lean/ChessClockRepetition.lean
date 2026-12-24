import ChessClockSame

/-! A repetition-free forced attack can be played under the complete game rules.
Choose an attacking move for the largest quiet clock still admitting a forced
mate. A quiet continuation raises this clock credit. A pawn move or capture
strictly decreases the positional resource. The resulting rank separates all
later positions from the actual earlier positions, including a draw claim
announced by naming a legal move. -/
namespace ChessClockRepetition
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessReachableHistory

def Separated (c : Color) (g : Game) := ∀ p ∈ g.earlier, rank c g.pos < rank c p

theorem Separated.extend {c : Color} {g : Game} (s : Separated c g) {m : Move}
    (lt : rank c (play g.pos m) < rank c g.pos) : Separated c (g.next m) := by
  intro p h
  rcases List.mem_cons.mp h with rfl | mem
  · exact lt
  · exact lt.trans (s _ mem)

theorem Separated.no_repeat {c : Color} {g : Game} (s : Separated c g) {n : Nat}
    (two : 1 < n) : ¬ Repeated n g := by
  classical
  have empty : visits g.pos g.earlier = 0 := by
    unfold visits
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    have ne : ¬Same g.pos q := by
      intro eq
      exact (Nat.ne_of_lt (s q hq)) (ChessClockSame.rank_eq (c := c) eq)
    simp [ne]
  rw [repeated_count,visits_cons,empty]
  split <;> omega

private theorem live {c : Color} {g : Game} (sep : Separated c g) (nondead : ¬ Dead g.pos)
    (has : ∃ m,Legal g.pos m) (early : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|five|limit⟩)
  · exact mate.2 has
  · exact st.2 has
  · exact nondead d
  · exact sep.no_repeat (by decide) five
  · omega

/-- On histories compatible with the decreasing positional rank, the opponent
of the defender can force a genuine win, with all FIDE draw rules in force. -/
theorem wins (c : Color) (g : Game) (a : Attack c g.pos g.clock)
    (fits : g.clock ≤ credit c g.pos) (past : Separated c g) :
    Guarantees c.other (fun o => o = winOf c.other) g := by
  generalize he : rank c g.pos = r
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    have step {m : Move} (hm : Legal g.pos m) (under : credit c g.pos < 150)
        (ch : Attack c (play g.pos m) (nextClock g.pos m (credit c g.pos))) :
        Guarantees c.other (fun o => o = winOf c.other) (g.next m) ∧ ¬ Repeated 3 (g.next m) := by
      obtain ⟨lower,nextLimit⟩ := descent hm under ch
      have sep := past.extend (m := m) lower
      have le := next_mono g.pos m fits
      have win := ih (rank c (play g.pos m)) (he ▸ lower) (g.next m)
        (ch.mono _ le) (le.trans nextLimit) sep rfl
      exact ⟨win,sep.no_repeat (by decide)⟩
    cases at_credit a with
    | mate t mate =>
      exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
    | own m turn clk hm child =>
      have t : g.pos.turn = c.other := by cases h : g.pos.turn <;> cases c <;> simp_all [Color.other]
      exact .move m (live past a.canMate ⟨m,hm⟩ (by omega)) t hm (step hm clk child).1
    | reply t has clk early children =>
      have t' : g.pos.turn ≠ c.other := by rw [t]; cases c <;> decide
      have cont (m : Move) (hm : Legal g.pos m) := step hm (by omega) (children m hm)
      apply Guarantees.reply (live past a.canMate has (by omega)) t' _ (fun m hm => (cont m hm).1)
      rintro (repNow | clock | ⟨m,hm,rep|limit⟩)
      · exact (past.no_repeat (by decide) repNow).elim
      · omega
      · exact ((cont m hm).2 rep).elim
      · have nc := lt_of_le_of_lt (next_mono g.pos m fits) (early m hm)
        change 100 ≤ nextClock g.pos m g.clock at limit
        omega

theorem fresh_win (c : Color) (p : Position) (a : Attack c p 0) :
    Guarantees c.other (fun o => o = winOf c.other) (⟨p,0,[]⟩ : Game) :=
  wins c _ a (Nat.zero_le _) (by intro q mem; cases mem)

#print axioms wins
#print axioms fresh_win
end ChessClockRepetition

