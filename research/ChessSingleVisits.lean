import ChessRestart
import ChessClockBounded
import ChessClockRoot
import ChessCheckingMate

namespace ChessSingleVisits
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessReachableHistory ChessExecutable

/-- Only legal future positions at ranks still available to the decreasing mating strategy matter. -/
def Sparse (c : Color) (g : Game) := ∀ p, Reach g.pos p → rank c p ≤ rank c g.pos → visits p g.earlier ≤ 1

theorem Sparse.extend {c : Color} {g : Game} (s : Sparse c g) {m : Move} (hm : Legal g.pos m)
    (lt : rank c (play g.pos m) < rank c g.pos) : Sparse c (g.next m) := by
  intro p reach low
  have bound : rank c p < rank c g.pos := lt_of_le_of_lt low lt
  have different : ¬ Same p g.pos := fun e => (Nat.ne_of_lt bound) (ChessClockSame.rank_eq (c := c) e)
  change visits p (g.pos::g.earlier) ≤ 1
  rw [visits_cons,if_neg different,zero_add]
  exact s p (reach.head ⟨m,hm,rfl⟩) bound.le

theorem Sparse.no_repeat {c : Color} {g : Game} (s : Sparse c g) {n : Nat}
    (three : 2 < n) : ¬ Repeated n g := by
  have once := s g.pos .refl (Nat.le_refl _)
  rw [repeated_count,visits_cons]
  split <;> omega
private theorem live {c : Color} {g : Game} (sep : Sparse c g) (nondead : ¬ Dead g.pos)
    (has : ∃ m,Legal g.pos m) (early : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|five|limit⟩)
  · exact mate.2 has
  · exact st.2 has
  · exact nondead d
  · exact sep.no_repeat (by decide) five
  · omega

/-- If the relevant earlier positions have each occurred at most once, the opponent
of the defender can force a genuine win, with all FIDE draw rules in force. -/
theorem wins (c : Color) (g : Game) (a : Attack c g.pos g.clock)
    (fits : g.clock ≤ credit c g.pos) (past : Sparse c g) :
    Guarantees c.other (fun o => o = winOf c.other) g := by
  generalize he : rank c g.pos = r
  induction r using Nat.strong_induction_on generalizing g with
  | h r ih =>
    have step {m : Move} (hm : Legal g.pos m) (under : credit c g.pos < 150)
        (ch : Attack c (play g.pos m) (nextClock g.pos m (credit c g.pos))) :
        Guarantees c.other (fun o => o = winOf c.other) (g.next m) ∧ ¬ Repeated 3 (g.next m) := by
      obtain ⟨lower,nextLimit⟩ := descent hm under ch
      have sep := past.extend hm lower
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

private def tag (p : Position) := (squares.map p.board, p.turn)

private theorem tag_eq {p q : Position} (h : Same p q) : tag p = tag q := by
  simp [tag,h.1,h.2.1]

private theorem visits_le_one {xs : List Position} (distinct : (xs.map tag).Nodup) (p : Position) :
    visits p xs ≤ 1 := by
  classical
  unfold visits
  let ys := xs.filter (fun q => @decide (Same p q) (Classical.propDecidable _))
  have sub : ys.Sublist xs := List.filter_sublist
  have nodup : (ys.map tag).Nodup := distinct.sublist (sub.map tag)
  have same : ∀ q ∈ ys, tag q = tag p := fun q h => (tag_eq (@of_decide_eq_true (Same p q) (Classical.propDecidable _) (List.mem_filter.mp h).2)).symm
  change ys.length ≤ 1
  cases e : ys with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b rest =>
      have ab : tag a = tag b := (same a (by simp [e])).trans (same b (by simp [e])).symm
      rw [e] at nodup
      simp [ab] at nodup


/-- Exact nonloss at the original quiet clock, including announced repetition claims. -/
theorem outcome (c : Color) (g : Game) (s : Sparse c g) :
    ChessRestart.Safe c g ↔ ¬ Attack c g.pos g.clock := by
  constructor
  · intro safe attack
    apply ChessClockDefense.loss_incompatible _ safe
    by_cases small : g.clock ≤ 150
    · exact wins c g attack (le_credit attack small) s
    · cases attack with
      | mate t mate => exact .ended (.inl ⟨mate,by rw [t]⟩) rfl
      | own _ _ limit _ _ => omega
      | reply _ _ limit _ _ => omega
  · exact ChessClockDefense.safe_of_not_attack c g

theorem forget (c : Color) (g : Game) (s : Sparse c g) :
    ChessRestart.Safe c g ↔ ChessRestart.Safe c ⟨g.pos,g.clock,[]⟩ :=
  (outcome c g s).trans (ChessClockRoot.fresh c g.pos g.clock).symm

def distinctEarlier (g : Game) := (g.earlier.map tag).Nodup
instance (g : Game) : Decidable (distinctEarlier g) := by unfold distinctEarlier; infer_instance

theorem of_distinct (c : Color) {g : Game} (h : distinctEarlier g) : Sparse c g :=
  fun p _ _ => visits_le_one h p

theorem at_same_clock {g h : Game} (c : Color) (a : distinctEarlier g) (b : distinctEarlier h)
    (same : Same g.pos h.pos) (clk : g.clock = h.clock) :
    ChessRestart.Safe c g ↔ ChessRestart.Safe c h := by
  rw [outcome c g (of_distinct c a),outcome c h (of_distinct c b),clk]
  exact not_congr (ChessClockSame.attack_iff same)

theorem clockTest (c : Color) (g : Game) (s : Sparse c g) :
    ChessRestart.Safe c g ↔ ChessClockSearch.test c (ChessFiniteHorizon.horizon ⟨g.pos,g.clock,[]⟩ + 1) g.pos g.clock = false :=
  (forget c g s).trans ((ChessBoundedSearch.exact_at c _).trans (ChessClockBounded.fresh ..))

#print axioms clockTest
#print axioms outcome
#print axioms forget
#print axioms at_same_clock
end ChessSingleVisits
