import StaticThreshold

/-! Port of the history-forgetting proof in the accepted reduction
R2.H2.R1 by @winsid96. This preserves the underlying repetition rule
and the exact horizon, with Std-compatible tactics. -/
namespace ChessStaticThreshold
open ChessB7Rules

theorem safety_mono (W : Nat → Position → Nat → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : Nat) (p : Position) (c : Nat), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (n j : Nat) (p : Position) (a b : Nat) (depth : n ≤ j) (le : a ≤ b) (win : W j p a) : W n p b := by
  induction n generalizing j p a b with
  | zero => exact zero p b
  | succ n ih =>
    obtain _ | j := j
    · omega
    obtain ⟨mate, cont⟩ := (step _ _ _).mp win
    refine (step _ _ _).mpr ⟨mate, fun small => ?_⟩
    have moves := cont (Nat.lt_of_le_of_lt le small)
    by_cases ht : p.turn = .black <;> simp only [ht, ↓reduceIte] at moves ⊢
    · intro has
      obtain ⟨m, hm, next⟩ := moves has
      exact ⟨m, hm, ih j _ _ _ (Nat.le_of_succ_le_succ depth) (clock_mono p m le) next⟩
    · exact fun m hm => ih j _ _ _ (Nat.le_of_succ_le_succ depth) (clock_mono p m le) (moves m hm)

theorem dead_safe (W : Nat → Position → Nat → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : Nat) (p : Position) (c : Nat), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (n : Nat) (p : Position) (c : Nat) (dead : Dead p) : W n p c := by
  induction n generalizing p c with
  | zero => exact zero p c
  | succ n ih =>
    refine (step _ _ _).mpr ⟨fun mate => (dead ⟨_, .refl _, mate⟩).elim, fun _ => ?_⟩
    have all (m : Move) (hm : Legal p m) : W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock := by
      apply ih
      rintro ⟨q, path, mate⟩
      exact dead ⟨q, Reach.head ⟨m,hm,rfl⟩ path, mate⟩
    split
    · rintro ⟨m,hm⟩
      exact ⟨m, hm, all m hm⟩
    · exact all

/- Positions are stored newest first. On a minimal losing line,
two equal boards force the newer position's en passant field to be
empty. Among three equivalent positions, the newest two would then
be literally equal. -/
theorem at_most_two (g : Game) (pair : (g.pos :: g.earlier).Pairwise
    (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q)) (k : Nat) (hk : 3 ≤ k) :
    ¬ Repeated k g := by
  rintro ⟨l, sub, len, same⟩
  have hl := pair.sublist sub
  obtain _ | ⟨p, _ | ⟨q, _ | ⟨r, tail⟩⟩⟩ := l <;> simp only [List.length_nil, List.length_cons] at len
  · omega
  · omega
  · omega
  have hp := same p (by simp)
  have hq := same q (by simp)
  have hr := same r (by simp)
  obtain ⟨pn, diff⟩ := (List.pairwise_cons.mp hl).1 q (by simp) (hp.1.symm.trans hq.1)
  have qn := ((List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 r
    (by simp) (hq.1.symm.trans hr.1)).1
  apply diff
  have board := hp.1.symm.trans hq.1
  have turn := hp.2.1.symm.trans hq.2.1
  have short := hp.2.2.1.symm.trans hq.2.2.1
  have long := hp.2.2.2.1.symm.trans hq.2.2.2.1
  cases p
  cases q
  simp only [Position.mk.injEq]
  exact ⟨board, turn, short, long, pn.trans qn.symm⟩

theorem extend_pair (B : Board → Nat) (W : Nat → Position → Nat → Prop)
    (n : Nat) (g : Game)
    (trail : ∀ q ∈ g.earlier, B g.pos.board ≤ B q.board ∧
      (B g.pos.board = B q.board → g.pos.enPassant = none ∧ W n q g.clock))
    (pair : g.earlier.Pairwise (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q))
    (fail : ¬ W n g.pos g.clock) :
    (g.pos :: g.earlier).Pairwise (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q) := by
  refine List.pairwise_cons.mpr ⟨?_, pair⟩
  intro q hq eq
  obtain ⟨empty, safe⟩ := (trail q hq).2 (congrArg B eq)
  exact ⟨empty, fun e => fail (e.symm ▸ safe)⟩

/- The induction is on the desired horizon, which may be shorter than
the one certified by S. Thus we can first obtain safety one ply earlier
at the current node, even when S itself is not downward closed. -/
theorem forget_history (W : Nat → Position → Nat → Prop)
    (zero : ∀ p c, W 0 p c)
    (step : ∀ (n : Nat) (p : Position) (c : Nat), W (n+1) p c ↔
      (Checkmate p → p.turn ≠ .black) ∧
      (c < 100 → if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧
          W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock
      else ∀ m, Legal p m → W n (play p m) (Game.next ⟨p,c,[]⟩ m).clock))
    (B : Board → Nat)
    (desc : ∀ (g : Game) (m : Move), Legal g.pos m →
      B (g.next m).pos.board ≤ B g.pos.board ∧
      (B (g.next m).pos.board = B g.pos.board →
        g.clock ≤ (g.next m).clock ∧ (g.next m).pos.enPassant = none))
    (S : Nat → Game → Prop)
    (playable : ∀ (n : Nat) (g : Game), S (n+1) g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m))
)
    (n j : Nat) (g : Game) (depth : n ≤ j) (region : S j g)
    (pair : g.earlier.Pairwise (fun p q : Position =>
      p.board = q.board → p.enPassant = none ∧ p ≠ q))
    (trail : ∀ q ∈ g.earlier, B g.pos.board ≤ B q.board ∧
      (B g.pos.board = B q.board → g.pos.enPassant = none ∧ W n q g.clock)) :
    W n g.pos g.clock := by
  induction n generalizing j g with
  | zero => exact zero _ _
  | succ n ih =>
    obtain _ | j := j
    · omega
    have shorter : W n g.pos g.clock := by
      apply ih (j+1) g (by omega) region pair
      intro q hq
      obtain ⟨le, eq⟩ := trail q hq
      exact ⟨le, fun h => ⟨(eq h).1, safety_mono W zero step n (n+1) q _ _
        (by omega) (Nat.le_refl _) (eq h).2⟩⟩
    apply Classical.byContradiction
    intro fail
    have fresh := extend_pair B W _ g trail pair fail
    have child (m : Move) (hm : Legal g.pos m) :
        ∀ q ∈ (g.next m).earlier, B (g.next m).pos.board ≤ B q.board ∧
        (B (g.next m).pos.board = B q.board →
          (g.next m).pos.enPassant = none ∧ W n q (g.next m).clock) := by
      obtain ⟨down, keep⟩ := desc g m hm
      intro q hq
      rcases List.mem_cons.mp hq with rfl | old
      · exact ⟨down, fun h => ⟨(keep h).2,
          safety_mono W zero step n n _ _ _ (Nat.le_refl _) (keep h).1 shorter⟩⟩
      · obtain ⟨le, eq⟩ := trail q old
        refine ⟨Nat.le_trans down le, fun h => ?_⟩
        obtain ⟨clock, empty⟩ := keep (by omega)
        exact ⟨empty, safety_mono W zero step n (n+1) q _ _ (by omega) clock (eq (by omega)).2⟩
    have go (m : Move) (hm : Legal g.pos m) (next : S j (g.next m)) :
        W n (g.next m).pos (g.next m).clock :=
      ih j _ (by omega) next fresh (child m hm)
    obtain ⟨mate, act⟩ := playable j g region
    apply fail
    refine (step _ _ _).mpr ⟨mate, fun small => ?_⟩
    have live (has : ∃ m, Legal g.pos m) : ∀ o, ¬ Ended g o := by
      rintro o (⟨mat, _⟩ | ⟨_, _, stale | dead | rep | clock⟩)
      · exact mat.2 has
      · exact stale.2 has
      · exact fail (dead_safe W zero step _ _ _ dead)
      · exact at_most_two g fresh 5 (by decide) rep
      · omega
    by_cases ht : g.pos.turn = .black
    · rw [if_pos ht]
      intro has
      have choices := act (live has)
      rw [if_pos ht] at choices
      rcases choices with (rep | large | ⟨m, hm, reason⟩) | ⟨m, hm, next⟩
      · exact (at_most_two g fresh 3 (Nat.le_refl _) rep).elim
      · omega
      · refine ⟨m, hm, ?_⟩
        change W n (g.next m).pos (g.next m).clock
        rcases reason with repeatNext | large
        · apply Classical.byContradiction
          intro fails
          exact at_most_two _ (extend_pair B W n _ (child m hm) fresh fails) 3 (Nat.le_refl _) repeatNext
        · cases n with
          | zero => exact zero _ _
          | succ k =>
            have white : (g.next m).pos.turn ≠ .black := by
              change g.pos.turn.other ≠ .black
              rw [ht]
              decide
            exact (step _ _ _).mpr ⟨fun _ => white, fun h => (Nat.not_lt.mpr large h).elim⟩
      · exact ⟨m, hm, go m hm next⟩
    · rw [if_neg ht]
      intro m hm
      have all := act (live ⟨m,hm⟩)
      rw [if_neg ht] at all
      exact go m hm (all m hm)


#print axioms forget_history
end ChessStaticThreshold
