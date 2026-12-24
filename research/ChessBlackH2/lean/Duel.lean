import BlackH2

/-! A test on two deterministic maps from positions to legal moves.
The test grants Black an early exit even on a *second* occurrence, including
an announced one. This is a proof shortcut, not an actual draw rule. -/
namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2
open ChessClockAttack ChessClockRepetition

structure Book where
  pick : Position → Move
  legal : ∀ p, (∃ m, Legal p m) → Legal p (pick p)

def Escape (g : Game) : Prop :=
  Repeated 2 g ∨ 150 ≤ g.clock ∨ (g.pos.turn = .black ∧
    (100 ≤ g.clock ∨ ∃ m, Legal g.pos m ∧ (Repeated 2 (g.next m) ∨ 100 ≤ (g.next m).clock)))

def chosen (W B : Book) (p : Position) : Move :=
  if p.turn = .black then B.pick p else W.pick p

/-- At depth n, test plies 0 through n-1. A lack of legal moves
is harmless except when Black is checkmated. -/
def Duel (W B : Book) : Nat → Game → Prop
  | 0, _ => True
  | n+1, g => (g.pos.turn = .black → ¬ Checkmate g.pos) ∧
      (¬ Escape g → (∃ m, Legal g.pos m) → Duel W B n (g.next (chosen W B g.pos)))

def Holds (W B : Book) : Prop := Duel W B 11800 initial

private def Defends (p : Position) (m : Move) : Prop :=
  (∃ a, Legal p a) → p.turn = .black → ∀ k, k < 100 → ¬ Attack .black p k →
    100 ≤ nextClock p m k ∨ ¬ Attack .black (play p m) (nextClock p m k)

private theorem local_defence (p : Position) :
    ∃ m, ((∃ a, Legal p a) → Legal p m) ∧ Defends p m := by
  classical
  by_cases moves : ∃ a, Legal p a
  · obtain ⟨defaultMove,legal⟩ := moves
    by_cases turn : p.turn = .black
    · by_cases useful : ∃ k, k < 100 ∧ ¬ Attack .black p k
      · obtain ⟨small,safe⟩ := Nat.find_spec useful
        have h := (ChessClockRegions.complement_closed .black p _ safe).2
          (by omega) ⟨defaultMove,legal⟩
        rw [if_pos turn] at h
        obtain ⟨m,hm,good⟩ := h.resolve_left (Nat.not_le.mpr small)
        refine ⟨m,fun _ => hm,?_⟩
        intro _ _ k early free
        have le := next_mono p m (Nat.find_min' useful (m := k) ⟨early,free⟩)
        exact good.imp (fun a => a.trans le) (fun no a => no (a.mono _ le))
      · exact ⟨defaultMove,fun _ => legal,fun _ _ k early free => (useful ⟨k,early,free⟩).elim⟩
    · exact ⟨defaultMove,fun _ => legal,fun _ t => (turn t).elim⟩
  · let m : Move := ⟨(0,0),(0,0),none⟩
    exact ⟨m,fun has => (moves has).elim,fun has => (moves has).elim⟩

private def Presses (p : Position) (m : Move) : Prop :=
  p.turn ≠ .black → Attack .black p (credit .black p) →
    credit .black p < 150 ∧ Attack .black (play p m) (nextClock p m (credit .black p))

private theorem local_attack (p : Position) :
    ∃ m, ((∃ a, Legal p a) → Legal p m) ∧ Presses p m := by
  classical
  by_cases useful : p.turn ≠ .black ∧ Attack .black p (credit .black p)
  · obtain ⟨white,att⟩ := useful
    cases att with
    | mate t _ | reply t _ _ _ _ => exact (white t).elim
    | own m _ clk hm child => exact ⟨m,fun _ => hm,fun _ _ => ⟨clk,child⟩⟩
  · obtain ⟨m,legal,_⟩ := local_defence p
    exact ⟨m,legal,fun t a => (useful ⟨t,a⟩).elim⟩

theorem uniform_black (h : H2) : ∃ B, ∀ W, Holds W B := by
  classical
  choose pick legal good using local_defence
  let B : Book := ⟨pick,legal⟩
  refine ⟨B,fun W => ?_⟩
  suffices ∀ (n : Nat) (g : Game), ¬ Attack .black g.pos g.clock → Duel W B n g from
    this 11800 initial (exact_attack.mp h)
  intro n
  induction n with
  | zero => intro g _; trivial
  | succ n ih =>
    intro g safe
    rw [Duel]
    refine ⟨fun t mat => safe (.mate t mat),?_⟩
    intro keep has
    apply ih
    by_cases turn : g.pos.turn = .black
    · rw [chosen,if_pos turn]
      have clk : g.clock < 100 := Nat.lt_of_not_ge (fun l => keep (.inr (.inr ⟨turn,.inl l⟩)))
      rcases good _ has turn g.clock clk safe with limit | child
      · exact (keep (.inr (.inr ⟨turn,.inr ⟨_,legal _ has,.inr limit⟩⟩))).elim
      · exact child
    · rw [chosen,if_neg turn]
      have clk : g.clock < 150 := Nat.lt_of_not_ge (fun l => keep (.inr (.inl l)))
      exact fun a => safe (.own _ turn clk (W.legal _ has) a)

open BlockCount.ChessKingsPersist
local notation "R" => BlockCount.ChessFiftyMoveRank.rank Color.black

/-- An attacking book chosen at maximum clock credit defeats even the relaxed
test. Two ranks are used. One forbids repetitions. The other bounds depth. -/
theorem uniform_white (loss : ¬ H2) : ∃ W, ∀ B, ¬ Holds W B := by
  classical
  choose pick legal good using local_attack
  let W : Book := ⟨pick,legal⟩
  have start : Attack .black initial.pos 0 := by
    by_contra no
    exact loss (exact_attack.mpr no)
  refine ⟨W,fun B => ?_⟩
  suffices ∀ (n : Nat) (g : Game), Valid g.pos → R g ≤ n →
      (g.pos.turn = .black ↔ n % 2 = 1) →
      Attack .black g.pos g.clock → g.clock ≤ credit .black g.pos →
      Separated .black g → ¬ Duel W B n g from
    this 11800 initial initial_valid (BlockCount.ChessFiftyMoveRank.initial_bound .black)
      (by change Color.white = Color.black ↔ 11800 % 2 = 1; decide)
      start (Nat.zero_le _) (by intro p hp; cases hp)
  intro n
  induction n with
  | zero =>
    intro g _ bound parity
    have white : g.pos.turn ≠ .black := fun t => by have := parity.mp t; omega
    unfold BlockCount.ChessFiftyMoveRank.rank BlockCount.ChessFiftyMoveRank.countdown at bound
    rw [if_neg white] at bound
    omega
  | succ n ih =>
    intro g valid bound parity a fits past ok
    rw [Duel] at ok
    have step {m : Move} (hm : Legal g.pos m) (under : credit .black g.pos < 150)
        (ch : Attack .black (play g.pos m) (nextClock g.pos m (credit .black g.pos))) :
        Separated .black (g.next m) := past.extend (descent hm under ch).1
    have advance {m : Move} (hm : Legal g.pos m) (under : credit .black g.pos < 150)
        (ch : Attack .black (play g.pos m) (nextClock g.pos m (credit .black g.pos)))
        (eq : chosen W B g.pos = m)
        (proceed : ¬ Escape g) (pass : g.pos.turn = .black → ¬ CanClaimDraw g) : False := by
      have child := ok.2 proceed ⟨m,hm⟩
      rw [eq] at child
      have lt := BlockCount.ChessFiftyMoveRank.decreases (g := g) valid hm ch.canMate pass
      have flip : (g.next m).pos.turn = .black ↔ n % 2 = 1 := by
        change g.pos.turn.other = .black ↔ _
        cases t : g.pos.turn <;> simp [t,Color.other] at parity ⊢ <;> omega
      have le := next_mono g.pos m fits
      exact ih (g.next m) (next_valid valid hm) (by omega) flip
        (ch.mono _ le) (le.trans (descent hm under ch).2) (step hm under ch) child
    cases at_credit a with
    | mate turn mat => exact ok.1 turn mat
    | own m turn clk hm ca =>
      obtain ⟨under,ch⟩ := good _ turn (at_credit a)
      refine advance (legal _ ⟨m,hm⟩) under ch (if_neg turn) ?_ (fun t => (turn t).elim)
      rintro (rp | late | ⟨t,_⟩)
      · exact past.no_repeat (by decide) rp
      · omega
      · exact turn t
    | reply turn has clk early children =>
      have under : credit .black g.pos < 150 := by omega
      have both (j : Nat) (two : 1 < j) : ¬ (Repeated j g ∨ 100 ≤ g.clock ∨
          ∃ m, Legal g.pos m ∧ (Repeated j (g.next m) ∨ 100 ≤ (g.next m).clock)) := by
        rintro (rep | late | ⟨m,hm,rep|limit⟩)
        · exact past.no_repeat two rep
        · omega
        · exact (step hm under (children m hm)).no_repeat two rep
        · have nc := lt_of_le_of_lt (next_mono g.pos m fits) (early m hm)
          change 100 ≤ nextClock g.pos m g.clock at limit
          omega
      refine advance (B.legal _ has) under (children _ (B.legal _ has)) (if_pos turn)
        ?_ (fun _ => both 3 (by decide))
      rintro (rep | late | ⟨_,claim⟩)
      · exact past.no_repeat (by decide) rep
      · omega
      · exact both 2 (by decide) (.inr claim)

/-- For each fixed White book a single surviving Black response suffices. -/
theorem test_each : H2 ↔ ∀ W, ∃ B, Holds W B := by
  constructor
  · intro h W
    obtain ⟨B,hB⟩ := uniform_black h
    exact ⟨B,hB W⟩
  · intro tests
    by_contra loss
    obtain ⟨W,hW⟩ := uniform_white loss
    obtain ⟨B,hB⟩ := tests W
    exact hW B hB

theorem test_all : H2 ↔ ∃ B, ∀ W, Holds W B :=
  ⟨uniform_black,fun ⟨B,works⟩ => test_each.mpr (fun W => ⟨B,works W⟩)⟩

theorem test_counterexample : ¬ H2 ↔ ∃ W, ∀ B, ¬ Holds W B := by
  refine ⟨uniform_white,?_⟩
  rintro ⟨W,wins⟩ h
  obtain ⟨B,safe⟩ := test_each.mp h W
  exact wins B safe

#print axioms test_each
#print axioms test_all
#print axioms test_counterexample
end BlackH2
