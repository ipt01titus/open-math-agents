import ChessClockAttack

/-! If the history-free clock game has no forced mating attack, the defender
has a non-loss strategy in the full game, including its actual repetition history.
Terminal mate precedes every automatic or optional draw. -/
namespace ChessClockDefense
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessClockAttack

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

/-- The nonexistence of a clock-only attack suffices for FIDE non-loss,
independently of the earlier-position list. -/
theorem safe_of_not_attack (c : Color) (g : Game) (no : ¬ Attack c g.pos g.clock) :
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
          have choice : ∃ m, Legal g.pos m ∧ ¬ Attack c (g.next m).pos (g.next m).clock := by
            by_contra all
            apply no (.reply turn (can_move live) clock early ?_)
            intro m hm
            exact Classical.byContradiction (fun absent => all ⟨m,hm,absent⟩)
          obtain ⟨m,hm,child⟩ := choice
          exact .move m live turn hm
            (ih _ (ChessFiniteHorizon.horizon_decreases live hm) child)
      · apply Guarantees.reply live turn (fun _ => draw_ok c)
        intro m hm
        apply ih _ (ChessFiniteHorizon.horizon_decreases live hm)
        exact fun child => no (.own m turn (before_automatic live) hm child)

/-- Two completed plays of the same official game cannot have distinct outcomes. -/
private theorem ended_unique {g : Game} {o p : Outcome} (a : Ended g o) (b : Ended g p) : o = p := by
  rcases a with ⟨hm,rfl⟩ | ⟨hn,rfl,_⟩
  · rcases b with ⟨_,rfl⟩ | ⟨hn,_,_⟩
    · rfl
    · exact (hn hm).elim
  · rcases b with ⟨hm,_⟩ | ⟨_,rfl,_⟩
    · exact (hn hm).elim
    · rfl

private theorem at_end {c : Color} {P : Outcome → Prop} {g : Game} {o : Outcome}
    (h : Guarantees c P g) (ho : Ended g o) : P o := by
  cases h with
  | ended he good => exact ended_unique he ho ▸ good
  | claim live _ _ _ => exact (live o ho).elim
  | move _ live _ _ _ => exact (live o ho).elim
  | reply live _ _ _ => exact (live o ho).elim

/-- Playing independently specified strategies against each other gives an outcome
satisfying both predicates, including the case where a player claims a draw. -/
theorem compatible {c : Color} {P Q : Outcome → Prop} {g : Game} :
    Guarantees c P g → Guarantees c.other Q g → ∃ o, P o ∧ Q o := by
  intro h
  induction h with
  | ended he good =>
    intro opponent
    exact ⟨_,good,at_end opponent he⟩
  | claim live turn claim good =>
    intro opponent
    cases opponent with
    | ended he _ => exact (live _ he).elim
    | claim _ ht _ _ => cases c <;> simp_all [Color.other]
    | move _ _ ht _ _ => cases c <;> simp_all [Color.other]
    | reply _ _ claim_ok _ => exact ⟨.draw,good,claim_ok claim⟩
  | move m live turn hm _ ih =>
    intro opponent
    cases opponent with
    | ended he _ => exact (live _ he).elim
    | claim _ ht _ _ => cases c <;> simp_all [Color.other]
    | move _ _ ht _ _ => cases c <;> simp_all [Color.other]
    | reply _ _ _ replies => exact ih (replies m hm)
  | @reply g live turn claim_ok _ ih =>
    intro opponent
    cases opponent with
    | ended he _ => exact (live _ he).elim
    | claim _ _ claim good => exact ⟨.draw,claim_ok claim,good⟩
    | move m _ _ hm child => exact ih m hm child
    | reply _ ht _ _ => cases who : g.pos.turn <;> cases c <;> simp_all [Color.other]

theorem loss_incompatible {c : Color} {g : Game}
    (loss : Guarantees c.other (fun o => o = winOf c.other) g) :
    ¬ Guarantees c (nonloss c) g := by
  intro safe
  obtain ⟨_,different,same⟩ := compatible safe loss
  exact different same

theorem attack_of_forced_loss {c : Color} {g : Game}
    (loss : Guarantees c.other (fun o => o = winOf c.other) g) : Attack c g.pos g.clock := by
  by_contra absent
  exact loss_incompatible loss (safe_of_not_attack c g absent)

#print axioms safe_of_not_attack
#print axioms compatible
#print axioms loss_incompatible
#print axioms attack_of_forced_loss
end ChessClockDefense

