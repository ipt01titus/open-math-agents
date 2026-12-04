import ChessHistorySearch

/-! A sufficient horizon for non-loss when the designated player uses optional draw claims. -/
namespace ChessClaimHorizon
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch

/-- Count future clock resets until the game enters a certified non-loss region. -/
structure ResetBudget where
  domain : Position → Prop
  cutoff : Position → Prop
  certified : ∀ c (g : Game), domain g.pos → cutoff g.pos → Guarantees c (nonloss c) g
  value : Position → Nat
  next_mem : ∀ {p m}, domain p → Legal p m → domain (play p m)
  mono : ∀ {p m}, domain p → Legal p m → ¬ cutoff (play p m) → value (play p m) ≤ value p
  strict : ∀ {p m}, domain p → Legal p m → ¬ cutoff (play p m) →
    (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) →
    value (play p m) < value p

/-- The extra opponent ply is needed if the clock is high and the opponent declines to claim. -/
def countdown (c : Color) (turn : Color) (clock : Nat) : Nat :=
  max (100 - clock) (if turn = c then 0 else 1)

def horizon (r : ResetBudget) (c : Color) (g : Game) : Nat :=
  100 * r.value g.pos + countdown c g.pos.turn g.clock

/-- A quiet move cannot cross 100 on a turn of the designated player who has no available claim.
On the opponent's turn a quiet move can cross 100, handing the claim to the designated player. -/
theorem decreases (r : ResetBudget) {c : Color} {g : Game} {m : Move}
    (mem : r.domain g.pos) (hm : Legal g.pos m)
    (uncut : ¬ r.cutoff (play g.pos m)) (pass : g.pos.turn = c → ¬ CanClaimDraw g) :
    horizon r c (g.next m) < horizon r c g := by
  have monotone := r.mono mem hm uncut
  have flip : (g.next m).pos.turn = g.pos.turn.other := rfl
  have pos : (g.next m).pos = play g.pos m := rfl
  unfold horizon countdown
  rw [flip, pos]
  by_cases reset : g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none
  · have drop := r.strict mem hm uncut reset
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

private theorem draw_ok (c : Color) : nonloss c .draw := by
  cases c <;> simp [nonloss, winOf, Color.other]

private theorem mate_ok {c t : Color} (other : t ≠ c) : nonloss c (winOf t.other) := by
  cases c <;> cases t <;> simp_all [nonloss, winOf, Color.other]

private theorem active {g : Game} (live : ∀ o, ¬ Ended g o) : Active g := by
  have nm : ¬ Checkmate g.pos := fun h => live _ (.inl ⟨h,rfl⟩)
  have noDraw : ¬ (Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock) :=
    fun h => live .draw (.inr ⟨nm,rfl,h⟩)
  exact ⟨nm,fun h => noDraw (.inl h),fun h => noDraw (.inr (.inr (.inl h))),
    Nat.lt_of_not_ge (fun h => noDraw (.inr (.inr (.inr h))))⟩

theorem sufficient (r : ResetBudget) (c : Color) (n : Nat) {g : Game} (mem : r.domain g.pos)
    (enough : horizon r c g < n) (hold : Held c n g) : Guarantees c (nonloss c) g := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    obtain ⟨safe, step⟩ := hold
    by_cases done : ∃ o, Ended g o
    · obtain ⟨o,he⟩ := done
      apply Guarantees.ended he
      rcases he with ⟨hm,rfl⟩ | ⟨_,rfl,_⟩
      · exact mate_ok (safe hm)
      · exact draw_ok c
    · have live : ∀ o, ¬ Ended g o := fun o ho => done ⟨o,ho⟩
      have cont := step (active live)
      have child (m : Move) (hm : Legal g.pos m) (pass : g.pos.turn = c → ¬ CanClaimDraw g)
          (held : Held c n (g.next m)) : Guarantees c (nonloss c) (g.next m) := by
        have nextMem := r.next_mem mem hm
        by_cases hit : r.cutoff (play g.pos m)
        · exact r.certified c (g.next m) nextMem hit
        · have drop := decreases r (c := c) mem hm hit pass
          exact ih nextMem (by omega) held
      by_cases turn : g.pos.turn = c
      · by_cases can : CanClaimDraw g
        · exact .claim live turn can (draw_ok c)
        · rw [if_pos turn] at cont
          obtain ⟨m,hm,held⟩ := cont.resolve_left can
          exact .move m live turn hm (child m hm (fun _ => can) held)
      · rw [if_neg turn] at cont
        apply Guarantees.reply live turn (fun _ => draw_ok c)
        intro m hm
        exact child m hm (fun h => (turn h).elim) (cont m hm)

theorem exact_at (r : ResetBudget) (c : Color) (g : Game) (mem : r.domain g.pos) :
    Guarantees c (nonloss c) g ↔ Held c (horizon r c g + 1) g :=
  ⟨necessary c _, sufficient r c _ mem (by omega)⟩

#print axioms decreases
#print axioms exact_at
end ChessClaimHorizon
