import Seven

/-! Immediate knight reversals and the maximum starting clock of a win.
    Attack takes the colour DEFENDING against a forced win. -/
namespace ChessKnightExit
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessClockAttack ChessCastleTrade
open ChessReturnClaims ChessReturnValue ChessRestart ChessSparseCandidates ChessMoveDecisions
open ChessSingleVisits ChessBoundedSearch

set_option maxHeartbeats 32000000
set_option maxRecDepth 32000

/-- Black to move after its knight v has gone out and White's knight has come home. -/
def lone (v : Move) := play (cell wWait v) (back wWait)

def test (u v : Move) :=
  matchesPos (play (cell u v) (back u)) (lone v) &&
  matchesPos (play (lone v) (back v)) initial.pos &&
  decide (Legal (lone v) (back v) ∧ nextClock (lone v) (back v) 0 = 1)

theorem tests : wn.all (fun u => bn.all (test u)) = true := by decide +kernel

theorem unroll {u v : Move} (a : u ∈ wn) (b : v ∈ bn) :
    play (cell u v) (back u) = lone v ∧
    play (lone v) (back v) = initial.pos ∧
    Legal (lone v) (back v) ∧ ∀ k, nextClock (lone v) (back v) k = k + 1 := by
  obtain ⟨ab,z⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tests u a) v b)
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨l,k⟩ := of_decide_eq_true z
  refine ⟨exactPos p,exactPos q,l,fun m => ?_⟩
  unfold nextClock at *
  split <;> simp_all

theorem lateImpossible (d : Color) {k : Nat} (late : credit d initial.pos < k) :
    ¬ Root d k := by
  intro win
  have cap : credit d initial.pos < 150 := by
    have top := at_credit win
    cases top with
    | mate _ h => exact (h.2 ⟨_,(white _).mpr (.inr waiting.1)⟩).elim
    | own _ _ lim _ _ => exact lim
    | reply _ _ lim _ _ => omega
  have sub := le_credit (win.mono (credit d initial.pos + 1) (by omega)) (by omega)
  omega

theorem choice {d : Color} {p : Position} {k : Nat} (t : p.turn ≠ d)
    (a : Attack d p k) :
    ∃ m, Legal p m ∧ Attack d (play p m) (nextClock p m k) := by
  cases a with
  | mate eq _ => exact (t eq).elim
  | own m _ _ l h => exact ⟨m,l,h⟩
  | reply eq _ _ _ _ => exact (t eq).elim

theorem forced {d : Color} {p : Position} {k : Nat} {m : Move} (t : p.turn = d)
    (a : Attack d p k) (l : Legal p m) :
    Attack d (play p m) (nextClock p m k) := by
  cases a with
  | mate _ h => exact (h.2 ⟨m,l⟩).elim
  | own _ ne _ _ _ => exact (ne t).elim
  | reply _ _ _ _ h => exact h m l

def Strike (u v : Move) :=
  ∃ x, Legal (cell u v) x ∧ x ≠ back u ∧
    Attack .black (play (cell u v) x) (nextClock (cell u v) x 2)

def Counter (v : Move) :=
  ∃ y, Legal (lone v) y ∧ y ≠ back v ∧
    Attack .white (play (lone v) y) (nextClock (lone v) y 3)

def Stand (u v : Move) :=
  ∀ x, Legal (cell u v) x → x ≠ back u →
    Attack .white (play (cell u v) x) (nextClock (cell u v) x 2)

/-- If the root cannot be won four ticks later, the third move of
    a White win cannot be a knight retreat against a knight reply. -/
theorem mustStrike {u v : Move} {k : Nat} (a : u ∈ wn) (b : v ∈ bn)
    (h : Attack .black (cell u v) (k+2)) (late : ¬ Root .black (k+4)) :
    Strike u v := by
  obtain ⟨x,l,c⟩ := choice (by exact (by decide : Color.white ≠ Color.black)) h
  refine ⟨x,l,?_,c.mono _ (next_mono _ _ (by omega))⟩
  rintro rfl
  obtain ⟨p,q,r,t⟩ := unroll a b
  have s : nextClock (cell u v) (back u) (k+2) = k+3 := (bnClock a b _).2.2
  rw [s,p] at c
  have w := forced rfl c r
  rw [q,t] at w
  exact late w

theorem mustCounter {u v : Move} {k : Nat} (a : u ∈ wn) (b : v ∈ bn)
    (h : Attack .white (cell u v) (k+2)) (late : ¬ Root .white (k+4)) :
    Counter v ∧ Stand u v := by
  constructor
  · obtain ⟨p,q,_,t⟩ := unroll a b
    have l : Legal (cell u v) (back u) := (bnClock a b 0).2.1
    have s : nextClock (cell u v) (back u) (k+2) = k+3 := (bnClock a b _).2.2
    have c := forced rfl h l
    rw [s,p] at c
    obtain ⟨y,ly,w⟩ := choice (by exact (by decide : Color.black ≠ Color.white)) c
    refine ⟨y,ly,?_,w.mono _ (next_mono _ _ (by omega))⟩
    rintro rfl
    rw [q,t] at w
    exact late w
  · exact fun x l _ => forced rfl (h.mono 2 (by omega)) l

theorem strikeWins {u v : Move} (h : Strike u v) : Attack .black (cell u v) 2 := by
  obtain ⟨x,l,_,w⟩ := h
  exact .own x (by exact (by decide : Color.white ≠ Color.black)) (by decide) l w

theorem counterWins {u v : Move} (a : u ∈ wn) (b : v ∈ bn)
    (h : Counter v ∧ Stand u v) : Attack .white (cell u v) 2 := by
  obtain ⟨⟨y,l,_,w⟩,s⟩ := h
  have leg : Legal (cell u v) (back u) := (bnClock a b 2).2.1
  refine .reply rfl ⟨_,leg⟩ (by decide) (by intros; unfold nextClock; split <;> decide) ?_
  intro x lx
  by_cases e : x = back u
  · subst x
    have clk : nextClock (cell u v) (back u) 2 = 3 := (bnClock a b 2).2.2
    rw [clk,(unroll a b).1]
    exact .own y (by exact (by decide : Color.black ≠ Color.white)) (by decide) l w
  · exact s x lx e

#print axioms unroll
#print axioms lateImpossible
#print axioms mustStrike
#print axioms mustCounter
#print axioms strikeWins
#print axioms counterWins
end ChessKnightExit
