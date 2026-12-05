import ChessRepeatValue
import ChessPawnRoomLine

namespace ChessHistorySignature
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessRepeatValue

/-- Each position at which another legal move was made was still playable. -/
def PlayedPast (g : Game) := ∀ p ∈ g.earlier, ¬ Checkmate p

theorem PlayedPast.next {g : Game} (old : PlayedPast g) {m : Move} (hm : Legal g.pos m) :
    PlayedPast (g.next m) := by
  intro p mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · exact fun mate => mate.2 ⟨m,hm⟩
  · exact old p earlier

theorem played {g h : Game} {n : Nat} (path : ChessPawnRoomLine.Played g n h) (old : PlayedPast g) :
    PlayedPast h := by
  induction path with
  | stop => exact old
  | move m live hm sub ih => exact ih (old.next hm)

/-- Positions represented at least twice in the list preceding the current position. -/
def twice (g : Game) (p : Position) := 2 ≤ visits p g.earlier

theorem twice_nonmate {g : Game} (old : PlayedPast g) (p : Position) (two : twice g p) :
    ¬ Checkmate p := by
  classical
  intro mate
  have never (q : Position) (mem : q ∈ g.earlier) : ¬ Same p q :=
    fun eq => old q mem ((ChessClockSame.checkmate_iff eq).mp mate)
  have zero : visits p g.earlier = 0 := by
    simpa [visits,List.filter_eq_nil_iff] using never
  change 2 ≤ visits p g.earlier at two
  omega

theorem exact_value (c : Color) (g : Game) (old : PlayedPast g) :
    ChessRestart.Safe c g ↔ ¬ ChessRepeatGuard.Attack (twice g) c g.pos g.clock ∨
      Repeated 5 g ∨ (g.pos.turn = c ∧ twice g g.pos) := by
  apply full
  · intro p absent _ _
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge absent)
  · exact fun _ h => h
  · exact twice_nonmate old

theorem same_left {p q : Position} (h : Same p q) (r : Position) : Same p r ↔ Same q r := by
  have symm {a b : Position} (e : Same a b) : Same b a :=
    ⟨e.1.symm,e.2.1.symm,e.2.2.1.symm,e.2.2.2.1.symm,fun s => (e.2.2.2.2 s).symm⟩
  have trans {a b d : Position} (e : Same a b) (f : Same b d) : Same a d :=
    ⟨e.1.trans f.1,e.2.1.trans f.2.1,e.2.2.1.trans f.2.2.1,e.2.2.2.1.trans f.2.2.2.1,
      fun s => (e.2.2.2.2 s).trans (f.2.2.2.2 s)⟩
  exact ⟨trans (symm h),trans h⟩

theorem visits_same {p q : Position} (h : Same p q) (xs : List Position) :
    visits p xs = visits q xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [visits_cons,visits_cons,ih,propext (same_left h a)]

/-- A sufficient exact signature for both colours, including games already at a repetition. -/
theorem equivalent {g h : Game} (gp : PlayedPast g) (hp : PlayedPast h)
    (board : Same g.pos h.pos) (clock : g.clock = h.clock)
    (seen : ∀ p, twice g p ↔ twice h p) (five : Repeated 5 g ↔ Repeated 5 h) (c : Color) :
    ChessRestart.Safe c g ↔ ChessRestart.Safe c h := by
  have flags : twice g = twice h := funext (fun p => propext (seen p))
  have current : twice h g.pos = twice h h.pos := by unfold twice; rw [visits_same board]
  rw [exact_value c g gp,exact_value c h hp,flags,clock,board.2.1,current,propext five,
    propext (ChessRepeatGuard.attack_iff (B := twice h) (c := c) (k := h.clock) board)]

#print axioms exact_value
#print axioms equivalent
end ChessHistorySignature
