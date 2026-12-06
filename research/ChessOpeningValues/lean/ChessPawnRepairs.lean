import ChessPawnPairValues

/-! A flexible defence from the normal initial position. Only winning exceptions to a file's fixed double reply need to be repaired. -/
namespace ChessPawnRepairs
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessPairIndex ChessPawnScores
open ChessMoveDecisions ChessSparseCandidates
abbrev Opening := Fin 20
abbrev File := Fin 8

def whiteMove (u : Opening) := wmove (20*u.val)
def blackMove (v : Opening) := bmove v.val
def cell (u v : Opening) := (initial.next (whiteMove u)).next (blackMove v)
def s (f : File) : Opening := ⟨singleIndex f,by
  have all : ∀ i : File, singleIndex i < 19 := by decide +kernel
  have := all f; omega⟩
def d (f : File) : Opening := ⟨singleIndex f+1,by
  have all : ∀ i : File, singleIndex i < 19 := by decide +kernel
  have := all f; omega⟩

theorem cell_eq (u v : Opening) : cell u v = start (20*u.val+v.val) := by
  have hi := v.isLt
  simp [cell, whiteMove, blackMove, start, wmove, bmove, Nat.add_mod, Nat.mod_eq_of_lt hi,
    show (20*u.val+v.val)/20=u.val by omega]

theorem legal (u v : Opening) : Legal initial.pos (whiteMove u) ∧
    Legal (initial.next (whiteMove u)).pos (blackMove v) := by
  have all : ∀ a b : Opening, Legal initial.pos (whiteMove a) ∧ Legal (initial.next (whiteMove a)).pos (blackMove b) := by decide +kernel
  exact all u v

theorem whiteCovered (m : Move) (l : Legal initial.pos m) : ∃ u : Opening, m = whiteMove u := by
  have all : allLegal initial.pos (fun m => decide (∃ i : Opening, m = whiteMove i)) = true := by decide +kernel
  exact of_decide_eq_true ((allLegal_spec ..).mp all m l)

theorem blackCovered (u : Opening) (m : Move) (l : Legal (initial.next (whiteMove u)).pos m) : ∃ v : Opening, m = blackMove v := by
  have all : ∀ i : Opening, allLegal (initial.next (whiteMove i)).pos (fun m => decide (∃ v : Opening, m = blackMove v)) = true := by decide +kernel
  exact of_decide_eq_true ((allLegal_spec ..).mp (all u) m l)

theorem endedWithMove {g : Game} {m : Move} (ok : Legal g.pos m) {o : Outcome}
    (ends : Ended g o) (c : Color) : ChessBoundedSearch.nonloss c o := by
  rcases ends with ⟨mate,_⟩ | ⟨_,rfl,_⟩
  · exact (mate.2 ⟨m,ok⟩).elim
  · exact draw_ok c

theorem pick {c : Color} {g : Game} (t : g.pos.turn = c) {m : Move} (leg : Legal g.pos m)
    (child : Safe c (g.next m)) : Safe c g := by
  classical
  by_cases fin : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := fin; exact .ended h (endedWithMove leg h c)
  · exact .move m (fun o h => fin ⟨o,h⟩) t leg child

theorem face {c : Color} {g : Game} (t : g.pos.turn ≠ c) {m : Move} (leg : Legal g.pos m)
    (all : ∀ m, Legal g.pos m → Safe c (g.next m)) : Safe c g := by
  classical
  by_cases fin : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := fin; exact .ended h (endedWithMove leg h c)
  · exact .reply (fun o h => fin ⟨o,h⟩) t (fun _ => draw_ok c) all

/-- Black may change its reply separately after each White opening. White's first move is the single step on f. -/
theorem root_of_repairedExceptions (f : File) (fix : ∀ u : Opening,
    Guarantees .white (fun o => o = .whiteWins) (cell u (d f)) →
      Safe .white (cell (s f) u) ∧ ∃ v : Opening, Safe .black (cell u v)) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  classical
  have ds (u : Opening) : cell u (d f) = direct f u := by
    rw [cell_eq]; change start (20*u.val + (singleIndex f+1)) = _; rw [← Nat.add_assoc]; rfl
  have ss (u : Opening) : cell (s f) u = slow f u := cell_eq ..
  have rows (u : Opening) : Safe .white (cell (s f) u) ∧ ∃ v : Opening, Safe .black (cell u v) := by
    by_cases w : Guarantees .white (fun o => o = .whiteWins) (cell u (d f))
    · exact fix u w
    · have b : Safe .black (cell u (d f)) := by by_contra no; exact w (ChessOutcomeDuality.win_iff.mpr no)
      refine ⟨?_,d f,b⟩
      by_contra lost
      have bl : Guarantees .black (fun o => o = .blackWins) (cell (s f) u) := ChessOutcomeDuality.win_iff.mpr lost
      rw [ss] at bl
      have two := (lossForcesWin f u).2 ((pointsMeaning _).2.2.mpr bl)
      rw [ds] at w
      exact w ((pointsMeaning _).1.mp two)
  constructor
  · apply pick (m := whiteMove (s f)) rfl (legal (s f) 0).1
    apply face (m := blackMove 0) (by intro h; cases h) (legal (s f) 0).2
    intro m l
    obtain ⟨v,rfl⟩ := blackCovered (s f) m l
    exact (rows v).1
  · apply face (m := whiteMove 0) (by intro h; cases h) (legal 0 0).1
    intro m l
    obtain ⟨u,rfl⟩ := whiteCovered m l
    obtain ⟨v,hv⟩ := (rows u).2
    exact pick rfl (legal u v).2 hv

#print axioms root_of_repairedExceptions
end ChessPawnRepairs
