import FortressCheck
import Certificate

/-!
Arbitrarily many quiet moves are allowed. The invariant is needed only
on the opponent's turn. The game argument is never reset, so all clocks,
castling rights and prior positions in the original definition are retained.
-/
namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ThreeCapture

def invariant (d : Color) (n : Nat) (p : Position) :=
  ∃ v : Mode, n = extra v + 1 ∧ Ready d (layout d v) p

variable {d : Color} {v w : Mode} {p : Position} {s a : Square} {k : Kind}

theorem exchange_answer (h : Hit d (layout d v) p s)
    (j : exchange d v s a k w) :
    Answer (invariant d) (remaining d v s) p := by
  obtain ⟨l,c,ep,fit⟩ := take (layouts d v) h j.1
  generalize e : remaining d v s = n
  cases n with
  | zero => exact answer_last (fun mate => mate.2 ⟨_,l⟩)
  | succ n =>
    cases n with
    | zero => exact answer_finish l c
    | succ n =>
      obtain ⟨budget,eq⟩ := j.2 (by omega)
      apply answer_take l c
      refine ⟨w,by omega,congrArg Color.other h.turn,ep,⟨?_,fit.remote⟩,layouts d w⟩
      exact fun x near => (eq x near).trans (fit.eq x near)

theorem respond (w : Ready d (layout d v) p) (m : Move) (l : Legal p m) :
    Answer (invariant d) (if capture p m then extra v else extra v + 1) (play p m) := by
  by_cases n : inside d m.dst
  · obtain ⟨h,possible,cap⟩ := inbound w l n
    rw [if_congr cap rfl rfl]
    change Answer (invariant d) (remaining d v m.dst) (play p m)
    have plan := responseTable d v m.dst n
    unfold valid at plan
    split at plan
    · exact (possible plan).elim
    split at plan
    · rw [plan.1]
      exact answer_last (benign w h plan.2)
    split at plan
    · rw [plan.1]
      exact answer_last (escape w.layout h plan.2)
    exact exchange_answer h plan
  · obtain ⟨nc,fit⟩ := outside w l n
    rw [if_neg nc]
    have t : (play p m).turn = d := (congrArg Color.other w.turn).trans (opp2 d)
    obtain ⟨keep,plan⟩ := quietTable d v
    obtain ⟨leg,quiet,state⟩ := waitMove t fit (layouts d (nextWait v)) plan
    exact answer_quiet leg quiet ⟨_,congrArg Nat.succ keep,state⟩

theorem sound (d : Color) (g : Game) (n : Nat) (h : invariant d n g.pos) :
    stages d n g := by
  have turn : g.pos.turn = d.other := by
    obtain ⟨_,_,w⟩ := h
    exact w.turn
  apply alternating d (invariant d) _ g n turn h
  rintro k p ⟨v,e,w⟩ _ m l
  have eq := Nat.succ.inj e
  rw [eq]
  exact respond w m l

/-- Enter any of the certified modes with its indicated capture budget. -/
theorem transfer (d : Color) (g : Game) (v : Mode) (t : g.pos.turn = d.other)
    (ep : g.pos.enPassant = none) (fit : Fits d (layout d v) g.pos.board) :
    stages d (extra v + 1) g :=
  sound d g _ ⟨v,rfl,t,ep,fit,layouts d v⟩

/-- After Nc3, d3, Qd2, e3, Nf3 in a quiet opening, the hypotheses are
satisfied. The formation alone suffices, regardless of earlier moves. -/
theorem settled (d : Color) (g : Game) (t : g.pos.turn = d.other)
    (ep : g.pos.enPassant = none) (fit : Fits d (layout d 0) g.pos.board) :
    stages d 3 g := transfer d g 0 t ep fit

#print axioms sound
#print axioms transfer
#print axioms settled
end Fortress
