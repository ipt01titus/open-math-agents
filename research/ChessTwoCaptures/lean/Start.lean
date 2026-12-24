import Base
import Thirty

/-!
Two successive knight moves reach the initial defensive formation. A capture
by the opponent before the second move is met by an immediate recapture.
Credit: @ipt01titus.
-/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
open FirstCapture ChessBoundedSearch

variable {d : Color} {g : Game} {n : Nat} {m : Move}

/-- A live choice or reply gives the next stage according to whether the
move captures. Earlier automatic endings are handled separately. -/
theorem stage_move (turn : g.pos.turn = d) (lm : Legal g.pos m)
    (take : capture g.pos m → stages d n (g.next m))
    (pass : ¬ capture g.pos m → stages d (n+1) (g.next m)) :
    stages d (n+1) g := by
  rw [stages]
  by_cases live : ∀ o, ¬ Ended g o
  · exact .move m live turn lm take pass
  · push Not at live
    obtain ⟨o,e⟩ := live
    apply Through.ended e
    rcases e with ⟨mat,_⟩|⟨_,rfl,_⟩
    · exact (mat.2 ⟨m,lm⟩).elim
    · exact draw d

theorem stage_reply (turn : g.pos.turn ≠ d)
    (take : ∀ m, Legal g.pos m → capture g.pos m → stages d n (g.next m))
    (pass : ∀ m, Legal g.pos m → ¬ capture g.pos m → stages d (n+1) (g.next m)) :
    stages d (n+1) g := by
  rw [stages]
  by_cases live : ∀ o, ¬ Ended g o
  · exact .reply live turn take pass
  · push Not at live
    obtain ⟨o,e⟩ := live
    apply Through.ended e
    rcases e with ⟨_,rfl⟩|⟨_,rfl,_⟩
    · rw [opposite turn,opp2]
      cases d <;> simp [nonloss,winOf,Color.other]
    · exact draw d

theorem last_take (turn : g.pos.turn = d) (lm : Legal g.pos m)
    (cap : capture g.pos m) : stages d 1 g := by
  apply stage_move turn lm _ (fun nc => (nc cap).elim)
  intro _
  rw [stages]
  intro eq
  change g.pos.turn.other = d at eq
  rw [turn] at eq
  exact (opp d eq).elim

def toC (d : Color) : Move := ⟨(1,homeRank d),(2,passedRank d),none⟩
def toH (d : Color) : Move := ⟨(6,pawnRank d),(7,passedRank d),none⟩

def answer (d : Color) (p : Position) (m : Move) : Prop :=
  if capture p m then
    Legal (play p m) (toH d) ∧ capture (play p m) (toH d)
  else
    Legal (play p m) (toC d) ∧ ¬ capture (play p m) (toC d) ∧
    StartPos d (play (play p m) (toC d))

instance (d : Color) (p : Position) (m : Move) : Decidable (answer d p m) := by
  unfold answer
  infer_instance

def AfterFirst (d : Color) (p : Position) : Prop :=
  ∀ m, Legal p m → answer d p m

instance (d : Color) (p : Position) : Decidable (AfterFirst d p) := by
  unfold AfterFirst
  infer_instance

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem white_setup : AfterFirst .white (play initial.pos (first .white)) := by
  decide +kernel

/-- Partition the twenty first moves by origin file to limit peak memory
during kernel reduction. -/
private def group (i : Fin 8) : Prop :=
  ∀ m, Legal initial.pos m → m.src.1 = i →
    AfterFirst .black (play (play initial.pos m) (first .black))

private instance (i : Fin 8) : Decidable (group i) := by
  unfold group
  infer_instance

private theorem file0 : group 0 := by decide +kernel
private theorem file1 : group 1 := by decide +kernel
private theorem file2 : group 2 := by decide +kernel
private theorem file3 : group 3 := by decide +kernel
private theorem file4 : group 4 := by decide +kernel
private theorem file5 : group 5 := by decide +kernel
private theorem file6 : group 6 := by decide +kernel
private theorem file7 : group 7 := by decide +kernel

theorem black_setup : ∀ m, Legal initial.pos m →
    AfterFirst .black (play (play initial.pos m) (first .black)) := by
  intro m lm
  have split : ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide
  rcases split m.src.1 with h|h|h|h|h|h|h|h
  · exact file0 m lm h
  · exact file1 m lm h
  · exact file2 m lm h
  · exact file3 m lm h
  · exact file4 m lm h
  · exact file5 m lm h
  · exact file6 m lm h
  · exact file7 m lm h

private theorem fromReady
    (close : ∀ h : Game, StartPos d h.pos → stages d 2 h)
    (r : Ready d g.pos) (t : AfterFirst d (play g.pos (first d))) : stages d 2 g := by
  apply stage_move r.1 r.2.1 (fun c => (r.2.2.1 c).elim)
  intro _
  have who : (g.next (first d)).pos.turn = d.other := congrArg Color.other r.1
  have back (m : Move) : ((g.next (first d)).next m).pos.turn = d :=
    (congrArg Color.other who).trans (opp2 d)
  apply stage_reply (show (g.next (first d)).pos.turn ≠ d from fun eq => opp d (who.symm.trans eq))
  · intro m l c
    have a := t m l
    change capture (play g.pos (first d)) m at c
    rw [answer,if_pos c] at a
    exact last_take (back m) a.1 a.2
  · intro m l c
    have a := t m l
    change ¬ capture (play g.pos (first d)) m at c
    rw [answer,if_neg c] at a
    exact stage_move (back m) a.1 (fun x => (a.2.1 x).elim) (fun _ => close _ a.2.2)

theorem start (d : Color) (close : ∀ g : Game, StartPos d g.pos → FirstCapture.stages d 2 g) :
    FirstCapture.stages d 2 initial := by
  cases d with
  | white => exact fromReady close white_ready white_setup
  | black =>
    apply stage_reply (by decide)
    · exact fun m l c => ((black_ready m l).1 c).elim
    · exact fun m l _ => fromReady close (black_ready m l).2 (black_setup m l)

#print axioms start
end TwoCapture
