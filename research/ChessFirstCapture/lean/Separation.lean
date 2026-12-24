import PolicyLine
import Thirty

/-! A strict difference between the first two tests on reachable positions. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessShuttle ChessBoundedSearch

theorem unmated {d : Color} {g : Game} {A : Game → Prop} (x : Through d A g) :
    Unmated d g := by
  intro t mat
  have loss : Ended g (winOf d.other) := .inl ⟨mat,by rw [t]⟩
  cases x with
  | ended e good =>
    rcases e with ⟨_,rfl⟩|⟨no,_⟩
    · exact good (by rw [t])
    · exact no mat
  | claim live _ _ | move _ live _ _ _ _ | reply live _ _ _ => exact live _ loss

theorem weaker (d : Color) (n : Nat) (g : Game) :
    stages d (n+1) g → stages d n g := by
  induction n generalizing g with
  | zero => exact unmated
  | succ n ih =>
    intro h
    exact transport (I := fun _ => True) (A := stages d (n+1)) (B := stages d n)
      (fun _ _ i _ _ => i) (fun _ _ _ _ _ => ih _) h trivial

theorem separation (d : Color) :
    stages d 1 (atCheck d) ∧ ¬ stages d 2 (atCheck d) := by
  have v : LiveRoute (atCheck d) [reply d, finish d] :=
    live_suffix (ms := path d) (live d)
  rw [LiveRoute,LiveRoute,LiveRoute] at v
  obtain ⟨active,noClaim,leg,active2,_,leg2,mate⟩ := v
  obtain ⟨t,_,_,cap,_,_,cap2,turn,_⟩ := forced d
  have foe : (atMateInOne d).pos.turn ≠ d := by
    change (atCheck d).pos.turn.other ≠ d
    rw [t]
    exact opp d
  have fail : ¬ stages d 1 (atMateInOne d) := by
    intro x
    rw [stages] at x
    cases x with
    | ended e _ => exact active2 _ e
    | claim _ e _ | move _ _ e _ _ _ => exact foe e
    | reply _ _ take _ => exact take (finish d) leg2 cap2 turn mate
  constructor
  · rw [stages]
    exact .move (reply d) active t leg (fun _ eq => (foe eq).elim) (fun q => (q cap).elim)
  · intro x
    rw [stages] at x
    cases x with
    | ended e _ => exact active _ e
    | claim _ _ c => exact noClaim c
    | move m _ _ legal take _ =>
      have eq := (unique d m).mp legal
      subst m
      exact fail (take cap)
    | reply _ diff _ _ => exact diff t

#print axioms weaker
#print axioms separation
end FirstCapture
