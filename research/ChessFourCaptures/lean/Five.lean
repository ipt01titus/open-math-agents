import Prologue
import EarlyContact

/-!
Five-move approach using exactly the 22-square region of Fortress.
The a- and h-files of the third rank may contain arbitrary enemies.
The two premises are independent: reachability before the first entry
is separated from closure after the fifth move.
-/
namespace FourCapture.Five
open OMA.S_wp_first_move_advantage_in_chess FirstCapture ChessMoveDecisions Fortress

def action (d : Color) (i : Nat) : Move × Kind :=
  match i with
  | 0 => (⟨home d 1,third d 2,none⟩,.knight)
  | 1 => (⟨row d 3,third d 3,none⟩,.pawn)
  | 2 => (⟨home d 2,third d 4,none⟩,.bishop)
  | 3 => (⟨home d 3,home d 2,none⟩,.queen)
  | _ => (⟨home d 6,third d 5,none⟩,.knight)

/-- Friendly placement after i prescribed moves. -/
def formation (d : Color) : Nat → Board
  | 0 => fun x =>
    if x.2 = homeRank d then some ⟨d,backRank x.1⟩
    else if x.2 = pawnRank d then some ⟨d,.pawn⟩ else none
  | n+1 =>
    let (m,k) := action d n
    put (formation d n) m.src m.dst ⟨d,k⟩

private def Plan (d : Color) (b c : Board) (m : Move) (k : Kind) :=
  ok d c ∧ m.promotion = none ∧
    (pushPlan d b c m.src m.dst ∨ waitPlan d b c m.src m.dst k)
private instance (d : Color) (b c : Board) (m : Move) (k : Kind) :
    Decidable (Plan d b c m k) := by unfold Plan; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem plans (d : Color) : ∀ i : Fin 5,
    Plan d (formation d i) (formation d (i.val+1)) (action d i).1 (action d i).2 := by
  cases d <;> decide +kernel

theorem advance {d : Color} {i : Nat} {p : Position}
    (bound : i < 5) (t : p.turn = d) (fit : Fits d (formation d i) p.board) :
    let m := (action d i).1
    Legal p m ∧ ¬ capture p m ∧ Ready d (formation d (i+1)) (play p m) := by
  have run {m : Move} {k : Kind} (plan : Plan d (formation d i) (formation d (i+1)) m k) :
      Legal p m ∧ ¬ capture p m ∧ Ready d (formation d (i+1)) (play p m) := by
    obtain ⟨a,s,prom⟩ := m
    obtain ⟨o,pr,how⟩ := plan
    change prom = none at pr
    subst prom
    rcases how with pushHere | waitHere
    · exact push t fit o pushHere
    · exact waitMove t fit o waitHere
  exact run (plans d ⟨i,bound⟩)

private theorem initialFits (d : Color) :
    Fits d (formation d 0) initial.pos.board := by
  constructor
  · unfold localEq
    cases d <;> decide +kernel
  · unfold away
    cases d <;> decide +kernel

/-- R.Q.KB.R, PPP.PPPP and ..NPBN.. in defender coordinates. -/
def target (d : Color) (s : Square) : Option Piece :=
  let f := s.1
  if s.2 = homeRank d then
    match f.val with
    | 0 | 7 => some ⟨d,.rook⟩
    | 2 => some ⟨d,.queen⟩
    | 4 => some ⟨d,.king⟩
    | 5 => some ⟨d,.bishop⟩
    | _ => none
  else if s.2 = pawnRank d then
    if f = 3 then none else some ⟨d,.pawn⟩
  else if s.2 = passedRank d then
    match f.val with
    | 3 => some ⟨d,.pawn⟩
    | 4 => some ⟨d,.bishop⟩
    | 2 | 5 => some ⟨d,.knight⟩
    | _ => none
  else none

theorem reached (d : Color) : formation d 5 = target d := by
  apply funext
  cases d <;> decide +kernel

def playNext (d : Color) (i : Nat) (g : Game) := g.next (action d i).1

/-- Reachable defensive turns along the prescribed opening, with no enemy
entry onto the 22 local squares. The original game history is retained. -/
inductive Visit (d : Color) : Nat → Game → Prop where
  | white : d = .white → Visit d 0 initial
  | black (m : Move) : d = .black → (∀ o, ¬ Ended initial o) → Legal initial.pos m →
      Visit d 0 (initial.next m)
  | next {i g} (m : Move) :
      Visit d i g → i < 4 → (∀ o, ¬ Ended g o) → Legal g.pos (action d i).1 →
      (∀ o, ¬ Ended (playNext d i g) o) → Legal (playNext d i g).pos m →
      ¬ inside d m.dst → Visit d (i+1) ((playNext d i g).next m)

-- The first two moves coincide with the earlier three-capture approach.
private def constantChoice (_ : Position) := false

private theorem sameStart {d : Color} {g : Game} (v : Visit d 0 g) :
    Fortress.Approach.Visit d constantChoice 0 false g := by
  cases v with
  | white eq => exact .white eq
  | black r eq live lr => exact .black r eq live lr

theorem afterFirst {d : Color} {g : Game}
    (v : Visit d 0 g) (m : Move)
    (l : Legal (playNext d 0 g).pos m) : ¬ inside d m.dst :=
  Fortress.Approach.afterKnight (sameStart v) m l

theorem afterSecond {g : Game}
    (v : Visit .white 1 g) (m : Move)
    (l : Legal (playNext .white 1 g).pos m) : ¬ inside .white m.dst := by
  have v' : Fortress.Approach.Visit .white constantChoice 1 false g := by
    cases v with
    | next r prev bound live leg act lr out =>
      exact .next r (sameStart prev) bound live leg act lr out
  exact Fortress.Approach.afterPawn v' m l

/-- The outstanding first entries occur after defensive moves 3–4 against
White or 2–4 against Black. The prior moves are required to be live. -/
def Contacts (d : Color) : Prop :=
  ∀ i g, Visit d i g → 1 ≤ i → i < 4 → (d = .white → 2 ≤ i) →
    (∀ o, ¬ Ended g o) → Legal g.pos (action d i).1 →
    let a := playNext d i g
    (∀ o, ¬ Ended a o) → ∀ m, Legal a.pos m → inside d m.dst →
      stages d (if capture a.pos m then 3 else 4) (a.next m)

/-- Independent closure obligation at the stated target. -/
def Closure (d : Color) : Prop :=
  ∀ g : Game, g.pos.turn = d.other → g.pos.enPassant = none →
    Fits d (target d) g.pos.board → stages d 4 g

/-- All other replies permit the next prescribed move. -/
theorem reduction (d : Color) (early : Contacts d) (close : Closure d) :
    stages d 4 initial := by
  have build (i : Nat) (g : Game) (v : Visit d i g) (bound : i < 5)
      (t : g.pos.turn = d) (fit : Fits d (formation d i) g.pos.board) :
      stages d 4 g := by
    induction eq : 4 - i using Nat.strong_induction_on generalizing i g with
    | h k ih =>
      obtain ⟨l,q,ready⟩ := advance bound t fit
      apply TwoCapture.ownStep t l
      intro live
      rw [if_neg q]
      by_cases last : i = 4
      · subst i
        have atEnd : Ready d (target d) (playNext d 4 g).pos := by
          rw [← reached]
          exact ready
        exact close _ atEnd.turn atEnd.ep atEnd.fit
      have lt : i < 4 := by omega
      let a := playNext d i g
      have st : Ready d (formation d (i+1)) a.pos := ready
      change stages d 4 a
      apply TwoCapture.otherStep (fun z => opp d (st.turn.symm.trans z))
      intro m lm active
      by_cases entry : inside d m.dst
      · have one : 1 ≤ i := by
          by_contra fail
          have z : i = 0 := by omega
          subst i
          exact afterFirst v m lm entry
        have two : d = .white → 2 ≤ i := by
          intro w
          subst w
          by_contra fail
          have z : i = 1 := by omega
          subst i
          exact afterSecond v m lm entry
        exact early i g v one lt two live l active m lm entry
      obtain ⟨nc,post⟩ := outside st lm entry
      rw [if_neg nc]
      have back : (a.next m).pos.turn = d :=
        (congrArg Color.other st.turn).trans (opp2 d)
      have visit : Visit d (i+1) (a.next m) := .next m v lt live l active lm entry
      exact ih (4 - (i+1)) (by omega) _ _ visit (by omega) back post rfl
  cases d with
  | white =>
    exact build 0 _ (.white rfl) (by decide) rfl (initialFits .white)
  | black =>
    apply TwoCapture.otherStep (by decide)
    intro m l live
    have start : Ready .black (formation .black 0) initial.pos :=
      ⟨rfl,rfl,initialFits .black,by decide +kernel⟩
    obtain ⟨nc,fit⟩ := outside start l (Fortress.Approach.firstOutside m l)
    rw [if_neg nc]
    exact build 0 _ (.black m rfl live l) (by decide) rfl fit

theorem conditional_both (early : ∀ d, Contacts d) (close : ∀ d, Closure d) :
    stages .white 4 initial ∧ stages .black 4 initial :=
  ⟨reduction .white (early .white) (close .white),
   reduction .black (early .black) (close .black)⟩

#print axioms afterFirst
#print axioms afterSecond
#print axioms advance
#print axioms reached
#print axioms reduction
#print axioms conditional_both
end FourCapture.Five
