import ChessLocalPivot
namespace ChessPawnChain
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessRestart ChessPawnScores ChessOpeningValueTable
open ChessSparseCandidates ChessRankSwap

def slow (g : Game) (f : File) := g.next (whiteMove (s f))
def fastEnd (g : Game) (f : File) (u : Move) := (g.next u).next (blackMove (d f))
def slowEnd (g : Game) (f : File) (v : Move) := ((slow g f).next v).next (follow f)

def pair (g : Game) (f : File) (v : Move) : Bool :=
  let u := mv v
  decide (Legal g.pos u ∧ Legal (g.next u).pos (blackMove (d f)) ∧
    Legal ((slow g f).next v).pos (follow f) ∧
    (fastEnd g f u).clock = 0 ∧ (slowEnd g f v).clock = 0) &&
  ChessFrontierSame.samePosition (pos (fastEnd g f u).pos) (slowEnd g f v).pos

def test (g : Game) (f : File) : Bool :=
  decide (Legal g.pos (whiteMove (s f)) ∧ Legal (slow g f).pos (mv (whiteMove (s f)))) &&
  allLegal g.pos (fun u => decide (Legal (g.next u).pos (blackMove (d f)))) &&
  allLegal (slow g f).pos (fun v => !decide (Legal (slow g f).pos v) || pair g f v)

def centre (g : Game) (f : File) : Game := (slow g f).next (mv (whiteMove (s f)))
def Remaining (g : Game) (f : File) := ∀ u, Legal g.pos u → u ≠ whiteMove (s f) →
    Safe .black (fastEnd g f u)

private theorem reset {g : Game} {m : Move} (hist : ChessIrreversible.Past g)
    (leg : Legal g.pos m) (zero : (g.next m).clock = 0) (c : Color) :
    Safe c (g.next m) ↔ Safe c ⟨(g.next m).pos,0,[]⟩ :=
  (ChessClockRoot.after_reset hist leg zero c).trans (ChessClockRoot.fresh c _ 0).symm

theorem pivot {g : Game} {f : File} (turn : g.pos.turn = .white) (hist : ChessIrreversible.Past g) (ok : test g f = true) (holds : Remaining g f)
    (middle : Safe .white (centre g f) ∧ Safe .black (centre g f)) :
    Safe .white g ∧ Safe .black g := by
  obtain ⟨⟨start,fast⟩,pairs⟩ : (decide (Legal g.pos (whiteMove (s f)) ∧
      Legal (slow g f).pos (mv (whiteMove (s f)))) = true ∧
      allLegal g.pos (fun u => decide (Legal (g.next u).pos (blackMove (d f)))) = true) ∧
      allLegal (slow g f).pos (fun v =>
        !decide (Legal (slow g f).pos v) || pair g f v) = true := by
    simpa only [test,Bool.and_eq_true] using ok
  obtain ⟨leg,probe⟩ := of_decide_eq_true start
  have tb (u : Move) : (g.next u).pos.turn = .black := by
    change g.pos.turn.other = .black
    rw [turn]; rfl
  have tw (u v : Move) : ((g.next u).next v).pos.turn = .white := by
    change g.pos.turn.other.other = .white
    rw [turn]; rfl
  constructor
  · apply pick turn leg
    apply face (m := mv (whiteMove (s f))) (by change (g.next _).pos.turn ≠ .white; rw [tb]; decide) probe
    intro v lv
    by_cases central : v = mv (whiteMove (s f))
    · subst v; exact middle.1
    have diff : mv v ≠ whiteMove (s f) := fun e => central (by simpa only [mv2] using congrArg mv e)
    have pv := (allLegal_spec ..).mp pairs v lv
    have good : pair g f v = true := by simpa [lv] using pv
    obtain ⟨facts,same⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨lu,lf,ls,zf,zs⟩ := of_decide_eq_true facts
    apply pick (tw _ _) ls
    have fromFast := (reset (ChessIrreversible.past_next hist lu) lf zf .black).mp (holds _ lu diff)
    have sw := (ChessRankSwap.freshSwap .black _ 0).mpr fromFast
    apply (reset (ChessIrreversible.past_next (ChessIrreversible.past_next hist leg) lv) ls zs .white).mpr
    change Safe .white ⟨(slowEnd g f v).pos,0,[]⟩
    change Safe .white ⟨pos (fastEnd g f (mv v)).pos,0,[]⟩ at sw
    unfold Safe at sw ⊢
    rw [ChessClockRoot.fresh] at sw ⊢
    exact (not_congr (ChessClockSame.attack_iff (ChessFrontierSame.sound same))).mp sw
  · apply face (m := whiteMove (s f)) (by rw [turn]; decide) leg
    intro u lu
    by_cases central : u = whiteMove (s f)
    · subst u
      exact pick (tb _) probe middle.2
    · exact pick (tb _) (of_decide_eq_true ((allLegal_spec ..).mp fast u lu)) (holds _ lu central)


def Ends : Game → List File → Game
  | g, [] => g
  | g, f :: fs => Ends (centre g f) fs

def Tests : Game → List File → Bool
  | _, [] => true
  | g, f :: fs => test g f && Tests (centre g f) fs

def SideDefences : Game → List File → Prop
  | _, [] => True
  | g, f :: fs => Remaining g f ∧ SideDefences (centre g f) fs

/-- Each listed file transfers a full-game draw back across one pair of pawn moves. -/
theorem chain {g : Game} (turn : g.pos.turn = .white) (past : ChessIrreversible.Past g)
    (fs : List File) (tests : Tests g fs = true) (sides : SideDefences g fs)
    (ending : Safe .white (Ends g fs) ∧ Safe .black (Ends g fs)) :
    Safe .white g ∧ Safe .black g := by
  induction fs generalizing g with
  | nil => exact ending
  | cons f fs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp tests
    obtain ⟨head,tail⟩ := sides
    apply pivot turn past one head
    have pack := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp one).1).1
    obtain ⟨w,b⟩ := of_decide_eq_true pack
    apply ih (g := centre g f) _ (ChessIrreversible.past_next (ChessIrreversible.past_next past w) b) rest tail ending
    change g.pos.turn.other.other = .white
    rw [turn]; rfl

theorem fromInitial (fs : List File) (tests : Tests initial fs = true) (sides : SideDefences initial fs)
    (ending : Safe .white (Ends initial fs) ∧ Safe .black (Ends initial fs)) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  chain rfl ChessIrreversible.initial_past fs tests sides ending

#print axioms pivot
#print axioms chain
#print axioms fromInitial
end ChessPawnChain
