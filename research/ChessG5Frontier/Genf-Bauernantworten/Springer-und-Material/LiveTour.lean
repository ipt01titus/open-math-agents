import Excursion
import ClockSplit

/-! The excursion consists of legal game moves, not just legal board
    transformations. Every earlier state has a cooperative route to mate. -/
namespace ChessKnightExcursion
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions ChessClockRows

set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

def Playable : Game → List Move → Prop
  | g, [] => ∀ o, ¬ Ended g o
  | g, m :: ms => (∀ o, ¬ Ended g o) ∧ Legal g.pos m ∧ Playable (g.next m) ms

private theorem nextReach {g : Game} {xs : List Move} (ok : lawful g xs = true) :
    Relation.ReflTransGen Next g.pos (xs.foldl Game.next g).pos := by
  induction xs generalizing g with
  | nil => exact .refl
  | cons m t ih =>
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp ok
    exact (ih h).head ⟨m,of_decide_eq_true l,rfl⟩

private def quick : List Move :=
  [⟨(5,1),(5,2),none⟩,⟨(4,6),(4,4),none⟩,⟨(6,1),(6,3),none⟩,⟨(3,7),(7,3),none⟩]

private theorem alive : ¬ Dead initial.pos := by
  let g := quick.foldl Game.next initial
  have lawQ : lawful initial quick = true := by decide +kernel
  have checkedQ : InCheck g.pos.board g.pos.turn := by decide +kernel
  have noneQ : exactList g.pos [] = true := by decide +kernel
  have mate : Checkmate g.pos := ⟨checkedQ,fun ⟨m,l⟩ => List.not_mem_nil ((exactList_spec noneQ m).mp l)⟩
  exact fun dead => dead ⟨g.pos,nextReach lawQ,mate⟩

private theorem earlier {g : Game} {xs : List Move}
    (clean : distinctEarlier (xs.foldl Game.next g)) : distinctEarlier g := by
  induction xs generalizing g with
  | nil => exact clean
  | cons m t ih =>
    have step := ih (g := g.next m) clean
    unfold distinctEarlier at *
    exact (List.nodup_cons.mp step).2

private theorem route {g : Game} {xs : List Move}
    (lawfulPath : lawful g xs = true) (simplePath : distinctEarlier (xs.foldl Game.next g))
    (endBoard : (xs.foldl Game.next g).pos = initial.pos)
    (bound : g.clock + xs.length < 150) : Playable g xs := by
  induction xs generalizing g with
  | nil =>
    change g.pos = initial.pos at endBoard
    have d := of_distinct .white (g := g) simplePath
    have existsL : ∃ m, Legal g.pos m :=
      ⟨wWait,by rw [endBoard]; exact (white _).mpr (.inr waiting.1)⟩
    change g.clock + 0 < 150 at bound
    rw [Playable]
    rintro o (⟨mate,_⟩ | ⟨_,_,st|dead|five|lim⟩)
    · exact mate.2 existsL
    · exact st.2 existsL
    · rw [endBoard] at dead; exact alive dead
    · exact d.no_repeat (by decide) five
    · omega
  | cons m t ih =>
    have d := of_distinct .white (earlier simplePath)
    have path := nextReach lawfulPath
    rw [endBoard] at path
    obtain ⟨l,ok⟩ := Bool.and_eq_true_iff.mp lawfulPath
    have l' := of_decide_eq_true l
    rw [List.length_cons] at bound
    have nextBound : (g.next m).clock + t.length < 150 := by
      change nextClock g.pos m g.clock + t.length < 150
      unfold nextClock; split <;> omega
    refine ⟨?_,l',ih ok simplePath endBoard nextBound⟩
    rintro o (⟨mate,_⟩ | ⟨_,_,st|dead|five|lim⟩)
    · exact mate.2 ⟨m,l'⟩
    · exact st.2 ⟨m,l'⟩
    · apply alive
      rintro ⟨q,future,mat⟩
      exact dead ⟨q,path.trans future,mat⟩
    · exact d.no_repeat (by decide) five
    · omega

theorem playable : Playable initial tour :=
  route law unique standard (by rw [hundred.1]; decide)

theorem mayClaim : CanClaimDraw reached :=
  .inr (.inl hundred.2.ge)

theorem tourValue (d : Color) : Safe d reached ↔ ¬ Root d 100 := by
  rw [outcome d reached (of_distinct d unique),standard,hundred.2]
  rfl

theorem whiteSafe : Safe .white reached := (tourValue .white).mpr (blackClaim (by decide))

theorem winExactly : WhiteWins reached ↔ PawnWin := by
  rw [white_win,tourValue,not_not,whiteLate (by decide : 98 ≤ 100) (by decide)]

theorem winsAtStart (w : WhiteWins reached) : WhiteWins initial :=
  (wins (d := .black) (k := 0)).mp ((whiteSplit (by decide : 0 < 150)).mpr (.inl (winExactly.mp w)))

#print axioms playable
#print axioms mayClaim
#print axioms tourValue
#print axioms whiteSafe
#print axioms winExactly
#print axioms winsAtStart
end ChessKnightExcursion
