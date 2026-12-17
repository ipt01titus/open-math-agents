import DualBook

/-! An exact repair test for any exceptional set in a column of double pushes. -/
namespace ChessDualValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessReturnTempo

set_option maxHeartbeats 30000000
set_option maxRecDepth 26000

def OutsideSet (f : Fin 8) (E : Move → Prop) :=
  ∀ u, Legal initial.pos u → ¬ E u → ¬ FastWin f u

/-- Among moves other than completing the first pawn push, White can
    avoid defeat after the slow first move and the mirror of u. -/
def Escape (f : Fin 8) (u : Move) :=
  ∃ x, Legal (slow f u).pos x ∧ x ≠ finishPawn f ∧
    ¬ Attack .white (play (slow f u).pos x)
      (nextClock (slow f u).pos x (time2 (single f) (mv u)))

theorem slowTest (f : Fin 8) {u : Move} (l : Legal initial.pos u) :
    BlackWins (slow f u) ↔ FastWin f u ∧ ¬ Escape f u := by
  have z : time2 (single f) (mv u) < 99 := by
    unfold time2
    rw [singleClock]
    unfold nextClock
    split <;> decide
  constructor
  · intro h
    refine ⟨(fastWhite f l).mp (reject f l h),?_⟩
    rintro ⟨x,lx,_,n⟩
    have a := (winAt (single f) (mv u) .white).mp h
    cases a with
    | mate _ m => exact m.2 ⟨_,lx⟩
    | own _ ne _ _ _ => exact ne rfl
    | reply _ _ _ _ k => exact n (k x lx)
  · rintro ⟨w,no⟩
    apply (winAt (single f) (mv u) .white).mpr
    refine Attack.reply rfl ⟨_,(pair f l).2.2.2.1⟩ (by omega) ?_ ?_
    · intro x _
      unfold nextClock
      split <;> omega
    · intro x lx
      by_cases e : x = finishPawn f
      · subst x
        exact (reverseExact f l).mpr w
      · exact Classical.byContradiction fun n => no ⟨x,lx,e,n⟩

variable {f : Fin 8} {E : Move → Prop}

theorem whitePatch (h : OutsideSet f E) :
    WhiteWins initial ↔ ∃ u, Legal initial.pos u ∧ E u ∧ RowWin u := by
  rw [startTest]
  constructor
  · rintro ⟨u,m,pr⟩
    have l : Legal initial.pos u := (exactList_spec verified.1 _).mpr m
    have w := (deletion l).mpr pr
    refine ⟨u,l,?_,w⟩
    by_contra no
    apply h _ l no
    apply (fastWhite f l).mp
    apply (winAt u (doubleReply f) .black).mpr
    have lv := (pair f l).2.1
    cases w with
    | mate _ a => exact (a.2 ⟨_,lv⟩).elim
    | own _ ne _ _ _ => exact (ne rfl).elim
    | reply _ _ _ _ k => exact k _ lv
  · rintro ⟨u,l,_,w⟩
    exact ⟨u,(exactList_spec verified.1 _).mp l,(deletion l).mp w⟩

theorem singlePatch (h : OutsideSet f E) :
    Beaten (single f) ↔ ∃ u, Legal initial.pos u ∧ E u ∧ FastWin f u ∧ ¬ Escape f u := by
  rw [beatenIff]
  constructor
  · rintro ⟨v,l,b⟩
    have a := mirroredLegal l
    have w : BlackWins (slow f (mv v)) := by
      unfold slow
      rw [mv2]
      exact b
    have p := (slowTest f a).mp w
    exact ⟨mv v,a,Classical.byContradiction (fun n => h _ a n p.1),p⟩
  · rintro ⟨u,l,_,p⟩
    exact ⟨mv u,(pair f l).2.2.1,(slowTest f l).mpr p⟩

theorem blackPatch (h : OutsideSet f E) :
    BlackWins initial ↔ OtherStarts f ∧
      ∃ u, Legal initial.pos u ∧ E u ∧ FastWin f u ∧ ¬ Escape f u := by
  rw [allBeaten,← singlePatch h]
  constructor
  · exact fun a => ⟨fun u l _ => a u l,a _ (sl f)⟩
  · rintro ⟨a,b⟩ u l
    by_cases r : u = single f
    · subst u; exact b
    · exact a u l r

/-- A repair for each exceptional row, in both directions. White's
    alternative must only be tested if the original Black reply loses. -/
def Patched (f : Fin 8) (E : Move → Prop) :=
  ∀ u, Legal initial.pos u → E u →
    ¬ RowWin u ∧ (FastWin f u → Escape f u)

theorem patchIff (h : OutsideSet f E) :
    Patched f E ↔ Safe .black initial ∧ Safe .white (initial.next (single f)) := by
  have once : distinctEarlier (initial.next (single f)) := by
    unfold distinctEarlier
    rw [show (initial.next (single f)).earlier = [initial.pos] from rfl]
    simp
  have k : Safe .black initial ↔ ¬ WhiteWins initial :=
    not_not.symm.trans (not_congr white_win).symm
  have a : Safe .white (initial.next (single f)) ↔ ¬ Beaten (single f) :=
    outcome _ _ (of_distinct _ once)
  rw [k,a,whitePatch h,singlePatch h]
  constructor
  · intro t
    exact ⟨fun ⟨u,l,e,w⟩ => (t u l e).1 w,fun ⟨u,l,e,w,n⟩ => n ((t u l e).2 w)⟩
  · rintro ⟨no,ok⟩ u l e
    exact ⟨fun w => no ⟨u,l,e,w⟩,fun w => Classical.byContradiction fun n => ok ⟨u,l,e,w,n⟩⟩

theorem patchDraw (h : OutsideSet f E) (p : Patched f E) :
    Guarantees .white (fun o => o ≠ .blackWins) initial ∧
    Guarantees .black (fun o => o ≠ .whiteWins) initial := by
  refine ⟨(safeIff _).mpr ?_,((patchIff h).mp p).1⟩
  intro b
  obtain ⟨_,u,l,e,w,n⟩ := (blackPatch h).mp b
  exact n ((p _ l e).2 w)

#print axioms slowTest
#print axioms whitePatch
#print axioms singlePatch
#print axioms blackPatch
#print axioms patchIff
#print axioms patchDraw
end ChessDualValue
