import ReturnDelete

/-! A pivot with White's natural second pawn step excluded. -/
namespace ChessReturnTempo
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessKnightExcursion

set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

def centre (f : Fin 8) := cell (single f) (mv (single f))
def FastWin (f : Fin 8) (u : Move) := Attack .black (fast f u).pos 0

def Outside (f : Fin 8) :=
  ∀ u, Legal initial.pos u → u ≠ single f → ¬ FastWin f u

/-- White beats every response except possibly the single-step mirror. -/
def OtherReplies (f : Fin 8) :=
  ∀ v, Legal (first (single f)) v → v ≠ mv (single f) →
    Attack .black (cell (single f) v) (time2 (single f) v)

/-- Black beats all first moves except possibly this single step. -/
def OtherStarts (f : Fin 8) :=
  ∀ u, Legal initial.pos u → u ≠ single f → Attack .white (first u) (tick u)

def AtCentre (c : Color) (f : Fin 8) (x : Move) :=
  Attack c (play (centre f) x) (nextClock (centre f) x 0)

def AlternativeWin (f : Fin 8) :=
  ∃ x, Legal (centre f) x ∧ x ≠ finishPawn f ∧ AtCentre .black f x

def AlternativeHold (f : Fin 8) :=
  ∃ x, Legal (centre f) x ∧ x ≠ finishPawn f ∧ ¬ AtCentre .white f x

theorem sl (f : Fin 8) : Legal initial.pos (single f) :=
  (pair f ((white _).mpr (.inr waiting.1))).1

theorem mirroredLegal {f : Fin 8} {v : Move}
    (l : Legal (first (single f)) v) : Legal initial.pos (mv v) := by
  have check : ∀ i : Fin 8, allLegal (first (single i))
      (fun m => decide (Legal initial.pos (mv m))) = true := by decide +kernel
  exact of_decide_eq_true ((allLegal_spec ..).mp (check f) v l)

theorem directClock (f : Fin 8) {u : Move} (l : Legal initial.pos u) :
    time2 u (doubleReply f) = 0 := by
  have z := (pair f l).2.2.2.2.1
  unfold time2
  unfold nextClock at z ⊢
  split <;> simp_all

theorem centreClock (f : Fin 8) : time2 (single f) (mv (single f)) = 0 := by
  have q : ∀ i : Fin 8, time2 (single i) (mv (single i)) = 0 := by decide +kernel
  exact q f

theorem reverseExact (f : Fin 8) {u : Move} (l : Legal initial.pos u) :
    Attack .white (play (cell (single f) (mv u)) (finishPawn f))
      (nextClock (cell (single f) (mv u)) (finishPawn f) (time2 (single f) (mv u))) ↔
    FastWin f u := by
  obtain ⟨_,_,_,_,_,z,_,_,mirror⟩ := pair f l
  unfold time2 FastWin
  rw [singleClock]
  change Attack .white (completed f u).pos
    (nextClock (slow f u).pos (finishPawn f) (nextClock (first (single f)) (mv u) 0)) ↔ _
  rw [z,← ChessClockSame.attack_iff (c := .white) (k := 0) mirror]
  exact ⟨fun h => by simpa only [pos2,Color.other] using attackF h,fun h => attackF h⟩

theorem centreLoss (f : Fin 8) :
    AtCentre .white f (finishPawn f) ↔ FastWin f (single f) := by
  have eq := reverseExact f (sl f)
  rw [centreClock] at eq
  exact eq

/-- A common test for the full list, the pawn sublist, or one single step. -/
theorem subsetPivot {f : Fin 8} {rows : List Move}
    (legal : ∀ u ∈ rows, Legal initial.pos u) (includeF : single f ∈ rows)
    (h : ∀ u ∈ rows, u ≠ single f → ¬ FastWin f u) :
    (∃ u ∈ rows, Pruned u) ↔ OtherReplies f ∧ AlternativeWin f := by
  constructor
  · rintro ⟨u,mem,pr⟩
    have l := legal u mem
    have a := (deletion l).mpr pr
    have all (v) (lv : Legal (first u) v) : Attack .black (cell u v) (time2 u v) := by
      unfold RowWin at a
      cases a with
      | mate _ m => exact (m.2 ⟨v,lv⟩).elim
      | own _ nt _ _ _ => exact (nt rfl).elim
      | reply _ _ _ _ r => exact r v lv
    have eq : u = single f := by
      by_contra n
      have loss := all _ (pair f l).2.1
      rw [directClock f l] at loss
      exact h u mem n loss
    subst u
    refine ⟨fun v lv _ => all v lv,?_⟩
    obtain ⟨x,lx,allow,cont⟩ := pr _ (pair f l).2.2.1
    unfold Continue at cont
    rw [centreClock] at cont
    exact ⟨x,lx,fun eq => allow f rfl eq (mv2 _),cont⟩
  · rintro ⟨others,x,lx,_,a⟩
    have row : RowWin (single f) := by
      unfold RowWin
      rw [singleClock]
      apply Attack.reply rfl ⟨_,(pair f (sl f)).2.2.1⟩ (by decide)
      · intro v _
        unfold nextClock
        split <;> decide
      · intro v lv
        by_cases eq : v = mv (single f)
        · subst v
          have z := centreClock f
          unfold time2 at z
          rw [singleClock] at z
          rw [z]
          exact .own x (by intro eq; cases eq) (by decide) lx a
        · have step := others v lv eq
          unfold time2 at step
          rw [singleClock] at step
          exact step
    exact ⟨single f,includeF,(deletion (sl f)).mp row⟩


theorem singleCriterion (f : Fin 8) :
    RowWin (single f) ↔ OtherReplies f ∧ AlternativeWin f := by
  have one := subsetPivot (f := f) (rows := [single f])
    (by intro u m; rw [List.mem_singleton] at m; rw [m]; exact sl f)
    (List.mem_singleton.mpr rfl)
    (by intro u m ne; exact (ne (List.mem_singleton.mp m)).elim)
  rw [deletion (sl f)]
  simpa only [List.mem_singleton,exists_eq_left] using one

theorem whitePivot {f : Fin 8} (h : Outside f) :
    WhiteWins initial ↔ OtherReplies f ∧ AlternativeWin f := by
  have legal : ∀ u ∈ openings, Legal initial.pos u :=
    fun u mem => (exactList_spec verified.1 u).mpr mem
  exact startTest.trans (subsetPivot legal ((exactList_spec verified.1 _).mp (sl f))
    (fun u mem => h u (legal u mem)))

theorem blackPivot {f : Fin 8} (h : Outside f) :
    BlackWins initial ↔ OtherStarts f ∧ FastWin f (single f) ∧ ¬ AlternativeHold f := by
  rw [show BlackWins initial ↔ Root .white 0 from (wins (d := .white) (k := 0)).symm]
  constructor
  · intro root
    have all (u) (l : Legal initial.pos u) : Attack .white (first u) (tick u) := by
      unfold Root at root
      cases root with
      | mate _ m => exact (m.2 ⟨u,l⟩).elim
      | own _ nt _ _ _ => exact (nt rfl).elim
      | reply _ _ _ _ r => exact r u l
    refine ⟨fun u l _ => all u l,?_⟩
    have row := all _ (sl f)
    cases row with
    | mate t _ => cases t
    | reply t _ _ _ _ => cases t
    | own v _ _ lv afterV =>
      have uLegal := mirroredLegal lv
      have strike : ∀ x, Legal (cell (single f) v) x →
          Attack .white (play (cell (single f) v) x)
            (nextClock (cell (single f) v) x (time2 (single f) v)) := by
        intro x lx
        cases afterV with
        | mate _ m => exact (m.2 ⟨x,lx⟩).elim
        | own _ nt _ _ _ => exact (nt rfl).elim
        | reply _ _ _ _ r => exact r x lx
      have eq : mv v = single f := by
        by_contra n
        apply h _ uLegal n
        apply (reverseExact f uLegal).mp
        rw [mv2]
        have leg := (pair f uLegal).2.2.2.1
        change Legal (cell (single f) (mv (mv v))) (finishPawn f) at leg
        rw [mv2] at leg
        exact strike _ leg
      have ev : v = mv (single f) := by rw [← eq,mv2]
      subst v
      rw [centreClock] at strike
      refine ⟨(centreLoss f).mp (strike _ (pair f (sl f)).2.2.2.1),?_⟩
      rintro ⟨x,lx,_,avoid⟩
      exact avoid (strike x lx)
  · rintro ⟨other,fastWin,noAlt⟩
    apply Attack.reply rfl ⟨_,sl f⟩ (by decide)
    · intro u _
      unfold nextClock
      split <;> decide
    · intro u lu
      by_cases eq : u = single f
      · subst u
        change Attack .white (first (single f)) (tick (single f))
        have playCentre : Attack .white (centre f) 0 := by
          apply Attack.reply rfl ⟨_,(pair f (sl f)).2.2.2.1⟩ (by decide)
          · intro x _
            unfold nextClock
            split <;> decide
          · intro x lx
            by_cases e : x = finishPawn f
            · subst x; exact (centreLoss f).mpr fastWin
            · exact Classical.byContradiction fun n => noAlt ⟨x,lx,e,n⟩
        apply Attack.own (mv (single f)) (by intro eq; cases eq)
          (by rw [singleClock]; decide) (pair f (sl f)).2.2.1
        change Attack .white (centre f) (time2 (single f) (mv (single f)))
        rw [centreClock]
        exact playCentre
      · exact other u lu eq

#print axioms reverseExact
#print axioms centreLoss
#print axioms singleCriterion
#print axioms whitePivot
#print axioms blackPivot
end ChessReturnTempo
