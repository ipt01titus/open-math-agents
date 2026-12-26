import UnlimitedCertificates

/-! Indexed clock graphs, directly sufficient for R2.H2 in the
local exact-rule model. Each edge checks the full board equality and
clock inequality. Unlike a bounded landing test, this includes every
legal White move, without imposing a landing or wait limit. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions
structure ClockIndexEdge where
  m : Move
  child : Nat
structure ClockIndexRow where
  p : Position
  c : Nat
  edges : List ClockIndexEdge

def plainClockRows (rows : Array ClockIndexRow) : List ClockRow :=
  rows.toList.map fun a => ⟨a.p,a.c⟩

def clockAtB (rows : Array ClockIndexRow) (i : Nat) (p : Position) (c : Nat) : Bool :=
  match rows[i]? with
  | none => false
  | some a => posEqB a.p p && decide (a.c ≤ c)

theorem clockAt_sound (rows : Array ClockIndexRow) (i : Nat) (p : Position) (c : Nat)
    (h : clockAtB rows i p c = true) : ClockCovers (plainClockRows rows) p c := by
  unfold clockAtB at h
  split at h
  · contradiction
  · rename_i a ha
    simp only [Bool.and_eq_true,posEqB_iff,decide_eq_true_eq] at h
    obtain ⟨eq,le⟩ := h
    refine ⟨⟨a.p,a.c⟩,List.mem_map.mpr ⟨a,?_,rfl⟩,eq,le⟩
    obtain ⟨hi,he⟩ := Array.getElem?_eq_some_iff.mp ha
    subst a
    exact List.getElem_mem (by simpa using hi)

def clockEdgeB (rows : Array ClockIndexRow) (a : ClockIndexRow) (m : Move) : Bool :=
  a.edges.any fun e => decide (e.m = m) &&
    clockAtB rows e.child (play a.p m) (afterClock a.p a.c m)

theorem clockEdge_sound (rows : Array ClockIndexRow) (a : ClockIndexRow) (m : Move)
    (h : clockEdgeB rows a m = true) :
    ClockCovers (plainClockRows rows) (play a.p m) (afterClock a.p a.c m) := by
  simp only [clockEdgeB,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,_,_,child⟩ := h
  exact clockAt_sound _ _ _ _ child

def clockIndexedRowB (rows : Array ClockIndexRow) (a : ClockIndexRow) : Bool :=
  notLostB a.p && (if a.c < 100 then
    if a.p.turn = .black then
      (a.edges.any fun e => decide (Legal a.p e.m) &&
        clockAtB rows e.child (play a.p e.m) (afterClock a.p a.c e.m))
      || (legalMoves a.p).isEmpty
    else everyMove a.p (clockEdgeB rows a)
  else true)

def clockIndexedGraphB (rows : Array ClockIndexRow) : Bool :=
  rows.toList.all (clockIndexedRowB rows)

theorem clockIndexedRow_sound (rows : Array ClockIndexRow) (a : ClockIndexRow)
    (h : clockIndexedRowB rows a = true) :
    ClockRowRule (plainClockRows rows) ⟨a.p,a.c⟩ := by
  unfold clockIndexedRowB at h
  simp only [Bool.and_eq_true,notLostB_iff] at h
  refine ⟨h.1,fun small => ?_⟩
  have step := h.2
  rw [if_pos small] at step
  by_cases turn : a.p.turn = .black
  · rw [if_pos turn] at step
    simp only [ClockRow.p,ClockRow.c,turn,↓reduceIte]
    intro has
    rw [Bool.or_eq_true] at step
    rcases step with yes | no
    · simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨e,_,legal,child⟩ := yes
      exact ⟨e.m,legal,clockAt_sound _ _ _ _ child⟩
    · exact ((legal_empty a.p).mp no has).elim
  · rw [if_neg turn,everyMove_iff] at step
    simp only [turn,↓reduceIte]
    intro m hm
    exact clockEdge_sound rows a m (step m hm)

theorem clockIndexedGraph_sound (rows : Array ClockIndexRow)
    (good : clockIndexedGraphB rows = true) :
    clockGraphB (plainClockRows rows) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp ht
  rw [← eq]
  exact (clockRowB_iff _ _).mpr (clockIndexedRow_sound _ _ (List.all_eq_true.mp good a ha))

theorem clockIndexed_H2 (rows : Array ClockIndexRow) (i : Nat)
    (good : clockIndexedGraphB rows = true)
    (root : clockAtB rows i initial.pos 0 = true) : H2 :=
  concrete_graph_H2 _ (clockIndexedGraph_sound rows good)
    ((clockCoverB_iff _ _ _).mpr (clockAt_sound rows i _ _ root))

#print axioms clockIndexedGraph_sound
#print axioms clockIndexed_H2
end ChessStaticThreshold
