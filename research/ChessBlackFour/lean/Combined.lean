import Landings

/-! A single policy can protect both a time interval and a number of
entries. The entry count starts *after* Black's second move. -/
namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture BlackH2
open ChessBoundedSearch
set_option maxHeartbeats 2600000

/-- Count a move into the shield twice if it captures, once otherwise.
The first two White moves are covered by the fixed setup and cost nothing. -/
def charge (k b : Nat) (p : Position) (m : Move) : Nat :=
  if 2 < k then b else
  if inside .black m.dst then if capture p m then 0 else b-1 else b

/-- All contracts are tested on White's turn. The two counters mean
remaining White moves and remaining entry units. Either can require play. -/
def Contract (k b : Nat) (p : Position) : Prop :=
  ∃ I : Nat → Nat → Position → Prop, I k b p ∧
  ∀ t u q, I t u q → (0 < t ∨ 0 < u) → ∀ m, Legal q m →
    ¬ Checkmate (play q m) ∧ ((∃ s, Legal (play q m) s) →
      ∃ s, Legal (play q m) s ∧ I (t-1) (charge t u q m) (play (play q m) s))

private inductive Ready : Nat → Nat → Position → Prop where
  | start : Ready 4 2 initial.pos
  | next {p} : stage p → Ready 3 2 p
  | screen {p} : Screen p → Ready 2 2 p
  | time {k p} : Survives k p → Ready k 0 p
  | watch {k b p v i} : k ≤ 1 → State .black v i p → gates .black v p →
      (b = 1 ∨ b = 2 ∧ firstPhase v = true) → Ready k b p

private theorem nextState {k b p v i} (small : k ≤ 2)
    (st : State .black v i p) (gate : gates .black v p)
    (budget : b = 1 ∨ b = 2 ∧ firstPhase v = true)
    (urgent : k = 2 → Screen p ∧ b = 2) (m) (l : Legal p m) :
    ¬ Checkmate (play p m) ∧ ((∃ s, Legal (play p m) s) →
      ∃ s, Legal (play p m) s ∧ Ready (k-1) (charge k b p m) (play (play p m) s)) := by
  rw [charge,if_neg (Nat.not_lt.mpr small)]
  by_cases n : inside .black m.dst
  · rw [if_pos n]
    by_cases cap : capture p m
    · rw [if_pos cap]
      have result : Survives ((k-1)+1) p := by
        by_cases big : k = 2
        · rw [big]; exact two_more (urgent big).1
        · rw [show k-1=0 by omega]; exact from_state st gate
      rw [Survives] at result
      refine ⟨(result m l).1,fun has => ?_⟩
      obtain ⟨r,lr,more⟩ := (result m l).2 has
      exact ⟨r,lr,.time more⟩
    rw [if_neg cap]
    obtain ⟨h,u,taken⟩ := TwoCapture.inbound st l n
    have empty : shell .black v i m.dst = none :=
      Classical.byContradiction (fun full => cap (taken.mpr full))
    have trig : trigger .black v i m.dst :=
      ⟨n,noKing st l,u,fun late => gate.1 late m l,fun stop => stop.2.1 empty⟩
    have how := table _ _ _ _ trig
    obtain ⟨lm,_⟩ := TwoCapture.take h how.1
    refine ⟨fun mat => mat.2 ⟨_,lm⟩,fun _ => ⟨_,lm,?_⟩⟩
    rcases budget with first | ⟨second,phase⟩
    · have low : k ≤ 1 := by
        by_contra bad
        have := (urgent (by omega)).2
        omega
      rw [first,show k-1=0 by omega]
      exact .time trivial
    · obtain ⟨_,next,guarded⟩ :=
        TwoCapture.advance st gate l h how.1 (how.2 phase empty)
      rw [second]
      exact .watch (by omega) next guarded (.inl rfl)
  · rw [if_neg n]
    obtain ⟨_,fit⟩ := TwoCapture.outside st l n
    have turn : (play p m).turn = .black := congrArg Color.other st.turn
    obtain ⟨r,w,j,leg,_,phase,state,late,nz⟩ := quiet turn fit
    refine ⟨fun mat => mat.2 ⟨_,leg⟩,fun _ => ⟨_,leg,
      .watch (by omega) state ⟨fun e => (late e).elim,fun e => (nz e).elim⟩ ?_⟩⟩
    rw [phase]
    exact budget

theorem combined : Contract 4 2 initial.pos := by
  refine ⟨Ready,.start,?_⟩
  intro t u q mem pos m l
  cases mem with
  | start =>
    obtain ⟨leg,st⟩ := setup m l
    exact ⟨fun mat => mat.2 ⟨_,leg⟩,fun _ => ⟨_,leg,.next st⟩⟩
  | next st =>
    obtain ⟨leg,shield⟩ := st m l
    exact ⟨fun mat => mat.2 ⟨_,leg⟩,fun _ => ⟨_,leg,.screen shield⟩⟩
  | screen g =>
    have gate : gates .black 0 _ :=
      ⟨fun h => by contradiction,fun _ x lx land r lr => noD g.1 g.2.1 lx land lr⟩
    exact nextState (by decide) (TwoCapture.init g.1) gate (.inr ⟨rfl,rfl⟩)
      (fun _ => ⟨g,rfl⟩) m l
  | watch low st gate bud =>
    exact nextState (by omega) st gate bud (fun h => by omega) m l
  | time h =>
    have z : charge t 0 q m = 0 := by simp [charge]
    rw [z]
    cases t with
    | zero => omega
    | succ k =>
      rw [Survives] at h
      refine ⟨(h m l).1,fun has => ?_⟩
      obtain ⟨r,lr,more⟩ := (h m l).2 has
      exact ⟨r,lr,.time more⟩

theorem keeps_time {k b p} (h : Contract k b p) : Survives k p := by
  obtain ⟨I,root,step⟩ := h
  induction k generalizing b p with
  | zero => trivial
  | succ k ih =>
    rw [Survives]
    intro m l
    obtain ⟨safe,cont⟩ := step _ _ _ root (.inl (by omega)) m l
    refine ⟨safe,fun has => ?_⟩
    obtain ⟨r,lr,next⟩ := cont has
    exact ⟨r,lr,ih next⟩

#print axioms combined
#print axioms keeps_time
end BlackFour
