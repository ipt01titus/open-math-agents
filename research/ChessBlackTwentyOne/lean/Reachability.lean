import Stationary

/-! Policy verification is pure graph reachability. A failed
certificate must not hide an illegal prescribed Black move.
The checker can use overlapping classes/cyclic certificates; its
concrete-to-abstract simulation hypotheses are explicit. -/
namespace ChessStaticThreshold
open ChessB7Rules

abbrev Node := Position × Nat

def Ready (s : BoardPolicy) (v : Node) : Prop :=
  NotLost v.1 ∧ (v.2 < 100 → v.1.turn = .black →
    (∃ m, Legal v.1 m) → Legal v.1 (s v.1))

def Edge (s : BoardPolicy) (a b : Node) : Prop :=
  a.2 < 100 ∧ ∃ m, Legal a.1 m ∧ (a.1.turn = .black → m = s a.1) ∧
    b = (play a.1 m,afterClock a.1 a.2 m)

inductive Reach (s : BoardPolicy) (start : Node) : Node → Prop
  | root : Reach s start start
  | next {a b : Node} : Reach s start a → Edge s a b → Reach s start b

theorem ready_of_policy (s : BoardPolicy) (v : Node)
    (h : PolicySafe s v.1 v.2) : Ready s v := by
  obtain ⟨nm,step⟩ := h 1
  refine ⟨nm,fun small turn has => ?_⟩
  have x := step small
  rw [if_pos turn] at x
  exact (x has).1

theorem policy_edge (s : BoardPolicy) {a b : Node}
    (h : PolicySafe s a.1 a.2) (e : Edge s a b) : PolicySafe s b.1 b.2 := by
  obtain ⟨small,m,hm,choice,rfl⟩ := e
  intro n
  have step := (h (n+1)).2 small
  by_cases turn : a.1.turn = .black <;> simp only [turn,↓reduceIte] at step
  · rw [choice turn]
    exact (step ⟨m,hm⟩).2
  · exact step m hm

theorem policy_reachability (s : BoardPolicy) (v : Node) :
    PolicySafe s v.1 v.2 ↔ ∀ b, Reach s v b → Ready s b := by
  constructor
  · intro h b hb
    apply ready_of_policy
    induction hb with
    | root => exact h
    | next _ e ih => exact policy_edge s ih e
  · intro cert n
    have prove (k : Nat) : ∀ a, Reach s v a → PolicySafeN s k a.1 a.2 := by
      induction k with
      | zero => intro a _; trivial
      | succ k ih =>
        intro a ha
        obtain ⟨nm,rule⟩ := cert a ha
        refine ⟨nm,fun small => ?_⟩
        have child (m : Move) (hm : Legal a.1 m) (ch : a.1.turn = .black → m = s a.1) :
            PolicySafeN s k (play a.1 m) (afterClock a.1 a.2 m) :=
          ih _ (.next ha ⟨small,m,hm,ch,rfl⟩)
        by_cases turn : a.1.turn = .black <;> simp only [turn,↓reduceIte]
        · intro has
          have legal := rule small turn has
          exact ⟨legal,child _ legal (fun _ => rfl)⟩
        · exact fun m hm => child m hm (fun h => (turn h).elim)
    exact prove n v .root

-- A finite graph checker: good and successor lists are executable.
-- Membership in the certificate is explicit, and every cycle is
-- accepted only if all its vertices and all outgoing edges pass.
def checked {α : Type} [DecidableEq α] (good : α → Bool)
    (out : α → List α) (nodes : List α) : Bool :=
  nodes.all fun a => good a && (out a).all fun b => nodes.contains b

theorem checked_local {α : Type} [DecidableEq α] (good : α → Bool)
    (out : α → List α) (nodes : List α) (h : checked good out nodes = true)
    (a : α) (ha : a ∈ nodes) : good a = true ∧ ∀ b ∈ out a, b ∈ nodes := by
  unfold checked at h
  have loc := List.all_eq_true.mp h a ha
  have both : good a = true ∧ (out a).all (fun b => nodes.contains b) = true := by
    simpa using loc
  refine ⟨both.1,fun b hb => ?_⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp both.2 b hb)

theorem graph_certificate {α : Type} [DecidableEq α]
    (s : BoardPolicy) (v : Node) (repr : α → Node → Prop)
    (good : α → Bool) (out : α → List α) (nodes : List α)
    (covers : ∃ a ∈ nodes, repr a v)
    (sound : ∀ a b, repr a b → good a = true → Ready s b)
    (sim : ∀ a b c, repr a b → Edge s b c → ∃ t ∈ out a, repr t c)
    (verified : checked good out nodes = true) : PolicySafe s v.1 v.2 := by
  apply (policy_reachability s v).mpr
  have covered (b : Node) (hb : Reach s v b) : ∃ a ∈ nodes, repr a b := by
    induction hb with
    | root => exact covers
    | next _ he ih =>
      obtain ⟨a,ha,rep⟩ := ih
      obtain ⟨t,ht,rel⟩ := sim a _ _ rep he
      exact ⟨t,(checked_local good out nodes verified a ha).2 _ ht,rel⟩
  intro b hb
  obtain ⟨a,ha,rep⟩ := covered b hb
  exact sound a b rep (checked_local good out nodes verified a ha).1

theorem graph_H2 {α : Type} [DecidableEq α]
    (s : BoardPolicy) (repr : α → Node → Prop)
    (good : α → Bool) (out : α → List α) (nodes : List α)
    (covers : ∃ a ∈ nodes, repr a (initial.pos,0))
    (sound : ∀ a b, repr a b → good a = true → Ready s b)
    (sim : ∀ a b c, repr a b → Edge s b c → ∃ t ∈ out a, repr t c)
    (verified : checked good out nodes = true) : H2 := by
  have safe : Safe initial.pos 0 := fun n => policy_safe_sound s n _ _
    (graph_certificate s (initial.pos,0) repr good out nodes covers sound sim verified n)
  obtain ⟨T,lab,mem⟩ := (all_depths_iff initial.pos 0 (by decide)).mp safe
  exact sufficient T lab (Nat.eq_zero_of_le_zero mem)

-- Dominance pruning for the clock: larger clocks are never harder
-- when the prescribed move depends on the position alone.
theorem pure_clock_mono (s : BoardPolicy) (n : Nat) (p : Position)
    {a b : Nat} (le : a ≤ b) (h : PolicySafeN s n p a) :
    PolicySafeN s n p b := by
  induction n generalizing p a b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨nm,step⟩ := h
    refine ⟨nm,fun small => ?_⟩
    have next := step (by omega)
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at next ⊢
    · intro has
      obtain ⟨legal,ok⟩ := next has
      exact ⟨legal,ih _ (clock_mono p (s p) le) ok⟩
    · exact fun m hm => ih _ (clock_mono p m le) (next m hm)

#print axioms policy_reachability
#print axioms graph_certificate
#print axioms graph_H2
#print axioms pure_clock_mono
end ChessStaticThreshold
