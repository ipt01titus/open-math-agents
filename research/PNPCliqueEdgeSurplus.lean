import Mathlib

/-!
# CLIQUE with an upper bound on the number of excess edges
Contributor: @ipt01titus. The parameter k is the required clique size.
The running-time discussion uses explicit adjacency matrices. The formal
statements concern finite graphs, branching calls and the padding map.
-/

namespace OMA.CliqueEdgeSurplus

open Finset SimpleGraph

variable {V : Type*}

def HasClique (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, G.IsNClique k S

section Eligible
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def eligible (r : ℕ) : Finset V := univ.filter fun v => r ≤ G.degree v

theorem clique_subset_eligible {r : ℕ} {S : Finset V}
    (h : G.IsNClique (r+1) S) : S ⊆ eligible G r := by
  intro v hv
  have sub : S.erase v ⊆ G.neighborFinset v := by
    intro w hw
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    exact (G.mem_neighborFinset v w).mpr (h.isClique hv hmem hne.symm)
  have hc := Finset.card_le_card sub
  simpa [eligible, Finset.card_erase_of_mem hv, h.card_eq] using hc

omit [DecidableEq V] in
theorem eligible_mul_le (r : ℕ) :
    (eligible G r).card * r ≤ 2 * G.edgeFinset.card := by
  calc
    _ = ∑ _v ∈ eligible G r, r := by simp
    _ ≤ ∑ v ∈ eligible G r, G.degree v :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v, G.degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
    _ = _ := G.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
theorem eligible_card_le {r t : ℕ} (hr : 0 < r)
    (he : G.edgeFinset.card ≤ (r+1).choose 2 + t) :
    (eligible G r).card ≤ r+1 + 2*t/r := by
  have hbase : (r+1)*r = (r+1).choose 2 * 2 := by
    simpa using Nat.add_one_mul_choose_eq r 1
  have hmul := eligible_mul_le G r
  by_cases hb : (eligible G r).card ≤ r+1
  · exact hb.trans (Nat.le_add_right _ _)
  · have hsub : ((eligible G r).card - (r+1)) * r ≤ 2*t := by
      rw [Nat.sub_mul]
      omega
    exact (Nat.sub_le_iff_le_add.mp ((Nat.le_div_iff_mul_le hr).mpr hsub)).trans_eq (Nat.add_comm ..)
end Eligible

/-- Add t mutually adjacent vertices adjacent to every original vertex. -/
def pad (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V ⊕ Fin t) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => a ≠ b
    | .inl _, .inr _ | .inr _, .inl _ => True
  symm := by
    constructor
    rintro (a | a) (b | b) h <;> first | exact G.adj_symm h | exact Ne.symm h | trivial
  loopless := by constructor; rintro (a | a) <;> simp

instance (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : DecidableRel (pad G t).Adj :=
  fun a b => by cases a <;> cases b <;> dsimp [pad] <;> infer_instance

theorem pad_correct (G : SimpleGraph V) (k t : ℕ) :
    HasClique (pad G t) (k+t) ↔ HasClique G k := by
  classical
  constructor
  · rintro ⟨S, h⟩
    have hc := S.card_toLeft_add_card_toRight
    have hb : S.toRight.card ≤ t := by simpa using S.toRight.card_le_univ
    obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq
      (show k ≤ S.toLeft.card by have := h.card_eq; omega)
    refine ⟨T, ⟨?_, hsize⟩⟩
    intro a ha b hb' hab
    exact h.isClique (Finset.mem_toLeft.mp (hT ha)) (Finset.mem_toLeft.mp (hT hb'))
      (fun heq => hab (Sum.inl.inj heq))
  · rintro ⟨S, h⟩
    refine ⟨S.disjSum (Finset.univ : Finset (Fin t)), ⟨?_, by simp [h.card_eq]⟩⟩
    rintro (a | a) ha (b | b) hb hab
    · exact h.isClique (by simpa using ha) (by simpa using hb) (fun e => hab (congrArg Sum.inl e))
    · trivial
    · trivial
    · exact fun e => hab (congrArg Sum.inr e)

private theorem choose_add_bound (a b : ℕ) :
    (a+b).choose 2 ≤ a.choose 2 + b*(a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+(b+1) = (a+b)+1 by omega, Nat.choose_succ_succ' (a+b) 1, Nat.choose_one_right]
    nlinarith

/-- The nonnegative excess is measured by natural subtraction. Thus an
instance with fewer than choose(K,2) edges satisfies the upper promise too. -/
theorem pad_surplus [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k d : ℕ) (hd : 0 < d) :
    let n := Fintype.card V
    let t := (n+1)^d
    let K := k+t
    ((pad G t).edgeFinset.card - K.choose 2)^d ≤ 2^d * K^(d+1) := by
  dsimp only
  let n := Fintype.card V
  let t := (n+1)^d
  let K := k+t
  change ((pad G t).edgeFinset.card - K.choose 2)^d ≤ 2^d*K^(d+1)
  have ht : n+1 ≤ t := Nat.le_self_pow (by omega) _
  have htk : t ≤ K := Nat.le_add_left _ _
  have hn : n ≤ K := by omega
  have hg : (pad G t).edgeFinset.card ≤ (t+n).choose 2 := by
    simpa [n, Nat.add_comm] using (pad G t).card_edgeFinset_le_card_choose_two
  have hc := choose_add_bound t n
  have hchoose := Nat.choose_le_choose 2 htk
  have hprod : n*(t+n) ≤ (2*(n+1))*K := by
    nlinarith [Nat.mul_le_mul_left n htk, Nat.mul_le_mul_left n hn]
  have hbase : (pad G t).edgeFinset.card - K.choose 2 ≤ (2*(n+1))*K := by omega
  calc
    _ ≤ ((2*(n+1))*K)^d := Nat.pow_le_pow_left hbase _
    _ = (2^d * t)*K^d := by simp only [mul_pow, t]
    _ ≤ (2^d * K)*K^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htk)
    _ = _ := by ring


/-- The number of entries written in the padded adjacency matrix is polynomial
in the original vertex count for every fixed positive d. -/
theorem pad_matrix_size (n d : ℕ) (hd : 0 < d) :
    (n + (n+1)^d)^2 ≤ 4 * (n+1)^(2*d) := by
  have ht : n+1 ≤ (n+1)^d := Nat.le_self_pow (by omega) _
  have hx : n + (n+1)^d ≤ 2*(n+1)^d := by omega
  calc
    _ ≤ (2*(n+1)^d)^2 := Nat.pow_le_pow_left hx _
    _ = _ := by rw [Nat.mul_comm 2 d, pow_mul]; ring

section Branch
variable [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cliqueIn (S : Finset V) (k : ℕ) : Prop :=
  ∃ T ⊆ S, G.IsNClique k T

/-- Select a nonedge by scanning pairs of the current vertices in order. -/
def conflict (S : Finset V) : Option (V × V) :=
  ((S.sort).product S.sort).find? fun p => decide (p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)

private theorem conflict_none {S : Finset V} (h : conflict G S = none) : G.IsClique S := by
  intro a ha b hb hab
  by_contra hn
  have hm : (a,b) ∈ (S.sort).product S.sort :=
    List.mem_product.mpr ⟨(Finset.mem_sort _).mpr ha, (Finset.mem_sort _).mpr hb⟩
  exact (List.find?_eq_none.mp h _ hm) (by simpa using And.intro hab hn)

private theorem conflict_some {S : Finset V} {a b : V} (h : conflict G S = some (a,b)) :
    a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ¬ G.Adj a b := by
  have hm := List.mem_product.mp (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  exact ⟨(Finset.mem_sort _).mp hm.1, (Finset.mem_sort _).mp hm.2, of_decide_eq_true hp⟩

omit [LinearOrder V] [DecidableRel G.Adj] in
private theorem cliqueIn_of_clique {S : Finset V} {k : ℕ} (h : G.IsClique S) :
    cliqueIn G S k ↔ k ≤ S.card := by
  constructor
  · rintro ⟨T, ht, hc⟩
    exact hc.card_eq ▸ Finset.card_le_card ht
  · intro hk
    obtain ⟨T, ht, he⟩ := Finset.exists_subset_card_eq hk
    exact ⟨T, ht, ⟨fun _ ha _ hb hne => h (ht ha) (ht hb) hne, he⟩⟩

omit [DecidableRel G.Adj] in
private theorem cliqueIn_split {S : Finset V} {k : ℕ} {a b : V}
    (hne : a ≠ b) (hn : ¬ G.Adj a b) :
    cliqueIn G S k ↔ cliqueIn G (S.erase a) k ∨ cliqueIn G (S.erase b) k := by
  constructor
  · rintro ⟨T, ht, hc⟩
    by_cases ha : a ∈ T
    · have hb : b ∉ T := fun h => hn (hc.isClique ha h hne)
      exact Or.inr ⟨T, fun v hv => Finset.mem_erase.mpr ⟨fun h => hb (h ▸ hv), ht hv⟩, hc⟩
    · exact Or.inl ⟨T, fun v hv => Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hv), ht hv⟩, hc⟩
  · rintro (⟨T, ht, hc⟩ | ⟨T, ht, hc⟩) <;>
      exact ⟨T, ht.trans (Finset.erase_subset _ _), hc⟩

/-- Return the answer and count the calls in the full two-branch search tree. -/
def search (k : ℕ) : ℕ → Finset V → Bool × ℕ
  | 0, S => (decide (k ≤ S.card ∧ G.IsClique (S : Set V)), 1)
  | fuel+1, S =>
    match conflict G S with
    | none => (decide (k ≤ S.card), 1)
    | some (a,b) =>
      let left := search k fuel (S.erase a)
      let right := search k fuel (S.erase b)
      (left.1 || right.1, left.2 + right.2 + 1)

theorem search_correct (k fuel : ℕ) (S : Finset V) (hs : S.card ≤ k+fuel) :
    (search G k fuel S).1 = true ↔ cliqueIn G S k := by
  induction fuel generalizing S with
  | zero =>
    simp only [search, decide_eq_true_eq]
    constructor
    · rintro ⟨hk, hc⟩
      exact (cliqueIn_of_clique G hc).mpr hk
    · rintro ⟨T, ht, hc⟩
      have hcard := hc.card_eq
      have heq : T = S := Finset.eq_of_subset_of_card_le ht (by omega)
      subst T
      exact ⟨by omega, hc.isClique⟩
  | succ f ih =>
    cases h : conflict G S with
    | none =>
      simpa [search, h] using (cliqueIn_of_clique (k := k) G (conflict_none G h)).symm
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨ha,hb,hne,hn⟩ := conflict_some G h
      have hl : (S.erase a).card ≤ k+f := by rw [Finset.card_erase_of_mem ha]; omega
      have hr : (S.erase b).card ≤ k+f := by rw [Finset.card_erase_of_mem hb]; omega
      simp only [search, h, Bool.or_eq_true, ih _ hl, ih _ hr]
      exact (cliqueIn_split G hne hn).symm

theorem search_calls (k fuel : ℕ) (S : Finset V) :
    (search G k fuel S).2 + 1 ≤ 2^(fuel+1) := by
  induction fuel generalizing S with
  | zero => simp [search]
  | succ f ih =>
    cases h : conflict G S with
    | none =>
      simp only [search, h, pow_succ (2:ℕ) (f+1)]
      have : 0 < 2^(f+1) := by positivity
      omega
    | some p =>
      obtain ⟨a,b⟩ := p
      have hl := ih (S.erase a)
      have hr := ih (S.erase b)
      simp only [search, h, pow_succ (2:ℕ) (f+1)]
      omega

variable [Fintype V]

/-- End-to-end decision with the exact surplus-derived fuel and call count. -/
theorem surplus_search {r t : ℕ} (hr : 0 < r)
    (he : G.edgeFinset.card ≤ (r+1).choose 2+t) :
    let ans := search G (r+1) (2*t/r) (eligible G r)
    (ans.1 = true ↔ HasClique G (r+1)) ∧ ans.2 + 1 ≤ 2^(2*t/r+1) := by
  refine ⟨(search_correct G _ _ _ (eligible_card_le G hr he)).trans ?_, search_calls ..⟩
  constructor
  · rintro ⟨T, _, hc⟩
    exact ⟨T,hc⟩
  · rintro ⟨T, hc⟩
    exact ⟨T, clique_subset_eligible G hc, hc⟩

omit [Fintype V] in
/-- A logarithmic deletion budget gives polynomially many calls. -/
theorem logarithmic_calls (k fuel n c : ℕ) (S : Finset V)
    (h : fuel ≤ c * Nat.log 2 (n+1)) :
    (search G k fuel S).2 + 1 ≤ 2*(n+1)^c := by
  have hb : 2^fuel ≤ (n+1)^c := by
    calc
      _ ≤ 2^(c * Nat.log 2 (n+1)) := Nat.pow_le_pow_right (by decide) h
      _ = (2^Nat.log 2 (n+1))^c := by rw [Nat.mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  calc
    _ ≤ 2^(fuel+1) := search_calls ..
    _ ≤ _ := by rw [pow_succ]; omega

end Branch


section Matching
/-- Each bucket has two vertices; two different buckets are fully joined. -/
def twins (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (m : ℕ) : DecidableRel (twins m).Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 ≠ b.1))

@[instance_reducible] private def twinOrder (m : ℕ) : LinearOrder (Fin m × Bool) :=
  LinearOrder.lift' (fun p : Fin m × Bool => toLex p) (fun _ _ h => h)

attribute [local instance] twinOrder
local instance (m : ℕ) : DecidableEq (Fin m × Bool) := (twinOrder m).toDecidableEq

private def intact {m : ℕ} (S : Finset (Fin m × Bool)) : Finset (Fin m) :=
  univ.filter fun i => (i,false) ∈ S ∧ (i,true) ∈ S

private theorem intact_erase {m : ℕ} (S : Finset (Fin m × Bool)) (a : Fin m × Bool) :
    (intact S).card ≤ (intact (S.erase a)).card + 1 := by
  have sub : (intact S).erase a.1 ⊆ intact (S.erase a) := by
    intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    obtain ⟨hf, ht⟩ := (Finset.mem_filter.mp hm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
      ⟨fun h => hne (congrArg Prod.fst h), hf⟩, Finset.mem_erase.mpr
      ⟨fun h => hne (congrArg Prod.fst h), ht⟩⟩
  have hc := Finset.card_le_card sub
  by_cases h : a.1 ∈ intact S
  · rw [Finset.card_erase_of_mem h] at hc
    omega
  · rw [Finset.erase_eq_of_notMem h] at hc
    omega

private theorem has_conflict_of_intact {m : ℕ} {S : Finset (Fin m × Bool)}
    (hp : 0 < (intact S).card) : conflict (twins m) S ≠ none := by
  intro hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨hf,ht⟩ := (Finset.mem_filter.mp hi).2
  exact (conflict_none (twins m) hn hf ht (by simp)) rfl

private theorem calls_pos {m : ℕ} (k f : ℕ) (S : Finset (Fin m × Bool)) :
    0 < (search (twins m) k f S).2 := by
  cases f with
  | zero => simp [search]
  | succ f =>
    cases h : conflict (twins m) S with
    | none => simp [search,h]
    | some p => obtain ⟨a,b⟩ := p; simp [search,h]

private theorem twins_tree {m : ℕ} (k depth fuel : ℕ) (S : Finset (Fin m × Bool))
    (hf : depth ≤ fuel) (hi : depth ≤ (intact S).card) :
    2^(depth+1) ≤ (search (twins m) k fuel S).2 + 1 := by
  induction depth generalizing fuel S with
  | zero =>
    have := calls_pos k fuel S
    norm_num
    omega
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      cases h : conflict (twins m) S with
      | none => exact (has_conflict_of_intact (by omega) h).elim
      | some ab =>
        obtain ⟨a,b⟩ := ab
        have ha := intact_erase S a
        have hb := intact_erase S b
        have hl := ih f (S.erase a) (by omega) (by omega)
        have hr := ih f (S.erase b) (by omega) (by omega)
        simp only [search, h, pow_succ (2:ℕ) (d+1)]
        omega

theorem twins_no_clique (m : ℕ) : ¬ HasClique (twins m) (m+1) := by
  rintro ⟨S,h⟩
  have hinj : Set.InjOn Prod.fst (S : Set (Fin m × Bool)) := by
    intro a ha b hb heq
    by_contra hab
    exact h.isClique ha hb hab heq
  have hc := Finset.card_image_of_injOn hinj
  have hb : (S.image Prod.fst).card ≤ m := by simpa using (S.image Prod.fst).card_le_univ
  have := h.card_eq
  omega

private theorem twins_eligible (m : ℕ) (hm : 2 ≤ m) : eligible (twins m) m = univ := by
  ext a
  simp only [eligible, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hneigh : (twins m).neighborFinset a = univ \ {(a.1,false), (a.1,true)} := by
    ext x
    obtain ⟨i,b⟩ := x
    rw [SimpleGraph.mem_neighborFinset]
    cases b <;> simp [twins, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hneigh, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
  omega

/-- On 2m vertices the end-to-end surplus search makes at least 2^m-1 calls
on a NO instance, even at the minimum sufficient deletion budget m-1. -/
theorem twins_exponential (m : ℕ) (hm : 2 ≤ m) (fuel : ℕ) (hf : m-1 ≤ fuel) :
    let S := eligible (twins m) m
    (search (twins m) (m+1) fuel S).1 = false ∧
      2^m ≤ (search (twins m) (m+1) fuel S).2+1 := by
  dsimp only
  rw [twins_eligible m hm]
  have hc : (univ : Finset (Fin m × Bool)).card ≤ m+1+fuel := by simp; omega
  have hn := search_correct (twins m) (m+1) fuel _ hc
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨T,_,ht⟩ := hn.mp hh
    exact twins_no_clique m ⟨T,ht⟩
  · have hi : m-1 ≤ (intact (univ : Finset (Fin m × Bool))).card := by simp [intact]
    have htree := twins_tree (m+1) (m-1) fuel _ hf hi
    rwa [show m-1+1=m by omega] at htree

theorem twins_minimum_budget (m : ℕ) (hm : 2 ≤ m) :
    (search (twins m) (m+1) (m-1) (eligible (twins m) m)).2 + 1 = 2^m := by
  apply Nat.le_antisymm _ (twins_exponential m hm _ le_rfl).2
  have h := search_calls (twins m) (m+1) (m-1) (eligible (twins m) m)
  rwa [show m-1+1=m by omega] at h

theorem twins_surplus_run (m : ℕ) (hm : 2 ≤ m) :
    let t := (twins m).edgeFinset.card - (m+1).choose 2
    let ans := search (twins m) (m+1) (2*t/m) (eligible (twins m) m)
    ans.1 = false ∧ 2^m ≤ ans.2+1 := by
  let t := (twins m).edgeFinset.card - (m+1).choose 2
  have he : (twins m).edgeFinset.card ≤ (m+1).choose 2+t := by dsimp [t]; omega
  have hsize := eligible_card_le (twins m) (by omega : 0 < m) he
  rw [twins_eligible m hm] at hsize
  simp at hsize
  apply twins_exponential m hm
  change m-1 ≤ 2*t/m
  omega

#guard search (twins 4) 5 3 univ == (false,15)
#guard search (twins 4) 4 4 univ == (true,31)
#guard search (twins 5) 6 4 univ == (false,31)

end Matching

#print axioms clique_subset_eligible
#print axioms eligible_mul_le
#print axioms eligible_card_le
#print axioms pad_correct
#print axioms pad_surplus
#print axioms pad_matrix_size
#print axioms search_correct
#print axioms search_calls
#print axioms surplus_search
#print axioms logarithmic_calls
#print axioms twins_no_clique
#print axioms twins_exponential
#print axioms twins_minimum_budget
#print axioms twins_surplus_run

end OMA.CliqueEdgeSurplus
