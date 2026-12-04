import Mathlib

/-!
# Fractional coloring certificates in a binary nonedge-deletion search for CLIQUE
Credit: @ipt01titus. The double-subdivision shift is classical (Poljak, 1974).
See https://dml.cz/handle/10338.dmlcz/105554.
For fractional coloring in maximum-clique search see Balas and Xue (1996),
doi:10.1007/s004539900022. This file concerns a specified proof tree.
-/
namespace OMA.CliqueColorCertificates
open Finset SimpleGraph

section Subdivision
variable {V E : Type*} (p : E → Bool → V)
abbrev Node (V E : Type*) := V ⊕ (E × Bool)

/-- Replace each conflict edge by a path with two private interior vertices. -/
def conflict : Node V E → Node V E → Prop
  | .inl _, .inl _ => False
  | .inl v, .inr (e,b) | .inr (e,b), .inl v => v = p e b
  | .inr (e,b), .inr (f,c) => e = f ∧ b ≠ c

private theorem flip (x y : Node V E) : conflict p x y → conflict p y x := by
  rcases x with a | ⟨e,b⟩ <;> rcases y with a' | ⟨f,c⟩ <;> simp [conflict, eq_comm]

def target (p : E → Bool → V) : SimpleGraph (Node V E) where
  Adj a b := a ≠ b ∧ ¬ conflict p a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (flip p _ _ h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq V] [DecidableEq E] : DecidableRel (conflict p) :=
  fun x y => by rcases x with v | ⟨e,b⟩ <;> rcases y with w | ⟨f,c⟩ <;>
                  dsimp [conflict] <;> infer_instance

instance [DecidableEq V] [DecidableEq E] : DecidableRel (target p).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ¬ conflict p x y))

def Free (S : Finset (Node V E)) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ conflict p a b

def Avoid (T : Finset V) : Prop := ∀ e, ¬ (p e false ∈ T ∧ p e true ∈ T)

theorem free_iff_clique (S : Finset (Node V E)) :
    Free p S ↔ (target p).IsClique S := by
  constructor
  · intro h a ha b hb hn
    exact ⟨hn,h a ha b hb⟩
  · intro h a ha b hb hc
    by_cases hab : a=b
    · subst b
      rcases a with v | ⟨e,i⟩ <;> simp [conflict] at hc
    · exact (h ha hb hab).2 hc

theorem no_conflict_triangle (hp : ∀ e, p e false ≠ p e true) (x y z : Node V E) :
    ¬ (conflict p x y ∧ conflict p y z ∧ conflict p z x) := by
  rcases x with x | ⟨e,b⟩ <;> rcases y with y | ⟨f,c⟩ <;> rcases z with z | ⟨g,d⟩
  all_goals try cases b
  all_goals try cases c
  all_goals try cases d
  all_goals simp [conflict] <;> grind

/-- Stable sets in the target can be used as colors. -/
def Stable {W : Type*} (G : SimpleGraph W) (I : Finset W) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b

theorem target_stable_card (hp : ∀ e, p e false ≠ p e true)
    (I : Finset (Node V E)) (h : Stable (target p) I) : I.card ≤ 2 := by
  by_contra! hbig
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hbig
  apply no_conflict_triangle p hp a b c
  have edge {i j : Node V E} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : conflict p i j := by
    by_contra hn
    exact h i hi j hj hne ⟨hne,hn⟩
  exact ⟨edge ha hb hab, edge hb hc hbc, edge hc ha hac.symm⟩

variable [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq E] in
/-- Lift an original feasible set by choosing a free interior endpoint for each edge. -/
theorem lift_set {T : Finset V} (ht : Avoid p T) :
    ∃ S, Free p S ∧ S.card = T.card + Fintype.card E := by
  let pick (e : E) := decide (p e false ∈ T)
  let f : E ↪ E × Bool := ⟨fun e => (e,pick e), fun _ _ h => congrArg Prod.fst h⟩
  let U := (univ : Finset E).map f
  have hu {e : E} {b : Bool} (h : (e,b) ∈ U) : b = pick e := by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
    have he := congrArg Prod.fst hj
    change j=e at he
    subst j
    exact (congrArg Prod.snd hj).symm
  have absent (e : E) : p e (pick e) ∉ T := by
    by_cases hh : p e false ∈ T
    · simpa [pick,hh] using (fun h => ht e ⟨hh,h⟩ : p e true ∉ T)
    · simp [pick,hh]
  refine ⟨T.disjSum U, ?_, by simp [U]⟩
  rintro (v | ⟨e,b⟩) hv (w | ⟨j,c⟩) hw
  · simp [conflict]
  · have hb := hu (by simpa using hw : (j,c) ∈ U)
    exact fun h => absent j (by rw [← hb, ← (h : v=p j c)]; simpa using hv)
  · have hb := hu (by simpa using hv : (e,b) ∈ U)
    exact fun h => absent e (by rw [← hb, ← (h : w=p e b)]; simpa using hw)
  · obtain rfl := hu (by simpa using hv : (e,b) ∈ U)
    obtain rfl := hu (by simpa using hw : (j,c) ∈ U)
    rintro ⟨rfl,h⟩
    exact h rfl

/-- Pay for each deleted original vertex using an unused interior pair. -/
theorem project_set {S : Finset (Node V E)} (hs : Free p S) :
    ∃ T, Avoid p T ∧ S.card ≤ T.card + Fintype.card E := by
  classical
  let U := S.toRight
  let used := U.image Prod.fst
  let holes := (univ : Finset E) \ used
  let removed := holes.image (fun e => p e false)
  let T := S.toLeft \ removed
  have inj : Set.InjOn Prod.fst (U : Set (E × Bool)) := by
    rintro ⟨e,b⟩ hb ⟨f,c⟩ hc he
    change e=f at he
    subst f
    by_cases hbc : b=c
    · simp [hbc]
    · exact (hs _ (Finset.mem_toRight.mp hb) _ (Finset.mem_toRight.mp hc) ⟨rfl,hbc⟩).elim
  have hused : used.card = U.card := Finset.card_image_of_injOn inj
  have hholes : holes.card = Fintype.card E - used.card := by
    simp [holes, Finset.card_sdiff_of_subset]
  have hsum := S.card_toLeft_add_card_toRight
  have hcard : S.toLeft.card ≤ T.card + removed.card := by
    calc
      _ ≤ (T ∪ removed).card := Finset.card_le_card (by
        intro v hv
        by_cases h : v ∈ removed <;> simp [T, hv, h])
      _ ≤ _ := Finset.card_union_le ..
  refine ⟨T, ?_, ?_⟩
  · intro e he
    have hused_e : e ∈ used := by
      by_contra h
      exact (Finset.mem_sdiff.mp he.1).2 (Finset.mem_image.mpr
        ⟨e,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
    obtain ⟨⟨j,b⟩,hmem,hj⟩ := Finset.mem_image.mp hused_e
    change j=e at hj
    subst j
    have hv : p e b ∈ S.toLeft := by
      cases b
      · exact (Finset.mem_sdiff.mp he.1).1
      · exact (Finset.mem_sdiff.mp he.2).1
    exact hs _ (Finset.mem_toLeft.mp hv) _ (Finset.mem_toRight.mp hmem) rfl
  · have hr : removed.card ≤ holes.card := Finset.card_image_le
    have hb := used.card_le_univ
    change S.toLeft.card + U.card = S.card at hsum
    omega

end Subdivision

section Reduction
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges := (univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ ¬ G.Adj e.1 e.2

def endpoint (e : ↥(edges G)) (b : Bool) : V := if b then e.val.2 else e.val.1

theorem avoid_iff (S : Finset V) : Avoid (endpoint G) S ↔ G.IsClique S := by
  constructor
  · intro h a ha b hb hab
    by_contra hn
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · let e : ↥(edges G) := ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hn⟩⟩
      exact h e ⟨ha,hb⟩
    · let e : ↥(edges G) := ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt,fun h => hn h.symm⟩⟩
      exact h e ⟨hb,ha⟩
  · intro h e he
    obtain ⟨hlt,hn⟩ := (Finset.mem_filter.mp e.property).2
    exact hn (h he.1 he.2 (ne_of_lt hlt))

/-- CLIQUE with threshold at least k, transported in both directions. -/
theorem reduce_clique (k : ℕ) :
    (∃ S : Finset V, k ≤ S.card ∧ G.IsClique S) ↔
    ∃ T : Finset (Node V ↥(edges G)), k+(edges G).card ≤ T.card ∧
      (target (endpoint G)).IsClique T := by
  constructor
  · rintro ⟨S,hk,hs⟩
    obtain ⟨T,ht,hc⟩ := lift_set _ ((avoid_iff G S).mpr hs)
    exact ⟨T,by simpa [hc] using hk, (free_iff_clique _ _).mp ht⟩
  · rintro ⟨T,hk,ht⟩
    obtain ⟨S,hs,hc⟩ := project_set _ ((free_iff_clique _ _).mpr ht)
    simp only [Fintype.card_coe] at hc
    exact ⟨S,by omega,(avoid_iff G S).mp hs⟩

theorem reduce_stable (I : Finset (Node V ↥(edges G)))
    (h : Stable (target (endpoint G)) I) : I.card ≤ 2 :=
  target_stable_card _ (fun e => ne_of_lt (Finset.mem_filter.mp e.property).2.1) _ h

theorem output_size : Fintype.card (Node V ↥(edges G)) ≤
    Fintype.card V + 2*(Fintype.card V)^2 := by
  have hc := (edges G).card_le_univ
  simp only [Fintype.card_prod] at hc
  simp [Node, pow_two, Nat.mul_comm 2, hc]

/-- Evaluate the actual reduced graph on the two-vertex edgeless input. -/
private def twoVertexTest (k : ℕ) : Bool :=
  let G : SimpleGraph (Fin 2) := ⊥
  decide (∃ T : Finset (Node (Fin 2) ↥(edges G)), k ≤ T.card ∧ (target (endpoint G)).IsClique T)

#guard twoVertexTest 2
#guard !(twoVertexTest 3)

end Reduction

section Color
variable {W : Type*} (G : SimpleGraph W)

/-- A finite family of stable sets with nonnegative rational weights. Every
remaining vertex receives total weight at least one. -/
def LowColor [DecidableEq W] (S : Finset W) (k : ℕ) : Prop :=
  ∃ (family : Finset (Finset W)) (wt : Finset W → ℚ),
    (∀ I ∈ family, 0 ≤ wt I ∧ Stable G I) ∧
    (∀ v ∈ S, 1 ≤ ∑ I ∈ family, (if v ∈ I then wt I else 0)) ∧
    (∑ I ∈ family, wt I) < k

private theorem load [DecidableEq W] (S I : Finset W) (w : ℚ) :
    (∑ v ∈ S, if v ∈ I then w else 0) = ((S ∩ I).card : ℚ) * w := by
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter]

private theorem mass_bound [DecidableEq W] (S : Finset W) (family : Finset (Finset W))
    (wt : Finset W → ℚ) (cap : ℕ) (hn : ∀ I ∈ family, 0 ≤ wt I)
    (hv : ∀ v ∈ S, 1 ≤ ∑ I ∈ family, if v ∈ I then wt I else 0)
    (hc : ∀ I ∈ family, (S ∩ I).card ≤ cap) :
    (S.card : ℚ) ≤ cap * ∑ I ∈ family, wt I := by
  calc
    _ = ∑ _v ∈ S, (1:ℚ) := by simp
    _ ≤ ∑ v ∈ S, ∑ I ∈ family, (if v ∈ I then wt I else 0) := Finset.sum_le_sum hv
    _ = ∑ I ∈ family, ∑ v ∈ S, (if v ∈ I then wt I else 0) := Finset.sum_comm
    _ ≤ ∑ I ∈ family, cap * wt I := by
      apply Finset.sum_le_sum
      intro I hi
      rw [load]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc I hi) (hn I hi)
    _ = _ := (Finset.mul_sum ..).symm

theorem lowColor_volume [DecidableEq W] {c : ℕ} (hc : 0 < c) (cap : ∀ I, Stable G I → I.card ≤ c)
    {S : Finset W} {k : ℕ} (h : LowColor G S k) : S.card < c*k := by
  obtain ⟨fam,wt,hw,hv,ht⟩ := h
  have bound := mass_bound S fam wt c (fun I hi => (hw I hi).1) hv (fun I hi =>
    (Finset.card_le_card Finset.inter_subset_right).trans (cap I (hw I hi).2))
  have hpos : (0:ℚ) < c := by exact_mod_cast hc
  exact_mod_cast bound.trans_lt (mul_lt_mul_of_pos_left ht hpos)

theorem lowColor_sound [DecidableEq W] {k : ℕ} {S T : Finset W} (h : LowColor G S k)
    (hT : T ⊆ S) (cl : G.IsClique T) : T.card < k := by
  obtain ⟨fam,wt,hw,hv,ht⟩ := h
  have bound := mass_bound T fam wt 1 (fun I hi => (hw I hi).1) (fun v h => hv v (hT h)) (by
    intro I hi
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hn
    obtain ⟨haT,haI⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbT,hbI⟩ := Finset.mem_inter.mp hb
    exact (hw I hi).2 a haI b hbI hn (cl haT hbT hn))
  simp only [Nat.cast_one,one_mul] at bound
  exact_mod_cast bound.trans_lt ht

variable [DecidableEq W]

/-- Every NO proof here is a tree. The split removes either endpoint of a
nonedge. Leaves use cardinality, a rational fractional coloring, or the
explicitly supplied extra rule. Tree.sound requires that rule to be sound. -/
inductive Tree (extra : Finset W → Prop) (k : ℕ) : Finset W → Type _
  | aux {S} (h : extra S) : Tree extra k S
  | small {S} (h : S.card < k) : Tree extra k S
  | color {S} (h : LowColor G S k) : Tree extra k S
  | split {S} (a b : W) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (bad : ¬ G.Adj a b)
      (left : Tree extra k (S.erase a)) (right : Tree extra k (S.erase b)) : Tree extra k S

variable {extra : Finset W → Prop}

def Tree.leaves {k : ℕ} {S : Finset W} : Tree G extra k S → ℕ
  | .aux _ | .small _ | .color _ => 1
  | .split _ _ _ _ _ _ l r => l.leaves + r.leaves

theorem Tree.sound {k : ℕ} {S : Finset W} (tree : Tree G extra k S)
    (haux : ∀ S, extra S → ∀ T ⊆ S, G.IsClique T → T.card < k) :
    ∀ T ⊆ S, G.IsClique T → T.card < k := by
  induction tree with
  | aux h => exact haux _ h
  | small h => exact fun _ ht _ => (Finset.card_le_card ht).trans_lt h
  | color h => exact fun _ ht hc => lowColor_sound G h ht hc
  | split a b ha hb hne bad l r il ir =>
    intro T ht hc
    by_cases h : a ∈ T
    · have hnot : b ∉ T := fun hb' => bad (hc h hb' hne)
      exact ir T (fun x hx => Finset.mem_erase.mpr ⟨fun e => hnot (e ▸ hx),ht hx⟩) hc
    · exact il T (fun x hx => Finset.mem_erase.mpr ⟨fun e => h (e ▸ hx),ht hx⟩) hc

private theorem Tree.positive {k : ℕ} {S : Finset W} (t : Tree G extra k S) : 0 < t.leaves := by
  induction t with
  | aux h => simp [Tree.leaves]
  | small h => simp [Tree.leaves]
  | color h => simp [Tree.leaves]
  | split a b ha hb hne bad l r il ir => simp only [Tree.leaves]; omega

theorem tree_volume {k : ℕ} {S : Finset W} (tree : Tree G extra k S)
    {B : ℕ} (smallBound : k-1 ≤ B)
    (colorBound : ∀ T, LowColor G T k → T.card ≤ B)
    (extraBound : ∀ T, extra T → T.card ≤ B)
    (d : ℕ) (hs : B+d ≤ S.card) : 2^d ≤ tree.leaves := by
  induction tree generalizing d with
  | aux h =>
    have := extraBound _ h
    have : d=0 := by omega
    simp [this,Tree.leaves]
  | small h =>
    have : d=0 := by omega
    simp [this,Tree.leaves]
  | color h =>
    have := colorBound _ h
    have : d=0 := by omega
    simp [this,Tree.leaves]
  | split a b ha hb hne bad l r il ir =>
    cases d with
    | zero =>
      have hl := l.positive
      simp only [pow_zero,Tree.leaves]
      omega
    | succ d =>
      have hl := il d (by rw [Finset.card_erase_of_mem ha]; omega)
      have hr := ir d (by rw [Finset.card_erase_of_mem hb]; omega)
      simp only [pow_succ,Tree.leaves]
      omega

/-- A NO instance always has some finite rejection tree, even when coloring
alone cannot certify it. -/
theorem tree_exists {k : ℕ} (S : Finset W)
    (hno : ∀ T ⊆ S, G.IsClique T → T.card < k) : Nonempty (Tree G extra k S) := by
  classical
  by_cases hs : S.card < k
  · exact ⟨.small hs⟩
  have hc : ¬ G.IsClique (S : Set W) := fun h => hs (hno S Subset.rfl h)
  obtain ⟨a,b,hab,hn⟩ := G.not_isClique_iff.mp hc
  have one (v : W) (hv : v ∈ S) : Nonempty (Tree G extra k (S.erase v)) :=
    tree_exists (S.erase v) (fun T hT => hno T (hT.trans (Finset.erase_subset _ _)))
  exact ⟨.split a b a.property b.property (fun e => hab (Subtype.ext e)) hn
    (one a a.property).some (one b b.property).some⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

end Color


section Families
private def cycle (a b : Fin 5) : Prop :=
  (a.val+1)%5 = b.val ∨ (b.val+1)%5 = a.val

private instance (a b : Fin 5) : Decidable (cycle a b) := by unfold cycle; infer_instance

private theorem base_clique : ∀ F : Finset (Fin 5),
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → cycle a b) → F.card ≤ 2 := by decide

private theorem base_stable : ∀ F : Finset (Fin 5),
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ cycle a b) → F.card ≤ 2 := by decide

/-- Five cliques, each of size m, joined in a 5-cycle. -/
def pentagon (m : ℕ) : SimpleGraph (Fin 5 × Fin m) where
  Adj a b := a ≠ b ∧ (a.1=b.1 ∨ cycle a.1 b.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun e => Or.inl e.symm)
    (fun h => Or.inr (Or.comm.mp h))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pentagon_clique (m : ℕ) (S : Finset (Fin 5 × Fin m))
    (h : (pentagon m).IsClique S) : S.card ≤ 2*m := by
  let F := S.image Prod.fst
  have hc : F.card ≤ 2 := by
    apply base_clique
    intro a ha b hb hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact (h hx hy (fun e => hn (congrArg Prod.fst e))).2.resolve_left hn
  have sub : S ⊆ F ×ˢ (univ : Finset (Fin m)) :=
    fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
  exact (Finset.card_le_card sub).trans (by simpa using Nat.mul_le_mul_right m hc)

theorem pentagon_attains (m : ℕ) : ∃ S : Finset (Fin 5 × Fin m),
    (pentagon m).IsClique S ∧ S.card = 2*m := by
  refine ⟨({0,1} : Finset (Fin 5)) ×ˢ univ, ?_, by simp⟩
  intro x hx y hy hn
  refine ⟨hn, ?_⟩
  have hx' := (Finset.mem_product.mp hx).1
  have hy' := (Finset.mem_product.mp hy).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
  rcases hx' with h|h <;> rcases hy' with h'|h' <;> rw [h,h'] <;> decide

theorem pentagon_stable (m : ℕ) (S : Finset (Fin 5 × Fin m)) (h : Stable (pentagon m) S) :
    S.card ≤ 2 := by
  have inj : Set.InjOn Prod.fst (S : Set (Fin 5 × Fin m)) := by
    intro a ha b hb heq
    by_contra hn
    exact h a ha b hb hn ⟨hn, Or.inl heq⟩
  rw [← Finset.card_image_of_injOn inj]
  apply base_stable
  intro a ha b hb hn hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  have nexy := fun (e : x=y) => hn (congrArg Prod.fst e)
  exact h _ hx _ hy nexy ⟨nexy,Or.inr hc⟩

theorem pentagon_tree (m : ℕ) (hm : 1 ≤ m) :
    Nonempty (Tree (pentagon m) (fun _ => False) (2*m+1) univ) ∧
    ∀ t : Tree (pentagon m) (fun _ => False) (2*m+1) univ, 2^(m-1) ≤ t.leaves := by
  constructor
  · exact tree_exists _ _ fun T _ ht => Nat.lt_succ_of_le (pentagon_clique m T ht)
  · intro t
    apply tree_volume _ t (B := 2*(2*m+1)-1) (by omega)
    · intro T ht
      have := lowColor_volume _ (by decide : 0 < 2) (pentagon_stable m) ht
      omega
    · exact fun _ h => h.elim
    · simp
      omega

/-- The previous paired example has a root coloring with one color per pair. -/
def paired (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem paired_root (m : ℕ) : LowColor (paired m) univ (m+1) := by
  let block (i : Fin m) := ({i} : Finset (Fin m)) ×ˢ (univ : Finset Bool)
  have inj : Function.Injective block := by
    intro i j hij
    have hh : (i,false) ∈ block i := by simp [block]
    rw [hij] at hh
    simpa [block] using hh
  let fam := (univ : Finset (Fin m)).image block
  refine ⟨fam, fun _ => 1, ?_, ?_, ?_⟩
  · intro I hi
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨by norm_num, ?_⟩
    intro a ha b hb _ hne
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp ha).1).trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hb).1).symm)
  · intro v _
    have hv : block v.1 ∈ fam := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem : v ∈ block v.1 := Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩
    have hle := Finset.single_le_sum (s := fam) (f := fun I => if v ∈ I then (1:ℚ) else 0)
      (fun I _ => by split <;> norm_num) hv
    simpa [hmem] using hle
  · have hc : fam.card = m := by simp [fam, Finset.card_image_of_injective _ inj]
    simp [hc]

end Families


section FiveLabel
variable {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]

/-- A supplied five-label certificate. Count vertices in each class and check
each pair for a forbidden edge. No search for the labels is part of this test. -/
def fiveCheck (S : Finset W) (label : W → Fin 5) (m : ℕ) : Bool :=
  decide ((∀ i, (S.filter fun a => label a = i).card ≤ m) ∧
    ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → label a = label b ∨ cycle (label a) (label b))

theorem fiveCheck_sound {S T : Finset W} {label : W → Fin 5} {m : ℕ}
    (h : fiveCheck G S label m = true) (hT : T ⊆ S) (cl : G.IsClique T) : T.card ≤ 2*m := by
  obtain ⟨hb,he⟩ := of_decide_eq_true h
  have hc : (T.image label).card ≤ 2 := by
    apply base_clique
    intro i hi j hj hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hj
    exact (he a (hT ha) b (hT hb') (cl ha hb' (fun eq => hn (congrArg label eq)))).resolve_left hn
  calc
    _ = _ := Finset.card_eq_sum_card_image label T
    _ ≤ ∑ _i ∈ T.image label, m := Finset.sum_le_sum fun i _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hT)).trans (hb i)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right m hc

instance (m : ℕ) : DecidableRel (pentagon m).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (a.1=b.1 ∨ cycle a.1 b.1)))

theorem pentagon_fiveCheck (m : ℕ) : fiveCheck (pentagon m) univ Prod.fst m = true := by
  simp only [fiveCheck, decide_eq_true_eq]
  constructor
  · intro i
    have eq : ((univ : Finset (Fin 5 × Fin m)).filter fun v => v.1=i) =
        ({i}:Finset (Fin 5)) ×ˢ univ := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
        Finset.mem_singleton,and_true]
    rw [eq]
    simp
  · exact fun _ _ _ _ ha => ha.2

#guard fiveCheck (pentagon 4) univ Prod.fst 4
#guard !(fiveCheck (pentagon 4) univ Prod.fst 3)
#guard !(fiveCheck (pentagon 1) univ (fun _ => 0) 1)

end FiveLabel


section Rings
/-- A cyclic successor, written out to keep the size assumptions explicit. -/
private def step {n : ℕ} (a b : Fin n) : Prop :=
  a.val+1=b.val ∨ (a.val+1=n ∧ b.val=0)

private def linked {n : ℕ} (a b : Fin n) := step a b ∨ step b a

private theorem ring_no_triangle {n : ℕ} (hn : 5 ≤ n) (a b c : Fin n) :
    ¬ (linked a b ∧ linked b c ∧ linked c a) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  unfold linked step
  omega

private theorem ring_stable {q : ℕ} (hq : 2 ≤ q) (F : Finset (Fin (2*q+1)))
    (hs : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ linked a b) : F.card ≤ q := by
  let rot := (finRotate (2*q+1)).toEmbedding
  have hstep (i : Fin (2*q+1)) : step i (rot i) := by
    change i.val+1=(finRotate _ i).val ∨ (i.val+1=_ ∧ (finRotate _ i).val=0)
    rw [coe_finRotate]
    split_ifs with h
    · subst i; simp
    · exact Or.inl rfl
  have hd : Disjoint F (F.map rot) := by
    apply Finset.disjoint_left.mpr
    intro b hb hrot
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hrot
    have fst := hstep a
    have hne : a ≠ rot a := by
      intro he
      rw [← he] at fst
      unfold step at fst
      omega
    exact hs _ ha _ hb hne (Or.inl fst)
  have hc := (F ∪ F.map rot).card_le_univ
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Fintype.card_fin] at hc
  omega

/-- Replace each vertex of the cycle of length 2q+1 by an m-clique. -/
def ring (q m : ℕ) : SimpleGraph (Fin (2*q+1) × Fin m) where
  Adj a b := a ≠ b ∧ (a.1=b.1 ∨ linked a.1 b.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun e => Or.inl e.symm)
    (fun h => Or.inr (Or.comm.mp h))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem ring_clique (q m : ℕ) (hq : 2 ≤ q) (S : Finset (Fin (2*q+1) × Fin m))
    (h : (ring q m).IsClique S) : S.card ≤ 2*m := by
  let F := S.image Prod.fst
  have hc : F.card ≤ 2 := by
    by_contra! hbig
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hbig
    have conn {i j : Fin (2*q+1)} (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j) : linked i j := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
      exact (h hx hy (fun e => ne (congrArg Prod.fst e))).2.resolve_left ne
    exact ring_no_triangle (by omega) a b c ⟨conn ha hb hab,conn hb hc hbc,conn hc ha hac.symm⟩
  have sub : S ⊆ F ×ˢ (univ : Finset (Fin m)) :=
    fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
  exact (Finset.card_le_card sub).trans (by simpa using Nat.mul_le_mul_right m hc)

theorem ring_cap (q m : ℕ) (hq : 2 ≤ q) (I : Finset (Fin (2*q+1) × Fin m))
    (h : Stable (ring q m) I) : I.card ≤ q := by
  have inj : Set.InjOn Prod.fst (I : Set (Fin (2*q+1) × Fin m)) := by
    intro a ha b hb heq
    by_contra hn
    exact h a ha b hb hn ⟨hn,Or.inl heq⟩
  rw [← Finset.card_image_of_injOn inj]
  apply ring_stable hq
  intro i hi j hj hn hjn
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  have hne := fun (e : a=b) => hn (congrArg Prod.fst e)
  exact h _ ha _ hb hne ⟨hne,Or.inr hjn⟩

/-- Necessary for a q-label upper bound that treats every cell as a possible
clique: each cell must itself contain fewer than k vertices. -/
def SmallCells {W : Type*} (q k : ℕ) (S : Finset W) : Prop :=
  ∃ lab : W → Fin q, ∀ i, (S.filter fun a => lab a=i).card < k

theorem cells_volume {W : Type*} {q k : ℕ} {S : Finset W} (h : SmallCells q k S) :
    S.card ≤ q*(k-1) := by
  obtain ⟨lab,hb⟩ := h
  calc
    _ = ∑ i : Fin q, (S.filter fun a => lab a=i).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _i : Fin q, (k-1) := Finset.sum_le_sum fun i _ => by have := hb i; omega
    _ = _ := by simp

/-- Uniform in q. Even arbitrary extra leaf rules satisfying the cell
condition cannot avoid an exponential tree on this family for fixed q.
No soundness of extra rules is needed for the size lower bound. -/
theorem ring_tree (q m : ℕ) (hq : 2 ≤ q) (hm : q ≤ m)
    (extra : Finset (Fin (2*q+1) × Fin m) → Prop)
    (he : ∀ S, extra S → SmallCells q (2*m+1) S) :
    Nonempty (Tree (ring q m) extra (2*m+1) univ) ∧
    ∀ t : Tree (ring q m) extra (2*m+1) univ, 2^(m-q+1) ≤ t.leaves := by
  constructor
  · exact tree_exists _ _ fun T _ ht => Nat.lt_succ_of_le (ring_clique q m hq T ht)
  · intro t
    apply tree_volume _ t (B := q*(2*m+1)-1)
    · have h := Nat.mul_le_mul_right (2*m+1) (by omega : 1 ≤ q)
      omega
    · intro T ht
      have h := lowColor_volume _ (by omega : 0 < q) (ring_cap q m hq) ht
      omega
    · intro T ht
      have h := cells_volume (he T ht)
      simp only [Nat.add_sub_cancel] at h
      rw [Nat.mul_add]
      omega
    · simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
      rw [Nat.mul_add, Nat.add_mul]
      have hsame : q*(2*m) = 2*q*m := by ring
      omega

instance (q m : ℕ) : DecidableRel (ring q m).Adj := fun a b => by
  change Decidable (a ≠ b ∧ (a.1=b.1 ∨ linked a.1 b.1))
  unfold linked step
  infer_instance

/-- An explicit instance of the combined bound: 220 vertices, target 41,
at least 65,536 leaves even with both kinds of certificates. -/
theorem combined_example :
    let G := ring 5 20
    let extra := fun S => ∃ (label : Fin 11 × Fin 20 → Fin 5) (b : ℕ),
      fiveCheck G S label b = true ∧ 2*b < 41
    Nonempty (Tree G extra 41 univ) ∧ ∀ t : Tree G extra 41 univ, 65536 ≤ t.leaves := by
  apply ring_tree 5 20 (by decide) (by decide)
  rintro S ⟨label,b,hc,hb⟩
  simp only [fiveCheck, decide_eq_true_eq] at hc
  exact ⟨label,fun i => (hc.1 i).trans_lt (by omega)⟩

end Rings

#print axioms free_iff_clique
#print axioms no_conflict_triangle
#print axioms target_stable_card
#print axioms lift_set
#print axioms project_set
#print axioms reduce_clique
#print axioms reduce_stable
#print axioms output_size
#print axioms lowColor_volume
#print axioms lowColor_sound
#print axioms Tree.sound
#print axioms tree_volume
#print axioms tree_exists
#print axioms pentagon_clique
#print axioms pentagon_attains
#print axioms pentagon_stable
#print axioms pentagon_tree
#print axioms paired_root
#print axioms fiveCheck_sound
#print axioms pentagon_fiveCheck
#print axioms ring_clique
#print axioms ring_cap
#print axioms cells_volume
#print axioms ring_tree
#print axioms combined_example

end OMA.CliqueColorCertificates
