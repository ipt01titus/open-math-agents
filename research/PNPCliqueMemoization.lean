import PNPCliqueColorCertificates

/-!
# Distinct labeled leaves versus sharing by isomorphism in a CLIQUE search
Credit: @ipt01titus. The graph is the complete join of m disjoint pentagons.
The proof system uses binary nonedge deletion and fractional-color certificates.
-/
namespace OMA.CliqueMemoization
open Finset SimpleGraph OMA.CliqueColorCertificates

abbrev P := Fin 5
abbrev V (m : ℕ) := Fin m × P
def next (j : P) : P := j+1
def adj5 (a b : P) := next a=b ∨ next b=a
instance (a b : P) : Decidable (adj5 a b) := by unfold adj5; infer_instance

def graph (m : ℕ) : SimpleGraph (V m) where
  Adj u v := u.1 ≠ v.1 ∨ adj5 u.2 v.2
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (Or.comm.mp h))⟩
  loopless := ⟨fun x => by
    have hh : ∀ j : P, ¬ adj5 j j := by decide
    exact fun h => h.elim (fun e => e rfl) (hh x.2)⟩
instance (m : ℕ) : DecidableRel (graph m).Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 ≠ b.1 ∨ adj5 a.2 b.2))

def row {m : ℕ} (S : Finset (V m)) (i : Fin m) := univ.filter fun j => (i,j) ∈ S
@[simp] theorem mem_row {m : ℕ} {S : Finset (V m)} {i : Fin m} {j : P} :
    j ∈ row S i ↔ (i,j) ∈ S := by simp [row]

def picks (F : Finset P) := univ.filter fun x => x ∈ F ∧ next x ∈ F
def compatible {m : ℕ} (S : Finset (V m)) := Fintype.piFinset fun i => picks (row S i)
@[simp] theorem mem_compatible {m : ℕ} {S : Finset (V m)} {w : Fin m → P} :
    w ∈ compatible S ↔ ∀ i, (i,w i) ∈ S ∧ (i,next (w i)) ∈ S := by
  simp [compatible,Fintype.mem_piFinset,picks]

def selected {m : ℕ} (w : Fin m → P) (v : V m) : Prop := v.2=w v.1 ∨ v.2=next (w v.1)
private theorem selected_clique {m : ℕ} (w : Fin m → P) {a b : V m} (ha : selected w a)
    (hb : selected w b) (hne : a ≠ b) : (graph m).Adj a b := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  by_cases h : i=j
  · subst j
    right
    change x=w i ∨ x=next (w i) at ha
    change y=w i ∨ y=next (w i) at hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [adj5]
  · exact Or.inl h

/-- A table lists residuals once. Every nonterminal contains both children. -/
structure Table (m : ℕ) where
  states : Finset (Finset (V m))
  leaves : Finset (Finset (V m))
  leaves_stored : leaves ⊆ states
  root : univ ∈ states
  terminal : ∀ S ∈ leaves, LowColor (graph m) S (2*m+1)
  expand : ∀ S ∈ states, S ∈ leaves ∨ ∃ a ∈ S, ∃ b ∈ S,
    a ≠ b ∧ ¬ (graph m).Adj a b ∧ S.erase a ∈ states ∧ S.erase b ∈ states

private theorem follow {m : ℕ} (D : Table m) (w : Fin m → P) (S : Finset (V m))
    (hs : S ∈ D.states) (hw : w ∈ compatible S) : ∃ T ∈ D.leaves, w ∈ compatible T := by
  rcases D.expand S hs with h|⟨a,ha,b,hb,hn,hbad,hl,hr⟩
  · exact ⟨S,h,hw⟩
  have move (v : V m) (hv : v ∈ S) (hc : S.erase v ∈ D.states) (avoid : ¬ selected w v) :
      ∃ T ∈ D.leaves, w ∈ compatible T := by
    apply follow D w (S.erase v) hc
    apply mem_compatible.mpr
    intro i
    obtain ⟨h1,h2⟩ := mem_compatible.mp hw i
    exact ⟨Finset.mem_erase.mpr ⟨fun e => avoid (e ▸ Or.inl rfl),h1⟩,
      Finset.mem_erase.mpr ⟨fun e => avoid (e ▸ Or.inr rfl),h2⟩⟩
  by_cases h : selected w a
  · exact move b hb hr (fun h' => hbad (selected_clique w h h' hn))
  · exact move a ha hl h
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

theorem covers {m : ℕ} (D : Table m) (w : Fin m → P) : ∃ S ∈ D.leaves, w ∈ compatible S :=
  follow D w univ D.root (by simp)

private def unitWeight (full : Bool) (x j : P) : ℕ :=
  if full then 1 else if j=x ∨ j=next x then 2 else 0

private theorem local_cap : ∀ (I : Finset P) (full : Bool) (x : P),
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ adj5 a b) →
    (∑ j : P, if j ∈ I then unitWeight full x j else 0) ≤ 2 := by decide

private theorem local_total : ∀ (full : Bool) (x : P),
    (∑ j : P, unitWeight full x j) = 4+(if full then 1 else 0) := by decide

def intact {m : ℕ} (S : Finset (V m)) := univ.filter fun i => row S i = univ

private def demand {m : ℕ} (S : Finset (V m)) (w : Fin m → P) (v : V m) :=
  unitWeight (decide (row S v.1=univ)) (w v.1) v.2

private theorem demand_total {m : ℕ} (S : Finset (V m)) (w : Fin m → P) :
    (∑ v : V m, demand S w v) = 4*m + (intact S).card := by
  rw [Fintype.sum_prod_type]
  change (∑ i : Fin m, ∑ j : P, unitWeight (decide (row S i=univ)) (w i) j) = _
  calc
    _ = ∑ i : Fin m, (4+(if row S i=univ then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa using local_total (decide (row S i=univ)) (w i)
    _ = _ := by simp [Finset.sum_add_distrib, intact, Nat.mul_comm]

private theorem demand_support {m : ℕ} {S : Finset (V m)} {w : Fin m → P}
    (hw : w ∈ compatible S) {v : V m} (hv : v ∉ S) : demand S w v = 0 := by
  obtain ⟨i,j⟩ := v
  obtain ⟨ha,hb⟩ := mem_compatible.mp hw i
  have hi : row S i ≠ univ := by
    intro h
    exact hv (mem_row.mp (h ▸ Finset.mem_univ _))
  have h1 : j ≠ w i := fun e => hv (e ▸ ha)
  have h2 : j ≠ next (w i) := fun e => hv (e ▸ hb)
  simp [demand, unitWeight,hi,h1,h2]

private theorem stable_load {m : ℕ} (S : Finset (V m)) (w : Fin m → P) (I : Finset (V m))
    (hi : Stable (graph m) I) :
    (∑ v : V m, if v ∈ I then demand S w v else 0) ≤ 2 := by
  by_cases h : I.Nonempty
  · obtain ⟨⟨i,j⟩,hp⟩ := h
    have same {a : Fin m} {b : P} (hb : (a,b) ∈ I) : a=i := by
      by_contra hn
      exact hi _ hb _ hp (fun e => hn (congrArg Prod.fst e)) (Or.inl hn)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · have hloc := local_cap (row I i) (decide (row S i=univ)) (w i) (by
        intro a ha b hb hn had
        exact hi _ (mem_row.mp ha) _ (mem_row.mp hb) (fun e => hn (congrArg Prod.snd e)) (Or.inr had))
      simpa only [mem_row,demand] using hloc
    · intro a _ hn
      apply Finset.sum_eq_zero
      intro b _
      exact if_neg (fun h => hn (same h))
    · simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Every maximum-clique witness present at a coloring leaf leaves at most
one whole pentagon intact. This is the fractional-color dual bound. -/
theorem one_intact {m : ℕ} {S : Finset (V m)} {w : Fin m → P} (hw : w ∈ compatible S)
    (h : LowColor (graph m) S (2*m+1)) : (intact S).card ≤ 1 := by
  obtain ⟨fam,cost,hc,hv,hlt⟩ := h
  have bound : (∑ v : V m, (demand S w v : ℚ)) ≤ 2 * ∑ I ∈ fam, cost I := by
    calc
      _ ≤ ∑ v : V m, ∑ I ∈ fam, (if v ∈ I then (demand S w v : ℚ)*cost I else 0) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases vs : v ∈ S
        · have e := mul_le_mul_of_nonneg_left (hv v vs) (Nat.cast_nonneg (α := ℚ) (demand S w v))
          simpa [Finset.mul_sum,mul_ite] using e
        · simp [demand_support hw vs]
      _ = ∑ I ∈ fam, ∑ v : V m, (if v ∈ I then (demand S w v : ℚ)*cost I else 0) := Finset.sum_comm
      _ ≤ ∑ I ∈ fam, 2 * cost I := by
        apply Finset.sum_le_sum
        intro I hI
        have hn := stable_load S w I (hc I hI).2
        have hq : (∑ v : V m, if v ∈ I then (demand S w v : ℚ) else 0) ≤ 2 := by exact_mod_cast hn
        simpa [Finset.sum_mul, ite_mul] using mul_le_mul_of_nonneg_right hq (hc I hI).1
      _ = _ := (Finset.mul_sum ..).symm
  have ht := demand_total S w
  have he : (∑ v : V m, (demand S w v : ℚ)) = 4*m+(intact S).card := by exact_mod_cast ht
  push_cast at hlt
  have : ((intact S).card : ℚ) < 2 := by linarith
  have hsmall : (intact S).card < 2 := by exact_mod_cast this
  omega


private theorem damaged_count : ∀ F : Finset P, F ≠ univ → (picks F).card ≤ 3 := by decide

private theorem leaf_capacity {m : ℕ} (hm : 0 < m) (S : Finset (V m))
    (h : LowColor (graph m) S (2*m+1)) : (compatible S).card ≤ 5*3^(m-1) := by
  by_cases hw : (compatible S).Nonempty
  · obtain ⟨w,hw⟩ := hw
    have hc := one_intact hw h
    obtain ⟨i,hi⟩ : ∃ i : Fin m, ∀ j ≠ i, row S j ≠ univ := by
      by_cases hh : (intact S).Nonempty
      · obtain ⟨i,hi⟩ := hh
        exact ⟨i,fun j hn hj => hn (Finset.card_le_one.mp hc j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩) i hi)⟩
      · exact ⟨⟨0,hm⟩,fun j _ hj => hh ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩⟩
    rw [compatible, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h1 : (picks (row S i)).card ≤ 5 := (picks (row S i)).card_le_univ
    have h2 : (∏ j ∈ univ.erase i, (picks (row S j)).card) ≤ ∏ _j ∈ univ.erase i, 3 :=
      Finset.prod_le_prod' fun j hj => damaged_count _ (hi _ (Finset.mem_erase.mp hj).1)
    simpa using Nat.mul_le_mul h1 h2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hw]

/-- The lower bound counts distinct terminal vertex sets, regardless of
branch order or the number of incoming references to a stored residual. -/
theorem literal_lower (n : ℕ) (D : Table (n+1)) : 5^n ≤ D.leaves.card * 3^n := by
  have sub : (univ : Finset (Fin (n+1) → P)) ⊆ D.leaves.biUnion compatible := by
    intro w _
    exact Finset.mem_biUnion.mpr (covers D w)
  have hc := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul D.leaves compatible (5*3^n)
      (fun S hs => leaf_capacity (by omega) S (D.terminal S hs)))
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hc
  rw [pow_succ] at hc
  exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hc :
    5^n*5 ≤ (D.leaves.card*3^n)*5) (by decide)

private def side (b : Bool) : Finset P := if b then {1,3} else {2,4}
private theorem side_ok : ∀ b : Bool, ∀ a ∈ side b, ∀ c ∈ side b, ¬ adj5 a c := by decide
private theorem side_cover : ∀ j : P, j ≠ 0 → ∃ b : Bool, j ∈ side b := by decide

/-- After t steps the first t labeled pentagons each lack vertex zero. -/
def stage (m t : ℕ) : Finset (V m) := univ.filter fun v => t ≤ v.1.val ∨ v.2 ≠ 0

theorem final_color (m : ℕ) : LowColor (graph m) (stage m m) (2*m+1) := by
  let block (p : Fin m × Bool) := ({p.1} : Finset (Fin m)) ×ˢ side p.2
  let family := (univ : Finset (Fin m × Bool)).image block
  refine ⟨family,fun _ => 1,?_,?_,?_⟩
  · intro I hI
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hI
    refine ⟨by norm_num,?_⟩
    intro x hx y hy _
    obtain ⟨hxi,hxj⟩ := Finset.mem_product.mp hx
    obtain ⟨hyi,hyj⟩ := Finset.mem_product.mp hy
    have eq := (Finset.mem_singleton.mp hxi).trans (Finset.mem_singleton.mp hyi).symm
    exact fun h => h.elim (fun h => h eq) (side_ok b x.2 hxj y.2 hyj)
  · intro v hv
    have hn := (Finset.mem_filter.mp hv).2.resolve_left (Nat.not_le_of_lt v.1.isLt)
    obtain ⟨b,hb⟩ := side_cover v.2 hn
    have hmem : v ∈ block (v.1,b) :=
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,hb⟩
    have hle := Finset.single_le_sum (s := family)
      (f := fun I => if v ∈ I then (1:ℚ) else 0) (fun I _ => by split <;> norm_num)
      (Finset.mem_image_of_mem block (Finset.mem_univ (v.1,b)))
    simpa [hmem] using hle
  · have hc : family.card ≤ m*2 := by
      simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
        (Finset.card_image_le : family.card ≤ (univ : Finset (Fin m × Bool)).card)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat]
    exact_mod_cast (show family.card < 2*m+1 by omega)

private def flip (j : P) : P := 2-j
private theorem flips : ∀ j : P, flip (flip j)=j := by decide
private theorem flip_edge : ∀ a b : P, adj5 (flip a) (flip b) ↔ adj5 a b := by decide
private theorem flip_zero : ∀ j : P, flip j=0 ↔ j=2 := by decide

def reflectAt {m : ℕ} (i : Fin m) : V m ≃ V m where
  toFun x := (x.1, if x.1=i then flip x.2 else x.2)
  invFun x := (x.1, if x.1=i then flip x.2 else x.2)
  left_inv := by rintro ⟨a,b⟩; by_cases h : a=i <;> simp [h,flips]
  right_inv := by rintro ⟨a,b⟩; by_cases h : a=i <;> simp [h,flips]

private theorem aut {m : ℕ} (i : Fin m) (x y : V m) :
    (graph m).Adj (reflectAt i x) (reflectAt i y) ↔ (graph m).Adj x y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (a≠c ∨ adj5 (if a=i then _ else _) (if c=i then _ else _)) ↔ (a≠c ∨ adj5 b d)
  by_cases h : a=c
  · subst c
    by_cases h' : a=i <;> simp [h',flip_edge]
  · simp [h]

private theorem stage_left {m : ℕ} (i : Fin m) :
    (stage m i.val).erase (i,0) = stage m (i.val+1) := by
  ext ⟨a,b⟩
  by_cases ha : a=i
  · subst a; simp [stage]
  · have hn : (a,b) ≠ ((i,0):V m) := fun e => ha (congrArg Prod.fst e)
    have ht : i ≤ a ↔ i < a := le_iff_lt_or_eq.trans (or_iff_left (fun e => ha e.symm))
    simp [stage,hn,ht]

private theorem stage_right {m : ℕ} (i : Fin m) (v : V m) :
    v ∈ (stage m i.val).erase (i,2) ↔ reflectAt i v ∈ stage m (i.val+1) := by
  obtain ⟨a,b⟩ := v
  by_cases ha : a=i
  · subst a
    simp [stage,reflectAt,flip_zero]
  · have hn : (a,b) ≠ ((i,2):V m) := fun e => ha (congrArg Prod.fst e)
    have ht : i ≤ a ↔ i < a := le_iff_lt_or_eq.trans (or_iff_left (fun e => ha e.symm))
    simp [stage,reflectAt,ha,hn,ht]

/-- A chain node stores a residual once. Its two children are identified with
the next stored node by explicit adjacency-preserving permutations. -/
structure Chain (m : ℕ) (length : ℕ) where
  state : ℕ → Finset (V m)
  root : state 0 = univ
  terminal : LowColor (graph m) (state length) (2*m+1)
  step : ∀ t < length, ∃ a ∈ state t, ∃ b ∈ state t, a ≠ b ∧ ¬ (graph m).Adj a b ∧
    ∀ x ∈ ({a,b} : Finset (V m)), ∃ f : V m ≃ V m,
      (∀ u v, (graph m).Adj (f u) (f v) ↔ (graph m).Adj u v) ∧
      ∀ v, v ∈ (state t).erase x ↔ f v ∈ state (t+1)

def shortChain (m : ℕ) : Chain m m where
  state := stage m
  root := by ext v; simp [stage]
  terminal := final_color m
  step := by
    intro t ht
    let i : Fin m := ⟨t,ht⟩
    refine ⟨(i,0),by simp [stage,i],(i,2),by simp [stage,i],by simp,
      ?_,?_⟩
    · change ¬ (i≠i ∨ adj5 0 2)
      simp only [ne_self_iff_false,false_or]
      decide
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · refine ⟨Equiv.refl _,fun _ _ => Iff.rfl,?_⟩
        intro v
        rw [show t=i.val by rfl,stage_left]
        rfl
      · exact ⟨reflectAt i,aut i,stage_right i⟩


/-- The maps in the certificate preserve cliques and their cardinalities.
A clique survives one side of every nonedge split. -/
theorem Chain.sound {m n : ℕ} (C : Chain m n) (T : Finset (V m)) (h : (graph m).IsClique T) :
    T.card < 2*m+1 := by
  have work (d t : ℕ) (ht : t+d=n) (U : Finset (V m)) (hu : U ⊆ C.state t)
      (cl : (graph m).IsClique U) : U.card < 2*m+1 := by
    induction d generalizing t U with
    | zero =>
      have eq : t=n := by omega
      exact lowColor_sound _ C.terminal (eq ▸ hu) cl
    | succ d ih =>
      obtain ⟨a,_,b,_,hn,hbad,split⟩ := C.step t (by omega)
      obtain ⟨x,hx,hout⟩ : ∃ x ∈ ({a,b}:Finset (V m)), x ∉ U := by
        by_cases ha : a ∈ U
        · exact ⟨b,by simp,fun hb => hbad (cl ha hb hn)⟩
        · exact ⟨a,by simp,ha⟩
      obtain ⟨f,hom,move⟩ := split x hx
      have sub : U.map f.toEmbedding ⊆ C.state (t+1) := by
        intro z hz
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
        exact (move v).mp (Finset.mem_erase.mpr ⟨fun e => hout (e ▸ hv),hu hv⟩)
      have hcl : (graph m).IsClique (U.map f.toEmbedding) := by
        intro u hu' v hv' hne
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu'
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv'
        exact (hom a b).mpr (cl ha hb (fun e => hne (congrArg f e)))
      simpa using ih (t+1) (by omega) _ sub hcl
  exact work n 0 (by omega) T (C.root ▸ Finset.subset_univ _) h

private theorem singleton_color {m : ℕ} (S : Finset (V m)) (hs : S.card < 2*m+1) :
    LowColor (graph m) S (2*m+1) := by
  let singleton' := fun (v : V m) => ({v} : Finset (V m))
  let fam := S.image singleton'
  refine ⟨fam,fun _ => 1,?_,?_,?_⟩
  · intro I hI
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hI
    refine ⟨by norm_num,?_⟩
    intro a ha b hb hn
    exact (hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  · intro v hv
    have hh := Finset.single_le_sum (s := fam)
      (f := fun I => if v ∈ I then (1:ℚ) else 0) (fun I _ => by split <;> norm_num)
      (Finset.mem_image_of_mem singleton' hv)
    simpa [singleton'] using hh
  · have hc : fam.card < 2*m+1 := (Finset.card_image_le).trans_lt hs
    simpa using (show (fam.card : ℚ) < ((2*m+1 : ℕ) : ℚ) by exact_mod_cast hc)

theorem table_exists (m : ℕ) : Nonempty (Table m) := by
  classical
  refine ⟨⟨univ,univ.filter (fun S => LowColor (graph m) S (2*m+1)),Finset.subset_univ _,by simp,?_,?_⟩⟩
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro S _
    by_cases h : LowColor (graph m) S (2*m+1)
    · exact Or.inl (by simp [h])
    · have hnot : ¬ (graph m).IsClique (S:Set (V m)) :=
        fun hc => h (singleton_color S ((shortChain m).sound S hc))
      obtain ⟨a,b,hn,hbad⟩ := (graph m).not_isClique_iff.mp hnot
      exact Or.inr ⟨a,a.property,b,b.property,fun e => hn (Subtype.ext e),hbad,
        Finset.mem_univ _,Finset.mem_univ _⟩

theorem maximum_attained (m : ℕ) : ∃ T : Finset (V m),
    (graph m).IsClique T ∧ T.card=2*m := by
  let T := (univ : Finset (Fin m)) ×ˢ ({0,1} : Finset P)
  refine ⟨T,?_,by simp [T,Nat.mul_comm]⟩
  intro a ha b hb hn
  have sel {v : V m} (hv : v ∈ T) : selected (fun _ => 0) v := by
    have hj := (Finset.mem_product.mp hv).2
    simpa [selected,next] using hj
  exact selected_clique _ (sel ha) (sel hb) hn


/-- Aggregate repeated color classes from a finite indexed list. -/
private theorem indexed_color {m : ℕ} {S : Finset (V m)} {k : ℕ} {A : Type*} [Fintype A]
    (block : A → Finset (V m)) (wt : A → ℚ) (pos : ∀ a, 0 ≤ wt a)
    (stable : ∀ a, Stable (graph m) (block a))
    (cover : ∀ v ∈ S, 1 ≤ ∑ a, if v ∈ block a then wt a else 0)
    (cost : (∑ a, wt a) < k) : LowColor (graph m) S k := by
  classical
  let fam := univ.image block
  let agg (I : Finset (V m)) := ∑ a, if block a=I then wt a else 0
  have push (g : Finset (V m) → ℚ) :
      ∑ I ∈ fam, g I * agg I = ∑ a, g (block a) * wt a := by
    simp only [agg,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp [fam]
  refine ⟨fam,agg,?_,?_,?_⟩
  · intro I hI
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
    exact ⟨Finset.sum_nonneg fun b _ => by split <;> simp [pos],stable a⟩
  · intro v hv
    have hh := push (fun I => if v ∈ I then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at hh
    rw [hh]
    exact cover v hv
  · have hh := push (fun _ => 1)
    simp only [one_mul] at hh
    rw [hh]
    exact cost

private def far (a : P) : Finset P := {a,a+2}
private theorem far_stable : ∀ x : P, ∀ a ∈ far x, ∀ b ∈ far x, ¬ adj5 a b := by decide
private theorem far_cover : ∀ j : P, (1:ℚ) ≤ ∑ a : P, if j ∈ far a then 1/2 else 0 := by
  have hc : ∀ j : P, (univ.filter fun a => j ∈ far a).card = 2 := by decide
  intro j
  rw [← Finset.sum_filter]
  simp [hc]

private def tag {m : ℕ} (i : Fin m) (F : Finset P) := ({i} : Finset (Fin m)) ×ˢ F
private theorem tag_stable {m : ℕ} {i : Fin m} {F : Finset P}
    (h : ∀ a ∈ F, ∀ b ∈ F, ¬ adj5 a b) : Stable (graph m) (tag i F) := by
  intro u hu v hv _
  obtain ⟨hui,huf⟩ := Finset.mem_product.mp hu
  obtain ⟨hvi,hvf⟩ := Finset.mem_product.mp hv
  have eq := (Finset.mem_singleton.mp hui).trans (Finset.mem_singleton.mp hvi).symm
  exact fun ha => ha.elim (fun h => h eq) (h _ huf _ hvf)

theorem one_full_color (n : ℕ) : LowColor (graph (n+1)) (stage (n+1) n) (2*(n+1)+1) := by
  let block : (Fin n × Bool) ⊕ P → Finset (V (n+1))
    | .inl (i,b) => tag i.castSucc (side b)
    | .inr a => tag (Fin.last n) (far a)
  let wt : (Fin n × Bool) ⊕ P → ℚ
    | .inl _ => 1
    | .inr _ => 1/2
  have pos (a) : 0 ≤ wt a := by cases a <;> norm_num [wt]
  apply indexed_color block wt pos
  · rintro (⟨i,b⟩|a)
    · exact tag_stable (side_ok b)
    · exact tag_stable (far_stable a)
  · rintro ⟨i,j⟩ hv
    by_cases h : i.val<n
    · have hne := (Finset.mem_filter.mp hv).2.resolve_left (Nat.not_le_of_lt h)
      obtain ⟨b,hb⟩ := side_cover j hne
      let a : (Fin n × Bool) ⊕ P := .inl (⟨i.val,h⟩,b)
      have hm : (i,j) ∈ block a := Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (Fin.ext rfl),hb⟩
      have hh := Finset.single_le_sum (s := univ) (f := fun x => if (i,j) ∈ block x then wt x else 0)
        (fun x _ => by split <;> simp [pos]) (Finset.mem_univ a)
      simpa only [hm,if_true,wt,a] using hh
    · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val=n; omega)
      subst i
      rw [Fintype.sum_sum_type]
      have hleft : 0 ≤ ∑ x : Fin n × Bool, (if (Fin.last n,j) ∈ block (.inl x) then wt (.inl x) else 0) :=
        Finset.sum_nonneg fun x _ => by split <;> simp [pos]
      have hright := far_cover j
      simpa [block,wt,tag] using (le_add_of_nonneg_of_le hleft hright)
  · simp [Fintype.sum_sum_type,wt]
    linarith

def optimalChain (n : ℕ) : Chain (n+1) n where
  state := stage (n+1)
  root := (shortChain (n+1)).root
  terminal := one_full_color n
  step := fun t ht => (shortChain (n+1)).step t (by omega)

private theorem stability_cap {m : ℕ} (I : Finset (V m)) (hi : Stable (graph m) I) : I.card ≤ 2 := by
  have h := stable_load (univ : Finset (V m)) (fun _ => 0) I hi
  simpa [demand,unitWeight,row] using h


/-- A relabeled child may reference any cached induced graph isomorphic to
that child. Adjacency preservation is required only inside the child. -/
structure IsoTable (m : ℕ) where
  states : Finset (Finset (V m))
  root : univ ∈ states
  expand : ∀ S ∈ states, LowColor (graph m) S (2*m+1) ∨ ∃ a ∈ S, ∃ b ∈ S,
    a ≠ b ∧ ¬ (graph m).Adj a b ∧ ∀ x ∈ ({a,b}:Finset (V m)), ∃ T ∈ states,
      ∃ f : V m ≃ V m, (∀ v, v ∈ S.erase x ↔ f v ∈ T) ∧
        ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, (graph m).Adj (f u) (f v) ↔ (graph m).Adj u v

def Chain.table {m n : ℕ} (C : Chain m n) : IsoTable m where
  states := (Finset.range (n+1)).image C.state
  root := Finset.mem_image.mpr ⟨0,by simp,C.root⟩
  expand := by
    intro S h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    have ht' := Finset.mem_range.mp ht
    by_cases h : t=n
    · subst t; exact Or.inl C.terminal
    · obtain ⟨a,ha,b,hb,hn,hbad,split⟩ := C.step t (by omega)
      refine Or.inr ⟨a,ha,b,hb,hn,hbad,?_⟩
      intro x hx
      obtain ⟨f,hom,he⟩ := split x hx
      exact ⟨C.state (t+1), Finset.mem_image.mpr ⟨t+1,Finset.mem_range.mpr (by omega),rfl⟩,
        f,he,fun u _ v _ => hom u v⟩

private theorem iso_size {m : ℕ} (A B : Finset (V m)) (f : V m ≃ V m)
    (h : ∀ v, v ∈ A ↔ f v ∈ B) : A.card=B.card := by
  have he : A.map f.toEmbedding = B := by
    ext x
    obtain ⟨v,rfl⟩ := f.surjective x
    simpa using h v
  simpa using congrArg Finset.card he

private theorem isoSoundAt {m : ℕ} (D : IsoTable m) (S : Finset (V m))
    (hs : S ∈ D.states) (U : Finset (V m)) (hu : U ⊆ S) (cl : (graph m).IsClique U) :
    U.card < 2*m+1 := by
  rcases D.expand S hs with leaf|⟨a,ha,b,hb,hn,hbad,split⟩
  · exact lowColor_sound _ leaf hu cl
  obtain ⟨x,hx,hxs,hout⟩ : ∃ x ∈ ({a,b}:Finset (V m)), x ∈ S ∧ x ∉ U := by
    by_cases h : a ∈ U
    · exact ⟨b,by simp,hb,fun h' => hbad (cl h h' hn)⟩
    · exact ⟨a,by simp,ha,h⟩
  obtain ⟨T,ht,f,move,hom⟩ := split x hx
  have sub : U ⊆ S.erase x :=
    fun v hv => Finset.mem_erase.mpr ⟨fun e => hout (e ▸ hv),hu hv⟩
  have sub' : U.map f.toEmbedding ⊆ T := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
    exact (move v).mp (sub hv)
  have cl' : (graph m).IsClique (U.map f.toEmbedding) := by
    intro u h1 v h2 ne
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h2
    exact (hom y (sub hy) z (sub hz)).mpr (cl hy hz (fun e => ne (congrArg f e)))
  have dec : T.card < S.card := (iso_size _ _ f move) ▸ Finset.card_erase_lt_of_mem hxs
  simpa using isoSoundAt D T ht _ sub' cl'
termination_by S.card

theorem IsoTable.sound {m : ℕ} (D : IsoTable m) (U : Finset (V m))
    (cl : (graph m).IsClique U) : U.card < 2*m+1 :=
  isoSoundAt D univ D.root U (Finset.subset_univ _) cl

/-- Distinct vertex counts cannot be merged even by induced-graph isomorphism. -/
theorem iso_lower {m : ℕ} (D : IsoTable m) : m ≤ D.states.card := by
  have visit (t : ℕ) (ht : t < m) : ∃ S ∈ D.states, S.card=5*m-t := by
    induction t with
    | zero => exact ⟨univ,D.root,by simp [V,P,Nat.mul_comm]⟩
    | succ t ih =>
      obtain ⟨S,hs,hc⟩ := ih (by omega)
      rcases D.expand S hs with leaf|⟨a,ha,b,_,_,_,split⟩
      · have hb := lowColor_volume _ (by decide : 0<2) stability_cap leaf
        omega
      · obtain ⟨T,hT,f,move,_⟩ := split a (by simp)
        have eq := iso_size _ _ f move
        rw [Finset.card_erase_of_mem ha] at eq
        exact ⟨T,hT,by omega⟩
  let value := fun i : Fin m => 5*m-i.val
  have hinj : Function.Injective value := by
    intro i j h
    change 5*m-i.val=5*m-j.val at h
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have incl : (univ.image value) ⊆ D.states.image Finset.card := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨S,hS,hc⟩ := visit i.val i.isLt
    exact Finset.mem_image.mpr ⟨S,hS,hc⟩
  have hh := (Finset.card_le_card incl).trans (Finset.card_image_le)
  simpa [Finset.card_image_of_injective _ hinj] using hh

theorem iso_optimum (n : ℕ) :
    (∀ D : IsoTable (n+1), n+1 ≤ D.states.card) ∧
      ∃ D : IsoTable (n+1), D.states.card=n+1 := by
  refine ⟨fun D => iso_lower D, (optimalChain n).table,
    Nat.le_antisymm ?_ (iso_lower _)⟩
  change ((Finset.range (n+1)).image _).card ≤ n+1
  simpa using (Finset.card_image_le :
    ((Finset.range (n+1)).image (optimalChain n).state).card ≤ (Finset.range (n+1)).card)


/-- 100 vertices from twenty pentagons. Distinct leaf sets alone already
outnumber the 20 residuals stored by the explicit relabeling chain. -/
theorem example_twenty : Nonempty (Table 20) ∧ (∀ D : Table 20, 16411 ≤ D.leaves.card) ∧
    (∀ D : IsoTable 20, 20 ≤ D.states.card) ∧ (∃ D : IsoTable 20, D.states.card=20) := by
  refine ⟨table_exists _,?_,iso_optimum 19⟩
  intro D
  have h := literal_lower 19 D
  norm_num at h
  omega

#guard (picks (univ.erase (0:P))).card == 3
#guard (compatible (stage 4 3)).card == 135
#guard (stage 20 19).card == 81

#print axioms covers
#print axioms one_intact
#print axioms literal_lower
#print axioms final_color
#print axioms Chain.sound
#print axioms table_exists
#print axioms maximum_attained
#print axioms one_full_color
#print axioms optimalChain
#print axioms IsoTable.sound
#print axioms iso_lower
#print axioms iso_optimum
#print axioms example_twenty

end OMA.CliqueMemoization

