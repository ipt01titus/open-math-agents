import PNPSATRectangle

/-! # A sharp deficiency lower bound from connected pairwise incompatibilities

Each of n visible settings can occur in an accepted input on its own. If each
setting after the first is incompatible with some earlier setting, any
pointwise existential CNF encoding has auxiliary deficiency at least n-1.
This permits arbitrary signed clauses, width and arbitrarily many auxiliaries.
For the complete bipartite clause rectangle it matches the flag-chain bound.
-/
namespace OMA.SATFeedback.CoverLower
open Finset Deficiency Projection Joint
variable {Y J : Type} [DecidableEq Y] [DecidableEq J]

/-- A satisfiable row set B becomes unsatisfiable after extension to T.
Some subset U of T has excess strictly above the maximum on B. In particular
adjoining U to an old witness adds one, if all overlap is contained in B. -/
private theorem gain (F : Family Y J) (B T S : Finset J) (inc : B ⊆ T)
    (yes : satRows F B) (no : ¬ satRows F T) (overlap : S ∩ T ⊆ B) :
    ∃ U ⊆ T, excess F S + 1 ≤ excess F (S ∪ U) := by
  classical
  obtain ⟨A,hA,hmax⟩ := B.powerset.exists_max_image (excess F) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have subA := mem_powerset.mp hA
  have satA : satRows F A := by
    obtain ⟨y,hy⟩ := yes
    exact ⟨y,fun i hi => hy i (subA hi)⟩
  have existsU : ∃ U ⊆ T, excess F A < excess F U := by
    by_contra! h
    exact no (extend_maximizer F A T (subA.trans inc) h satA)
  obtain ⟨U,sub,big⟩ := existsU
  have contained : S ∩ U ⊆ B := fun _ h => overlap
    (mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩)
  have meet := hmax (S ∩ U) (mem_powerset.mpr contained)
  have union := excess_supermodular F S U
  exact ⟨U,sub,by omega⟩

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
abbrev Bit (k : ℕ) := Fin (k+1)

def pinned (D : Finset (Bit k)) : Finset (Bit k ⊕ I) := D.disjSum univ

/-- This is a structure theorem about any CNF with base rows and pin rows.
The parents give a spanning tree in an order where parents precede children. -/
theorem connected_pins (F : Family Y (Bit k ⊕ I))
    (single : ∀ i, satRows F (pinned {i}))
    (parent : ∀ j : Fin k, ∃ p : Bit k, p.val ≤ j.val ∧ ¬ satRows F (pinned {p,j.succ})) :
    k ≤ deficit F := by
  classical
  let upto (j : Bit k) := univ.filter (fun v : Bit k => v.val ≤ j.val)
  have build (j : Bit k) : ∃ S ⊆ pinned (I:=I) (upto j), (j.val : ℤ) ≤ excess F S := by
    induction j using Fin.induction with
    | zero => exact ⟨∅,empty_subset _,by simp [excess,neighbors]⟩
    | succ j ih =>
      obtain ⟨p,hp,no⟩ := parent j
      obtain ⟨S,hS,old⟩ := ih
      have inc : pinned (I:=I) {p} ⊆ pinned {p,j.succ} := by
        intro r hr
        rcases r with r|r <;> simp [pinned] at hr ⊢
        exact Or.inl hr
      have overlap : S ∩ pinned {p,j.succ} ⊆ pinned (I:=I) {p} := by
        intro r hr
        have h1 := hS (mem_inter.mp hr).1
        have h2 := (mem_inter.mp hr).2
        rcases r with r|r
        · simp [pinned,upto] at h1 h2 ⊢
          rcases h2 with h|h
          · exact h
          · subst r; simp at h1
        · simp [pinned]
      obtain ⟨U,hU,raise⟩ := gain F _ _ S inc (single p) no overlap
      have grow : S ∪ U ⊆ pinned (I:=I) (upto j.succ) := by
        intro r hr
        rcases mem_union.mp hr with inS|inU
        · have mem := hS inS
          rcases r with r|r <;> simp [pinned,upto] at mem ⊢
          exact Nat.le_succ_of_le (show r.val ≤ j.val from mem)
        · have mem := hU inU
          rcases r with r|r <;> simp [pinned,upto] at mem ⊢
          rcases mem with rfl|rfl
          · exact Nat.le_succ_of_le hp
          · exact le_refl _
      refine ⟨S ∪ U,grow,?_⟩
      simp only [Fin.val_succ,Fin.val_castSucc] at *
      omega
  obtain ⟨S,_,cost⟩ := build (Fin.last k)
  have low := subset_lower F S
  simp only [Fin.val_last] at cost
  unfold excess at cost
  omega

variable {X Z : Type} [DecidableEq Z]
def rename (name : X → Bit k) (s : Finset (Lit X)) : Finset (Lit (Bit k)) :=
  s.image fun l => (name l.1,l.2)

private theorem passes_rename (name : X → Bit k) (s : Finset (Lit X)) (a : Word (Bit k)) :
    passes (rename name s) a ↔ passes s (a ∘ name) := by
  constructor
  · rintro ⟨l,hl,hit⟩
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hl
    exact ⟨u,mem,hit⟩
  · rintro ⟨u,mem,hit⟩
    exact ⟨_,mem_image.mpr ⟨u,mem,rfl⟩,hit⟩

def probe (name : X → Bit k) (pol : Word (Bit k)) (P : Family X I) (Q : Family Z I) :=
  anchored (fun i => {(i,pol i)}) (fun i => rename name (P i)) Q

omit [DecidableEq I] in
private theorem probe_spec (name : X → Bit k) (pol : Word (Bit k)) (P : Family X I)
    (Q : Family Z I) (D : Finset (Bit k)) :
    satRows (probe name pol P Q) (pinned D) ↔
      ∃ a : Word (Bit k), (∀ v ∈ D, a v=pol v) ∧ acceptsInput P Q (a ∘ name) := by
  classical
  constructor
  · rintro ⟨w,ok⟩
    let a := fun x => w (.inl x)
    let z := fun y => w (.inr y)
    have split : Sum.elim a z = w := funext (fun x => by cases x <;> rfl)
    rw [← split] at ok
    refine ⟨a,?_,z,?_⟩
    · intro v hv
      have h := (merge_passes _ _ a z).mp (ok (.inl v) (by simpa [pinned] using hv))
      simpa [passes,holds] using h
    · intro i
      have h := (merge_passes _ _ a z).mp (ok (.inr i) (by simp [pinned]))
      exact h.imp_left ((passes_rename name (P i) a).mp)
  · rintro ⟨a,vals,z,ok⟩
    refine ⟨Sum.elim a z,?_⟩
    rintro (v|i) mem
    · apply (merge_passes _ _ a z).mpr
      exact Or.inl ⟨_,mem_singleton_self _,vals v (by simpa [pinned] using mem)⟩
    · exact (merge_passes _ _ a z).mpr ((ok i).imp_left ((passes_rename name (P i) a).mpr))

/-- The extra pins used in the proof cost zero auxiliary deficiency: the
pinned original value itself is a private matching neighbor for each pin row.
No assumptions on the signs or syntax of the submitted encoding are used. -/
theorem incompatibility_lower (name : X → Bit k) (pol : Word (Bit k))
    (P : Family X I) (Q : Family Z I) (R : Word (Bit k) → Prop)
    (faithful : ∀ a, R a ↔ acceptsInput P Q (a ∘ name))
    (single : ∀ v, ∃ a, R a ∧ a v=pol v)
    (parent : ∀ j : Fin k, ∃ p : Bit k, p.val ≤ j.val ∧
      ∀ a, R a → a p=pol p → a j.succ ≠ pol j.succ) :
    k ≤ deficit Q := by
  let F := probe name pol P Q
  have good (v) : satRows F (pinned {v}) := by
    obtain ⟨a,ok,h⟩ := single v
    exact (probe_spec _ _ _ _ _).mpr ⟨a,fun u hu => (mem_singleton.mp hu) ▸ h,(faithful a).mp ok⟩
  have bad (j : Fin k) : ∃ p : Bit k, p.val ≤ j.val ∧ ¬ satRows F (pinned {p,j.succ}) := by
    obtain ⟨p,lt,no⟩ := parent j
    refine ⟨p,lt,?_⟩
    intro sat
    obtain ⟨a,h,ok⟩ := (probe_spec _ _ _ _ _).mp sat
    exact no a ((faithful a).mpr ok) (h p (by simp)) (h j.succ (by simp))
  have result := connected_pins F good bad
  change k ≤ deficit (anchored (fun i => {(i,pol i)}) (fun i => rename name (P i)) Q) at result
  rw [anchored_deficit _ _ _ (fun v => mem_image.mpr ⟨(v,pol v),mem_singleton_self _,rfl⟩)] at result
  exact result

/-- Enumerate one left and one right input first, then all the other inputs
in arbitrary order. Their all-cross-pairs formula has exactly k+2 ports. -/
theorem rectangle_lower (name : X → Bit (k+1)) (left : Bit (k+1) → Bool)
    (first : left 0=true) (second : left 1=false)
    (P : Family X I) (Q : Family Z I)
    (faithful : ∀ a : Word (Bit (k+1)),
      (∀ u v, left u=true → left v=false → a u=true ∨ a v=true) ↔ acceptsInput P Q (a ∘ name)) :
    k+1 ≤ deficit Q := by
  let R := fun a : Word (Bit (k+1)) =>
    ∀ u v, left u=true → left v=false → a u=true ∨ a v=true
  apply incompatibility_lower name (fun _ => false) P Q R faithful
  · intro v
    let a := fun u => decide (u ≠ v)
    refine ⟨a,?_,by simp [a]⟩
    intro u w hu hw
    by_cases h : u=v
    · right
      have ne : w≠v := by rintro rfl; subst u; simp_all
      simp [a,ne]
    · exact Or.inl (decide_eq_true h)
  · intro j
    cases h : left j.succ with
    | false =>
      refine ⟨0,Nat.zero_le _,?_⟩
      intro a ok bad
      have yes := ok 0 j.succ first h
      simp_all
    | true =>
      have nonzero : 1 ≤ j.val := by
        by_contra! e
        have eq : j.succ=(1 : Bit (k+1)) := by
          apply Fin.ext
          change j.val+1 = 1 % (k+2)
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [eq,second] at h
        contradiction
      refine ⟨1,?_,?_⟩
      · change 1 % (k+2) ≤ j.val
        exact (Nat.mod_le _ _).trans nonzero
      · intro a ok bad
        have yes := ok j.succ 1 h second
        simp_all

/-- Reindex an ordinary rectangle with contiguous sides by swapping its first
right port into position one. The bound is still on the original CNF. -/
theorem contiguous_lower (name : X → Bit (k+1)) (cut : ℕ) (lo : 0 < cut) (hi : cut < k+2)
    (P : Family X I) (Q : Family Z I)
    (faithful : ∀ a : Word (Bit (k+1)),
      (∀ u v : Bit (k+1), u.val < cut → cut ≤ v.val → a u=true ∨ a v=true) ↔
      acceptsInput P Q (a ∘ name)) : k+1 ≤ deficit Q := by
  let r : Bit (k+1) := ⟨cut,hi⟩
  let e := Equiv.swap (1 : Bit (k+1)) r
  have zr : (0 : Bit (k+1)) ≠ r := fun eq => by
    have same := congrArg Fin.val eq
    change 0=cut at same
    omega
  have zu : (0 : Bit (k+1)) ≠ 1 := by
    intro eq
    have same := congrArg Fin.val eq
    change 0=1%(k+2) at same
    rw [Nat.mod_eq_of_lt (by omega)] at same
    contradiction
  have ez : e 0=0 := Equiv.swap_apply_of_ne_of_ne zu zr
  have er : e 1=r := Equiv.swap_apply_left _ _
  let left := fun i : Bit (k+1) => decide ((e i).val < cut)
  apply rectangle_lower (e.symm ∘ name) left (by simp [left,ez,lo]) (by simp [left,er,r]) P Q
  intro a
  change _ ↔ acceptsInput P Q ((a ∘ e.symm) ∘ name)
  rw [← faithful]
  constructor
  · intro h u v hu hv
    exact h (e.symm u) (e.symm v) (by simp [left,hu]) (by simp [left,Nat.not_lt.mpr hv])
  · intro h u v hu hv
    have uok : (e u).val < cut := of_decide_eq_true hu
    have vok : cut ≤ (e v).val := Nat.le_of_not_gt (of_decide_eq_false hv)
    simpa using h (e u) (e v) uok vok

/-- The achieved raw deficiency and the universal lower bound in one statement.
The side cut is positive and leaves at least one right port. -/
theorem sharp_rectangle (name : X → Bit (k+1)) (cut : ℕ) (lo : 0 < cut) (hi : cut < k+2)
    (P : Family X I) (Q : Family Z I)
    (faithful : ∀ a : Word (Bit (k+1)),
      (∀ u v : Bit (k+1), u.val < cut → cut ≤ v.val → a u=true ∨ a v=true) ↔
      acceptsInput P Q (a ∘ name)) :
    deficit (Rectangle.encode cut (fun i : Bit (k+1) => (i,true))) = k+1 ∧ k+1 ≤ deficit Q :=
  ⟨Rectangle.encoded_deficit _ _,contiguous_lower name cut lo hi P Q faithful⟩

#print axioms sharp_rectangle
#print axioms contiguous_lower
#print axioms connected_pins
#print axioms incompatibility_lower
#print axioms rectangle_lower
end OMA.SATFeedback.CoverLower
