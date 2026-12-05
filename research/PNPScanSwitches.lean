import PNPScanSortedValues

/-! A common choice for paired lanes transports whole records by a permutation.
The output adjacency gadget compares keys in little-endian order and rejects
conflicting values on ties. -/
namespace ScanSwitches
open ScanSortedValues
variable {I R : Type*}

def chooseLane (partner : I → I) (sw : I → Bool) (i : I) := if sw i then partner i else i

def stage (partner : I → I) (inv : Function.Involutive partner)
    (sw : I → Bool) (shared : ∀ i, sw (partner i)=sw i) : Equiv.Perm I := by
  let f := chooseLane partner sw
  have hf : Function.Involutive f := by
    intro i
    by_cases h : sw i = true <;> simp [f,chooseLane,h,shared,inv i]
  exact ⟨f,f,hf,hf⟩

def routed (xs : I → R) : List (Equiv.Perm I) → I → R
  | [] => xs
  | p::ps => routed (xs ∘ p) ps

theorem permutation (xs : I → R) (ps : List (Equiv.Perm I)) :
    ∃ p : Equiv.Perm I, ∀ i, routed xs ps i = xs (p i) := by
  induction ps generalizing xs with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨t,ht⟩ := ih (xs ∘ p)
    exact ⟨t.trans p,ht⟩

theorem extend_comparison (a b bound : ℕ) (ha : a < bound) (hb : b < bound)
    (x y : Bool) (tie : Prop) :
    (let l := a + if x then bound else 0
     let r := b + if y then bound else 0
     l<r ∨ l=r ∧ tie) ↔
    if x=y then a<b ∨ a=b ∧ tie else x=false ∧ y=true := by
  cases x <;> cases y <;> simp <;> omega

variable {K V : Type*} [LinearOrder K]

theorem adjacency_of_pairs (xs : List (K × V)) (h : xs.Pairwise Precedes) : Adj xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b t =>
      have hh := List.pairwise_cons.mp h
      exact ⟨hh.1 b (by simp),ih hh.2⟩

theorem sorted_exists (xs : List (K × V)) (h : Consistent xs) :
    ∃ ys, xs.Perm ys ∧ Adj ys := by
  let cmp (a b : K × V) := decide (a.1 ≤ b.1)
  let ys := xs.mergeSort cmp
  have hp : xs.Perm ys := (List.mergeSort_perm xs cmp).symm
  have ord : ys.Pairwise (fun a b => a.1 ≤ b.1) := by
    have hh := List.pairwise_mergeSort (le:=cmp)
      (by intro a b c; simpa [cmp] using (@le_trans K _ a.1 b.1 c.1))
      (by intro a b; simpa [cmp] using (le_total a.1 b.1)) xs
    simpa [ys,cmp] using hh
  refine ⟨ys,hp,adjacency_of_pairs ys ?_⟩
  apply ord.imp_of_mem
  intro a b ha hb le
  rcases lt_or_eq_of_le le with lt|eqn
  · exact Or.inl lt
  · exact Or.inr (Prod.ext eqn (h a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb) eqn))

theorem routing_certificate [Nonempty V] (xs : List (K × V)) :
    (∃ ys, xs.Perm ys ∧ Adj ys) ↔ ∃ x : K → V, ∀ a ∈ xs, x a.1 = a.2 := by
  rw [← assignment]
  exact ⟨fun ⟨_,hp,ha⟩ => sort_certificate _ _ hp ha, sorted_exists xs⟩

#print axioms permutation
#print axioms extend_comparison
#print axioms routing_certificate
end ScanSwitches
