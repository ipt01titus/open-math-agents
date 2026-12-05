import PNPScanMajority

namespace ScanFibers
open ScanMajority
variable {V : Type*} [DecidableEq V]
abbrev Rel (V : Type*) := (V → Bool) → Prop

def sameOn (s : Finset V) (x y : V → Bool) := ∀ i ∈ s, x i = y i
def fiber (R : Rel V) (s : Finset V) (v x : V → Bool) := R x ∧ sameOn s x v
def strong (R : Rel V) (s : Finset V) := ∀ v, Closed (fiber R s v)

omit [DecidableEq V] in
theorem triple_test (R : Rel V) (s : Finset V) : strong R s ↔
    ∀ a b c, R a → R b → R c → sameOn s b a → sameOn s c a → R (vote a b c) := by
  constructor
  · intro hs a b c ha hb hc hb' hc'
    exact (hs a a b c ⟨ha,fun _ _ => rfl⟩ ⟨hb,hb'⟩ ⟨hc,hc'⟩).1
  · intro h v a b c ha hb hc
    exact ⟨h _ _ _ ha.1 hb.1 hc.1
      (fun i hi => (hb.2 i hi).trans (ha.2 i hi).symm)
      (fun i hi => (hc.2 i hi).trans (ha.2 i hi).symm),
      fun i hi => by simp [vote,ha.2 i hi,hb.2 i hi,maj₁]⟩

omit [DecidableEq V] in
theorem mono (R : Rel V) {s t : Finset V} (hs : strong R s) (sub : s ⊆ t) : strong R t := by
  rw [triple_test] at hs ⊢
  intro a b c ha hb hc ba ca
  exact hs a b c ha hb hc (fun i hi => ba i (sub hi)) (fun i hi => ca i (sub hi))

theorem common_bound (A B : Rel V) (a b k : Finset V)
    (ha : strong A a) (hb : strong B b) (hka : strong A k) (hkb : strong B k)
    (mina : ∀ s, strong A s → a.card ≤ s.card) (minb : ∀ s, strong B s → b.card ≤ s.card) :
    strong A (a ∪ b) ∧ strong B (a ∪ b) ∧ (a ∪ b).card ≤ 2*k.card := by
  refine ⟨mono A ha Finset.subset_union_left, mono B hb Finset.subset_union_right, ?_⟩
  have h := Finset.card_union_le a b
  have h1 := mina _ hka
  have h2 := minb _ hkb
  omega

omit [DecidableEq V] in
theorem branch_spec [Fintype V] (A B : Rel V) (s : Finset V) (ha : strong A s) (hb : strong B s) :
    (∃ x, A x ∧ B x) ↔ ∃ v x, ((∃ y, fiber A s v y) ∧ PairFits (fiber A s v) x) ∧
                               ((∃ y, fiber B s v y) ∧ PairFits (fiber B s v) x) := by
  constructor
  · rintro ⟨x,h1,h2⟩
    exact ⟨x,x,(reconstruct _ _ (ha x)).mp ⟨h1,fun _ _ => rfl⟩,
      (reconstruct _ _ (hb x)).mp ⟨h2,fun _ _ => rfl⟩⟩
  · rintro ⟨v,x,h1,h2⟩
    exact ⟨x,((reconstruct _ _ (ha v)).mpr h1).1,((reconstruct _ _ (hb v)).mpr h2).1⟩

#print axioms triple_test
#print axioms common_bound
#print axioms branch_spec
end ScanFibers
