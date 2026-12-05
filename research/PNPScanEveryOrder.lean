import PNPScanGridBalance
import PNPScanCutWitness

/-! Every balanced cut of the square grid has exponentially many different cover
residuals. A cut summary is allowed any finite state space and any suffix decoder. -/
namespace ScanEveryOrder
open ScanGridBalance ScanCutWitness

abbrev Pt (n : ℕ) := Fin n × Fin n
def near {n : ℕ} (a b : Fin n) := a.val+1=b.val ∨ b.val+1=a.val

def grid (n : ℕ) : SimpleGraph (Pt n) where
  Adj u v := (u.1=v.1 ∧ near u.2 v.2) ∨ (near u.1 v.1 ∧ u.2=v.2)
  symm := ⟨by rintro u v (⟨he,h⟩|⟨h,he⟩); exact Or.inl ⟨he.symm,h.symm⟩; exact Or.inr ⟨h.symm,he.symm⟩⟩
  loopless := ⟨by intro u; simp [near]⟩

theorem crossing {n : ℕ} (p : Fin n → Prop) (x y : Fin n) (hx : p x) (hy : ¬p y) :
    ∃ a b, near a b ∧ p a ∧ ¬p b := by
  classical
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    obtain ⟨i, hi⟩ := step_on_fin (fun j => decide (p j)) x y (by simp [hx,hy])
    have hn : near i.castSucc i.succ := Or.inl rfl
    by_cases h : p i.castSucc
    · exact ⟨_,_,hn,h,fun e => hi (by simp [h,e])⟩
    · have h' : p i.succ := by by_contra e; exact hi (by simp [h,e])
      exact ⟨_,_,hn.symm,h',h⟩

def frame {n : ℕ} (s : Finset (Pt n)) (k : ℕ) :=
  ∃ a b : Fin k → Pt n, (∀ i, a i ∈ s) ∧ (∀ i, b i ∉ s) ∧
    (∀ i j, ¬ (grid n).Adj (a i) (a j)) ∧ (∀ i j, (grid n).Adj (a i) (b j) ↔ i=j)

theorem from_lines {n k : ℕ} (s : Finset (Pt n)) (f : Fin n → Fin n → Pt n)
    (adj : ∀ r x t y, (grid n).Adj (f r x) (f t y) ↔ (r=t ∧ near x y) ∨ (near r t ∧ x=y))
    (m : Finset (Fin n)) (hm : 2*k ≤ m.card)
    (mixed : ∀ r ∈ m, ∃ x y, f r x ∈ s ∧ f r y ∉ s) : frame s k := by
  classical
  have ht : ∃ T : Finset (Fin n), k ≤ T.card ∧ T ⊆ m ∧ ∀ u ∈ T, ∀ v ∈ T, ¬near u v := by
    rcases one_parity m hm with ev | od
    · refine ⟨_,ev,Finset.filter_subset _ _,?_⟩
      intro u hu v hv
      have u0 := (Finset.mem_filter.mp hu).2
      have v0 := (Finset.mem_filter.mp hv).2
      unfold near
      omega
    · refine ⟨_,od,Finset.filter_subset _ _,?_⟩
      intro u hu v hv
      have u1 := (Finset.mem_filter.mp hu).2
      have v1 := (Finset.mem_filter.mp hv).2
      unfold near
      omega
  obtain ⟨T,hT,sub,sep⟩ := ht
  obtain ⟨e⟩ : Nonempty (Fin k ↪ ↥T) := Function.Embedding.nonempty_of_card_le (by simpa using hT)
  let r (i : Fin k) := (e i).val
  have inj : Function.Injective r := Subtype.val_injective.comp e.injective
  have spaced (i j : Fin k) : ¬ near (r i) (r j) := sep _ (e i).property _ (e j).property
  have he (i : Fin k) : ∃ a b, near a b ∧ f (r i) a ∈ s ∧ f (r i) b ∉ s := by
    obtain ⟨x,y,hx,hy⟩ := mixed _ (sub (e i).property)
    exact crossing _ x y hx hy
  choose x y hxy hxin hyout using he
  refine ⟨fun i => f (r i) (x i), fun i => f (r i) (y i), hxin, hyout, ?_, ?_⟩
  · intro i j h
    rcases (adj ..).mp h with h | h
    · obtain rfl := inj h.1
      rcases h.2 with h | h <;> omega
    · exact spaced i j h.1
  · intro i j
    rw [adj]
    exact ⟨fun h => h.elim (fun p => inj p.1) (fun p => False.elim (spaced i j p.1)),
      fun h => by subst j; exact Or.inl ⟨rfl,hxy i⟩⟩

theorem balanced_frame {k : ℕ} (s : Finset (Pt (4*k))) (hs : s.card = 8*k*k) : frame s k := by
  classical
  have total : Fintype.card (Pt (4*k)) = 8*k*k + 8*k*k := by
    simp [Fintype.card_prod, Pt]; ring
  have hsc : sᶜ.card = 8*k*k := by rw [Finset.card_compl, total, hs]; omega
  rcases few_mixed s sᶜ hs hsc with h | ⟨⟨i,hi⟩,⟨t,ht⟩⟩
  · apply from_lines s (fun r x => (r,x)) (fun _ _ _ _ => Iff.rfl) _ h
    intro r hr
    obtain ⟨r1,r2⟩ := Finset.mem_inter.mp hr
    obtain ⟨⟨r0,x⟩,hx,rfl⟩ := Finset.mem_image.mp r1
    obtain ⟨⟨r1,y⟩,hy,e⟩ := Finset.mem_image.mp r2
    change r1 = r0 at e
    subst r1
    exact ⟨x,y,hx,Finset.mem_compl.mp hy⟩
  · apply from_lines s (fun r x => (x,r)) (fun r x t y => by
      change ((x=y ∧ near r t) ∨ (near x y ∧ r=t)) ↔ _
      tauto) Finset.univ (by simp; omega)
    intro r _
    refine ⟨t,i,?_,?_⟩
    · by_contra h
      exact ht (Finset.mem_image.mpr ⟨(t,r), Finset.mem_compl.mpr h, rfl⟩)
    · intro h
      exact hi (Finset.mem_image.mpr ⟨(i,r), h, rfl⟩)

theorem every_balanced_cut {k : ℕ} (s : Finset (Pt (4*k))) (hs : s.card = 8*k*k)
    {S : Type*} [Fintype S] (summary : Set (Pt (4*k)) → S)
    (test : S → Set (Pt (4*k)) → Prop)
    (correct : ∀ z ⊆ (s : Set _), ∀ y, Disjoint y (s : Set _) →
      (test (summary z) y ↔ Safe (grid (4*k)) (z ∪ y))) : 2^k ≤ Fintype.card S := by
  obtain ⟨a,b,ha,hb,h1,h2⟩ := balanced_frame s hs
  apply state_bound (grid _) a b h1 h2 (fun w => summary (offBits a w)) (fun q i => test q {b i})
  intro w j
  apply correct
  · rintro _ ⟨i,_,rfl⟩
    exact ha i
  · simpa using hb j

#print axioms every_balanced_cut
end ScanEveryOrder
