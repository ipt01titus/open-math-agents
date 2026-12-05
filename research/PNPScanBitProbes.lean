import Mathlib

/-! A bit-probe lower bound for two explicit scan orders on the binary cube.
Swapping neighboring rows in the second order changes only two address bits
but destroys joint acceptance of a parity-colored word. -/
namespace ScanBitProbes
open Finset

abbrev Vertex (k : ℕ) := Fin k → Bool
abbrev Cell (k : ℕ) := Vertex k × Fin k

def flip {k} (v : Vertex k) (d : Fin k) : Vertex k :=
  Function.update v d (!v d)

theorem flip_at {k} (v : Vertex k) (d : Fin k) : flip v d d = !v d := by simp [flip]
theorem flip_off {k} (v : Vertex k) {d j : Fin k} (h : j ≠ d) :
    flip v d j = v j := by simp [flip,Function.update_of_ne h]

theorem flip_flip {k} (v : Vertex k) (d : Fin k) : flip (flip v d) d = v := by
  funext j
  by_cases h : j=d
  · subst j; simp [flip_at]
  · simp [flip_off _ h]

def weight {k} (v : Vertex k) : ℕ := ∑ d, (v d).toNat
def color {k} (v : Vertex k) : ℕ := weight v % 2

theorem opposite {k} (v : Vertex k) (d : Fin k) : color (flip v d) ≠ color v := by
  have split (u : Vertex k) :
      (∑ j ∈ univ.erase d, (u j).toNat) + (u d).toNat = weight u :=
    sum_erase_add _ _ (mem_univ d)
  have tail : (∑ j ∈ univ.erase d, (flip v d j).toNat) = ∑ j ∈ univ.erase d, (v j).toNat := by
    apply sum_congr rfl
    intro j hj
    rw [flip_off v (ne_of_mem_erase hj)]
  have a := split (flip v d)
  have b := split v
  rw [tail,flip_at] at a
  unfold color
  cases hd : v d <;> simp [hd] at a b <;> omega

def joint {k} (order : Equiv.Perm (Vertex k)) : Prop :=
  ∃ w : Vertex k → ℕ, (∀ v, w v = color v) ∧ ∀ v, w (order v) = color v

theorem identity_yes (k : ℕ) : joint (Equiv.refl (Vertex k)) := ⟨color,fun _ => rfl,fun _ => rfl⟩

theorem swapped_no {k} (v : Vertex k) (d : Fin k) :
    ¬joint (Equiv.swap v (flip v d)) := by
  rintro ⟨w,hw,h⟩
  have bad := h v
  rw [Equiv.swap_apply_left,hw] at bad
  exact opposite v d bad

def bits {k} (p : Equiv.Perm (Vertex k)) (x : Cell k) : Bool := p x.1 x.2

def mate {k} (x : Cell k) : Cell k := (flip x.1 x.2,x.2)

theorem mate_involution {k} (x : Cell k) : mate (mate x) = x := by simp [mate,flip_flip]

theorem changed_only {k} (x y : Cell k)
    (diff : bits (Equiv.refl _) y ≠ bits (Equiv.swap x.1 (flip x.1 x.2)) y) :
    y=x ∨ y=mate x := by
  rcases x with ⟨v,d⟩
  rcases y with ⟨u,j⟩
  change u j ≠ (Equiv.swap v (flip v d) u) j at diff
  by_cases h : u=v
  · subst u; rw [Equiv.swap_apply_left] at diff
    have e : j=d := by by_contra hn; exact diff (flip_off v hn).symm
    subst j; exact Or.inl rfl
  · by_cases hf : u=flip v d
    · subst u; rw [Equiv.swap_apply_right] at diff
      have e : j=d := by by_contra hn; exact diff (flip_off v hn)
      subst j; exact Or.inr rfl
    · exact False.elim (diff (by rw [Equiv.swap_apply_of_ne_of_ne h hf]))

inductive Tree (I : Type) where
  | answer (value : Bool)
  | ask (i : I) (zero one : Tree I)

def verdict {I} (read : I → Bool) : Tree I → Bool
  | .answer b => b
  | .ask i z o => if read i then verdict read o else verdict read z

def queried {I} [DecidableEq I] (read : I → Bool) : Tree I → Finset I
  | .answer _ => ∅
  | .ask i z o => insert i (if read i then queried read o else queried read z)

theorem transcript {I} [DecidableEq I] (t : Tree I) (f g : I → Bool)
    (agree : ∀ i ∈ queried f t, f i = g i) : verdict f t = verdict g t := by
  induction t with
  | answer b => rfl
  | ask i z o iz io =>
    have head := agree i (by simp [queried])
    cases h : f i with
    | false =>
      have hg : g i = false := head.symm.trans h
      simpa [verdict,h,hg] using iz (fun j hj => agree j (by simp [queried,h,hj]))
    | true =>
      have hg : g i = true := head.symm.trans h
      simpa [verdict,h,hg] using io (fun j hj => agree j (by simp [queried,h,hj]))

theorem address_lower_bound {k} (t : Tree (Cell k))
    (correct : ∀ p : Equiv.Perm (Vertex k), verdict (bits p) t = true ↔ joint p) :
    2^k*k ≤ 2*(queried (bits (Equiv.refl _)) t).card := by
  let Q := queried (bits (Equiv.refl _)) t
  have cover (x : Cell k) : x ∈ Q ∨ mate x ∈ Q := by
    by_contra! h
    let s := Equiv.swap x.1 (flip x.1 x.2)
    have agree : ∀ y ∈ Q, bits (Equiv.refl _) y = bits s y := by
      intro y hy
      by_contra diff
      rcases changed_only x y diff with e|e
      · exact h.1 (e ▸ hy)
      · exact h.2 (e ▸ hy)
    exact swapped_no x.1 x.2 ((correct s).mp
      ((transcript t _ _ agree).symm.trans ((correct _).mpr (identity_yes k))))
  have sub : (univ : Finset (Cell k)) ⊆ Q ∪ Q.image mate := by
    intro x _
    rcases cover x with hx|hx
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_image.mpr ⟨mate x,hx,mate_involution x⟩)
  have hcard := card_le_card sub
  have hc : (univ : Finset (Cell k)).card = 2^k*k := by simp [Cell,Vertex,Fintype.card_pi]
  rw [hc] at hcard
  have hu := card_union_le Q (Q.image mate)
  have hi := card_image_le (s:=Q) (f:=mate)
  change 2^k*k ≤ 2*Q.card
  omega

def evenRows (k : ℕ) : Finset (Vertex k) := univ.filter (fun v => color v = 0)

theorem color_lt {k} (v : Vertex k) : color v < 2 := Nat.mod_lt _ (by decide)

theorem even_suffices {k} (p : Equiv.Perm (Vertex k)) :
    joint p ↔ ∀ v ∈ evenRows k, color (p v) = 0 := by
  constructor
  · rintro ⟨w,hw,h⟩ v hv
    have hh := h v
    simpa [hw,(mem_filter.mp hv).2] using hh
  · intro test
    let E := evenRows k
    have sub : E.image p ⊆ E := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,test v hv⟩
    have size : (E.image p).card = E.card := card_image_of_injective E p.injective
    have eqE : E.image p = E := eq_of_subset_of_card_le sub size.ge
    refine ⟨color,fun _ => rfl,?_⟩
    intro v
    by_cases h : color v = 0
    · exact (test v (mem_filter.mpr ⟨mem_univ _,h⟩)).trans h.symm
    · have hp : color (p v) ≠ 0 := by
        intro hz
        have hm : p v ∈ E.image p := by
          rw [eqE]
          exact mem_filter.mpr ⟨mem_univ _,hz⟩
        obtain ⟨u,hu,huv⟩ := mem_image.mp hm
        have e := p.injective huv
        exact h (e ▸ (mem_filter.mp hu).2)
      have a := color_lt (p v)
      have b := color_lt v
      omega

theorem even_count {k} (d : Fin k) : 2*(evenRows k).card = 2^k := by
  let E := evenRows k
  let f := fun v : Vertex k => flip v d
  have inv : Function.Involutive f := fun v => flip_flip v d
  have complement : E.image f = univ \ E := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      have zero := (mem_filter.mp hu).2
      have neq := opposite u d
      exact mem_sdiff.mpr ⟨mem_univ _,fun hv => neq (((mem_filter.mp hv).2).trans zero.symm)⟩
    · intro hv
      have hn : color v ≠ 0 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have ff : color (f v) = 0 := by
        have a := color_lt v
        have b := color_lt (flip v d)
        have ne := opposite v d
        change color (flip v d) = 0
        omega
      exact mem_image.mpr ⟨f v,mem_filter.mpr ⟨mem_univ _,ff⟩,inv v⟩
  have h := card_image_of_injective E inv.injective
  rw [complement,card_sdiff,inter_univ] at h
  have total : (univ : Finset (Vertex k)).card = 2^k := by simp [Vertex,Fintype.card_pi]
  have sub := card_le_card (subset_univ E)
  rw [total] at h sub
  change 2*E.card = 2^k
  omega

def tableBits (k : ℕ) := 2*(k+1)+1+2*2^k*(k+1+12)

theorem constant_fraction {k} (hk : 13 ≤ k) (t : Tree (Cell k))
    (correct : ∀ p : Equiv.Perm (Vertex k), verdict (bits p) t = true ↔ joint p) :
    tableBits k ≤ 10*(queried (bits (Equiv.refl _)) t).card := by
  have middle := address_lower_bound t correct
  have four : 4 ≤ 2^k := by
    calc 4 = 2^2 := by decide
         _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have lengthPart := Nat.mul_le_mul_right k four
  have rowPart := Nat.mul_le_mul_left (2^k) hk
  unfold tableBits
  nlinarith
#print axioms opposite
#print axioms address_lower_bound
#print axioms even_suffices
#print axioms even_count
#print axioms constant_fraction
end ScanBitProbes
