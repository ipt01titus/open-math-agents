import Necessary

/-! Initial stages of the arithmetic enumeration. The seven column sums,
the complete list of 23 profiles, the pair-multiplicity bound and all
three-color palette bounds follow from the admissibility premise. -/
namespace RamseyRowCertificate
open Finset SimpleGraph RamseyPalette
open scoped Classical

lemma columns (A : Row → Finset C) (h : Admissible A) :
    ((∑ i, (A i).card) = 49 → ∀ c, (fiber A c).card = 7) ∧
    ((∑ i, (A i).card) = 48 → ∃ w, (fiber A w).card = 6 ∧ ∀ c, c ≠ w → (fiber A c).card = 7) := by
  classical
  obtain ⟨_,_,_,cap,_,_⟩ := h
  let d (c : C) := 7 - (fiber A c).card
  have bal (c : C) : (fiber A c).card + d c = 7 := Nat.add_sub_of_le (cap c)
  have ss := sum_congr (s₁ := univ) rfl (fun c _ => bal c)
  rw [sum_add_distrib] at ss
  have cnt : (∑ c, (fiber A c).card) = ∑ i, (A i).card := by simpa using weighted A (fun _ => 1)
  rw [cnt] at ss
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  constructor
  · intro eq c
    have le := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ c)
    have := bal c; omega
  · intro eq
    obtain ⟨w,hw⟩ : ∃ w, 0 < d w := by
      by_contra! none
      have z (c : C) : d c = 0 := Nat.eq_zero_of_le_zero (none c)
      simp [z,eq] at ss
    have ub := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ w)
    have base := bal w
    refine ⟨w,by omega,?_⟩
    intro c ne
    have outside := sum_erase_add univ d (mem_univ w)
    have sub := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ c⟩ : c ∈ univ.erase w)
    have := bal c
    omega

lemma small_palette (A : Row → Finset C) (ha : Admissible A) (u : Finset C) (hu : u.card ≤ 3) :
    (rows A u).card ≤ u.card := by
  obtain ⟨low,_,_,_,inter,_⟩ := ha
  have sub : (rows A u).biUnion A ⊆ u := by
    intro c h
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).2 mem
  apply (inter _ ?_).trans (card_le_card sub)
  intro i hi j hj _ d
  have ub := card_le_card (union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [card_union_of_disjoint d] at ub
  have := low i; have := low j; omega

lemma pair_multiplicity (A : Row → Finset C) (ha : Admissible A) (u : Finset C) (hu : u.card = 2) :
    (univ.filter (fun i => A i = u)).card ≤ 2 := by
  have sub : univ.filter (fun i => A i = u) ⊆ rows A u := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2 : A i = u).le⟩
  exact (card_le_card sub).trans (hu ▸ small_palette A ha u (by omega))

def multiplicity (A : Row → Finset C) (k : Nat) := (univ.filter (fun i => (A i).card = k)).card

lemma surplus_decomposition (A : Row → Finset C) (ha : Admissible A) :
    (∑ i, (A i).card) = 42 + multiplicity A 3 + 2*multiplicity A 4 +
      3*multiplicity A 5 + 4*multiplicity A 6 + 5*multiplicity A 7 := by
  have low := ha.1
  have pt (i : Row) : (A i).card = 2 + (if (A i).card = 3 then 1 else 0) +
      2*(if (A i).card = 4 then 1 else 0) + 3*(if (A i).card = 5 then 1 else 0) +
      4*(if (A i).card = 6 then 1 else 0) + 5*(if (A i).card = 7 then 1 else 0) := by
    have lo := low i
    have hi := card_le_univ (A i)
    simp only [Fintype.card_fin] at hi
    split <;> split <;> split <;> split <;> split <;> omega
  have sum := sum_congr (s₁ := univ) rfl (fun i _ => pt i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum,sum_boole,Nat.cast_id] at sum
  convert sum using 1
  norm_num [multiplicity]

/-- Count vectors are in support-size order 3, 4, 5, 6, 7. -/
def profiles48 : List (List Nat) := [[1,0,0,0,1],[0,1,0,1,0],[0,0,2,0,0],[2,0,0,1,0],
  [1,1,1,0,0],[0,3,0,0,0],[3,0,1,0,0],[2,2,0,0,0],[4,1,0,0,0],[6,0,0,0,0]]
def profiles49 : List (List Nat) := [[0,1,0,0,1],[0,0,1,1,0],[2,0,0,0,1],[1,1,0,1,0],
  [1,0,2,0,0],[0,2,1,0,0],[3,0,0,1,0],[2,1,1,0,0],[1,3,0,0,0],[4,0,1,0,0],
  [3,2,0,0,0],[5,1,0,0,0],[7,0,0,0,0]]

lemma profile_complete (A : Row → Finset C) (ha : Admissible A) :
    let v := [multiplicity A 3,multiplicity A 4,multiplicity A 5,multiplicity A 6,multiplicity A 7]
    ((∑ i, (A i).card) = 48 ∧ v ∈ profiles48) ∨ ((∑ i, (A i).card) = 49 ∧ v ∈ profiles49) := by
  have lo := ha.2.1
  have hi := ha.2.2.1
  have wt := surplus_decomposition A ha
  have t : ∀ (a : Fin 8) (b : Fin 4) (c : Fin 3) (d e : Fin 2),
      let n := a.val+2*b.val+3*c.val+4*d.val+5*e.val
      (n = 6 → [a.val,b.val,c.val,d.val,e.val] ∈ profiles48) ∧
      (n = 7 → [a.val,b.val,c.val,d.val,e.val] ∈ profiles49) := by decide +kernel
  have tab := t ⟨multiplicity A 3,by omega⟩ ⟨multiplicity A 4,by omega⟩
    ⟨multiplicity A 5,by omega⟩ ⟨multiplicity A 6,by omega⟩ ⟨multiplicity A 7,by omega⟩
  dsimp only at tab
  by_cases w : (∑ i, (A i).card) = 48
  · exact Or.inl ⟨w,tab.1 (by omega)⟩
  · exact Or.inr ⟨by omega,tab.2 (by omega)⟩
lemma palette_numeric (A : Row → Finset C) (ha : Admissible A) :
    15*(pairs A).card + 8*multiplicity A 3 + 2*multiplicity A 4 ≤ 280 := by
  have table : ∀ s : Finset C, 2 ≤ s.card → 10*(if s.card = 2 then 1 else 0) +
      4*(if s.card = 3 then 1 else 0) + (if s.card = 4 then 1 else 0) = incid s := by decide +kernel
  have sums := sum_congr (s₁ := univ) rfl (fun i _ => table (A i) (ha.1 i))
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at sums
  have weighted : 10*(pairs A).card + 4*multiplicity A 3 + multiplicity A 4 = ∑ i, incid (A i) := by
    simpa [pairs,multiplicity] using sums
  have caps (u : Finset C) : (rows A u).card ≤ ((rows A u).card-4)+4 := by omega
  have all := sum_le_sum (s := palettes) (fun u _ => caps u)
  rw [incidence_sum,sum_add_distrib] at all
  simp only [sum_const,palette_count,nsmul_eq_mul] at all
  have bound := ha.2.2.2.2.2
  omega

lemma maximum_five (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : Row) : (A i).card ≤ 5 := by
  classical
  have neigh (v) : Gᶜ.IsClique (G.neighborFinset v) := by simpa using n v
  have largest := max_support G A (by simp) neigh dis size hall hi i
  by_cases w : (∑ i, (A i).card) = 48
  · exact largest.2 w
  · have full := (columns A (necessary G A n dis size lo hi hall)).1 (by omega)
    by_contra! h
    obtain ⟨c,hc⟩ : ∃ c : C, c ∉ A i := by
      by_contra! all
      have eq := Finset.eq_univ_of_forall all
      rw [eq] at largest
      simp at largest
    obtain ⟨j,ij,_⟩ := covers_missing G A dis hall i c hc (full c)
    have upper := card_le_univ (A i ∪ A j)
    rw [card_union_of_disjoint (dis i j ij),Fintype.card_fin] at upper
    have := size j; omega

lemma five_neighbors_forced (G : SimpleGraph Row) (A : Row → Finset C)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j)) (size : ∀ i, 2 ≤ (A i).card)
    (i j : Row) (five : (A i).card = 5) (adj : G.Adj i j) : A j = (A i)ᶜ := by
  have sub : A j ⊆ (A i)ᶜ := by
    intro c h; exact mem_compl.mpr (fun k => disjoint_left.mp (dis i j adj) k h)
  apply eq_of_subset_of_card_le sub
  rw [card_compl,Fintype.card_fin,five]
  exact size j

end RamseyRowCertificate
