import Profiles
/-! Exclude three triple supports and one quintuple by two independent sets. -/
namespace RamseyExtra
open Finset SimpleGraph RamseyPalette RamseyRowCertificate
theorem no_three_triples_and_five (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j)) (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (n2 : (pairs A).card = 17) (n3 : multiplicity A 3 = 3) (n5 : multiplicity A 5 = 1) : False := by
  classical
  have neigh (i : Row) : Gᶜ.IsClique (G.neighborFinset i) := by simpa using n i
  have table : ∀ u : Finset (Fin 7), 2 ≤ u.card →
      10*(if u.card=2 then 1 else 0)+4*(if u.card=3 then 1 else 0) ≤ incid u := by decide +kernel
  have counts := sum_le_sum (s := (univ : Finset Row)) (fun i _ => table (A i) (size i))
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at counts
  change 10*(pairs A).card + 4*multiplicity A 3 ≤ _ at counts
  have b := palette_bound G A hall
  have cap := arcs_cap G A dis size
  have total : 84 ≤ ∑ i, pureDegree G A i := by omega
  let clean := univ.filter (fun i => pureDegree G A i = 5)
  have pd (i : Row) : pureDegree G A i ≤ 4*(if (A i).card=2 then 1 else 0) +
      (if pureDegree G A i = 5 then 1 else 0) := by
    have bound := pure_cap G A neigh dis hall i
    by_cases h : (A i).card = 2
    · rw [if_pos h] at bound ⊢
      by_cases e : pureDegree G A i = 5
      · simp [e]
      · rw [if_neg e]; omega
    · rw [if_neg h] at bound ⊢
      exact bound.trans (Nat.zero_le _)
  have all := sum_le_sum (s := (univ : Finset Row)) (fun i _ => pd i)
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at all
  change _ ≤ 4*(pairs A).card + clean.card at all
  obtain ⟨t,sub,ind,five⟩ := quintet G neigh clean (by omega)
  have onlyPairs {i} (hi : i ∈ t) : (A i).card = 2 ∧ ∀ j, G.Adj i j → (A j).card = 2 := by
    have val := (mem_filter.mp (sub hi)).2
    have pc := pure_cap G A neigh dis hall i
    have two : (A i).card = 2 := by by_contra h; simp [h] at pc; omega
    have eq : ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card = 5 := by simpa [pureDegree,two] using val
    have small := degree_bound G A neigh dis hall i
    have same := Finset.eq_of_subset_of_card_le (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
      (by rw [eq,G.card_neighborFinset_eq_degree]; omega)
    refine ⟨two,fun j adj => ?_⟩
    have hj : j ∈ (G.neighborFinset i).filter (fun j => (A j).card=2) := by rw [same]; exact (G.mem_neighborFinset i j).mpr adj
    exact (mem_filter.mp hj).2
  obtain ⟨a,b,c,ab,ac,bc,tr⟩ := Finset.card_eq_three.mp n3
  have h3 {x : Row} (h : x ∈ ({a,b,c} : Finset Row)) : (A x).card = 3 := by
    have hx : x ∈ univ.filter (fun i : Row => (A i).card = 3) := by rw [tr]; exact h
    exact (mem_filter.mp hx).2
  have pair : ∃ a b : Row, (A a).card=3 ∧ (A b).card=3 ∧ a ≠ b ∧ ¬ G.Adj a b := by
    by_cases e : G.Adj a b
    · by_cases f : G.Adj a c
      · exact ⟨b,c,h3 (by simp),h3 (by simp),bc,(neigh a ((G.mem_neighborFinset _ _).mpr e) ((G.mem_neighborFinset _ _).mpr f) bc).2⟩
      · exact ⟨a,c,h3 (by simp),h3 (by simp),ac,f⟩
    · exact ⟨a,b,h3 (by simp),h3 (by simp),ab,e⟩
  obtain ⟨x,y,hx,hy,xy,non⟩ := pair
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ.filter (fun i => (A i).card=5)).card from by change 0 < multiplicity A 5; omega)
  have hz5 := (mem_filter.mp hz).2
  have xz : x ≠ z := fun eq => by rw [eq] at hx; omega
  have yz : y ≠ z := fun eq => by rw [eq] at hy; omega
  have avoid {u : Row} (hu : (A u).card = 3) : ¬ G.Adj u z := by
    intro adj
    have ub := card_le_univ (A u ∪ A z)
    rw [card_union_of_disjoint (dis _ _ adj),Fintype.card_fin] at ub
    omega
  let large : Finset Row := {x,y,z}
  have stable : Gᶜ.IsClique (large : Set Row) := by
    intro i hi j hj ne
    change i ∈ ({x,y,z}:Finset Row) at hi; change j ∈ ({x,y,z}:Finset Row) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact ⟨ne,non⟩ | exact ⟨ne,fun h => non h.symm⟩ | exact ⟨ne,avoid hx⟩ | exact ⟨ne,avoid hy⟩ |
        exact ⟨ne,fun h => avoid hx h.symm⟩ | exact ⟨ne,fun h => avoid hy h.symm⟩ | exact False.elim (ne rfl)
  have lar {i} (h : i ∈ large) : 3 ≤ (A i).card := by
    change i ∈ ({x,y,z}:Finset Row) at h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> omega
  have sep : Disjoint t large := disjoint_left.mpr fun i hi hj => by have := (onlyPairs hi).1; have := lar hj; omega
  have cross {i j} (hi : i ∈ t) (hj : j ∈ large) : Gᶜ.Adj i j :=
    ⟨fun eq => disjoint_left.mp sep hi (eq ▸ hj),fun e => by have := (onlyPairs hi).2 j e; have := lar hj; omega⟩
  have together : Gᶜ.IsClique ((t ∪ large : Finset Row) : Set Row) := by
    intro i hi j hj ne
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact ind hi hj ne
    · exact cross hi hj
    · exact (cross hj hi).symm
    · exact stable hi hj ne
  have cap := (hall _ together).trans (card_le_univ _)
  have three : large.card = 3 := by simp [large,xy,xz,yz]
  rw [card_union_of_disjoint sep,Fintype.card_fin,three,five] at cap
  omega
#print axioms no_three_triples_and_five
end RamseyExtra
