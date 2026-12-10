import RCChecker
namespace RamseyCensus
open Finset SimpleGraph
def RootMapped (n : Nat) (g : Code) (m : Nat) (h : Code) : Prop :=
  ∃ p : Equiv.Perm (Fin (n+1)), p 0 = 0 ∧ ∀ i j : Fin (n+1),
    extended n g m i j = edge h (p i) (p j)
def RootStep (t n : Nat) (g : Code) (dest : Array Code) : Prop :=
  ∀ m < 2^n, m.testBit 0 → Legal t n g m → ∃ j : Fin dest.size, RootMapped n g m dest[j]
lemma rootImageSound {n : Nat} {g : Code} {dest : Array Code} {x : Image}
    (hn : 0 < n+1) (fixed : readOrder n x.order ⟨0,hn⟩ = ⟨0,hn⟩)
    (h : imageOK n g dest x) : ∃ k : Fin dest.size, RootMapped n g x.mask dest[k] := by
  simp only [imageOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_true_left,Bool.or_eq_true,beq_iff_eq] at h
  let f := readOrder n x.order
  have inj : Function.Injective f := by
    intro a b eq
    exact ((h.2 a b).1).resolve_left (fun hn => hn eq)
  refine ⟨⟨x.target,h.1⟩,Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fixed,?_⟩
  intro i j
  change extended n g x.mask i j = edge dest[x.target] (f i) (f j)
  simpa [f, h.1] using (h.2 i j).2

theorem rootCertificate {t n : Nat} {g : Code} {dest : Array Code} {pos neg : Array Nat}
    (hn : 0 < n) (basis : Basis n pos neg) (edges : List (Fin n × Fin n)) (sets : List (List (Fin n))) (imgs : List Image)
    (he : edges.all (fun e => edge g e.1 e.2))
    (hs : sets.all (independentOK t g)) (hi : imgs.all (imageOK n g dest))
    (hf : imgs.all fun x => readOrder n x.order 0 == 0)
    (hc : (coverBits pos neg edges sets imgs ||| atAxis neg 0) = allMarks n) : RootStep t n g dest := by
  intro m hm root legal
  have total : (coverBits pos neg edges sets imgs).testBit m = true := by
    have all : (coverBits pos neg edges sets imgs ||| atAxis neg 0).testBit m = true := by
      rw [hc,allMarks,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact hm
    have anti := (basis ⟨0,hn⟩ ⟨m,hm⟩).2
    change (atAxis neg 0).testBit m = !(m.testBit 0) at anti
    simpa [Nat.testBit_or,anti,root] using all
  obtain ⟨a,ha,hbit⟩ := hit_union total
  simp only [List.mem_append,List.mem_map] at ha
  rcases ha with ((⟨p,hp,rfl⟩ | ⟨s,hmem,rfl⟩) | ⟨x,hx,rfl⟩)
  · simp only [edgeBits,Nat.testBit_and,Bool.and_eq_true] at hbit
    have l := (basis p.1 ⟨m,hm⟩).1.symm.trans hbit.1
    have r := (basis p.2 ⟨m,hm⟩).1.symm.trans hbit.2
    exact False.elim (Bool.noConfusion ((legal.1 p.1 p.2 l r).symm.trans (List.all_eq_true.mp he p hp)))
  · have good := List.all_eq_true.mp hs s hmem
    simp only [independentOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at good
    have c : s.toFinset.card+1=t := by simpa [List.card_toFinset,good.1.2.dedup] using good.1.1
    obtain ⟨i,ii,mi⟩ := legal.2 s.toFinset c (by
      intro i hi j hj ne
      exact (good.2 i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)).resolve_left ne)
    have ii' : i ∈ s := List.mem_toFinset.mp ii
    have mem : atAxis neg i ∈ s.map (fun x : Fin n => atAxis neg x.val) := List.mem_map.mpr ⟨i,ii',rfl⟩
    have bit := hit_inter hbit (atAxis neg i) mem
    have anti := (basis i ⟨m,hm⟩).2
    change (atAxis neg i).testBit m = !(m.testBit i) at anti
    simp [bit,mi] at anti
  · have eq : x.mask = m := by simpa [Nat.testBit_two_pow] using hbit
    subst m
    exact rootImageSound (Nat.zero_lt_succ _) (beq_iff_eq.mp (List.all_eq_true.mp hf x hx)) (List.all_eq_true.mp hi x hx)

end RamseyCensus
