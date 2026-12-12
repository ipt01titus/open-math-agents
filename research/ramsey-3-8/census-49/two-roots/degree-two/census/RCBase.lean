import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic

namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical
abbrev Code := Array Nat
def edge (g : Code) (i j : Nat) : Bool := (g[i]?.getD 0).testBit j
def extended (n : Nat) (g : Code) (m i j : Nat) : Bool :=
  if i = n then if j = n then false else m.testBit j
  else if j = n then m.testBit i else edge g i j
def Represents {n : Nat} (G : SimpleGraph (Fin n)) (g : Code) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j, G.Adj (e i) (e j) ↔ edge g i j = true
def Complete (t n : Nat) (cat : Array Code) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → Gᶜ.CliqueFree t →
    ∃ k : Fin cat.size, Represents G cat[k]
def Legal (t n : Nat) (g : Code) (m : Nat) : Prop :=
  (∀ i j : Fin n, m.testBit i → m.testBit j → edge g i j = false) ∧
  (∀ s : Finset (Fin n), s.card + 1 = t →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → edge g i j = false) → ∃ i ∈ s, m.testBit i)
def Mapped (n : Nat) (g : Code) (m : Nat) (h : Code) : Prop :=
  ∃ p : Equiv.Perm (Fin (n+1)), ∀ i j : Fin (n+1),
     extended n g m i j = edge h (p i) (p j)
def Step (t n : Nat) (g : Code) (dest : Array Code) : Prop :=
  ∀ m < 2^n, Legal t n g m → ∃ j : Fin dest.size, Mapped n g m dest[j]
theorem start (t : Nat) : Complete t 0 #[#[]] := by
  intro G _ _
  exact ⟨0, Equiv.refl _, fun i => Fin.elim0 i⟩
theorem grow {t n : Nat} {src dest : Array Code} (prev : Complete t n src)
    (steps : ∀ j : Fin src.size, Step t n src[j] dest) : Complete t (n+1) dest := by
  classical
  intro G tri free
  let z := Fin.last n
  let H := G.comap (Fin.castSuccEmb : Fin n ↪ Fin (n+1))
  let inc : H ↪g G := SimpleGraph.Embedding.comap Fin.castSuccEmb G
  let inc' : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv inc
  obtain ⟨idx,e,he⟩ := prev H (tri.comap inc.isContained) (free.comap inc'.isContained)
  let f : Fin n → Fin (n+1) := fun i => (e i).castSucc
  have inj : Function.Injective f := Fin.castSucc_injective _ |>.comp e.injective
  let ft := Fin.snoc (α := fun _ : Fin (n+1) => Fin (n+1)) f z
  have ftinj : Function.Injective ft := Fin.snoc_injective_iff.mpr ⟨inj, by
    rintro ⟨i,hi⟩
    exact Fin.castSucc_ne_last (e i) hi⟩
  let perm := Equiv.ofBijective ft ⟨ftinj, Finite.injective_iff_surjective.mp ftinj⟩
  let bits := List.ofFn (fun i : Fin n => decide (G.Adj z (f i)))
  let bv := BitVec.ofBoolListLE bits
  let m := bv.toNat
  have bound : m < 2^n := by simpa [bits] using bv.isLt
  have test (i : Fin n) : m.testBit i = decide (G.Adj z (f i)) := by
    change bv.getLsbD i = _
    rw [show bv.getLsbD i.val = bits.getD i.val false from BitVec.getLsbD_ofBoolListLE]
    rw [List.getD_eq_getElem _ _ (by simpa [bits] using i.isLt)]
    simp [bits]
  have graph (i j : Fin n) : G.Adj (f i) (f j) ↔ edge src[idx] i j = true := he i j
  have mixed (i j : Fin (n+1)) :
      G.Adj (perm i) (perm j) ↔ extended n src[idx] m i j = true := by
    change G.Adj (Fin.snoc (α := fun _ : Fin (n+1) => Fin (n+1)) f z i) (Fin.snoc (α := fun _ : Fin (n+1) => Fin (n+1)) f z j) ↔ _
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [extended]
    · rename_i j
      simp [extended, test j, Nat.ne_of_lt j.isLt]
    · rename_i i
      simpa [extended, test i, Nat.ne_of_lt i.isLt] using
        (G.adj_comm (u := f i) (v := z))
    · rename_i i j
      simpa [extended, Nat.ne_of_lt i.isLt, Nat.ne_of_lt j.isLt] using graph i j
  have legal : Legal t n src[idx] m := by
    constructor
    · intro i j hi hj
      rw [test, decide_eq_true_eq] at hi hj
      apply Bool.eq_false_iff.mpr
      intro h
      have a := (graph i j).mpr h
      exact G.isIndepSet_neighborSet_of_triangleFree tri z hi hj a.ne a
    · intro s card independent
      by_contra! misses
      let F : Fin n ↪ Fin (n+1) := ⟨f,inj⟩
      have cs : Gᶜ.IsNClique s.card (s.map F) := by
        refine ⟨?_, card_map _⟩
        intro x hx y hy xy
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
        refine ⟨xy, fun a => ?_⟩
        have h := independent i hi j hj (fun h => xy (congrArg F h))
        exact Bool.noConfusion (h.symm.trans ((graph i j).mp a))
      have inert (w) (hw : w ∈ s.map F) : Gᶜ.Adj z w := by
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
        refine ⟨(Fin.castSucc_ne_last (e i)).symm, ?_⟩
        have h := misses i hi
        intro a
        have hit : m.testBit i = true := (test i).trans (decide_eq_true a)
        simp [hit] at h
      exact free _ (card ▸ cs.insert inert)
  obtain ⟨k,p,hp⟩ := steps idx m bound legal
  refine ⟨k,p.symm.trans perm, ?_⟩
  intro i j
  change G.Adj (perm (p.symm i)) (perm (p.symm j)) ↔ edge dest[k] i j = true
  rw [mixed, hp, p.apply_symm_apply, p.apply_symm_apply]
end RamseyCensus
namespace RamseyCensus
open Finset SimpleGraph

structure Image where
  mask : Nat
  target : Nat
  order : Nat
deriving Inhabited
def atAxis (a : Array Nat) (i : Nat) := a[i]?.getD 0
def Basis (n : Nat) (pos neg : Array Nat) : Prop :=
  ∀ i : Fin n, ∀ m : Fin (2^n),
    (atAxis pos i).testBit m = m.val.testBit i ∧ (atAxis neg i).testBit m = !(m.val.testBit i)
def allMarks (n : Nat) := 2^(2^n)-1
def unionBits : List Nat → Nat
  | [] => 0
  | a :: xs => a ||| unionBits xs
def interBits (top : Nat) : List Nat → Nat
  | [] => top
  | a :: xs => a &&& interBits top xs
lemma hit_union {v : Nat} {xs : List Nat} (h : (unionBits xs).testBit v) :
    ∃ a ∈ xs, a.testBit v := by
  induction xs with
  | nil => simp [unionBits] at h
  | cons x xs ih =>
    simp only [unionBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hx|hr
    · exact ⟨x,by simp,hx⟩
    · obtain ⟨a,ha,hit⟩ := ih hr
      exact ⟨a,by simp [ha],hit⟩
lemma hit_inter {top v : Nat} {xs : List Nat} (h : (interBits top xs).testBit v) :
    ∀ a ∈ xs, a.testBit v = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [interBits,Nat.testBit_and,Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.1
    · exact ih h.2 a ha

def edgeBits {n : Nat} (pos : Array Nat) (p : Fin n × Fin n) :=
  atAxis pos p.1 &&& atAxis pos p.2
def independentBits {n : Nat} (neg : Array Nat) (s : List (Fin n)) :=
  interBits (allMarks n) (s.map fun i : Fin n => atAxis neg i.val)
def coverBits {n : Nat} (pos neg : Array Nat) (edges : List (Fin n × Fin n))
    (sets : List (List (Fin n))) (images : List Image) : Nat :=
  unionBits (edges.map (edgeBits pos) ++ sets.map (independentBits neg) ++ images.map (fun x => 2^x.mask))
def readOrder (n p : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  Fin.ofNat (n+1) ((p >>> (5*i.val)) % 32)
def imageOK (n : Nat) (g : Code) (dest : Array Code) (x : Image) : Bool :=
  x.target < dest.size &&
  (List.finRange (n+1)).all fun i => (List.finRange (n+1)).all fun j =>
    let p := readOrder n x.order
    (decide (p i ≠ p j) || decide (i = j)) &&
      (extended n g x.mask i j == edge (dest[x.target]?.getD #[]) (p i) (p j))
lemma image_sound {n : Nat} {g : Code} {dest : Array Code} {x : Image}
    (h : imageOK n g dest x) : ∃ k : Fin dest.size, Mapped n g x.mask dest[k] := by
  simp only [imageOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_true_left,Bool.or_eq_true,beq_iff_eq] at h
  let f := readOrder n x.order
  have inj : Function.Injective f := by
    intro a b eq
    exact ((h.2 a b).1).resolve_left (fun hn => hn eq)
  refine ⟨⟨x.target,h.1⟩,Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,?_⟩
  intro i j
  change extended n g x.mask i j = edge dest[x.target] (f i) (f j)
  simpa [f, h.1] using (h.2 i j).2

def independentOK {n : Nat} (t : Nat) (g : Code) (s : List (Fin n)) : Bool :=
  s.length+1 == t && decide s.Nodup &&
    s.all fun i => s.all fun j => (i == j) || !(edge g i j)
theorem certificate {t n : Nat} {g : Code} {dest : Array Code} {pos neg : Array Nat}
    (basis : Basis n pos neg) (edges : List (Fin n × Fin n)) (sets : List (List (Fin n))) (imgs : List Image)
    (he : edges.all (fun e => edge g e.1 e.2))
    (hs : sets.all (independentOK t g)) (hi : imgs.all (imageOK n g dest))
    (hc : coverBits pos neg edges sets imgs = allMarks n) : Step t n g dest := by
  intro m hm legal
  have total : (coverBits pos neg edges sets imgs).testBit m = true := by
    rw [hc,allMarks,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hm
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
    exact image_sound (List.all_eq_true.mp hi x hx)
end RamseyCensus
namespace RamseyCensus
def Window (P : Nat → Prop) (lo len : Nat) := ∀ i, lo ≤ i → i < lo+len → P i
theorem single {P : Nat → Prop} (i : Nat) (h : P i) : Window P i 1 := by
  intro j hj hj'
  have eq : j = i := by omega
  exact eq ▸ h
theorem join {P : Nat → Prop} (a b c : Nat) (h : Window P a b) (k : Window P (a+b) c) :
    Window P a (b+c) := by
  intro i hi hj
  by_cases cut : i < a+b
  · exact h i hi cut
  · exact k i (by omega) (by omega)
def StepAt (t n : Nat) (src dest : Array Code) (i : Nat) := Step t n (src[i]?.getD #[]) dest
theorem growRange {t n : Nat} {src dest : Array Code} (prev : Complete t n src)
    (w : Window (StepAt t n src dest) 0 src.size) : Complete t (n+1) dest := by
  apply grow prev
  intro j
  have h := w j (Nat.zero_le _) (by simpa using j.isLt)
  simpa [StepAt,j.isLt] using h
end RamseyCensus
