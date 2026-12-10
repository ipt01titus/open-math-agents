import RCBase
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
