import PNPNandGrouped

/-!
# A finite construction of small NAND circuits for grouped tables

Research with @ipt01titus. The evaluator is the one used in @NotoriousPyro's
ordered recognition problem. The construction shares a dictionary of masks
across columns. Its main term is one NAND per batch and column.
See PNPNandResets.md for the restricted observation model.
-/

namespace ResetScan.Synthesis
open NandCube NandCube.MaskProof

abbrev Bits (k : ℕ) := Fin k → Bool
variable {r a b B s g z : ℕ}

/-- A wire is still readable after any later gates have been appended. -/
def Ready (G : Gates) (f : Bits r → Bool) : Prop :=
  ∃ i : ℕ, ∀ (t : Gates) (x : Bits r), wire (G ++ t) x i = f x

def Build (G : Gates) (f : Bits r → Bool) (c : ℕ) : Prop :=
  ∃ t : Gates, t.length ≤ c ∧ Ready (G ++ t) f

variable {G : Gates} {f h : Bits r → Bool}

lemma Ready.later (hf : Ready G f) (u : Gates) : Ready (G ++ u) f := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i, fun t x => by rw [List.append_assoc]; exact hi _ x⟩

lemma Ready.atEnd (hf : Ready G f) : ∃ i, ∀ x, wire G x i = f x := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i,fun x => by simpa using hi [] x⟩

lemma Ready.ofLast (e : ∀ x : Bits r, outG G x = f x) : Ready G f :=
  ⟨pos r G, fun t x => (keep G t x).trans (e x)⟩

lemma Ready.gate (hf : Ready G f) (hh : Ready G h) :
    Build G (fun x => !(f x && h x)) 1 := by
  obtain ⟨i,hi⟩ := hf.atEnd
  obtain ⟨j,hj⟩ := hh.atEnd
  exact ⟨[(i,j)],le_rfl,Ready.ofLast fun x => by rw [nand, hi, hj]⟩

lemma Ready.mux {c : Bits r → Bool} (hc : Ready G c) (hf : Ready G f) (hh : Ready G h) :
    Build G (fun x => cond (c x) (h x) (f x)) 4 := by
  obtain ⟨u,hu,nu⟩ := hc.gate hc
  obtain ⟨v,hv,nv⟩ := nu.gate (hf.later u)
  obtain ⟨w,hw,nw⟩ := ((hc.later u).later v).gate ((hh.later u).later v)
  obtain ⟨t,ht,nt⟩ := (nv.later w).gate nw
  refine ⟨u ++ v ++ w ++ t, by simp only [List.length_append]; omega, ?_⟩
  rw [show (fun x => cond (c x) (h x) (f x)) =
    (fun x => !((!((!(c x && c x)) && f x)) && (!(c x && h x)))) by
      funext x; cases c x <;> simp]
  simpa only [List.append_assoc] using nt

/-- Select among available outputs with four NAND gates per internal node. -/
theorem select (ix : Fin a → Fin r) (F : Bits a → Bits r → Bool)
    (all : ∀ y, Ready G (F y)) :
    Build G (fun x => F (fun i => x (ix i)) x) (4 * 2^a - 4) := by
  induction a generalizing G with
  | zero =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    convert (all (fun _ => false)).later [] using 1
    funext x
    exact congrArg (fun y => F y x) (Subsingleton.elim _ _)
  | succ a ih =>
    let rest : Fin a → Fin r := fun i => ix i.succ
    let branch (b : Bool) (y : Bits a) : Bits r → Bool := F (Fin.cons b y)
    obtain ⟨u,hu,nu⟩ := ih rest (branch false) (fun y => all _)
    obtain ⟨v,hv,nv⟩ := ih (G := G ++ u) rest (branch true) (fun y => (all _).later u)
    have test : Ready (G ++ u ++ v) (fun x => x (ix 0)) :=
      ⟨(ix 0).val+2,fun _ x => readVar _ x _⟩
    obtain ⟨w,hw,nw⟩ := test.mux (nu.later v) nv
    refine ⟨u ++ v ++ w, ?_, ?_⟩
    · simp only [List.length_append, pow_succ]
      have : 0 < (2:ℕ)^a := by positivity
      omega
    rw [← List.append_assoc, ← List.append_assoc]
    refine Eq.mp (congrArg (Ready (G ++ u ++ v ++ w)) ?_) nw
    funext x
    let y : Bits (a+1) := fun i => x (ix i)
    have eq : Fin.cons (x (ix 0)) (fun i : Fin a => x (rest i)) = y :=
      Fin.cons_self_tail y
    cases e : x (ix 0) <;> rw [e] at eq <;> simp only [branch, cond, eq, y]

/-- Reserve one wire per member of a finite family, charging each at most once. -/
theorem reserve {I : Type} [Fintype I] (F : I → Bits r → Bool) (c : ℕ)
    (ok : ∀ i (t : Gates), Build (G ++ t) (F i) c) :
    ∃ t : Gates, t.length ≤ Fintype.card I * c ∧ ∀ i, Ready (G ++ t) (F i) := by
  classical
  suffices aux : ∀ S : Finset I, ∃ t : Gates, t.length ≤ S.card * c ∧
      ∀ i ∈ S, Ready (G ++ t) (F i) by
    simpa using aux Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,hu,nu⟩ := ih
    obtain ⟨v,hv,nv⟩ := ok i u
    refine ⟨u ++ v, ?_, ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      exact Nat.add_le_add hu hv
    rw [← List.append_assoc]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact nv
    · exact (nu j hj).later v


/-- A dictionary entry is arbitrary on one batch and true elsewhere. -/
abbrev Key (B s : ℕ) := Fin B × Bits s

variable (slot : Bits a ↪ Fin B × Fin s)

def entry (d : Key B s) (x : Bits a) : Bool :=
  if (slot x).1 = d.1 then d.2 (slot x).2 else true

/-- The head of the list acts last. -/
def run (init : Bits a → Bool) : List (Key B s) → Bits a → Bool
  | [], x => init x
  | d :: ds, x => !(run init ds x && entry slot d x)

/-- First choose one common initial wire. Each desired function is then
obtained by choosing only the dictionary entries. The value outside the
listed batches may also be prescribed before the initial wire is chosen. -/
theorem program (l : List (Fin B)) (distinct : l.Nodup) (outside : Bits a → Bool) :
    ∃ init : Bits a → Bool, ∀ target : Bits a → Bool,
      ∃ ds : List (Key B s), ds.length = l.length ∧
        ∀ x, run slot init ds x = if (slot x).1 ∈ l then target x else outside x := by
  induction l generalizing outside with
  | nil => exact ⟨outside,fun _ => ⟨[],rfl,fun x => by simp [run]⟩⟩
  | cons j l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨init,univ⟩ := ih tail (fun x => if (slot x).1 = j then true else !outside x)
    refine ⟨init,fun target => ?_⟩
    let data := Function.extend slot (fun x => !target x) (fun _ => false)
    obtain ⟨ds,len,ev⟩ := univ (fun x => !target x)
    refine ⟨(j,fun i => data (j,i)) :: ds, by simp [len],fun x => ?_⟩
    have atRow : data (slot x) = !target x := slot.injective.extend_apply _ _ x
    rw [run, ev]
    by_cases here : (slot x).1 = j
    · have value : data (j,(slot x).2) = !target x := by rw [← here]; exact atRow
      simp [entry, here, fresh, value]
    · by_cases covered : (slot x).1 ∈ l <;> simp [entry, here, covered]

/-- Realize a column using exactly the available starting wire and masks.
No copying or extra inversion is needed between two consecutive gates. -/
lemma chain (row : Bits r → Bits a) (init : Bits a → Bool)
    (start : Ready G (fun x => init (row x)))
    (bank : ∀ d, Ready G (fun x => entry slot d (row x))) (ds : List (Key B s)) :
    Build G (fun x => run slot init ds (row x)) ds.length := by
  induction ds with
  | nil => exact ⟨[],le_rfl,start.later _⟩
  | cons d ds ih =>
    obtain ⟨t,ht,nt⟩ := ih
    obtain ⟨u,hu,nu⟩ := nt.gate ((bank d).later t)
    exact ⟨t ++ u, by rw [List.length_append, List.length_cons]; omega, by
      rw [← List.append_assoc]; exact nu⟩

/-- An explicit bound valid even when the last batch has fewer than s rows. -/
def cost (a b B s : ℕ) : ℕ :=
  (4*2^a - 4) + B*2^s*(4*2^a - 4) + 2^b*B + (4*2^b - 4)

theorem table (G : Gates) (ix : Fin a → Fin r) (iy : Fin b → Fin r)
    (space : 2^a ≤ B*s) (F : Bits a × Bits b → Bool) :
    Build G (fun x => F ((fun i => x (ix i)),(fun i => x (iy i)))) (cost a b B s) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Bits a) (β := Fin B × Fin s) (by simpa [Bits] using space)
  let row : Bits r → Bits a := fun x i => x (ix i)
  have supply (G' : Gates) (f : Bits a → Bool) :
      Build G' (fun x => f (row x)) (4*2^a - 4) := by
    apply select ix (fun y _ => f y)
    intro y
    cases f y
    · exact ⟨0,fun _ x => readFalse _ x⟩
    · exact ⟨1,fun _ x => readTrue _ x⟩
  obtain ⟨init,runs⟩ := program e (Finset.univ.toList) (Finset.nodup_toList _) (fun _ => true)
  obtain ⟨u,hu,nu⟩ := supply G init
  obtain ⟨v,hv,nv⟩ := reserve (G := G ++ u)
    (fun d x => entry e d (row x)) (4*2^a - 4) (fun d _ => supply _ (entry e d))
  have columns (y : Bits b) (t : Gates) :
      Build (G ++ u ++ v ++ t) (fun x => F (row x,y)) B := by
    obtain ⟨ds,len,ev⟩ := runs (fun x => F (x,y))
    have eq : (fun x => run e init ds (row x)) = (fun x => F (row x,y)) := by
      funext x
      simp [ev]
    have h := chain e row init ((nu.later v).later t) (fun d => (nv d).later t) ds
    rw [eq,len,Finset.length_toList,Finset.card_univ,Fintype.card_fin] at h
    exact h
  obtain ⟨w,hw,nw⟩ := reserve (G := G ++ u ++ v) (fun y x => F (row x,y)) B columns
  obtain ⟨t,ht,nt⟩ := select iy (fun y x => F (row x,y)) nw
  refine ⟨u ++ v ++ w ++ t, ?_, ?_⟩
  · simp [Key, Bits] at hv hw
    simp only [cost, List.length_append]
    omega
  · simpa only [List.append_assoc] using nt


lemma Ready.parity (hf : Ready G f) (hh : Ready G h) :
    Build G (fun x => Bool.xor (f x) (h x)) 4 := by
  obtain ⟨u,hu,nu⟩ := hf.gate hh
  obtain ⟨v,hv,nv⟩ := (hf.later u).gate nu
  obtain ⟨w,hw,nw⟩ := ((hh.later u).later v).gate (nu.later v)
  obtain ⟨t,ht,nt⟩ := (nv.later w).gate nw
  refine ⟨u ++ v ++ w ++ t, by simp only [List.length_append]; omega, ?_⟩
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  refine Eq.mp (congrArg (Ready (G ++ u ++ v ++ w ++ t)) ?_) nt
  funext x
  cases f x <;> cases h x <;> rfl

/-- Each group uses literal address bits. The argument also works if the
groups overlap, although the counting theorem will use disjoint groups. -/
theorem assemble (ix : Fin g → Fin a → Fin r) (iy : Fin g → Fin b → Fin r)
    (space : 2^a ≤ B*s) (u : Fin g → Bits a × Bits b → Bool) (G : Gates) :
    Build G (fun x => lookupXor u
      (fun j => ((fun i => x (ix j i)), (fun i => x (iy j i))))) (g * (cost a b B s + 4)) := by
  induction g generalizing G with
  | zero =>
    refine ⟨[],Nat.zero_le _,0,fun t x => ?_⟩
    simp [lookupXor, readFalse]
  | succ g ih =>
    obtain ⟨v,hv,nv⟩ := ih (fun j => ix j.succ) (fun j => iy j.succ)
      (fun j => u j.succ) G
    obtain ⟨w,hw,nw⟩ := table (G ++ v) (ix 0) (iy 0) space (u 0)
    obtain ⟨t,ht,nt⟩ := nw.parity (nv.later w)
    refine ⟨v ++ w ++ t, ?_, ?_⟩
    · rw [List.length_append, List.length_append, Nat.succ_mul]
      omega
    · simpa only [List.append_assoc, lookupXor, List.ofFn_succ, List.foldr_cons] using nt

/-- Splitting an address into row and column bits of g groups and z unused bits. -/
abbrev Layout (r g a b z : ℕ) := ((Fin g × (Fin a ⊕ Fin b)) ⊕ Fin z) ≃ Fin r

def splitBits (e : Layout r g a b z) : Bits r ≃ (Fin g → Bits a × Bits b) × Bits z :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr ((Equiv.curry _ _ _).trans
        (Equiv.arrowCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))) (Equiv.refl _)))

def gates (g a b B s : ℕ) := g * (cost a b B s + 4) + 2

/-- Copy the chosen output to the last wire and encode the gate list. -/
theorem toEasy {c n : ℕ} (hf : Build [] f c)
    (room : r+2+(c+2) < 2^(4*(r+1))) (cap : 8*(c+2) ≤ n^3) :
    Easy n f := by
  obtain ⟨G',hlen,avail⟩ := hf
  rw [List.nil_append] at avail
  obtain ⟨i,hi⟩ := avail.atEnd
  let u := G' ++ [(i,i)]
  let v := u ++ [(pos r u, pos r u)]
  have out (x : Bits r) : outG v x = f x := by
    unfold v
    rw [inv, readLast]
    unfold u
    rw [inv, hi, Bool.not_not]
  have costV : v.length ≤ c+2 := by simp [v,u]; omega
  obtain ⟨code,len,ev⟩ := encodeG (n := r) v (by omega)
  obtain ⟨t,ht,val⟩ := tbl f
  refine ⟨t,ht,val,code,?_,?_⟩
  · rw [len, show 8*(r+1)*v.length = (r+1)*(8*v.length) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro l hl
    obtain ⟨x, rfl⟩ : ∃ x : Fin r → Bool, l = List.ofFn x := by
      subst r
      exact ⟨l.get, (List.ofFn_get _).symm⟩
    rw [ev, out, val]

/-- The coding hypothesis of groupedErrors, derived from arithmetic alone. -/
theorem groupedEasy {n : ℕ} (e : Layout r g a b z) (space : 2^a ≤ B*s)
    (room : r+2+gates g a b B s < 2^(4*(r+1))) (cap : 8*gates g a b B s ≤ n^3)
    (u : Fin g → Bits a × Bits b → Bool) :
    Easy n (grouped (splitBits e) u) :=
  toEasy (assemble (fun j i => e (.inl (j,.inl i))) (fun j i => e (.inl (j,.inr i)))
    space u []) room cap

open FreeScan OrderedScan

/-- No coding or rarity assumptions remain. The cut protocol remains a
substantive restriction on the state map of the scanner. -/
theorem synthesisErrors {α : Type} {n m p L d t h w K : ℕ}
    {menu : Fin m → Tape (Fin r → Bool)} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Interleaved menu p L d t (blockState start step r))
    (layout : g*(a+b) + z = r) (space : 2^a ≤ B*s)
    (room : r+2+gates g a b B s < 2^(4*(r+1))) (cap : 8*gates g a b B s ≤ n^3)
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (rate : K + (2^a*2^b)*w ≤ 1 + g*(2^a*2^b - 1))
    (few : m < 2^K) (cheap : 2 ^ (p*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  let e : Layout r g a b z := Fintype.equivOfCardEq (by simp [layout])
  exact groupedErrors hn hr start step out protocol (splitBits e)
    (groupedEasy e space room cap) hg density (by simpa [Bits] using rate) few cheap

end ResetScan.Synthesis

