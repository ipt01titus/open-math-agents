import Mathlib

/-!
# Sparse Boolean polynomials behind an unknown zero-control mask

Research with @ipt01titus. Identify an address with its set of one bits.
A scan can discover the active coordinates as it goes. The central point
is that activating a coordinate need only copy old nonzero coefficients.
The results below are finite algebraic invariants, not TM2 time bounds.
-/

namespace SparseMask
open Finset

variable {α : Type} [DecidableEq α]
abbrev Table (α : Type) := Finset α → ZMod 2
abbrev Terms (α : Type) := Finset (Finset α)

def mob (x : Table α) (s : Finset α) : ZMod 2 :=
  ∑ u ∈ s.powerset, x u

lemma splitMob (x : Table α) {s : Finset α} {a : α} (ha : a ∉ s) :
    mob x (insert a s) = mob x s + mob (fun t => x (insert a t)) s :=
  sum_powerset_insert ha x

theorem inversion (x : Table α) (s : Finset α) : mob (mob x) s = x s := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [mob]
  | @insert a s ha ih =>
    rw [splitMob _ ha, ih]
    have inner : mob (fun t => mob x (insert a t)) s =
        mob (mob x) s + mob (mob (fun t => x (insert a t))) s := by
      unfold mob at *
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      exact sum_powerset_insert (fun h => ha (mem_powerset.mp ht h)) x
    rw [inner,ih,ih]
    exact (show ∀ a b : ZMod 2, a + (a + b) = b by decide) _ _

variable {pos : Finset α → ℕ} {k : ℕ} {x : Table α} {S : Finset α} {P : Terms α}

def Prefix (pos : Finset α → ℕ) (k : ℕ) (x : Table α) (S : Finset α) (P : Terms α) :=
  ∀ t, t ∈ P ↔ t ⊆ S ∧ pos t < k ∧ mob x t ≠ 0

def Seen (pos : Finset α → ℕ) (k : ℕ) (x : Table α) (S : Finset α) :=
  ∀ t, pos t < k → x t ≠ 0 → t ⊆ S

def Ordered (pos : Finset α → ℕ) := ∀ s t, s ⊂ t → pos s < pos t

lemma Ordered.weak (h : Ordered pos) {s t : Finset α} (sub : s ⊆ t) : pos s ≤ pos t := by
  by_cases e : s = t
  · exact le_of_eq (congrArg pos e)
  · exact (h _ _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,e⟩)).le

lemma copyTerm (order : Ordered pos) (seen : Seen pos k x S) {a : α} (new : a ∉ S)
    {t : Finset α} (absent : a ∉ t) (old : pos (insert a t) < k) :
    mob x (insert a t) = mob x t := by
  rw [splitMob _ absent]
  suffices mob (fun u => x (insert a u)) t = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro u hu
  by_contra nz
  have sub : insert a u ⊆ insert a t := insert_subset_insert a (mem_powerset.mp hu)
  exact new (seen _ (lt_of_le_of_lt (order.weak sub) old) nz (mem_insert_self _ _))

/-- Never enumerate all subsets of the newly active coordinates. -/
def activate (pos : Finset α → ℕ) (k : ℕ) (a : α) (P : Terms α) :=
  P ∪ ((P.image (insert a)).filter (fun t => pos t < k))

theorem activate_correct (order : Ordered pos) (seen : Seen pos k x S)
    (stored : Prefix pos k x S P) {a : α} (new : a ∉ S) :
    Prefix pos k x (insert a S) (activate pos k a P) := by
  intro u
  rw [activate,mem_union,mem_filter,mem_image]
  constructor
  · rintro (h|⟨⟨t,ht,rfl⟩,old⟩)
    · obtain ⟨sub,old,nz⟩ := (stored u).mp h
      exact ⟨sub.trans (subset_insert _ _),old,nz⟩
    · obtain ⟨sub,_,nz⟩ := (stored t).mp ht
      exact ⟨insert_subset_insert a sub,old,by
        rw [copyTerm order seen new (fun h => new (sub h)) old]; exact nz⟩
  rintro ⟨sub,old,nz⟩
  by_cases ha : a ∈ u
  · right
    have sm : u.erase a ⊆ S := by
      intro b hb
      exact (mem_insert.mp (sub (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
    refine ⟨⟨u.erase a,(stored _).mpr ⟨sm,lt_trans (order _ _ (erase_ssubset ha)) old,?_⟩,
      insert_erase ha⟩,old⟩
    have eq := copyTerm order seen new (notMem_erase a u)
      (by rwa [insert_erase ha])
    rw [insert_erase ha] at eq
    exact eq ▸ nz
  · left
    exact (stored _).mpr ⟨fun b hb => (mem_insert.mp (sub hb)).resolve_left
      (fun h => ha (h ▸ hb)), old,nz⟩


def value (P : Terms α) (i : Finset α) : ZMod 2 :=
  ∑ _ ∈ P.filter (fun t => t ⊆ i), (1 : ZMod 2)

lemma sparseSum (x : Table α) (D P : Terms α) (i : Finset α)
    (agree : ∀ t, t ∈ P ∧ t ⊆ i ↔ t ∈ D ∧ mob x t ≠ 0) :
    value P i = ∑ t ∈ D, mob x t := by
  apply sum_subset_zero_on_sdiff
  · exact fun t ht => ((agree t).mp (mem_filter.mp ht)).1
  · intro t ht
    obtain ⟨hd,ne⟩ := mem_sdiff.mp ht
    by_contra hn
    exact ne (mem_filter.mpr ((agree t).mpr ⟨hd,hn⟩))
  · intro t ht
    exact (show ∀ x : ZMod 2, x ≠ 0 → 1 = x by decide) _
      ((agree t).mp (mem_filter.mp ht)).2

lemma residual (order : Ordered pos) (stored : Prefix pos k x S P)
    {i : Finset α} (now : pos i = k) (inside : i ⊆ S) :
    x i - value P i = mob x i := by
  have ev : value P i = ∑ t ∈ i.powerset.erase i, mob x t := by
    apply sparseSum
    intro t
    rw [stored,mem_erase,mem_powerset]
    constructor
    · rintro ⟨⟨_,lt,nz⟩,sub⟩
      exact ⟨⟨fun h => (ne_of_lt lt) (h ▸ now),sub⟩,nz⟩
    · rintro ⟨⟨ne,sub⟩,nz⟩
      have lt := order t i (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      exact ⟨⟨sub.trans inside,by omega,nz⟩,sub⟩
  rw [ev,sub_eq_iff_eq_add,add_comm,sum_erase_add _ _ (mem_powerset.mpr (Subset.refl i))]
  exact (inversion x i).symm

def record (P : Terms α) (S i : Finset α) (b : ZMod 2) :=
  if i ⊆ S ∧ b - value P i ≠ 0 then insert i P else P

lemma record_correct (order : Ordered pos) (inj : Function.Injective pos)
    (stored : Prefix pos k x S P) {i : Finset α} (now : pos i = k) :
    Prefix pos (k+1) x S (record P S i (x i)) := by
  have eq : (i ⊆ S ∧ x i - value P i ≠ 0) ↔ (i ⊆ S ∧ mob x i ≠ 0) := by
    by_cases sub : i ⊆ S
    · rw [residual order stored now sub]
    · simp [sub]
  intro t
  have new : t ∈ record P S i (x i) ↔ t ∈ P ∨ t = i ∧ (i ⊆ S ∧ mob x i ≠ 0) := by
    unfold record
    rw [if_congr eq rfl rfl]
    split <;> simp_all only [mem_insert] <;> tauto
  rw [new,stored]
  by_cases e : t = i
  · subst t
    simp [now]
  have diff : pos t ≠ k := fun h => e (inj (h.trans now.symm))
  have iff : pos t < k+1 ↔ pos t < k := by omega
  simp [e,iff]

/-- At the end, evaluating the stored polynomial on the discovered
coordinates recovers every bit, including bits outside the support. -/
def decode (S : Finset α) (P : Terms α) (i : Finset α) : ZMod 2 :=
  if i ⊆ S then value P i else 0

theorem recover (seen : Seen pos k x S) (stored : Prefix pos k x S P)
    (done : ∀ i, pos i < k) : decode S P = x := by
  funext i
  unfold decode
  split
  · next sub =>
      rw [← inversion x i]
      apply sparseSum
      intro t
      rw [stored,mem_powerset]
      exact ⟨fun h => ⟨h.2,h.1.2.2⟩,fun h => ⟨⟨h.1.trans sub,done _,h.2⟩,h.1⟩⟩
  · next h =>
      exact Eq.symm (by_contra fun ne => h (seen i (done i) ne))

/-- A sparse polynomial restricted to a subcube obtained by clearing all
variables outside U. The scan is never given U or the coefficient list Q. -/
def Masked (x : Table α) (U : Finset α) (Q : Terms α) :=
  ∀ i, x i = if i ⊆ U then value Q i else 0

theorem bound {U : Finset α} {Q : Terms α} (model : Masked x U Q)
    (stored : Prefix pos k x S P) (active : S ⊆ U) : P ⊆ Q := by
  intro t ht
  obtain ⟨sub,_,nz⟩ := (stored _).mp ht
  let c : Table α := fun w => if w ∈ Q then 1 else 0
  have eq : mob x t = mob (mob c) t := by
    apply sum_congr rfl
    intro i hi
    rw [model, if_pos ((mem_powerset.mp hi).trans (sub.trans active))]
    change (∑ _ ∈ Q.filter (fun w => w ⊆ i), (1 : ZMod 2)) =
      ∑ w ∈ i.powerset, if w ∈ Q then (1 : ZMod 2) else 0
    rw [← sum_filter]
    congr 1
    ext w
    simp only [mem_filter,mem_powerset,and_comm]
  rw [eq,inversion] at nz
  by_contra no
  exact nz (if_neg no)


abbrev State (α : Type) := Finset α × Terms α

def grow (pos : Finset α → ℕ) (k : ℕ) : List α → State α → State α
  | [], m => m
  | a :: l, (s,p) =>
    if a ∈ s then grow pos k l (s,p)
    else grow pos k l (insert a s,activate pos k a p)

lemma grow_ok (order : Ordered pos) (l : List α) (seen : Seen pos k x S)
    (stored : Prefix pos k x S P) :
    (grow pos k l (S,P)).1 = S ∪ l.toFinset ∧
    Prefix pos k x (grow pos k l (S,P)).1 (grow pos k l (S,P)).2 := by
  induction l generalizing S P with
  | nil => simp [grow,stored]
  | cons a l ih =>
    rw [grow]
    by_cases ha : a ∈ S
    · rw [if_pos ha]
      obtain ⟨e,post⟩ := ih seen stored
      refine ⟨e.trans ?_,post⟩
      ext b
      simp only [mem_union,List.mem_toFinset,List.mem_cons]
      by_cases h : b = a
      · subst b; simp [ha]
      · simp [h]
    · rw [if_neg ha]
      have more : Seen pos k x (insert a S) :=
        fun t h n => (seen t h n).trans (subset_insert _ _)
      obtain ⟨e,post⟩ := ih more (activate_correct order seen stored ha)
      refine ⟨e.trans ?_,post⟩
      ext b
      simp only [mem_union,List.mem_toFinset,List.mem_cons,mem_insert]
      tauto

noncomputable def step (pos : Finset α → ℕ) (i : Finset α) (b : ZMod 2)
    (m : State α) : State α :=
  let m' := grow pos (pos i) (if b = 0 then [] else i.toList) m
  (m'.1, record m'.2 m'.1 i b)

theorem step_ok (order : Ordered pos) (inj : Function.Injective pos)
    (seen : Seen pos k x S) (stored : Prefix pos k x S P)
    {i : Finset α} (now : pos i = k) :
    let m := step pos i (x i) (S,P)
    Seen pos (k+1) x m.1 ∧ Prefix pos (k+1) x m.1 m.2 ∧
    m.1 = S ∪ (if x i = 0 then ∅ else i) := by
  subst k
  let l := if x i = 0 then [] else i.toList
  obtain ⟨sz,post⟩ := grow_ok order l seen stored
  have eq : (grow pos (pos i) l (S,P)).1 = S ∪ (if x i = 0 then ∅ else i) := by
    rw [sz]
    by_cases h : x i = 0 <;> simp [l,h]
  refine ⟨?_, record_correct order inj post rfl, eq⟩
  change Seen pos (pos i+1) x (grow pos (pos i) l (S,P)).1
  rw [eq]
  intro t lt nz
  by_cases same : pos t = pos i
  · have h := inj same
    subst t
    rw [if_neg nz]
    exact subset_union_right
  exact (seen t (by omega) nz).trans subset_union_left

variable {N : ℕ}
abbrev Order (α : Type) (N : ℕ) := Finset α ≃ Fin N
def rank (e : Order α N) (i : Finset α) : ℕ := (e i).val

noncomputable def scan (e : Order α N) (x : Table α) : ℕ → State α
  | 0 => (∅,∅)
  | k+1 =>
    if h : k < N then
      let i := e.symm ⟨k,h⟩
      step (rank e) i (x i) (scan e x k)
    else scan e x k

theorem scan_ok (e : Order α N) (order : Ordered (rank e)) (x : Table α)
    (k : ℕ) (hk : k ≤ N) :
    Seen (rank e) k x (scan e x k).1 ∧
    Prefix (rank e) k x (scan e x k).1 (scan e x k).2 ∧
    (∀ U, (∀ i, x i ≠ 0 → i ⊆ U) → (scan e x k).1 ⊆ U) := by
  induction k with
  | zero => simp [scan,Seen,Prefix]
  | succ k ih =>
    have lt : k < N := hk
    let i := e.symm ⟨k,lt⟩
    obtain ⟨seen,stored,active⟩ := ih (by omega)
    have inj : Function.Injective (rank e) := fun _ _ h => e.injective (Fin.ext h)
    obtain ⟨a,b,c⟩ := step_ok order inj seen stored (i := i) (by simp [rank,i])
    rw [scan,dif_pos lt]
    refine ⟨a,b,fun U upper => ?_⟩
    change (step (rank e) i (x i) (scan e x k)).1 ⊆ U
    rw [c]
    apply union_subset (active U upper)
    split
    · exact empty_subset _
    · next h => exact upper _ h

theorem scan_recovers (e : Order α N) (order : Ordered (rank e)) (x : Table α) :
    decode (scan e x N).1 (scan e x N).2 = x := by
  obtain ⟨seen,stored,_⟩ := scan_ok e order x N le_rfl
  exact recover seen stored (fun i => (e i).isLt)

theorem scan_bound (e : Order α N) (order : Ordered (rank e))
    {U : Finset α} {Q : Terms α} (model : Masked x U Q) (k : ℕ) (hk : k ≤ N) :
    (scan e x k).2 ⊆ Q := by
  obtain ⟨_,stored,active⟩ := scan_ok e order x k hk
  apply bound model stored
  apply active
  intro i nz
  by_contra bad
  exact nz ((model i).trans (if_neg bad))

/-- An overflow flag may merge arbitrary inputs. A masked sparse polynomial
never overflows and therefore has a singleton fibre against all inputs. -/
noncomputable def capped (e : Order α N) (budget : ℕ) (x : Table α) : Option (State α) := by
  classical
  exact if ∀ k ≤ N, (scan e x k).2.card ≤ budget then some (scan e x N) else none

theorem isolate (e : Order α N) (order : Ordered (rank e))
    {U : Finset α} {Q : Terms α} (model : Masked x U Q)
    {budget : ℕ} (room : Q.card ≤ budget) (y : Table α)
    (same : capped e budget y = capped e budget x) : y = x := by
  classical
  have safe : ∀ k ≤ N, (scan e x k).2.card ≤ budget :=
    fun k hk => (card_le_card (scan_bound e order model k hk)).trans room
  unfold capped at same
  rw [if_pos safe] at same
  split at same
  · have eq := Option.some.inj same
    calc
      y = decode (scan e y N).1 (scan e y N).2 := (scan_recovers e order y).symm
      _ = x := by rw [eq,scan_recovers e order]
  · contradiction

end SparseMask


namespace SparseMask

variable {α : Type} [DecidableEq α] {N : ℕ}

/-- The complete state supplies its own mask and polynomial. -/
theorem own_model (e : Order α N) (order : Ordered (rank e)) (x : Table α) :
    Masked x (scan e x N).1 (scan e x N).2 :=
  fun i => (congrFun (scan_recovers e order x) i).symm

/-- The canonical list is contained in every possible representation.
In particular its cardinality is the minimum among all allowed masks. -/
theorem minimum (e : Order α N) (order : Ordered (rank e)) (x : Table α)
    {U : Finset α} {Q : Terms α} (other : Masked x U Q) :
    (scan e x N).1 ⊆ U ∧ (scan e x N).2 ⊆ Q := by
  refine ⟨(scan_ok e order x N le_rfl).2.2 U ?_, scan_bound e order other N le_rfl⟩
  intro i nz
  by_contra bad
  exact nz ((other i).trans (if_neg bad))

/-- The overflow test decides the masked sparse representation problem. -/
theorem recognize (e : Order α N) (order : Ordered (rank e)) (x : Table α) (budget : ℕ) :
    (capped e budget x).isSome = true ↔
      ∃ U Q, Masked x U Q ∧ Q.card ≤ budget := by
  classical
  unfold capped
  constructor
  · intro good
    split at good
    · next h => exact ⟨_,_,own_model e order x,h N le_rfl⟩
    · contradiction
  · rintro ⟨U,Q,h,small⟩
    have safe : ∀ k ≤ N, (scan e x k).2.card ≤ budget :=
      fun k hk => (Finset.card_le_card (scan_bound e order h k hk)).trans small
    rw [if_pos safe]
    rfl

end SparseMask

