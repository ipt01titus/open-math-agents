import A268084Rigidity

/-!
# A268084. A sufficient parity conjecture and restrictions on its first failure

For a binary word, plot the two letter counts after each prefix, including the
empty and full prefixes. Write T for the number of anagram types of abelian
squares. If every residue class modulo two has at most T+1 vertices, the two
minimum formulas follow by counting all four classes.

This stronger conjecture remains open here. The first failing word would
have both ends in the same class, with exactly T+2 visits there. The other
three classes would each have at most T+1 visits. Any proper subword
containing all but one visit to that class would retain all square types.
-/

namespace Extremal.Parity
open OMA.S_oeis_a268084 AbelianSquareObstruction

def hit (x y : ℕ) : ℕ := if x%2=0 ∧ y%2=0 then 1 else 0

/-- Count the even-even vertices when starting the prefix path at (x,y). -/
def visits (x y : ℕ) : Word → ℕ
  | [] => hit x y
  | false::v => hit x y + visits (x+1) y v
  | true::v => hit x y + visits x (y+1) v

theorem hit_le (x y : ℕ) : hit x y ≤ 1 := by
  unfold hit
  split <;> omega

theorem partition (x y : ℕ) :
    hit x y + hit x (y+1) + hit (x+1) y + hit (x+1) (y+1) = 1 := by
  unfold hit
  split_ifs <;> omega

theorem all_visits (w : Word) (x y : ℕ) :
    visits x y w + visits x (y+1) w + visits (x+1) y w +
    visits (x+1) (y+1) w = w.length+1 := by
  induction w generalizing x y with
  | nil => exact partition x y
  | cons a v ih =>
    have := partition x y
    cases a
    · specialize ih (x+1) y
      simp only [visits,List.length_cons]
      omega
    · specialize ih x (y+1)
      simp only [visits,List.length_cons]
      omega

theorem change_origin {x y u v : ℕ} (hx : x%2=u%2) (hy : y%2=v%2) (w : Word) :
    visits x y w = visits u v w := by
  induction w generalizing x y u v with
  | nil => simp [visits,hit,hx,hy]
  | cons a s ih =>
    have he : hit x y = hit u v := by simp [hit,hx,hy]
    cases a
    · rw [visits,visits,he,ih (show (x+1)%2=(u+1)%2 by omega) hy]
    · rw [visits,visits,he,ih hx (show (y+1)%2=(v+1)%2 by omega)]

theorem split_visits (x y : ℕ) (u v : Word) :
    visits x y (u ++ v) + hit (x+u.count false) (y+u.count true) =
      visits x y u + visits (x+u.count false) (y+u.count true) v := by
  induction u generalizing x y with
  | nil => simp [visits,Nat.add_comm]
  | cons a u ih =>
    cases a
    · specialize ih (x+1) y
      simp [visits, show x+(u.count false+1)=x+1+u.count false by omega]
      omega
    · specialize ih x (y+1)
      simp [visits, show y+(u.count true+1)=y+1+u.count true by omega]
      omega

def small (w : Word) : Prop :=
  ∀ v : Word, v.length < w.length → ∀ x y, visits x y v ≤ numNonequiv v + 1

theorem front {w : Word} (sm : small w) (x y : ℕ) :
    visits x y w ≤ numNonequiv w + 1 + hit x y := by
  cases w with
  | nil => rw [visits]; omega
  | cons a v =>
    have low := sm v (by simp)
    have le := mono (show v <:+: a::v from ⟨[a],[],by simp⟩)
    cases a
    · rw [visits]; specialize low (x+1) y; omega
    · rw [visits]; specialize low x (y+1); omega

theorem back {w : Word} (sm : small w) (x y : ℕ) :
    visits x y w ≤ numNonequiv w + 1 + hit (x+w.count false) (y+w.count true) := by
  induction w using List.reverseRecOn with
  | nil => simp [visits]
  | append_singleton u a _ =>
    have sp := split_visits x y u [a]
    have le := mono (show u <:+: u ++ [a] from ⟨[],[a],by simp⟩)
    have low := sm u (by simp) x y
    cases a <;> simp [visits,←Nat.add_assoc] at sp ⊢ <;> omega

/-- A proper factor with T+1 visits in any class retains every type. -/
theorem retains {w v : Word} (sm : small w) (hv : v <:+: w)
    (short : v.length < w.length) {x y : ℕ}
    (many : numNonequiv w + 1 ≤ visits x y v) : types v = types w := by
  have := sm v short x y
  have l : numNonequiv w ≤ numNonequiv v := by omega
  exact Set.eq_of_subset_of_ncard_le (sub hv) l (types_finite w)

/-- The exceptional parity class is unique and contains both endpoints. -/
theorem ends {w : Word} (sm : small w) {x y : ℕ}
    (excess : numNonequiv w + 1 < visits x y w) :
    x%2=0 ∧ y%2=0 ∧ w.count false % 2 = 0 ∧ w.count true % 2 = 0 ∧
    visits 0 0 w = numNonequiv w + 2 := by
  have h := front sm x y
  have t := back sm x y
  have e : hit x y = 1 := by have := hit_le x y; omega
  have f : hit (x+w.count false) (y+w.count true) = 1 := by
    have := hit_le (x+w.count false) (y+w.count true)
    omega
  rw [e] at h
  simp [hit] at e f
  have := change_origin (u:=0) (v:=0) e.1 e.2 w
  omega

/-- One excursion can be removed from either end. The cut itself
is counted in both pieces, so an excursion has two visits. -/
theorem excursions {w : Word} (sm : small w)
    (eq : visits 0 0 w = numNonequiv w + 2)
    (u v : Word) (e : w = u ++ v)
    (z : u.count false % 2 = 0) (o : u.count true % 2 = 0) :
    (visits 0 0 u = 2 → types v = types w) ∧
    (visits 0 0 v = 2 → types u = types w) := by
  subst w
  have s := split_visits 0 0 u v
  simp only [Nat.zero_add] at s
  rw [change_origin (u:=0) (v:=0) z o v,show hit (u.count false) (u.count true)=1 by
    simp [hit,z,o]] at s
  constructor
  · intro q
    have pos : 0 < u.length := by
      by_contra! h
      have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      simp [this,visits,hit] at q
    exact retains sm ⟨u,[],by simp⟩ (by simp [pos]) (x:=0) (y:=0) (by omega)
  · intro q
    have pos : 0 < v.length := by
      by_contra! h
      have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      simp [this,visits,hit] at q
    exact retains sm ⟨[],v,by simp⟩ (by simp [pos]) (x:=0) (y:=0) (by omega)

/-- Every interior cut into u and v forces overlap. A return to the
even-even class contributes one, and the exclusive crossing types also
have to be paid for by types found separately on both sides. -/
theorem cut_overlap {w : Word} (sm : small w)
    (eq : visits 0 0 w = numNonequiv w + 2)
    {u v : Word} (e : w = u ++ v) (hu : 0 < u.length) (hv : 0 < v.length) :
    hit (u.count false) (u.count true) + (types w \ (types u ∪ types v)).ncard ≤
      (types u ∩ types v).ncard := by
  subst w
  have sp := split_visits 0 0 u v
  simp only [Nat.zero_add] at sp
  have l := sm u (by simp [hv]) 0 0
  have r := sm v (by simp [hu]) (u.count false) (u.count true)
  have h : types u ∪ types v ⊆ types (u ++ v) := Set.union_subset
    (sub ⟨[],v,by simp⟩) (sub ⟨u,[],by simp⟩)
  have i := Set.ncard_union_add_ncard_inter _ _ (types_finite u) (types_finite v)
  have j := Set.ncard_sdiff_add_ncard_of_subset h (types_finite (u ++ v))
  change visits 0 0 (u ++ v) = (types (u ++ v)).ncard + 2 at eq
  change visits 0 0 u ≤ (types u).ncard + 1 at l
  change visits (u.count false) (u.count true) v ≤ (types v).ncard + 1 at r
  omega

theorem not_square {w : Word} (sm : small w)
    (eq : visits 0 0 w = numNonequiv w + 2) : ¬IsAbSq w := by
  cases w with
  | nil => simp [visits,hit] at eq
  | cons a v =>
    intro hs
    have hw : (↑(a::v) : Multiset Bool) ∈ types (a::v) :=
      ⟨a::v,⟨⟨[],[],by simp⟩,hs⟩,rfl⟩
    have h : types v = types (a::v) := by
      have iv : v <:+: a::v := ⟨[a],[],by simp⟩
      cases a
      · simp [visits,hit] at eq
        exact retains sm iv (by simp) (x:=1) (y:=0) (by omega)
      · simp [visits,hit] at eq
        exact retains sm iv (by simp) (x:=0) (y:=1) (by omega)
    rw [←h] at hw
    obtain ⟨t,⟨it,_⟩,ht⟩ := hw
    have len := (Multiset.coe_eq_coe.mp ht).length_eq
    have le := it.length_le
    simp at len
    omega

/-- The following conditions concern only counts in the word and its
factors. The exclusion of this class is a sufficient open hypothesis. -/
def obstruction (w : Word) : Prop :=
  w.count false % 2 = 0 ∧ w.count true % 2 = 0 ∧
  visits 0 0 w = numNonequiv w + 2 ∧
  (∀ x y, hit x y = 0 → visits x y w ≤ numNonequiv w+1) ∧
  w.length ≤ 4*numNonequiv w + 4 ∧ ¬IsAbSq w ∧
  (∀ (v : Word) (x y : ℕ), v <:+: w → v.length < w.length →
    numNonequiv w + 1 ≤ visits x y v → types v = types w) ∧
  (∀ (u v : Word), w = u ++ v → 0 < u.length → 0 < v.length →
    hit (u.count false) (u.count true) + (types w \ (types u ∪ types v)).ncard ≤
      (types u ∩ types v).ncard)

theorem first_failure {w : Word} (sm : small w) {x y : ℕ}
    (excess : numNonequiv w + 1 < visits x y w) : obstruction w := by
  obtain ⟨_,_,z,o,eq⟩ := ends sm excess
  have others (i j : ℕ) (miss : hit i j = 0) : visits i j w ≤ numNonequiv w + 1 := by
    have := front sm i j
    omega
  refine ⟨z,o,eq,others,?_,not_square sm eq,
    fun _ _ _ hv hshort h => retains sm hv hshort h,
    fun _ _ e hu hv => cut_overlap sm eq e hu hv⟩
  have h := all_visits w 0 0
  have h1 := others 1 0 rfl
  have h2 := others 0 1 rfl
  have h3 := others 1 1 rfl
  simp only [Nat.zero_add] at h
  omega

theorem parity_iff : (∀ w, ¬obstruction w) ↔
    ∀ (w : Word) (x y : ℕ), visits x y w ≤ numNonequiv w + 1 := by
  constructor
  · intro no w
    induction w using (measure (fun v : Word => v.length)).wf.induction with
    | h w ih =>
      have sm : small w := fun v hv => ih v hv
      intro x y
      by_contra! h
      exact no w (first_failure sm h)
  · intro bound w h
    have eq := h.2.2.1
    have := bound w 0 0
    omega

theorem parity_lower (h : ∀ w, ¬obstruction w) (w : Word) :
    w.length/4 ≤ numNonequiv w := by
  have a := all_visits w 0 0
  simp only [Nat.zero_add] at a
  have a00 := parity_iff.mp h w 0 0
  have a01 := parity_iff.mp h w 0 1
  have a10 := parity_iff.mp h w 1 0
  have a11 := parity_iff.mp h w 1 1
  omega

theorem parity_criterion (h : ∀ w, ¬obstruction w) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  intro n hn
  have minimum (F : List Bool → ℕ) (bound : ∀ w : Word, w.length/4 ≤ F w) :
      n/4 ≤ sInf {v : ℕ | ∃ w : Word, w.length = n ∧ F w = v} := by
    let X := {v : ℕ | ∃ w : Word, w.length = n ∧ F w = v}
    have ne : X.Nonempty := ⟨_, List.replicate n false, List.length_replicate, rfl⟩
    obtain ⟨w,hw,he⟩ := Nat.sInf_mem ne
    have le := bound w
    rw [hw] at le
    exact le.trans he.le
  have high := upper n hn
  have low (w : Word) : w.length/4 ≤ numDistinct w :=
    (parity_lower h w).trans (Set.ncard_image_le (squareSet_finite w))
  exact ⟨le_antisymm high.1 (minimum numDistinct low),
    le_antisymm high.2 (minimum numNonequiv (parity_lower h))⟩

end Extremal.Parity
