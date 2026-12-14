import PNPNandOrderedProducts

/-!
# Adaptive ternary permutation queries with unrestricted read schedules

Credit to @ipt01titus. The ordered NAND encoding follows the definition
contributed by @NotoriousPyro to Left to Solve. The affine description
of width-three permutation programs is classical. See the accompanying
PNPNandFreeOrder.md for context and the separate sharp bounds on paper.

This file allows arbitrary bit repetitions within a query, independent
orders between queries and adaptive branching between observations.
It makes no assertion that all efficient scans admit such protocols.
-/

namespace FreeScan

abbrev F := ZMod 3
abbrev Word (ι : Type) := ι → Bool

variable {ι : Type} {f g : Word ι → F} {k l : ℕ}

def mix (x y : Word ι) : Word ι := fun i => xor (x i) (y i)

def Rank (f : Word ι → F) (k : ℕ) : Prop :=
  ∃ a b : Fin k → Word ι → F, ∀ x y, f (mix x y) = ∑ i, a i x * b i y

lemma Rank.ofSum {α : Type} [Fintype α]
    (a b : α → Word ι → F) (eq : ∀ x y, f (mix x y) = ∑ i, a i x * b i y)
    (size : Fintype.card α = k) : Rank f k := by
  let e := Fintype.equivFinOfCardEq size
  refine ⟨fun j => a (e.symm j), fun j => b (e.symm j), fun x y => ?_⟩
  rw [eq]
  exact (e.symm.sum_comp (fun i => a i x * b i y)).symm

theorem Rank.add (hf : Rank f k) (hg : Rank g l) :
    Rank (fun x => f x + g x) (k+l) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,u⟩ := hg
  apply Rank.ofSum (Sum.elim a c) (Sum.elim b d)
  · intro x y
    simp [Fintype.sum_sum_type,h,u]
  · simp

theorem Rank.mul (hf : Rank f k) (hg : Rank g l) :
    Rank (fun x => f x * g x) (k*l) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,u⟩ := hg
  apply Rank.ofSum (fun i : Fin k × Fin l => fun x => a i.1 x * c i.2 x)
    (fun i => fun y => b i.1 y * d i.2 y)
  · intro x y
    rw [h,u,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp

theorem Rank.mono (h : Rank f k) (le : k ≤ l) : Rank f l := by
  have hz : Rank (fun _ : Word ι => 0) (l-k) :=
    ⟨fun _ _ => 0, fun _ _ => 0, by simp⟩
  simpa [Nat.add_sub_of_le le] using h.add hz

theorem rank_const (c : F) : Rank (fun _ : Word ι => c) 1 :=
  ⟨fun _ _ => c, fun _ _ => 1, by simp⟩

theorem rank_bit (i : ι) (b : Bool → F) : Rank (fun x => b (x i)) 2 := by
  refine ⟨fun j x => if j = 0 then (if x i then 0 else 1) else (if x i then 1 else 0),
    fun j y => if j = 0 then b (y i) else b (!(y i)), ?_⟩
  intro x y
  cases hx : x i <;> cases hy : y i <;> simp [Fin.sum_univ_two,mix,hx,hy]

end FreeScan

namespace FreeScan

variable {ι : Type} {f : Word ι → F} {k : ℕ}

lemma mix_cancel (x y : Word ι) : mix x (mix x y) = y := by
  funext i
  simp [mix]

/-- The supports of a row basis of the XOR matrix cover every column. -/
theorem Rank.mass [Fintype ι] [DecidableEq ι] (h : Rank f k)
    (x₀ : Word ι) (nz : f x₀ ≠ 0) :
    2 ^ Fintype.card ι ≤ k * Fintype.card {x : Word ι // f x ≠ 0} := by
  classical
  obtain ⟨a,b,rep⟩ := h
  let A : Word ι → Fin k → F := fun x i => a i x
  obtain ⟨κ,s,inj,sp,li⟩ := exists_linearIndependent' F A
  let : Fintype κ := Fintype.ofInjective s inj
  have small : Fintype.card κ ≤ k := by
    simpa using li.fintype_card_le_finrank
  have covers (y : Word ι) : ∃ j : κ, f (mix (s j) y) ≠ 0 := by
    by_contra! bad
    let T : (Fin k → F) →ₗ[F] F :=
      { toFun := fun z => ∑ i, z i * b i y
        map_add' := by intro z w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro c z; simp [Finset.mul_sum, mul_assoc] }
    have sub : Submodule.span F (Set.range (A ∘ s)) ≤ LinearMap.ker T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change T ((A ∘ s) j) = 0
      exact (rep (s j) y).symm.trans (bad j)
    rw [sp] at sub
    have all (x : Word ι) : f (mix x y) = 0 := by
      rw [rep]
      exact LinearMap.mem_ker.mp (sub (Submodule.subset_span (Set.mem_range_self (f := A) x)))
    apply nz
    have eq : mix (mix y x₀) y = x₀ := by
      funext i
      cases hy : y i <;> cases hx : x₀ i <;> simp [mix,hy,hx]
    exact eq ▸ all (mix y x₀)
  let u : κ × {x : Word ι // f x ≠ 0} → Word ι := fun p => mix (s p.1) p.2
  have surj : Function.Surjective u := by
    intro y
    obtain ⟨j,hj⟩ := covers y
    exact ⟨(j,⟨mix (s j) y,hj⟩), mix_cancel (s j) y⟩
  have bound := Fintype.card_le_of_surjective u surj
  rw [Fintype.card_prod] at bound
  have card : Fintype.card (Word ι) = 2 ^ Fintype.card ι := by
    simp [Word]
  rw [← card]
  exact bound.trans (Nat.mul_le_mul_right _ small)

end FreeScan

/-! Products of arbitrary permutations of the three points of F₃.
The query is a list of position-dependent permutation labels. Each query
may choose its own order and may revisit any bit any number of times. -/

namespace FreeScan
variable {ι : Type}

abbrev Label (ι : Type) := ι × (Bool → Equiv.Perm F)
abbrev Query (ι : Type) := List (Label ι)

/-- Product in list order, with permutations acting on the left. -/
def Query.action (q : Query ι) (x : Word ι) : Equiv.Perm F :=
  (q.map (fun j => j.2 (x j.1))).prod

private def coeff (f : Equiv.Perm F) : F := f 1 - f 0

def Query.run (q : Query ι) (x : Word ι) : F × F :=
  (coeff (q.action x), q.action x 0)

private lemma coeff_ne (f : Equiv.Perm F) : coeff f ≠ 0 :=
  sub_ne_zero.mpr (f.injective.ne (by decide : (1 : F) ≠ 0))

private lemma affine (f : Equiv.Perm F) (z : F) :
    f z = coeff f * z + f 0 := by
  have last : ∀ a b c : F, b ≠ a → c ≠ a → c ≠ b → c = (b-a)*2+a := by decide
  have cases3 : ∀ t : F, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases cases3 z with rfl | rfl | rfl
  · simp
  · simp [coeff]
  · exact last _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide))

theorem Query.apply_eq (q : Query ι) (x : Word ι) (z : F) :
    q.action x z = (q.run x).1 * z + (q.run x).2 :=
  affine _ _

theorem Query.run_eq_iff (q : Query ι) (x y : Word ι) :
    q.run x = q.run y ↔ q.action x = q.action y := by
  constructor
  · intro h
    ext z
    rw [q.apply_eq x, q.apply_eq y, h]
  · intro h
    simp only [Query.run, h]

private lemma coeff_mul (f g : Equiv.Perm F) :
    coeff (f * g) = coeff f * coeff g := by
  change f (g 1) - f (g 0) = coeff f * (g 1 - g 0)
  rw [affine f (g 1), affine f (g 0)]
  ring

private lemma action_cons (j : Label ι) (q : Query ι) (x : Word ι) :
    Query.action (j :: q) x = j.2 (x j.1) * q.action x := by
  simp [Query.action]

private lemma scalar_xor (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (u v : Bool) :
    (if xor u v then b else a) = (if u then b else a) * (a * (if v then b else a)) := by
  have h : ∀ c d : F, c ≠ 0 → d ≠ 0 → ∀ s t : Bool,
      (if xor s t then d else c) = (if s then d else c) * (c * (if t then d else c)) := by
    decide
  exact h a b ha hb u v

private lemma equal_sign (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    (if a = b then (1 : F) else 0) = -1 + -(b : F) * a := by
  have h : ∀ c d : F, c ≠ 0 → d ≠ 0 →
      (if c = d then (1 : F) else 0) = -1 + -d * c := by decide
  exact h a b ha hb

private lemma equal_translation (a b : F) :
    (if a = b then (1 : F) else 0) = 1 + -1 * ((a + -b) * (a + -b)) := by
  have h : ∀ c d : F, (if c = d then (1 : F) else 0) =
      1 + -1 * ((c + -d) * (c + -d)) := by decide
  exact h a b

private lemma rank_unit_bit (i : ι) (g : Bool → F) (hg : ∀ b, g b ≠ 0) :
    Rank (fun x => g (x i)) 1 := by
  refine ⟨fun _ x => g (x i), fun _ y => g false * g (y i), ?_⟩
  intro x y
  rw [Fin.sum_univ_one]
  change g (xor (x i) (y i)) = g (x i) * (g false * g (y i))
  have h := scalar_xor (g false) (g true) (hg false) (hg true) (x i) (y i)
  have hv : ∀ t : Bool, (if t then g true else g false) = g t := by intro t; cases t <;> rfl
  simpa only [hv] using h

private lemma rank_coeff_bit (j : Label ι) :
    Rank (fun x => coeff (j.2 (x j.1))) 1 :=
  rank_unit_bit _ _ (fun _ => coeff_ne _)

private lemma rank_slope (q : Query ι) :
    Rank (fun x => coeff (q.action x)) 1 := by
  induction q with
  | nil =>
    simpa only [Query.action, List.map_nil, List.prod_nil] using
      (rank_const (ι := ι) (coeff 1))
  | cons j q ih =>
    simpa only [action_cons, coeff_mul] using (rank_coeff_bit j).mul ih

/-- For a chosen target c, avoid two forbidden preimages. The residual
term is a nonzero F₃ value at either input, so it is a rank-one sign. -/
private lemma rank_shift (q : Query ι) (c : F) :
    Rank (fun x => q.action x 0 + c) (q.length+1) := by
  induction q generalizing c with
  | nil =>
    simpa [Query.action] using (rank_const (ι := ι) c)
  | cons j q ih =>
    have avoid : ∀ u v : F, ∃ z : F, z ≠ u ∧ z ≠ v := by decide
    obtain ⟨z,h₀,h₁⟩ := avoid ((j.2 false).symm (-c)) ((j.2 true).symm (-c))
    let g := fun b => j.2 b z + c
    have hne : ∀ b, g b ≠ 0 := by
      intro b h
      have h' : j.2 b z = -c := eq_neg_of_add_eq_zero_left h
      have hz : z = (j.2 b).symm (-c) := by rw [← h', Equiv.symm_apply_apply]
      cases b
      · exact h₀ hz
      · exact h₁ hz
    have h := ((rank_coeff_bit j).mul (ih (-z))).add (rank_unit_bit j.1 g hne)
    have he : (fun x => Query.action (j :: q) x 0 + c) =
        (fun x => coeff (j.2 (x j.1)) * (Query.action q x 0 + -z) + g (x j.1)) := by
      funext x
      dsimp only [g]
      rw [action_cons, Equiv.Perm.mul_apply, affine (j.2 (x j.1)) (Query.action q x 0),
        affine (j.2 (x j.1)) z]
      ring
    rw [he]
    simpa only [Nat.one_mul, List.length_cons] using h

/-- Rank of the entire equal-permutation condition. Arbitrary repeated
reads are permitted, including different schedules across queries. -/
theorem queryRankSharp (q : Query ι) (x : Word ι) :
    Rank (fun y => if q.run y = q.run x then 1 else 0) (2*(1+(q.length+1)^2)) := by
  let a := fun y => coeff (q.action y)
  let b := fun y => q.action y 0
  have h := (rank_const (ι := ι) (-1)).add ((rank_const (-(a x))).mul (rank_slope q))
  have u := rank_shift q (-(b x))
  have v := (rank_const (ι := ι) 1).add ((rank_const (-1)).mul (u.mul u))
  have he : (fun y => if q.run y = q.run x then (1 : F) else 0) =
      fun y => (-1 + -(a x) * a y) * (1 + -1 * ((b y + -(b x)) * (b y + -(b x)))) := by
    funext y
    rw [← equal_sign (a y) (a x) (coeff_ne _) (coeff_ne _), ← equal_translation (b y) (b x)]
    change (if (a y,b y) = (a x,b x) then (1 : F) else 0) = _
    simp only [Prod.mk.injEq]
    by_cases hs : a y = a x <;> by_cases ht : b y = b x <;> simp [hs,ht]
  rw [he]
  simpa only [Nat.one_mul, pow_two] using h.mul v

theorem queryRank (q : Query ι) (x : Word ι) :
    Rank (fun y => if q.run y = q.run x then 1 else 0) (2*(1+(2*q.length+1)^2)) := by
  exact (queryRankSharp q x).mono (by gcongr; omega)

end FreeScan

namespace FreeScan

variable {ι α : Type} {L d t : ℕ} {out : Word ι → α}

def charge (L : ℕ) := 2 * (1 + (L+1)^2)

/-- Deterministic arbitrary branching between full group queries and bit probes. -/
inductive Protocol (L : ℕ) : ℕ → ℕ → ((Word ι) → α) → Prop
  | done (d t : ℕ) (a : α) : Protocol L d t (fun _ => a)
  | read {d t : ℕ} (i : ι) (k : Bool → Word ι → α)
      (next : ∀ b, Protocol L d t (k b)) :
      Protocol L d (t+1) (fun x => k (x i) x)
  | ask {d t : ℕ} (q : Query ι) (short : q.length ≤ L)
      (k : F × F → Word ι → α) (next : ∀ b, Protocol L d t (k b)) :
      Protocol L (d+1) t (fun x => k (q.run x) x)

/-- A low-rank predicate singles out exactly the observations of one path.
Its support may be strictly smaller than the fibre of the final answer. -/
theorem Protocol.path (P : Protocol L d t out) (x : Word ι) :
    ∃ f : Word ι → F, Rank f (charge L ^ d * 2 ^ t) ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → out y = out x := by
  induction P with
  | done d t a =>
    exact ⟨fun _ => 1,(rank_const 1).mono (by unfold charge; exact Nat.one_le_iff_ne_zero.mpr (by positivity)),
      one_ne_zero,fun _ _ => rfl⟩
  | @read d t i k next ih =>
    obtain ⟨f,small,nz,same⟩ := ih (x i)
    let b : Bool → F := fun a => if a = x i then 1 else 0
    refine ⟨_,(small.mul (rank_bit i b)).mono ?_,?_,?_⟩
    · rw [pow_succ, Nat.mul_assoc]
    · simpa [b] using nz
    · intro y nonzero
      obtain ⟨fy,by'⟩ := mul_ne_zero_iff.mp nonzero
      have eq : y i = x i := by simpa [b] using by'
      dsimp only
      rw [eq]
      exact same y fy
  | @ask d t q short k next ih =>
    obtain ⟨f,small,nz,same⟩ := ih (q.run x)
    have cost : Rank (fun y => if q.run y = q.run x then 1 else 0) (charge L) :=
      (queryRankSharp q x).mono (by unfold charge; gcongr)
    refine ⟨_,(cost.mul small).mono ?_,?_,?_⟩
    · rw [pow_succ', Nat.mul_assoc]
    · simpa using nz
    · intro y nonzero
      obtain ⟨qy,fy⟩ := mul_ne_zero_iff.mp nonzero
      have eq : q.run y = q.run x := by simpa using qy
      dsimp only
      rw [eq]
      exact same y fy

theorem Protocol.fibre [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Protocol L d t out) (x : Word ι) :
    2 ^ Fintype.card ι ≤ (charge L ^ d * 2 ^ t) *
      Fintype.card {y : Word ι // out y = out x} := by
  obtain ⟨f,small,nz,same⟩ := P.path x
  refine (small.mass x nz).trans (Nat.mul_le_mul_left _ ?_)
  exact Fintype.card_le_of_injective
    (fun y : {y : Word ι // f y ≠ 0} =>
      (⟨y.1, same y.1 y.2⟩ : {y : Word ι // out y = out x}))
    (by intro a b h; exact Subtype.ext (congrArg (fun z : {y : Word ι // out y = out x} => z.val) h))

theorem Protocol.partner [Fintype ι] (P : Protocol L d t out)
    (big : charge L ^ d * 2 ^ t < 2 ^ Fintype.card ι) (x : Word ι) :
    ∃ y, y ≠ x ∧ out y = out x := by
  classical
  by_contra! unique
  have sub : Subsingleton {y : Word ι // out y = out x} := by
    have eq (z : {y : Word ι // out y = out x}) : z.val = x :=
      by_contra fun ne => unique z.val ne z.property
    exact ⟨fun a b => Subtype.ext ((eq a).trans (eq b).symm)⟩
  have h := (P.fibre x).trans (Nat.mul_le_mul_left _ (Fintype.card_le_one_iff_subsingleton.mpr sub))
  exact (not_le.mpr big) (by simpa using h)

end FreeScan

namespace FreeScan
open OrderedScan NandCube

variable {α : Type} {n r L d t : ℕ}

/-- Only the complete state at one cut has to be obtainable by the protocol. -/
theorem easyCollision (hn : 1000000 ≤ n)
    (start : α) (step : α → Bool → α)
    (protocol : FreeScan.Protocol L d t (blockState start step r))
    (room : charge L ^ d * 2 ^ t < 2 ^ (2 ^ r)) :
    ∃ x y : List Bool, x.length = 2^r ∧ y.length = 2^r ∧ x ≠ y ∧
      Fits r ((r+1)*n^3) x ∧ stateAfter start step r x = stateAfter start step r y := by
  obtain ⟨x,hx,xv,easy⟩ := blank (r := r) hn
  have sz : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
  obtain ⟨Y,ne,eq⟩ := protocol.partner (by rw [sz]; exact room) (fun _ => false)
  obtain ⟨y,hy,yv⟩ := tbl Y
  refine ⟨x,y,hx,hy,?_,easy,?_⟩
  · intro same
    apply ne
    funext i
    rw [← yv i, ← same, xv]
  rw [atBlock start step x hx (fun _ => false) xv, atBlock start step y hy Y yv, eq]

theorem manyErrors (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : FreeScan.Protocol L d t (blockState start step r))
    (room : charge L ^ d * 2 ^ t < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) := by
  obtain ⟨x,y,hx,hy,diff,easy,merge⟩ := easyCollision hn start step protocol room
  exact collisionErrors hn hr start step out hx hy diff easy merge

theorem correctBound (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : FreeScan.Protocol L d t (blockState start step r))
    (ok : CorrectAt n start step out) :
    2 ^ (2 ^ r) ≤ (2*(1+(L+1)^2))^d * 2^t := by
  by_contra! room
  obtain ⟨W,hw,wrong⟩ := manyErrors hn hr start step out protocol room
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hw)
  exact (wrong x hx).2 (ok x (wrong x hx).1)

/-- A convenient integer form, with L+1 ≤ 2^b. -/
theorem bitBound {b : ℕ} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : FreeScan.Protocol L d t (blockState start step r))
    (ok : CorrectAt n start step out) (len : L+1 ≤ 2^b) :
    2^r ≤ (2 + b*2)*d + t := by
  have chargeBound : 2*(1+(L+1)^2) ≤ 2^(2+b*2) := by
    rw [pow_add, pow_mul]
    have large : 1 ≤ (2^b)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have mono := Nat.pow_le_pow_left len 2
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add, pow_mul]
  exact (correctBound hn hr start step out protocol ok).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left chargeBound d))

end FreeScan

namespace FreeScan

open Filter NandCube OrderedScan

lemma eventualGap (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, (2 + r^k*2) * r^k + r^k < (2:ℕ)^r := by
  have hd := tendsto_pow_const_div_const_pow_of_one_lt (k*2) (show (1:ℝ) < 2 by norm_num)
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 5 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with r small hr
  have h : (r:ℝ)^(k*2) / 2^r < 1 / 5 := small
  rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm] at h
  have bound : 5*r^(k*2) < (2:ℕ)^r := by exact_mod_cast h
  have pos : 1 ≤ r^k := Nat.one_le_pow _ _ hr
  rw [pow_mul] at bound
  exact lt_of_le_of_lt (by nlinarith [Nat.mul_le_mul_left (r^k) pos]) bound

/-- For all sufficiently large even widths and any underlying update, a
polynomial number of observations cannot suffice, even when each reversible
query may read a singly exponential number of individual input bits. -/
theorem eventualErrors (k : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ {α : Type} {L d t : ℕ}
      (start : α) (step : α → Bool → α) (out : α → Bool)
      (_ : FreeScan.Protocol L d t (blockState start step r))
      (_ : L+1 ≤ 2^(r^k)) (_ : d ≤ r^k) (_ : t ≤ r^k),
      ∃ W : Finset (List Bool), 2^(((r+r)/11)^2) ≤ W.card ∧
        ∀ v ∈ W, v.length = 2^(r+r) ∧
          ¬(out (v.foldl step start) = true ↔ Fits (r+r) ((r+r+1)^4) v) := by
  filter_upwards [eventualGap k, eventually_ge_atTop (500000:ℕ)] with r gap hr
  intro α L d t start step out p hL hd ht
  apply manyErrors (by omega : 1000000 ≤ r+r) le_rfl start step out p
  have upper : charge L ≤ 2^(2+r^k*2) := by
    unfold charge
    rw [pow_add, pow_mul]
    have large : 1 ≤ (2^(r^k))^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have mono := Nat.pow_le_pow_left hL 2
    omega
  have strict : (2 + r^k*2)*d + t < 2^r :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ hd) ht) gap
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left upper d)) ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) strict

end FreeScan
