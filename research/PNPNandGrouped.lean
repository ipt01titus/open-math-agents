import PNPNandResetBounds

/-!
# Prescribing the XOR of grouped lookup tables on dense address sets

Research with @ipt01titus on the ordered recognition step in Left to Solve.
The NAND model is due to @NotoriousPyro. See PNPNandResets.md for definitions,
the asymptotic estimates on paper, dependencies and limitations.
-/

/-!
# Counting prescriptions for XORs of independent lookup tables

At each stage take the largest section at a first-coordinate value.
Whenever an assignment satisfies all prescriptions, its tail satisfies
the prescriptions on the chosen section up to a single global XOR.
Given this tail and the original offset, the first table is forced at
every first-coordinate value that occurs in the sample.
-/

namespace ResetScan
open Finset

/-- The XOR of the outputs of one lookup table per coordinate. -/
def lookupXor {A : Type} {g : ℕ} (u : Fin g → A → Bool) (x : Fin g → A) : Bool :=
  (List.ofFn fun i => u i (x i)).foldr Bool.xor false

namespace Greedy

variable {A : Type} {g : ℕ}

private def drop {B : Type} (x : Fin (g+1) → B) : Fin g → B := fun i => x i.succ

private lemma drop_ext {B : Type} {x y : Fin (g+1) → B} (head : x 0 = y 0)
    (tail : drop x = drop y) : x = y := by
  funext i
  exact Fin.cases head (fun j => congrFun tail j) i

private lemma lookup_step (u : Fin (g+1) → A → Bool) (x : Fin (g+1) → A) :
    lookupXor u x = xor (u 0 (x 0)) (lookupXor (drop u) (drop x)) := by
  simp [lookupXor, List.ofFn_succ, drop]

variable [Fintype A] [DecidableEq A]

private def heads (S : Finset (Fin (g+1) → A)) : Finset A := S.image (fun x => x 0)

private def slice (S : Finset (Fin (g+1) → A)) (a : A) : Finset (Fin g → A) :=
  (S.filter (fun x => x 0 = a)).image drop

omit [Fintype A] in
private lemma largest (S : Finset (Fin (g+1) → A)) (hs : S.Nonempty) :
    ∃ a, (slice S a).Nonempty ∧ S.card ≤ (heads S).card * (slice S a).card := by
  obtain ⟨a,ha,best⟩ := (heads S).exists_max_image (fun t => (slice S t).card)
    (hs.image _)
  refine ⟨a,?_,?_⟩
  · obtain ⟨x,hx,e⟩ := Finset.mem_image.mp ha
    exact ⟨drop x, Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,e⟩,rfl⟩⟩
  calc
    _ = ∑ t ∈ heads S, (S.filter (fun x => x 0 = t)).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _ ∈ heads S, (slice S a).card := by
      apply Finset.sum_le_sum
      intro t ht
      refine le_trans ?_ (best t ht)
      apply le_of_eq
      symm
      apply Finset.card_image_iff.mpr
      intro x hx y hy eq
      exact drop_ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) eq
    _ = _ := by rw [sum_const, smul_eq_mul]

private def fit (S : Finset (Fin g → A)) (b : (Fin g → A) → Bool) (D : Finset Bool) :
    Finset ((Fin g → A → Bool) × Bool) :=
  univ.filter (fun p => p.2 ∈ D ∧ ∀ x ∈ S, xor p.2 (lookupXor p.1 x) = b x)

private lemma countStep (S : Finset (Fin (g+1) → A)) (a : A)
    (b : (Fin (g+1) → A) → Bool) (D : Finset Bool) :
    (fit S b D).card ≤
      (fit (slice S a) (fun y => b (Fin.cons a y)) univ).card * D.card *
        2^(Fintype.card A - (heads S).card) := by
  let key : ((Fin (g+1) → A → Bool) × Bool) →
      (((Fin g → A → Bool) × Bool) × Bool) × (↥((heads S)ᶜ) → Bool) :=
    fun p => (((drop p.1, xor p.2 (p.1 0 a)), p.2), fun t => p.1 0 t.val)
  let T := (fit (slice S a) (fun y => b (Fin.cons a y)) univ ×ˢ D) ×ˢ
    (univ : Finset (↥((heads S)ᶜ) → Bool))
  have maps : Set.MapsTo key (↑(fit S b D)) (↑T) := by
    intro p hp
    obtain ⟨hd,h⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_,hd⟩, Finset.mem_univ _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp hx
    have whole : (Fin.cons a (drop x) : Fin (g+1) → A) = x := by
      apply drop_ext
      · simpa using e.symm
      · funext i
        simp [drop]
    change xor (xor p.2 (p.1 0 a)) (lookupXor (drop p.1) (drop x)) = b (Fin.cons a (drop x))
    have val := h x mem
    rw [lookup_step,e,← Bool.xor_assoc] at val
    rw [whole]
    exact val
  have inj : Set.InjOn key (↑(fit S b D)) := by
    intro p hp q hq eq
    have shift : p.2 = q.2 := congrArg (fun v => v.1.2) eq
    have tail : drop p.1 = drop q.1 := congrArg (fun v => v.1.1.1) eq
    have free : (fun t : ↥((heads S)ᶜ) => p.1 0 t.val) =
        (fun t : ↥((heads S)ᶜ) => q.1 0 t.val) := congrArg Prod.snd eq
    refine Prod.ext (drop_ext ?_ tail) shift
    funext t
    by_cases ht : t ∈ heads S
    · obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp ht
      have val := ((Finset.mem_filter.mp hp).2.2 x mem).trans
        ((Finset.mem_filter.mp hq).2.2 x mem).symm
      rw [lookup_step,lookup_step,shift,tail] at val
      exact (show ∀ d u v w : Bool, xor d (xor u w) = xor d (xor v w) → u = v
        by decide) _ _ _ _ val
    · exact congrFun free ⟨t,Finset.mem_compl.mpr ht⟩
  refine (Finset.card_le_card_of_injOn key maps inj).trans ?_
  simp [T, Finset.card_product]

private lemma greedy (S : Finset (Fin g → A)) (hs : S.Nonempty) :
    ∃ s : Fin g → ℕ, (∀ i, 1 ≤ s i ∧ s i ≤ Fintype.card A) ∧
      S.card ≤ ∏ i, s i ∧
      ∀ (b : (Fin g → A) → Bool) (D : Finset Bool), (0 < g ∨ D = univ) →
        2^(1 + ∑ i, (s i - 1)) * (fit S b D).card ≤ D.card * (2^Fintype.card A)^g := by
  induction g with
  | zero =>
    refine ⟨Fin.elim0,(fun i => Fin.elim0 i),?_,?_⟩
    · exact S.card_le_univ.trans (by simp)
    intro b D hD
    have h := hD.resolve_left (by omega)
    subst D
    obtain ⟨x,hx⟩ := hs
    have sub : fit S b univ ⊆ {((fun _ _ => false), b x)} := by
      intro p hp
      refine Finset.mem_singleton.mpr (Prod.ext (Subsingleton.elim _ _) ?_)
      simpa [lookupXor] using (Finset.mem_filter.mp hp).2.2 x hx
    have one : (fit S b univ).card ≤ 1 :=
      (Finset.card_le_card sub).trans (by simp)
    simpa using Nat.mul_le_mul_left 2 one
  | succ g ih =>
    obtain ⟨a,ha,large⟩ := largest S hs
    obtain ⟨s,range,prod,estimate⟩ := ih (slice S a) ha
    have small : (heads S).card ≤ Fintype.card A := Finset.card_le_univ _
    have pos : 1 ≤ (heads S).card := Finset.card_pos.mpr (hs.image _)
    refine ⟨Fin.cons (heads S).card s,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro pos small
      · simpa using range j
    · rw [Fin.prod_univ_succ]
      simpa using large.trans (Nat.mul_le_mul_left _ prod)
    intro b D _
    let B : (Fin g → A) → Bool := fun y => b (Fin.cons a y)
    let M := (fit (slice S a) B univ).card
    let K := ∑ i, (s i - 1)
    let k := (heads S).card
    let T := Fintype.card A
    have ihb : 2^(1 + K) * M ≤ 2 * (2^T)^g := by
      simpa only [Finset.card_univ, Fintype.card_bool] using estimate B univ (Or.inr rfl)
    have step : (fit S b D).card ≤ M * D.card * 2^(T-k) := countStep S a b D
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change 2^(1 + (k - 1 + K)) * (fit S b D).card ≤ D.card * (2^T)^(g+1)
    have ex : k - 1 + (T-k) + 1 = T := by
      dsimp [T,k]
      omega
    calc
      _ ≤ 2^(1 + (k - 1 + K)) * (M * D.card * 2^(T-k)) := Nat.mul_le_mul_left _ step
      _ = (2^(1 + K) * M) * (D.card * 2^(k-1 + (T-k))) := by
        rw [show 1 + (k - 1 + K) = 1 + K + (k-1) by omega, pow_add, pow_add 2 (k-1)]
        ac_rfl
      _ ≤ (2 * (2^T)^g) * (D.card * 2^(k-1 + (T-k))) := Nat.mul_le_mul_right _ ihb
      _ = D.card * (2^T)^g * 2^(k-1 + (T-k) + 1) := by
        rw [pow_succ 2]
        ac_rfl
      _ = _ := by rw [ex,pow_succ (2^T),Nat.mul_assoc]

end Greedy
open Greedy

/-- Fix any nonempty sample S and arbitrary prescribed values b on S.
The greedy section sizes s give a lower bound on the number of bits of
information required to enforce all those values on XOR lookup tables. -/
theorem matchGreedy {A : Type} [Fintype A] [DecidableEq A] {g : ℕ} (hg : 0 < g)
    (S : Finset (Fin g → A)) (hs : S.Nonempty) (b : (Fin g → A) → Bool) :
    ∃ s : Fin g → ℕ, (∀ i, 1 ≤ s i ∧ s i ≤ Fintype.card A) ∧
      S.card ≤ ∏ i, s i ∧
      2^(1 + ∑ i, (s i - 1)) *
        (Finset.univ.filter (fun u : Fin g → A → Bool => ∀ x ∈ S, lookupXor u x = b x)).card
          ≤ (2^Fintype.card A)^g := by
  obtain ⟨s,range,prod,estimate⟩ := greedy S hs
  refine ⟨s,range,prod,?_⟩
  let U := univ.filter (fun u : Fin g → A → Bool => ∀ x ∈ S, lookupXor u x = b x)
  have sub : U.card ≤ (fit S b {false}).card := by
    refine Finset.card_le_card_of_injOn (fun u => (u,false)) ?_ ?_
    · intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self false,?_⟩
      intro x hx
      simpa using (Finset.mem_filter.mp hu).2 x hx
    · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  exact (Nat.mul_le_mul_left _ sub).trans (by simpa using estimate b {false} (Or.inl hg))

end ResetScan

namespace ResetScan
open Finset

/-- Each step toward T at least doubles the T-th power. -/
private lemma deficitPower {T : ℕ} (hT : 0 < T) (k n : ℕ) (eq : k + n = T) :
    2^k * n^T ≤ T^T := by
  induction k generalizing n with
  | zero => simp [show n = T by omega]
  | succ k ih =>
    have grow : 2 * n^T ≤ (n+1)^T := by
      have low : n^T ≤ T * n^(T-1) := by
        calc
          _ = n * n^(T-1) := by rw [← pow_succ', Nat.sub_add_cancel hT]
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc
        _ = n^T + n^T := two_mul _
        _ ≤ n^T + T * n^(T-1) := Nat.add_le_add_left low _
        _ ≤ (n+1)^T := by
          simpa using pow_add_mul_le_add_pow (Nat.zero_le n) (Nat.zero_le (2*n+1)) T
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ grow).trans (ih (n+1) (by omega))

/-- A large product forces small total deficit from the maximal size T. -/
theorem deficit {g T w : ℕ} (hT : 0 < T) (s : Fin g → ℕ) (size : ∀ i, 1 ≤ s i ∧ s i ≤ T)
    (prod : T ^ g ≤ 2 ^ w * ∏ i, s i) : g * (T-1) ≤ T*w + ∑ i, (s i - 1) := by
  have total : 2^(∑ i, (T - s i)) * (∏ i, s i)^T ≤ 2^(T*w) * (∏ i, s i)^T := by
    calc
      _ = ∏ i, (2^(T - s i) * (s i)^T) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow]
      _ ≤ ∏ _ : Fin g, T^T := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ =>
        deficitPower hT _ _ (Nat.sub_add_cancel (size i).2))
      _ = (T^g)^T := by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm T g, pow_mul]
      _ ≤ (2^w * ∏ i, s i)^T := Nat.pow_le_pow_left prod T
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm w T]
  have pos : 0 < ∏ i, s i := prod_pos (fun i _ => (size i).1)
  have loss := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right total (pow_pos pos _))
  calc
    _ = ∑ _ : Fin g, (T - 1) := by simp
    _ = ∑ i, ((T - s i) + (s i - 1)) := sum_congr rfl (fun i _ => by have := size i; omega)
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_right loss _

end ResetScan

namespace ResetScan
open Finset

/-- Projecting onto the first factor loses at most the size of the second. -/
theorem projectionCap {ι J α : Type} [Fintype α] [DecidableEq J]
    (e : ι ≃ J × α) (S : Finset ι) :
    S.card ≤ Fintype.card α * (S.image (fun i => (e i).1)).card := by
  let U := S.image (fun i => (e i).1)
  let f : ↥S → α × ↥U := fun i =>
    ((e i.val).2, ⟨(e i.val).1, mem_image_of_mem (fun j => (e j).1) i.property⟩)
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (congrArg (fun z : α × ↥U => z.2.val) h) (congrArg Prod.fst h)
  simpa only [Fintype.card_prod, Fintype.card_coe, U] using Fintype.card_le_of_injective f inj

/-- A prescribed pattern on a set of addresses either has no matching seed,
or all matching seeds induce the same pattern on its projection. -/
theorem projectPattern {ι J σ : Type} [Fintype σ] [DecidableEq J]
    (π : ι → J) (mul : ℕ) (cap : ∀ S : Finset ι, S.card ≤ mul * (S.image π).card)
    (fam : σ → J → Bool) (S : Finset ι) (b : ι → Bool) :
    ∃ (U : Finset J) (c : J → Bool), S.card ≤ mul * U.card ∧
      (Finset.univ.filter (fun a => ∀ i ∈ S, fam a (π i) = b i)).card ≤
      (Finset.univ.filter (fun a => ∀ j ∈ U, fam a j = c j)).card := by
  by_cases existsMatch : ∃ a, ∀ i ∈ S, fam a (π i) = b i
  · obtain ⟨a,ha⟩ := existsMatch
    refine ⟨S.image π, fam a, cap S, card_le_card ?_⟩
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ((mem_filter.mp hz).2 i hi).trans (ha i hi).symm
  · refine ⟨S.image π, fun _ => false, cap S, card_le_card ?_⟩
    intro z hz
    exact (existsMatch ⟨z,(mem_filter.mp hz).2⟩).elim

end ResetScan

namespace ResetScan
open Finset OrderedScan NandCube FreeScan

variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype R] [Nonempty R] {g r n h w K : ℕ}

def grouped (e : (Fin r → Bool) ≃ (Fin g → A) × R) (u : Fin g → A → Bool) : Block r :=
  fun i => lookupXor u (e i).1

private theorem compareFilters {β : Type} {T : Finset β} {p q : β → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (equal : p = q) :
    (@Finset.filter β p dp T).card ≤ (@Finset.filter β q dq T).card := by
  subst q
  have h : dp = dq := Subsingleton.elim _ _
  rw [h]

/-- A prescription on a 2^(-w) fraction of the address space costs almost
all lookup bits. The exponent loses at most one whole table per unit of w. -/
theorem groupedRarity (e : (Fin r → Bool) ≃ (Fin g → A) × R)
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (room : K + Fintype.card A * w ≤ 1 + g * (Fintype.card A - 1))
    (S : Finset (Fin r → Bool)) (b : Block r) (sz : S.card = h) :
    2^K * (univ.filter (fun u => ∀ i ∈ S, grouped e u i = b i)).card ≤
      Fintype.card (Fin g → A → Bool) := by
  obtain ⟨U,c,large,more⟩ := projectPattern (fun i => (e i).1) (Fintype.card R)
    (projectionCap e) lookupXor S b
  rw [sz] at large
  have hh : 0 < h := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at density
    exact (not_lt_of_ge density) (by positivity))
  have hu : U.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,mul_zero] at large
    omega))
  obtain ⟨s,size,many,rare⟩ := matchGreedy hg U hu c
  have domain : 2^r = (Fintype.card A)^g * Fintype.card R := by
    simpa [Fintype.card_fun] using Fintype.card_congr e
  have prod : (Fintype.card A)^g ≤ 2^w * ∏ i, s i := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := R))
    rw [← domain]
    refine density.trans ((Nat.mul_le_mul_left _ large).trans ?_)
    rw [Nat.mul_comm (Fintype.card R), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ many)
  have enough := deficit (Fintype.card_pos (α := A)) s size prod
  have exponent : K ≤ 1 + ∑ i, (s i - 1) := by omega
  have card : Fintype.card (Fin g → A → Bool) = (2^Fintype.card A)^g := by simp
  rw [card]
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) exponent) ?_) rare
  refine le_trans (compareFilters ?_) (le_trans more (compareFilters ?_))
  · rfl
  · rfl

/-- Concrete finite implication. Easy coding of the grouped family is a
separate hypothesis, instantiated asymptotically in the companion note. -/
theorem groupedErrors {α : Type} {m p L d t : ℕ}
    {menu : Fin m → Tape (Fin r → Bool)} (hn : 1000000 ≤ n) (hr : r+r ≤ n)
    (start : α) (step : α → Bool → α) (out : α → Bool)
    (protocol : Interleaved menu p L d t (blockState start step r))
    (e : (Fin r → Bool) ≃ (Fin g → A) × R) (small : ∀ u, Easy n (grouped e u))
    (hg : 0 < g) (density : 2^r ≤ 2^w * h)
    (room : K + Fintype.card A * w ≤ 1 + g * (Fintype.card A - 1))
    (few : m < 2^K) (cheap : 2 ^ (p*(h+1)) * (charge L ^ d * 2 ^ t) < 2 ^ (2 ^ r)) :
    ∃ W : Finset (List Bool), 2^((n/11)^2) ≤ W.card ∧
      ∀ v ∈ W, v.length = 2^n ∧ ¬(out (v.foldl step start) = true ↔ Fits n ((n+1)^4) v) :=
  rareErrors hn hr start step out protocol.controlled (grouped e) small h (2^K)
    (groupedRarity e hg density room) few cheap

end ResetScan
