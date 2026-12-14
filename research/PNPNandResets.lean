import PNPNandFreeOrder
import PNPNandAbelian

/-!
# Two-state transformations and the cost of agreeing along an adaptive path

Research with @ipt01titus on the ordered recognition step in Left to Solve.
The NAND model is due to @NotoriousPyro. See PNPNandResets.md for definitions,
the additional quartic argument on paper, dependencies and limitations.
-/

/-!
A Boolean state update either forgets its input or acts by a parity shift.
The list head acts last. We cover a prefix up to h distinct potential
reset positions. Avoiding one assignment on these positions guarantees
that the whole remaining tail is irrelevant whenever it was truncated.
-/

namespace ResetScan
open FreeScan

abbrev Tape (ι : Type) := List (ι × (Bool → Bool → Bool))

variable {ι : Type}

def Tape.run (q : Tape ι) (x : Word ι) (s : Bool) : Bool :=
  q.foldr (fun j t => j.2 (x j.1) t) s

namespace Two

private def Resets (j : ι × (Bool → Bool → Bool)) (x : Word ι) : Prop :=
  j.2 (x j.1) false = j.2 (x j.1) true

private def May (j : ι × (Bool → Bool → Bool)) : Prop :=
  ∃ b, j.2 b false = j.2 b true

private def Marks (w : Tape ι) (S : Finset ι) : Prop :=
  ∀ i, i ∈ S ↔ ∃ j ∈ w, j.1 = i ∧ May j

private lemma split [DecidableEq ι] (q : Tape ι) (h : ℕ)
    (w : Tape ι) (S : Finset ι) (bound : S.card ≤ h) (marks : Marks w S) :
    ∃ (u v : Tape ι) (D : Finset ι), w ++ q = u ++ v ∧ D.card ≤ h ∧
      Marks u D ∧ (v ≠ [] → D.card = h) := by
  induction q generalizing w S with
  | nil => exact ⟨w,[],S,rfl,bound,marks,fun ne => (ne rfl).elim⟩
  | cons j q ih =>
    by_cases eq : S.card = h
    · exact ⟨w,j::q,S,rfl,bound,marks,fun _ => eq⟩
    have grow (D : Finset ι) (size : D.card ≤ h) (mk : Marks (w ++ [j]) D) :
        ∃ (u v : Tape ι) (E : Finset ι), w ++ j :: q = u ++ v ∧ E.card ≤ h ∧
          Marks u E ∧ (v ≠ [] → E.card = h) := by
      simpa only [List.append_assoc, List.singleton_append] using ih (w ++ [j]) D size mk
    by_cases p : May j
    · apply grow (insert j.1 S) ((Finset.card_insert_le _ _).trans (by omega))
      intro i
      simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, marks i]
      constructor
      · rintro (rfl|⟨a,ha,eqi,pa⟩)
        · exact ⟨j,Or.inr rfl,rfl,p⟩
        · exact ⟨a,Or.inl ha,eqi,pa⟩
      · rintro ⟨a,ha,eqi,pa⟩
        rcases ha with hw|rfl
        · exact Or.inr ⟨a,hw,eqi,pa⟩
        · exact Or.inl eqi.symm
    · apply grow S bound
      intro i
      simp only [List.mem_append,List.mem_singleton,marks i]
      constructor
      · rintro ⟨a,ha,eqi,pa⟩
        exact ⟨a,Or.inl ha,eqi,pa⟩
      · rintro ⟨a,ha,eqi,pa⟩
        rcases ha with hw|rfl
        · exact ⟨a,hw,eqi,pa⟩
        · exact (p pa).elim

private lemma pattern (u : Tape ι) (S : Finset ι) (marks : Marks u S) :
    ∃ b : Word ι, ∀ x : Word ι, (∀ j ∈ u, ¬ Resets j x) → ∀ i ∈ S, x i = b i := by
  by_cases poss : ∃ b : Word ι, ∀ j ∈ u, ¬ Resets j b
  · obtain ⟨b,hb⟩ := poss
    refine ⟨b, ?_⟩
    intro x hx i hi
    obtain ⟨j,hj,rfl,c,hc⟩ := (marks i).mp hi
    have xc : x j.1 ≠ c := fun e => hx j hj (by unfold Resets; rw [e]; exact hc)
    have bc : b j.1 ≠ c := fun e => hb j hj (by unfold Resets; rw [e]; exact hc)
    exact (show ∀ a b d : Bool, a ≠ d → b ≠ d → a = b by decide) _ _ _ xc bc
  · exact ⟨fun _ => false, fun x hx => (poss ⟨x,hx⟩).elim⟩

private def sgn (b : Bool) : F := if b then -1 else 1

private lemma sgn_ne (b : Bool) : sgn b ≠ 0 :=
  (show ∀ t, sgn t ≠ 0 by decide) b

private lemma rank_sgn_bit (i : ι) (g : Bool → Bool) :
    Rank (fun x => sgn (g (x i))) 1 := by
  refine ⟨fun _ x => sgn (g (x i)), fun _ y => sgn (g false) * sgn (g (y i)), ?_⟩
  intro x y
  rw [Fin.sum_univ_one]
  exact (show ∀ (a : Bool → Bool) (u v : Bool),
    sgn (a (xor u v)) = sgn (a u) * (sgn (a false) * sgn (a v)) by decide) g (x i) (y i)

private lemma factor (u v : Tape ι) (S : Finset ι) (x : Word ι)
    (marked : ∀ j ∈ u, May j → j.1 ∈ S)
    (cut : v ≠ [] → ∃ j ∈ u, Resets j x) :
    ∃ (k : Word ι → F) (c : Bool → F), Rank k 1 ∧ (∀ y, k y ≠ 0) ∧
      ∀ y, (∀ i ∈ S, y i = x i) → ∀ z, sgn (Tape.run (u ++ v) y z) = k y * c z := by
  induction u with
  | nil =>
    have hv : v = [] := by
      by_contra ne
      obtain ⟨j,hj,_⟩ := cut ne
      simp at hj
    subst v
    exact ⟨fun _ => 1, sgn, rank_const 1, fun _ => one_ne_zero, by simp [Tape.run]⟩
  | cons j u ih =>
    by_cases actual : Resets j x
    · refine ⟨fun _ => 1, fun _ => sgn (j.2 (x j.1) false), rank_const 1,
        fun _ => one_ne_zero, ?_⟩
      intro y agree z
      have e := agree j.1 (marked j (by simp) ⟨x j.1,actual⟩)
      change sgn (j.2 (y j.1) (Tape.run (u ++ v) y z)) = 1 * _
      rw [e,one_mul]
      cases Tape.run (u ++ v) y z
      · rfl
      · exact congrArg sgn actual.symm
    · have rest : v ≠ [] → ∃ a ∈ u, Resets a x := by
        intro ne
        obtain ⟨a,ha,r⟩ := cut ne
        rcases List.mem_cons.mp ha with rfl|h
        · exact (actual r).elim
        · exact ⟨a,h,r⟩
      obtain ⟨k,c,small,nz,eq⟩ := ih
        (fun a ha => marked a (List.mem_cons_of_mem j ha)) rest
      let g : Bool → Bool := fun b => j.2 b false
      refine ⟨fun y => sgn (g (y j.1)) * k y,c,(rank_sgn_bit j.1 g).mul small,
        fun y => mul_ne_zero (sgn_ne _) (nz y),?_⟩
      intro y agree z
      have hr : ¬ Resets j y := by
        intro reset
        have e := agree j.1 (marked j (by simp) ⟨y j.1,reset⟩)
        exact actual (by unfold Resets; rw [← e]; exact reset)
      have shift : ∀ (a : Bool → Bool), a false ≠ a true → ∀ b, sgn (a b) =
          sgn (a false) * sgn b := by decide
      change sgn (j.2 (y j.1) (Tape.run (u ++ v) y z)) = sgn (j.2 (y j.1) false) * k y * c z
      rw [shift _ hr, eq y agree z, mul_assoc]

private theorem localCert (u v : Tape ι) (S : Finset ι) (x : Word ι)
    (marked : ∀ j ∈ u, May j → j.1 ∈ S)
    (cut : v ≠ [] → ∃ j ∈ u, Resets j x) :
    ∃ f : Word ι → F, Rank f 2 ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → (∀ i ∈ S, y i = x i) → Tape.run (u ++ v) y = Tape.run (u ++ v) x := by
  obtain ⟨k,c,small,nz,eq⟩ := factor u v S x marked cut
  refine ⟨fun y => k y + k x,small.add (rank_const (k x)),?_,?_⟩
  · exact (show ∀ a : F, a ≠ 0 → a + a ≠ 0 by decide) _ (nz x)
  intro y nonzero agree
  have same := (show ∀ a b : F, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a=b by decide)
    _ _ (nz y) (nz x) nonzero
  funext z
  apply (show ∀ a b : Bool, sgn a = sgn b → a = b by decide)
  rw [eq y agree,eq x (fun _ _ => rfl),same]

end Two
open Two

theorem guardTapeLocal [DecidableEq ι] (q : Tape ι) (h : ℕ) :
    ∃ (S : Finset ι) (b : Word ι), S.card ≤ h ∧
      ∀ x : Word ι, (S.card = h → ¬ ∀ i ∈ S, x i = b i) →
      ∃ f : Word ι → F, Rank f 2 ∧ f x ≠ 0 ∧
        ∀ y, f y ≠ 0 → (∀ i ∈ S, y i = x i) → q.run y = q.run x := by
  obtain ⟨u,v,S,eq,size,marks,full⟩ := Two.split q h [] ∅ (Nat.zero_le _) (by simp [Marks])
  rw [List.nil_append] at eq
  obtain ⟨b,pat⟩ := pattern u S marks
  refine ⟨S,b,size,?_⟩
  intro x avoid
  rw [eq]
  apply localCert
  · intro j hj p
    exact (marks j.1).mpr ⟨j,hj,rfl,p⟩
  · intro ne
    by_contra! none
    exact avoid (full ne) (pat x none)

private lemma pinRank [DecidableEq ι] (x : Word ι) (S : Finset ι) :
    ∃ f : Word ι → F, Rank f (2^S.card) ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → ∀ i ∈ S, y i = x i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simpa using (rank_const (ι := ι) 1), one_ne_zero, by simp⟩
  | @insert i S fresh ih =>
    obtain ⟨f,small,nz,pin⟩ := ih
    let p : Bool → F := fun a => if a = x i then 1 else 0
    refine ⟨fun y => f y * p (y i), ?_, by simpa [p] using nz,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,pow_succ]
      exact small.mul (rank_bit _ _)
    intro y h j hj
    obtain ⟨fy,py⟩ := mul_ne_zero_iff.mp h
    rcases Finset.mem_insert.mp hj with rfl|mem
    · simpa [p] using py
    · exact pin y fy j mem

/-- An arbitrary two-state tape has a rank-bounded fibre witness unless
it matches a single exceptional pattern on h distinct positions. -/
theorem guardTape [DecidableEq ι] (q : Tape ι) (h : ℕ) :
    ∃ (S : Finset ι) (b : Word ι), S.card ≤ h ∧
      ∀ x : Word ι, (S.card = h → ¬ ∀ i ∈ S, x i = b i) →
      ∃ f : Word ι → F, Rank f (2^(h+1)) ∧ f x ≠ 0 ∧
        ∀ y, f y ≠ 0 → q.run y = q.run x := by
  obtain ⟨S,b,bound,cert⟩ := guardTapeLocal q h
  refine ⟨S,b,bound,?_⟩
  intro x good
  obtain ⟨f,small,nz,same⟩ := cert x good
  obtain ⟨g,size,ne,pin⟩ := pinRank x S
  refine ⟨fun y => g y * f y,(size.mul small).mono ?_,mul_ne_zero ne nz,?_⟩
  · rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bound)
  intro y nonzero
  obtain ⟨gy,fy⟩ := mul_ne_zero_iff.mp nonzero
  exact same y fy (pin y gy)

end ResetScan

namespace ResetScan
open FreeScan Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

def AtCost (q : Tape ι) (x : Word ι) (h : ℕ) : Prop :=
  ∃ f : Word ι → F, Rank f (2^(h+1)) ∧ f x ≠ 0 ∧
    ∀ y, f y ≠ 0 → q.run y = q.run x

theorem available (q : Tape ι) (x : Word ι) : ∃ h, AtCost q x h := by
  obtain ⟨S,b,_,cert⟩ := guardTape q (Fintype.card ι + 1)
  have h : S.card ≤ Fintype.card ι := card_le_univ _
  exact ⟨_,cert x (by omega)⟩

noncomputable def price (q : Tape ι) (x : Word ι) : ℕ := Nat.find (available q x)

theorem affordable (q : Tape ι) (x : Word ι) : AtCost q x (price q x) :=
  Nat.find_spec (available q x)

/-- A nonempty upper tail forces one common pattern on h distinct positions. -/
theorem tailPattern (q : Tape ι) (h : ℕ) (bad : ∃ x, h < price q x) :
    ∃ (S : Finset ι) (b : Word ι), S.card = h ∧
      ∀ x, h < price q x → ∀ i ∈ S, x i = b i := by
  obtain ⟨S,b,_,cert⟩ := guardTape q h
  have must (x : Word ι) (expensive : h < price q x) :
      ¬ (S.card = h → ¬ ∀ i ∈ S, x i = b i) :=
    fun avoid => (Nat.find_min (available q x) expensive) (cert x avoid)
  obtain ⟨z,hz⟩ := bad
  exact ⟨S,b,by_contra fun ne => must z hz (fun eq => False.elim (ne eq)),
    fun x hx => by_contra fun ne => must x hx (fun _ => ne)⟩

/-- Average over one common seed for all the tapes. -/
theorem cheapSeed {m : ℕ} {σ : Type} [Fintype σ] [Nonempty σ]
    (menu : Fin m → Tape ι) (family : σ → Word ι) (k : ℕ)
    (mean : ∀ q : Tape ι, ∑ a, price q (family a) ≤ k * Fintype.card σ) :
    ∃ a, ∑ j, price (menu j) (family a) ≤ m * k := by
  have upper : ∑ a, ∑ j, price (menu j) (family a) ≤ m * k * Fintype.card σ := by
    rw [sum_comm]
    refine (sum_le_sum (fun j _ => mean (menu j))).trans ?_
    simp [Nat.mul_assoc]
  by_contra! fail
  have larger := sum_lt_sum_of_nonempty (univ_nonempty (α := σ)) (fun a _ => fail a)
  exact (not_lt_of_ge upper) (by simpa [Nat.mul_comm] using larger)

theorem joint {m : ℕ} (menu : Fin m → Tape ι) (x : Word ι) (S : Finset (Fin m)) :
    ∃ f : Word ι → F, Rank f (2^(∑ j ∈ S, (price (menu j) x + 1))) ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → ∀ j ∈ S, (menu j).run y = (menu j).run x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simpa using (rank_const (ι := ι) 1),one_ne_zero,by simp⟩
  | @insert j S fresh ih =>
    obtain ⟨f,small,fz,same⟩ := affordable (menu j) x
    obtain ⟨g,bound,gz,agree⟩ := ih
    refine ⟨fun y => f y * g y,?_,mul_ne_zero fz gz,?_⟩
    · rw [sum_insert fresh,pow_add]
      exact small.mul bound
    intro y nz i hi
    obtain ⟨fy,gy⟩ := mul_ne_zero_iff.mp nz
    rcases mem_insert.mp hi with rfl | hin
    · exact same y fy
    · exact agree y gy i hin

end ResetScan

namespace ResetScan
open FreeScan Finset

variable {ι α : Type} {m p L d t : ℕ}

/-- Freeze just the binary tapes queried along a given path. Once these
have the same transformations, an ordinary adaptive protocol suffices. -/
def Controlled (menu : Fin m → Tape ι) (p L d t : ℕ) (out : Word ι → α) :=
  ∀ x, ∃ (S : Finset (Fin m)) (g : Word ι → Bool), S.card ≤ p ∧ Protocol L d t g ∧
    ∀ y, (∀ j ∈ S, (menu j).run y = (menu j).run x) → g y = g x → out y = out x

variable [Fintype ι] {menu : Fin m → Tape ι} {out : Word ι → α}

theorem Controlled.fibre [DecidableEq ι] [DecidableEq α]
    (P : Controlled menu p L d t out) (x : Word ι) (B : ℕ)
    (low : ∀ S : Finset (Fin m), S.card ≤ p → ∑ j ∈ S, (price (menu j) x + 1) ≤ B) :
    2 ^ Fintype.card ι ≤ (2 ^ B * (charge L ^ d * 2 ^ t)) *
      Fintype.card {y : Word ι // out y = out x} := by
  obtain ⟨S,g,sz,proto,sim⟩ := P x
  obtain ⟨f,bound,nz,same⟩ := joint menu x S
  obtain ⟨u,small,un,agree⟩ := proto.path x
  have rank := (bound.mono (Nat.pow_le_pow_right (by decide : 0 < 2) (low S sz))).mul small
  have keep (y : Word ι) (hy : f y * u y ≠ 0) : out y = out x := by
    obtain ⟨fy,uy⟩ := mul_ne_zero_iff.mp hy
    exact sim y (same y fy) (agree y uy)
  refine (rank.mass x (mul_ne_zero nz un)).trans (Nat.mul_le_mul_left _ ?_)
  exact Fintype.card_le_of_injective
    (fun y : {y : Word ι // f y * u y ≠ 0} =>
      (⟨y.1, keep y.1 y.2⟩ : {y : Word ι // out y = out x}))
    (by intro a b h; exact Subtype.ext (congrArg (fun z : {y : Word ι // out y = out x} => z.val) h))

theorem Controlled.partner (P : Controlled menu p L d t out) (x : Word ι) {B : ℕ}
    (low : ∀ S : Finset (Fin m), S.card ≤ p → ∑ j ∈ S, (price (menu j) x + 1) ≤ B)
    (big : 2 ^ B * (charge L ^ d * 2 ^ t) < 2 ^ Fintype.card ι) :
    ∃ y, y ≠ x ∧ out y = out x := by
  classical
  by_contra! unique
  have sub : Subsingleton {y : Word ι // out y = out x} := by
    have eq (z : {y : Word ι // out y = out x}) : z.val = x :=
      by_contra fun ne => unique z.val ne z.property
    exact ⟨fun a b => Subtype.ext ((eq a).trans (eq b).symm)⟩
  have h := (P.fibre x B low).trans (Nat.mul_le_mul_left _ (Fintype.card_le_one_iff_subsingleton.mpr sub))
  exact (not_le.mpr big) (by simpa using h)

theorem cheapMenu {σ : Type} [Fintype σ] [Nonempty σ]
    (menu : Fin m → Tape ι) (p : ℕ) (family : σ → Word ι) (k : ℕ)
    (mean : ∀ q : Tape ι, ∑ a, price q (family a) ≤ k * Fintype.card σ) :
    ∃ a, ∀ S : Finset (Fin m), S.card ≤ p →
      ∑ j ∈ S, (price (menu j) (family a) + 1) ≤ m * k + min m p := by
  obtain ⟨a,small⟩ := cheapSeed menu family k mean
  refine ⟨a,fun S sz => ?_⟩
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · exact (sum_le_sum_of_subset (subset_univ _)).trans small
  · have h := card_le_univ S
    simpa using le_min (by simpa using h : S.card ≤ m) sz

end ResetScan

namespace ResetScan
open FreeScan Finset

variable {ι α : Type} {m p L d t : ℕ}

/-- A deterministic decision tree. Each binary-tape query returns both possible
final states. Any observation can determine the next kind of query. -/
inductive Interleaved (menu : Fin m → Tape ι) :
    ℕ → ℕ → ℕ → ℕ → (Word ι → α) → Prop
  | done (p L d t : ℕ) (a : α) : Interleaved menu p L d t (fun _ => a)
  | read {p L d t : ℕ} (i : ι) (k : Bool → Word ι → α)
      (next : ∀ b, Interleaved menu p L d t (k b)) :
      Interleaved menu p L d (t+1) (fun x => k (x i) x)
  | ask {p L d t : ℕ} (q : Query ι) (short : q.length ≤ L)
      (k : F × F → Word ι → α) (next : ∀ b, Interleaved menu p L d t (k b)) :
      Interleaved menu p L (d+1) t (fun x => k (q.run x) x)
  | tape {p L d t : ℕ} (j : Fin m) (k : (Bool → Bool) → Word ι → α)
      (next : ∀ b, Interleaved menu p L d t (k b)) :
      Interleaved menu (p+1) L d t (fun x => k ((menu j).run x) x)

namespace Interleaved

private def follow {β : Type} [DecidableEq β] (obs : Word ι → β)
    (x : Word ι) (g : Word ι → Bool) (b : β) : Word ι → Bool :=
  if b = obs x then g else fun _ => !(g x)

private lemma followProtocol {β : Type} [DecidableEq β] (obs : Word ι → β)
    (x : Word ι) (g : Word ι → Bool) (pg : Protocol L d t g) (b : β) :
    Protocol L d t (follow obs x g b) := by
  unfold follow
  split
  · exact pg
  · exact .done d t _

private lemma followEq {β : Type} [DecidableEq β] (obs : Word ι → β)
    (x : Word ι) (g : Word ι → Bool) (y : Word ι)
    (same : follow obs x g (obs y) y = follow obs x g (obs x) x) :
    obs y = obs x ∧ g y = g x := by
  by_cases e : obs y = obs x
  · exact ⟨e, by simpa [follow, e] using same⟩
  · cases gx : g x <;> simp [follow, e, gx] at same

/-- Freeze the tape answers on the path at x. The remaining Boolean protocol
rejects at the first disagreement with a bit or permutation on that path. -/
theorem controlled {menu : Fin m → Tape ι} {out : Word ι → α}
    (P : Interleaved menu p L d t out) : Controlled menu p L d t out := by
  induction P with
  | done p L d t a =>
    exact fun _ => ⟨∅, fun _ => true, by simp, .done d t true, fun _ _ _ => rfl⟩
  | @read p L d t i k next ih =>
    intro x
    obtain ⟨S,g,small,pg,sim⟩ := ih (x i) x
    let obs : Word ι → Bool := fun z => z i
    refine ⟨S, _, small, .read i (follow obs x g) (followProtocol obs x g pg), ?_⟩
    intro y tapes same
    obtain ⟨e,h⟩ := followEq obs x g y same
    change y i = x i at e
    dsimp only
    rw [e]
    exact sim y tapes h
  | @ask p L d t q short k next ih =>
    intro x
    obtain ⟨S,g,small,pg,sim⟩ := ih (q.run x) x
    refine ⟨S, _, small, .ask q short (follow q.run x g) (followProtocol q.run x g pg), ?_⟩
    intro y tapes same
    obtain ⟨e,h⟩ := followEq q.run x g y same
    dsimp only
    rw [e]
    exact sim y tapes h
  | @tape p L d t j k next ih =>
    intro x
    obtain ⟨S,g,small,pg,sim⟩ := ih ((menu j).run x) x
    refine ⟨insert j S, g, (card_insert_le j S).trans (by omega), pg, ?_⟩
    intro y tapes same
    dsimp only
    rw [tapes j (mem_insert_self j S)]
    exact sim y (fun i hi => tapes i (mem_insert_of_mem hi)) same

end Interleaved
end ResetScan

/-! A finite family can be separated by a short list of XOR tests. -/

namespace ResetHash

open Sketch Finset

variable {ι : Type} {n h : ℕ}

/-- Each mask selects the coordinates whose bits are combined by XOR. -/
def fingerprint (e : Fin n ≃ ι) (a : Fin h → Fin n → Bool) (x : ι → Bool) : Fin h → Bool :=
  fun j => parity (a j) (x ∘ e)

private lemma half {x y : Fin n → Bool} (ne : x ≠ y) :
    2 * Fintype.card {a : Fin n → Bool // parity a x = parity a y}
      = Fintype.card (Fin n → Bool) := by
  have point (a : Fin n → Bool) :
      2 * (if parity a x = parity a y then (1 : ℝ) else 0) =
         1 + signB (parity a x) * signB (parity a y) := by
    cases hx : parity a x <;> cases hy : parity a y <;> norm_num [signB]
  have s : (∑ a : Fin n → Bool, 2 * (if parity a x = parity a y then (1 : ℝ) else 0)) =
      ∑ a : Fin n → Bool, (1 + signB (parity a x) * signB (parity a y)) :=
    Finset.sum_congr rfl (fun a _ => point a)
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_add_distrib, parityOrthogonal ne,
    add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at s
  rw [Fintype.card_subtype]
  exact_mod_cast s

private def bad (h : ℕ) (x y : Fin n → Bool) :=
  (Finset.univ : Finset (Fin h → Fin n → Bool)).filter
    (fun a => ∀ j, parity (a j) x = parity (a j) y)

private lemma bad_count (h : ℕ) {x y : Fin n → Bool} (ne : x ≠ y) :
    2 ^ h * (bad h x y).card = Fintype.card (Fin h → Fin n → Bool) := by
  let e : {a : Fin h → Fin n → Bool // ∀ j, parity (a j) x = parity (a j) y} ≃
      (Fin h → {b : Fin n → Bool // parity b x = parity b y}) :=
    Equiv.subtypePiEquivPi (β := fun _ : Fin h => Fin n → Bool)
      (p := fun _ a => parity a x = parity a y)
  unfold bad
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    ← mul_pow, half ne]
  simp only [Fintype.card_fun, Fintype.card_fin]

/-- A single fixed list of parity tests separates the entire given family. -/
theorem injectiveFingerprint (e : Fin n ≃ ι) (A : Finset (ι → Bool))
    (bound : A.card ^ 2 < 2 ^ h) :
    ∃ a : Fin h → Fin n → Bool, Set.InjOn (fingerprint e a) (↑A : Set (ι → Bool)) := by
  classical
  let B : ((ι → Bool) × (ι → Bool)) → Finset (Fin h → Fin n → Bool) :=
    fun p => bad h (p.1 ∘ e) (p.2 ∘ e)
  have count (p) (hp : p ∈ A.offDiag) :
      2 ^ h * (B p).card = Fintype.card (Fin h → Fin n → Bool) := by
    apply bad_count
    intro eq
    apply (Finset.mem_offDiag.mp hp).2.2
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun eq (e.symm i)
  have small : (A.offDiag.biUnion B).card < (Finset.univ : Finset (Fin h → Fin n → Bool)).card := by
    rw [Finset.card_univ]
    apply (Nat.mul_lt_mul_left (by positivity : 0 < (2 : ℕ) ^ h)).mp
    calc
      _ ≤ 2 ^ h * ∑ p ∈ A.offDiag, (B p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = A.offDiag.card * Fintype.card (Fin h → Fin n → Bool) := by
        rw [Finset.mul_sum]
        exact Finset.sum_const_nat count
      _ < _ := Nat.mul_lt_mul_of_pos_right
        (by rw [Finset.offDiag_card]; rw [pow_two] at bound; omega) Fintype.card_pos
  obtain ⟨a, _, avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  refine ⟨a, ?_⟩
  intro x hx y hy eq
  by_contra ne
  apply avoid
  exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, ne⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => congrFun eq j⟩⟩

end ResetHash

/-!
A fixed family of parity tapes can select a final two-state equality tape.
The final tape may depend on the earlier answers. The lookup is unrestricted.
-/

namespace ResetBarrier

open ResetHash ResetScan FreeScan

variable {ι : Type} {n h : ℕ}

def answers (p : Fin h → Tape ι) (y : Word ι) : Fin h → Bool :=
  fun j => (p j).run y false

/-- The tape head acts last, so reverse the list for left-fold XOR. -/
def parityTape (e : Fin n ≃ ι) (mask : Fin n → Bool) : Tape ι :=
  ((List.ofFn (fun i : Fin n => i)).map
    (fun i => (e i, fun b s => Bool.xor s (mask i && b)))).reverse

theorem parityTape_run (e : Fin n ≃ ι) (mask : Fin n → Bool) (y : Word ι) :
    (parityTape e mask).run y false = Sketch.parity mask (y ∘ e) := by
  rw [parityTape, Tape.run, List.foldr_reverse, List.foldl_map]
  have eq : (List.ofFn (fun i : Fin n => i)).map (fun i => mask i && y (e i)) =
      List.ofFn (fun i => mask i && (y ∘ e) i) := by rw [List.map_ofFn]; rfl
  rw [Sketch.parity, ← eq, List.foldl_map]

def equalityTape (e : Fin n ≃ ι) (x : Word ι) : Tape ι :=
  (List.ofFn (fun i => e i)).map (fun t => (t, fun b s => (b == x t) && s))

theorem equalityTape_run (e : Fin n ≃ ι) (x y : Word ι) :
    (equalityTape e x).run y true = true ↔ y = x := by
  have check (l : List ι) :
      l.foldr (fun i s => (y i == x i) && s) true = true ↔ ∀ i ∈ l, y i = x i := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  rw [equalityTape, Tape.run, List.foldr_map]
  change (List.ofFn (fun i => e i)).foldr (fun i s => (y i == x i) && s) true = true ↔ _
  rw [check, List.forall_mem_ofFn_iff]
  exact ⟨fun hv => funext fun i => by simpa using hv (e.symm i), fun eq i => congrFun eq (e i)⟩

/-- A lookup indexed by the parity answers selects the equality test.
If A is nonempty, even unused entries may be filled with a word from A. -/
theorem lookup (e : Fin n ≃ ι) (A : Finset (Word ι)) (bound : A.card ^ 2 < 2 ^ h) :
    ∃ (a : Fin h → Fin n → Bool) (d : (Fin h → Bool) → Word ι),
      (∀ x ∈ A, d (answers (fun j => parityTape e (a j)) x) = x) ∧
      (A.Nonempty → ∀ b, d b ∈ A) := by
  classical
  obtain ⟨a, ha⟩ := injectiveFingerprint e A bound
  let p := fun j => parityTape e (a j)
  have inj : Set.InjOn (answers p) (↑A : Set (Word ι)) := by
    have eq : answers p = fingerprint e a := by
      funext x j
      exact parityTape_run e (a j) x
    exact eq.symm ▸ ha
  let d (b : Fin h → Bool) :=
    if hb : ∃ x ∈ A, answers p x = b then hb.choose
    else if hn : A.Nonempty then hn.choose else fun _ => false
  refine ⟨a, d, ?_, ?_⟩
  · intro x hx
    have hv : ∃ y ∈ A, answers p y = answers p x := ⟨x, hx, rfl⟩
    change d (answers p x) = x
    rw [show d (answers p x) = hv.choose by unfold d; rw [dif_pos hv]]
    exact inj hv.choose_spec.1 hx hv.choose_spec.2
  · intro hn b
    unfold d
    split
    · next hb => exact hb.choose_spec.1
    · exact hn.choose_spec

/-- Every target is isolated from all other words by one adaptive equality check. -/
theorem isolate (e : Fin n ≃ ι) (A : Finset (Word ι)) (bound : A.card ^ 2 < 2 ^ h) :
    ∃ (p : Fin h → Tape ι) (q : (Fin h → Bool) → Tape ι),
      (∀ j, (p j).length = n) ∧ (∀ b, (q b).length = n) ∧
      ∀ x ∈ A, ∀ y : Word ι, (q (answers p x)).run y true = true ↔ y = x := by
  obtain ⟨a, d, hd, _⟩ := lookup e A bound
  refine ⟨fun j => parityTape e (a j), fun b => equalityTape e (d b),
    by simp [parityTape], by simp [equalityTape], ?_⟩
  intro x hx y
  rw [equalityTape_run, hd x hx]

/-- The same lookup principle also gives an exact membership algorithm for nonempty A. -/
theorem recognize (e : Fin n ≃ ι) (A : Finset (Word ι)) (bound : A.card ^ 2 < 2 ^ h)
    (hn : A.Nonempty) :
    ∃ (p : Fin h → Tape ι) (q : (Fin h → Bool) → Tape ι),
      (∀ j, (p j).length = n) ∧ (∀ b, (q b).length = n) ∧
      ∀ y : Word ι, (q (answers p y)).run y true = true ↔ y ∈ A := by
  obtain ⟨a, d, hd, mem⟩ := lookup e A bound
  refine ⟨fun j => parityTape e (a j), fun b => equalityTape e (d b),
    by simp [parityTape], by simp [equalityTape], ?_⟩
  intro y
  rw [equalityTape_run]
  exact ⟨fun eq => eq.symm ▸ mem hn _, fun hy => (hd y hy).symm⟩

end ResetBarrier
