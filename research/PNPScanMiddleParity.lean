import PNPScanConditionalMarginals

namespace ScanMiddleParity

private theorem four_in_three : ∀ a b c d : Fin 3,
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide

private theorem exhaust : ∀ a b c r : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    r = a ∨ r = b ∨ r = c := by decide

/-- For the middle cut, two colours of suffix with mixed columns force one
dead state and exactly one live state per colour. -/
theorem middle_rectangles {X Y : Type*} (st : Bool → X → Fin 3)
    (readout : Fin 3 → Y → Bool) (tag : Y → Bool)
    (split : ∀ b x y, readout (st b x) y = true → tag y = b)
    (mixed : ∀ b, ∃ x z y, readout (st b x) y = true ∧ readout (st b z) y = false)
    (cover : ∀ y, ∃ x, readout (st (tag y) x) y = true) :
    ∃ good : Bool → Fin 3, ∀ b x y, readout (st b x) y =
      (decide (st b x = good b) && decide (tag y = b)) := by
  obtain ⟨a,b,y,ha,hb⟩ := mixed false
  obtain ⟨c,d,z,hc,hd⟩ := mixed true
  have ab : st false a ≠ st false b := by intro h; rw [h, hb] at ha; contradiction
  have cd : st true c ≠ st true d := by intro h; rw [h, hd] at hc; contradiction
  have cross : ∃ u v, st false u = st true v := by
    rcases four_in_three (st false a) (st false b) (st true c) (st true d) with h|h|h|h|h|h
    · exact (ab h).elim
    · exact ⟨_,_,h⟩
    · exact ⟨_,_,h⟩
    · exact ⟨_,_,h⟩
    · exact ⟨_,_,h⟩
    · exact (cd h).elim
  obtain ⟨u,v,uv⟩ := cross
  have dead (t : Y) : readout (st false u) t = false := by
    cases e : readout (st false u) t with
    | false => rfl
    | true =>
      have h₀ := split false u t e
      rw [uv] at e
      have h₁ := split true v t e
      simp_all
  have ac : st false a ≠ st true c := by
    intro h
    have h₀ := split false a y ha
    rw [h] at ha
    have h₁ := split true c y ha
    simp_all
  have au : st false a ≠ st false u := by intro h; rw [h, dead] at ha; contradiction
  have cu : st true c ≠ st false u := by intro h; rw [h, dead] at hc; contradiction
  let good (k : Bool) := if k then st true c else st false a
  have live (k : Bool) (x : X) (t : Y) (hx : readout (st k x) t = true) :
      st k x = good k := by
    rcases exhaust _ _ _ (st k x) ac au cu with h|h|h
    · have hy : readout (st k x) y = true := h ▸ ha
      have hk := split k x y hy
      have hj := split false a y ha
      have e : k = false := hk.symm.trans hj
      simpa [e, good] using h
    · have hz : readout (st k x) z = true := h ▸ hc
      have hk := split k x z hz
      have hj := split true c z hc
      have e : k = true := hk.symm.trans hj
      simpa [e, good] using h
    · rw [h, dead] at hx
      contradiction
  refine ⟨good, ?_⟩
  intro k x t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hx
    exact ⟨live k x t hx, split k x t hx⟩
  · rintro ⟨hs, htag⟩
    obtain ⟨w, hw⟩ := cover t
    rw [htag] at hw
    rw [hs, ← live k w t hw]
    exact hw

/-- Column mass propagates on any coordinate-flip path by alternating
zero and the common adjacent-column sum. -/
theorem walk_alternates {Y : Type*} (mass : Y → ℕ) (tag : Y → Bool) (K : ℕ)
    (edge : Y → Y → Prop)
    (flip : ∀ a b, edge a b → tag b = !tag a)
    (sumEdge : ∀ a b, edge a b → mass a + mass b = K)
    (root : Y) (zero : mass root = 0) (y : Y) (path : Relation.ReflTransGen edge root y) :
    mass y = if tag y = tag root then 0 else K := by
  induction path with
  | refl => simpa using zero
  | tail h e ih =>
    have hs := sumEdge _ _ e
    rw [flip _ _ e]
    split at ih <;> simp_all

open Finset

def wt {X : Type*} [Fintype X] (p : X → Bool) := ∑ x, (p x).toNat

theorem missing_column {X Y : Type*} [Fintype Y] (st : X → Fin 3)
    (f : Fin 3 → Y → Bool) (K : ℕ) (small : 3*K < Fintype.card Y)
    (row : ∀ x, wt (f (st x)) ≤ K) :
    ∃ y, ∀ x, f (st x) y = false := by
  classical
  by_contra! hf
  let r (q : Fin 3) (y : Y) := if ∃ x, st x = q then f q y else false
  have hr (q : Fin 3) : ∑ y, (r q y).toNat ≤ K := by
    by_cases hit : ∃ x, st x = q
    · obtain ⟨x, hx⟩ := hit
      simpa [r, show ∃ x, st x = q from ⟨x,hx⟩, wt, hx] using row x
    · simp [r,hit]
  have h := ScanConditionalMarginals.width_cover r hr (by
    intro y
    obtain ⟨x,hx⟩ := hf y
    exact ⟨st x, by simpa [r] using hx⟩)
  simp at h
  omega

/-- The pin counts on each full prefix, and on each adjacent pair of
prefixes with the middle bit pinned, force the first parity equation. -/
theorem prefix_law {X Y : Type*} [Fintype Y] (st : Bool → X → Fin 3)
    (out : Fin 3 → Y → Bool) (tag : Y → Bool)
    (E : X → X → Prop) (par : X → Bool) (root : X)
    (connect : ∀ x, Relation.ReflTransGen E root x)
    (flip : ∀ x z, E x z → par z = !par x) (K : ℕ) (kp : 0 < K)
    (bins : ∀ b : Bool, wt (fun y => decide (tag y = b)) = K)
    (row : ∀ x, wt (out (st false x)) + wt (out (st true x)) = K)
    (edge : ∀ x z, E x z → wt (out (st false x)) + wt (out (st false z)) = K)
    (rect : ∃ g : Bool → Fin 3, ∀ b x y, out (st b x) y =
      (decide (st b x = g b) && decide (tag y = b))) :
    ∃ a : Bool, ∀ b x y, out (st b x) y =
      (decide (b = xor (par x) a) && decide (tag y = b)) := by
  classical
  obtain ⟨g,hg⟩ := rect
  let live (b : Bool) (x : X) := decide (st b x = g b)
  have mass (b : Bool) (x : X) :
      wt (out (st b x)) = if live b x then K else 0 := by
    unfold wt
    simp_rw [hg]
    change (∑ y, (live b x && decide (tag y = b)).toNat) = _
    cases h : live b x
    · simp
    · simpa [wt] using bins b
  have exclusive (x : X) : live true x = !(live false x) := by
    have hx := row x
    rw [mass, mass] at hx
    cases h₀ : live false x <;> cases h₁ : live true x <;> simp_all
  have changeBit (x z : X) (h : E x z) : live false z = !(live false x) := by
    have hx := edge x z h
    rw [mass, mass] at hx
    cases h₀ : live false x <;> cases h₁ : live false z <;> simp_all
  have conserved (x : X) :
      xor (live false x) (par x) = xor (live false root) (par root) := by
    induction connect x with
    | refl => rfl
    | tail _ e ih =>
      rw [changeBit _ _ e, flip _ _ e]
      simpa using ih
  refine ⟨!(xor (live false root) (par root)), ?_⟩
  intro b x y
  rw [hg]
  change (live b x && _) = _
  congr 1
  rw [← conserved x]
  cases b <;> cases h₀ : live false x <;> cases hp : par x <;> simp [exclusive, h₀]

private theorem positive_entry {X : Type*} [Fintype X] (f : X → Bool) (h : 0 < wt f) :
    ∃ x, f x = true := by
  by_contra! hn
  simp [wt, hn] at h

private theorem negative_entry {X : Type*} [Fintype X] (f : X → Bool) (h : wt f < Fintype.card X) :
    ∃ x, f x = false := by
  by_contra! hn
  simp [wt, hn] at h

private theorem entry_mass {X : Type*} [Fintype X] (f : X → Bool) (x : X) (h : f x = true) :
    0 < wt f := by
  classical
  have hb := Finset.single_le_sum (s := (univ : Finset X)) (f := fun i => (f i).toNat)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  have h₁ : 1 ≤ wt f := by simpa [h, wt] using hb
  omega

private theorem flip_eq (b c d : Bool) :
    decide (xor b d = c) = decide (b = xor c d) := by cases b <;> cases c <;> cases d <;> decide

private theorem tag_if (s p e : Bool) (K : ℕ) :
    (if xor s p = e then 0 else K) = (if s = xor p (!e) then K else 0) := by
  cases s <;> cases p <;> cases e <;> rfl

/-- The cut-count version of the odd extremal theorem. X,Y are the exterior
blocks and b is the middle bit. The three families of marginal equalities are
the full-prefix, suffix-edge and prefix-edge restrictions, respectively. -/
theorem odd_cut_rigidity {X Y : Type*} [Fintype X] [Fintype Y]
    (first : X → Fin 3) (mid : Fin 3 → Bool → Fin 3) (out : Fin 3 → Y → Bool)
    (px : X → Bool) (py : Y → Bool) (root : X)
    (ex : X → X → Prop) (ey : Bool × Y → Bool × Y → Prop)
    (cx : ∀ x, Relation.ReflTransGen ex root x)
    (cy : ∀ u v, Relation.ReflTransGen ey u v)
    (fx : ∀ a b, ex a b → px b = !px a)
    (fy : ∀ (a b : Bool × Y), ey a b → xor b.1 (py b.2) = !(xor a.1 (py a.2)))
    (K : ℕ) (kp : 0 < K) (sx : Fintype.card X = 2*K) (sy : Fintype.card Y = 2*K)
    (halves : ∀ b : Bool, wt (fun y => decide (py y = b)) = K)
    (rows : ∀ x, wt (out (mid (first x) false)) + wt (out (mid (first x) true)) = K)
    (cols : ∀ (u v : Bool × Y), ey u v →
      wt (fun x => out (mid (first x) u.1) u.2) + wt (fun x => out (mid (first x) v.1) v.2) = K)
    (edges : ∀ x z, ex x z →
      wt (out (mid (first x) false)) + wt (out (mid (first z) false)) = K) :
    ∃ a d : Bool, ∀ b x y, out (mid (first x) b) y =
      (decide (b = xor (px x) a) && decide (b = xor (py y) d)) := by
  classical
  let st (b : Bool) (x : X) := mid (first x) b
  let n (v : Bool × Y) := wt (fun x => out (st v.1 x) v.2)
  let color (v : Bool × Y) := xor v.1 (py v.2)
  have space : 3*K < Fintype.card (Bool × Y) := by simp [Fintype.card_prod,sy]; omega
  obtain ⟨z,hz⟩ := missing_column first (fun q (v : Bool × Y) => out (mid q v.1) v.2)
    K space (by
      intro x
      unfold wt
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simpa [wt, Nat.add_comm] using (rows x).le)
  have nz : n z = 0 := by simp [n,st,wt,hz]
  let d := !(color z)
  let tag (y : Y) := xor (py y) d
  have masses (b : Bool) (y : Y) : n (b,y) = if b = tag y then K else 0 :=
    (walk_alternates n color K ey fy cols z nz (b,y) (cy _ _)).trans (tag_if b (py y) (color z) K)
  have bins (b : Bool) : wt (fun y => decide (tag y = b)) = K := by
    change wt (fun y => decide (xor (py y) d = b)) = _
    simp_rw [flip_eq (d := d)]
    exact halves _
  have split (b : Bool) (x : X) (y : Y) (h : out (st b x) y = true) : tag y = b := by
    have pos : 0 < n (b,y) := entry_mass _ x h
    by_contra ne
    rw [masses, if_neg (Ne.symm ne)] at pos
    omega
  have cover (y : Y) : ∃ x, out (st (tag y) x) y = true := by
    apply positive_entry
    change 0 < n (tag y,y)
    simpa [masses] using kp
  have mixed (b : Bool) : ∃ x z y, out (st b x) y = true ∧ out (st b z) y = false := by
    obtain ⟨y,hy⟩ := positive_entry (fun y => decide (tag y = b)) (by rw [bins]; exact kp)
    have htag : tag y = b := of_decide_eq_true hy
    obtain ⟨x,hx⟩ := cover y
    obtain ⟨z,hz⟩ := negative_entry (fun q => out (st b q) y) (by
      change n (b,y) < _
      rw [masses, htag, if_pos rfl, sx]
      omega)
    exact ⟨x,z,y,htag ▸ hx,hz⟩
  have rect := middle_rectangles st out tag split mixed cover
  obtain ⟨a,ha⟩ := prefix_law st out tag ex px root cx fx K kp bins rows edges rect
  refine ⟨a,d,?_⟩
  intro b x y
  simpa [tag, eq_comm] using ha b x y

#print axioms odd_cut_rigidity
#print axioms missing_column
#print axioms prefix_law
#print axioms middle_rectangles
#print axioms walk_alternates
end ScanMiddleParity
