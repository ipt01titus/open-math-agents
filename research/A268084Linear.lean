import A268084Projection

/-!
# Linear growth of the two minima in OEIS A268084

For all binary words w of length n ≥ 4 we have
  n ≤ 2^48 * numNonequiv w ≤ 2^48 * numDistinct w.
See `Extremal.Projection.linear_word` and
`Extremal.Projection.linear_minima` at the end of this file.

A missing count of a given letter forces a signed midpoint inequality
on a long interval of prefix columns. At a local scale having many
counts, we can force many square types into a single interval of slopes.
For well-separated centers these intervals are disjoint. Packing the
centers then allows us to add the contributions without counting a type
twice. The sharp lower bound floor(n/4) remains open here.
-/

/-! ## Column geometry and averaged first differences -/

/-!
# A268084. A sign rule for arbitrary heights in prefix columns

Let g(j) be the first position of column j in a binary prefix walk.
The possible positions in column j form the integer interval [g(j),g(j+1)).
Subtracting j recovers the height used in the path of letter counts.
The second difference in three equally spaced columns is unchanged by
this subtraction.

The extremal endpoint sums of the two outside columns differ by the
total amount available for sliding the two endpoints independently.
Theorems pos_sign and neg_sign show that if there is no square at this
width then the sign on the upper or lower boundaries controls arbitrary
choices in the three columns. Theorem steps_of_on sends a witness back
to the set of square types indexed by half-length and projected width.
-/

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

def On (g : ℕ → ℕ) (j u : ℕ) : Prop :=
  g j ≤ u ∧ u < g (j+1)

/-- Only the columns L through U-1 are used in a local test. -/
def Hit (g : ℕ → ℕ) (L U d : ℕ) : Prop :=
  ∃ j u v z, L ≤ j ∧ j+2*d < U ∧ On g j u ∧ On g (j+d) v ∧
    On g (j+2*d) z ∧ u+z = 2*v

theorem hit_at {g : ℕ → ℕ} {L U d j u v z : ℕ}
    (lo : L ≤ j) (hi : j+2*d < U)
    (hu : On g j u) (hv : On g (j+d) v) (hz : On g (j+2*d) z)
    (sm : g j + g (j+2*d) ≤ 2*v)
    (lg : 2*v+2 ≤ g (j+1) + g (j+2*d+1)) : Hit g L U d := by
  let i := max (g j) (2*v+1-g (j+2*d+1))
  refine ⟨j,i,v,2*v-i,lo,hi,?_,hv,?_,?_⟩
  all_goals unfold On at hu hz
  · unfold On i; omega
  · unfold On i; omega
  · unfold i; omega

/-- The sign at the three upper ends suffices in the increasing case.
Adding one to each of those three ends does not change the sign. -/
theorem pos_sign {g : ℕ → ℕ} {L U d j u v z : ℕ}
    (no : ¬ Hit g L U d) (lo : L ≤ j) (hi : j+2*d < U)
    (hu : On g j u) (hv : On g (j+d) v) (hz : On g (j+2*d) z)
    (h : 2*g (j+d+1) ≤ g (j+1) + g (j+2*d+1)) :
    2*v < u+z := by
  by_contra! bad
  apply no
  apply hit_at lo hi hu hv hz
  · have := hu.1; have := hz.1; omega
  · have := hv.2; omega

/-- The sign at the three lower ends suffices in the decreasing case. -/
theorem neg_sign {g : ℕ → ℕ} {L U d j u v z : ℕ}
    (no : ¬ Hit g L U d) (lo : L ≤ j) (hi : j+2*d < U)
    (hu : On g j u) (hv : On g (j+d) v) (hz : On g (j+2*d) z)
    (h : g j + g (j+2*d) ≤ 2*g (j+d)) :
    u+z < 2*v := by
  by_contra! bad
  apply no
  apply hit_at lo hi hu hv hz
  · have := hv.1; omega
  · have := hu.2; have := hz.2; omega

theorem steps_of_on {f g : ℕ → ℕ} {N d j u v z : ℕ}
    (fin : ∀ j, j ≤ f N + 1 → g j ≤ N+1 ∧ g j + f N ≤ N+j)
    (adv : ∀ j k, j ≤ k → k ≤ f N + 1 → g j + (k-j) ≤ g k)
    (flat : ∀ j i, j ≤ f N → g j ≤ i → i < g (j+1) → f i = j)
    (hd : 0 < d) (fit : j+2*d ≤ f N)
    (hu : On g j u) (hv : On g (j+d) v) (hz : On g (j+2*d) z)
    (eq : u+z=2*v) : (v-u,d) ∈ steps f N := by
  have h := adv (j+1) (j+d) (by omega) (by omega)
  have maxz := (fin (j+2*d+1) (by omega)).1
  have fu := flat _ _ (by omega : j ≤ f N) hu.1 hu.2
  have fv := flat _ _ (by omega : j+d ≤ f N) hv.1 hv.2
  have fz := flat _ _ fit hz.1 hz.2
  have := hu.2
  have := hv.1
  have := hz.2
  change 0 < v-u ∧ ∃ i, i+2*(v-u) ≤ N ∧ f (i+(v-u)) = f i+d ∧
    f (i+2*(v-u)) = f (i+(v-u))+d
  refine ⟨by omega,u,by omega,?_,?_⟩
  · rw [show u+(v-u)=v by omega,fu,fv]
  · rw [show u+(v-u)=v by omega,show u+2*(v-u)=z by omega,fz,fv]; omega

/-- If the bottom endpoints have nonpositive second difference at i,
all the upper endpoints from i through j have negative second difference.
At the upper ends we use the next first-visit positions, since translating
all three endpoints by one preserves the second difference. -/
theorem no_valley {g : ℕ → ℕ} {L U d i j : ℕ}
    (full : ∀ k, k < U → g k < g (k+1)) (no : ¬ Hit g L U d)
    (li : L ≤ i) (ij : i ≤ j) (ju : j+2*d < U)
    (bad : g i + g (i+2*d) ≤ 2*g (i+d)) :
    g (j+1)+g (j+2*d+1) < 2*g (j+d+1) := by
  have next (k : ℕ) (lk : L ≤ k) (ku : k+2*d < U)
      (sm : g k + g (k+2*d) ≤ 2*g (k+d)) :
      g (k+1)+g (k+2*d+1) < 2*g (k+d+1) := by
    by_contra! large
    have a : On g k (g k) := ⟨le_rfl,full k (by omega)⟩
    have b : On g (k+d) (g (k+d)) := ⟨le_rfl,full (k+d) (by omega)⟩
    have c : On g (k+2*d) (g (k+2*d)) := ⟨le_rfl,full (k+2*d) ku⟩
    exact (Nat.not_lt_of_ge sm) (pos_sign no lk ku a b c large)
  induction j, ij using Nat.le_induction with
  | base => exact next i li ju bad
  | succ j ij ih =>
    apply next (j+1) (by omega) ju
    rw [show j+1+2*d=j+2*d+1 by omega,show j+1+d=j+d+1 by omega]
    exact (ih (by omega)).le

end Extremal.Projection

/-!
# A268084. Commutation of discrete slopes and sums over intervals

The operator box n sums n translates. Smoothing by two copies gives
unnormalized triangular weights. Applying box m twice to the second
difference at stride d yields the same result as applying box d twice
at stride m. Thus two opposite strict signs are impossible on the
supports of these two triangular kernels.
-/

namespace Extremal.Projection

def diff (f : ℕ → ℤ) (d i : ℕ) : ℤ := f (i+d) - f i

def box (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, i => box f n i + f (i+n)

theorem box_concat (f : ℕ → ℤ) (m n i : ℕ) :
    box f (m+n) i = box f m i + box f n (i+m) := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    rw [Nat.add_succ,box,box,ih,←Nat.add_assoc i m n]
    omega

theorem diff_box (f : ℕ → ℤ) (d m : ℕ) :
    diff (box f m) d = box (diff f d) m := by
  funext i
  unfold diff
  induction m with
  | zero => simp [box]
  | succ m ih =>
    rw [box,box,box,show i+d+m=i+m+d by omega]
    omega

/-- Sum of m differences at stride d equals sum of d differences at stride m. -/
theorem swap_box (f : ℕ → ℤ) (d m : ℕ) :
    box (diff f d) m = box (diff f m) d := by
  rw [←diff_box,←diff_box]
  funext i
  unfold diff
  have h := box_concat f d m i
  rw [Nat.add_comm d m,box_concat] at h
  omega

theorem swap_diff (f : ℕ → ℤ) (d m : ℕ) :
    diff (diff f d) m = diff (diff f m) d := by
  funext i
  unfold diff
  rw [show i+m+d=i+d+m by omega]
  omega

theorem triangular_commute (f : ℕ → ℤ) (d m : ℕ) :
    box (box (diff (diff f d) d) m) m =
      box (box (diff (diff f m) m) d) d := by
  rw [swap_box (diff f d) d m,swap_diff f d m,←diff_box,
    swap_box (box (diff f m) d) d m,diff_box]

theorem box_monotone {f h : ℕ → ℤ} {m j : ℕ} (hm : 0 < m)
    (lt : ∀ k, j ≤ k → k < j+m → f k < h k) : box f m j < box h m j := by
  induction m with
  | zero => omega
  | succ m ih =>
    have last := lt (j+m) (by omega) (by omega)
    rw [box,box]
    by_cases pos : 0 < m
    · have := ih pos (fun i l u => lt i l (by omega))
      omega
    · rw [show m=0 by omega,box,box]
      rw [show m=0 by omega] at last
      omega

theorem triangle_monotone {f h : ℕ → ℤ} {m j : ℕ} (hm : 0 < m)
    (lt : ∀ k, j ≤ k → k+2 ≤ j+2*m → f k < h k) :
    box (box f m) m j < box (box h m) m j := by
  apply box_monotone hm
  intro i lo hi
  apply box_monotone hm
  exact fun k kl ku => lt k (by omega) (by omega)

theorem zero_box (m : ℕ) : box (fun _ => 0) m = fun _ => 0 := by
  funext j
  induction m with
  | zero => rfl
  | succ m ih => rw [box,ih,add_zero]

theorem incompatible {g : ℕ → ℕ} {m d j : ℕ} (hm : 0 < m) (hd : 0 < d)
    (positive : ∀ k, j ≤ k → k+2 ≤ j+2*d → 2*g (k+m) < g k + g (k+2*m))
    (negative : ∀ k, j ≤ k → k+2 ≤ j+2*m → g k + g (k+2*d) < 2*g (k+d)) :
    False := by
  let f : ℕ → ℤ := fun k => g k
  have pos : box (box (fun _ => 0) d) d j <
      box (box (diff (diff f m) m) d) d j := by
    apply triangle_monotone hd
    intro k l u
    have := positive k l u
    unfold diff f
    rw [show k+m+m=k+2*m by omega]
    omega
  have neg : box (box (diff (diff f d) d) m) m j <
      box (box (fun _ => 0) m) m j := by
    apply triangle_monotone hm
    intro k l u
    have := negative k l u
    unfold diff f
    rw [show k+d+d=k+2*d by omega]
    omega
  rw [zero_box,zero_box] at pos
  rw [zero_box,zero_box,triangular_commute] at neg
  exact (not_lt_of_ge pos.le) neg

end Extremal.Projection

/-!
# A268084. Triangular averaging with missing midpoint inequalities

This file proves the averaging bound using scores rather than constructing
a perfect matching. In each parity class of a row there are two lists of
scores. Each individual entry of either list has at least half of the other
list as valid partners. For an entry attaining the minimum of one list,
this bounds at least half of the opposite scores. Doing this in both
directions and adding proves the desired inequality for the two sums.

All arithmetic uses integers. The triangular weights are unnormalized.
-/

namespace Extremal.Projection

open Finset

/-- The two lower bounds a and b control the mean whenever a holds
everywhere and b holds on at least half of the indices. -/
theorem two_floors {S T : Finset ℕ} {a b : ℤ} {f : ℕ → ℤ}
    (sub : T ⊆ S) (many : S.card ≤ 2*T.card)
    (flo : ∀ i ∈ S, a ≤ f i) (hi : ∀ i ∈ T, b ≤ f i) :
    (S.card : ℤ) * (a+b) ≤ 2 * ∑ i ∈ S, f i := by
  rw [mul_add]
  by_cases low : b ≤ a
  · have bound : (∑ _i ∈ S, a) ≤ ∑ i ∈ S, f i := sum_le_sum flo
    rw [sum_const,nsmul_eq_mul] at bound
    have := mul_le_mul_of_nonneg_left low (show (0:ℤ) ≤ S.card by omega)
    omega
  have bound : (∑ _i ∈ T, (b-a)) ≤ ∑ i ∈ S, (f i - a) := by
    calc
      (∑ _i ∈ T, (b-a)) ≤ ∑ i ∈ T, (f i - a) := sum_le_sum fun i h => by have := hi i h; omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i h _ => sub_nonneg.mpr (flo i h))
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at bound
  have scale := mul_le_mul_of_nonneg_right
    (show (S.card : ℤ) ≤ 2*T.card by omega) (show 0 ≤ b-a by omega)
  rw [mul_assoc,mul_sub (S.card : ℤ)] at scale
  omega

/-- If the sum of scores is bounded below on a dense bipartite graph,
the same bound holds on average over the two lists of vertices. -/
theorem score_bound (S : Finset ℕ) (f h : ℕ → ℤ) (P : ℕ → ℕ → Prop)
    [DecidableRel P] (t : ℤ)
    (rows : ∀ i ∈ S, S.card ≤ 2*(S.filter (P i)).card)
    (cols : ∀ j ∈ S, S.card ≤ 2*(S.filter fun i => P i j).card)
    (edge : ∀ i ∈ S, ∀ j ∈ S, P i j → t ≤ f i + h j) :
    (S.card : ℤ)*t ≤ (∑ i ∈ S, f i) + (∑ j ∈ S, h j) := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨i,hi,fi⟩ := S.exists_min_image f ne
  obtain ⟨j,hj,hj'⟩ := S.exists_min_image h ne
  have left : (S.card : ℤ) * (f i + (t-h j)) ≤ 2*∑ k ∈ S, f k := by
    apply two_floors (filter_subset _ _) (cols j hj) fi
    intro k hk
    obtain ⟨kS,p⟩ := mem_filter.mp hk
    have := edge k kS j hj p
    omega
  have right : (S.card : ℤ) * (h j + (t-f i)) ≤ 2*∑ k ∈ S, h k := by
    apply two_floors (filter_subset _ _) (rows i hi) hj'
    intro k hk
    obtain ⟨kS,p⟩ := mem_filter.mp hk
    have := edge i hi k kS p
    omega
  rw [mul_add,mul_sub] at left right
  omega

/-- An injective map into the exceptional widths rules out at most
as many indices as the number of exceptions. -/
theorem exception_card {S B : Finset ℕ} {p : ℕ → ℕ}
    (inj : ∀ i ∈ S, ∀ j ∈ S, p i = p j → i=j) :
    (S.filter fun i => p i ∈ B).card ≤ B.card := by
  let E := S.filter fun i => p i ∈ B
  have sub : E.image p ⊆ B := by
    intro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have mono : Set.InjOn p E := by
    intro i hi j hj eq
    exact inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 eq
  exact (card_image_of_injOn mono).symm.le.trans (card_le_card sub)

theorem dense_pair {S B : Finset ℕ} {m : ℕ}
    (small : 10*B.card ≤ m) (large : m/2 ≤ S.card)
    (p q : ℕ → ℕ)
    (ip : ∀ i ∈ S, ∀ j ∈ S, p i = p j → i=j)
    (iq : ∀ i ∈ S, ∀ j ∈ S, q i = q j → i=j) :
    S.card ≤ 2*(S.filter fun i => p i ∉ B ∧ q i ∉ B).card := by
  let I := S.filter fun i => p i ∈ B
  let J := S.filter fun i => q i ∈ B
  let C := S.filter fun i => p i ∉ B ∧ q i ∉ B
  have li : I.card ≤ B.card := exception_card ip
  have lj : J.card ≤ B.card := exception_card iq
  have cover : S ⊆ C ∪ (I ∪ J) := by
    intro i h
    by_cases first : p i ∈ B
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr ⟨h,first⟩))))
    by_cases second : q i ∈ B
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_filter.mpr ⟨h,second⟩))))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,first,second⟩))
  have := card_le_card cover
  have := card_union_le I J
  have := card_union_le C (I ∪ J)
  change S.card ≤ 2*C.card
  omega

/-- Splitting just one index in the triangular weights into parity classes
keeps at least floor(m/2) choices in either class. -/
theorem parity_mass (m r : ℕ) (hr : r ≤ 1) :
    m/2 ≤ ((range m).filter fun i => i%2=r).card := by
  let p (i : ℕ) := 2*i+r
  have inj : Function.Injective p := by intro i j; unfold p; omega
  have sub : (range (m/2)).image p ⊆ (range m).filter fun i => i%2=r := by
    intro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold p; omega),by unfold p; omega⟩
  have := card_le_card sub
  rwa [card_image_of_injective _ inj,card_range] at this

/-- Left and right radii m+1+t+i and 3m+1+t+j.
The smaller midpoint test uses half their difference, the larger half
their sum. -/
def inner (m i j : ℕ) := (2*m+j-i)/2

def outer (m t i j : ℕ) := (4*m+2+2*t+i+j)/2

theorem row_parity {m t r : ℕ} {B : Finset ℕ}
    (hr : r ≤ 1) (small : 10*B.card ≤ m)
    (f h : ℕ → ℤ) (v : ℤ)
    (edge : ∀ i j, i < m → j < m → i%2=j%2 →
      inner m i j ∉ B → outer m t i j ∉ B → v ≤ f i + h j) :
    let S := (range m).filter fun i => i%2=r
    (S.card : ℤ)*v ≤ (∑ i ∈ S, f i) + (∑ j ∈ S, h j) := by
  intro S
  have bound (i : ℕ) (hi : i ∈ S) : i < m ∧ i%2=r :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have large : m/2 ≤ S.card := parity_mass m r hr
  apply score_bound S f h (fun i j => inner m i j ∉ B ∧ outer m t i j ∉ B) v
  · intro i hi
    have := bound i hi
    apply dense_pair small large (inner m i) (outer m t i)
    all_goals
      intro a ha b hb eq
      have := bound a ha
      have := bound b hb
      first | unfold inner at eq | unfold outer at eq
      omega
  · intro j hj
    have := bound j hj
    apply dense_pair small large (fun i => inner m i j) (fun i => outer m t i j)
    all_goals
      intro a ha b hb eq
      have := bound a ha
      have := bound b hb
      first | unfold inner at eq | unfold outer at eq
      omega
  · rintro i hi j hj ⟨p,q⟩
    exact edge i j (bound i hi).1 (bound j hj).1
      ((bound i hi).2.trans (bound j hj).2.symm) p q

theorem row_avg {m t : ℕ} {B : Finset ℕ} (small : 10*B.card ≤ m)
    (f h : ℕ → ℤ) (v : ℤ)
    (edge : ∀ i j, i < m → j < m → i%2=j%2 →
      inner m i j ∉ B → outer m t i j ∉ B → v ≤ f i + h j) :
    (m : ℤ)*v ≤ (∑ i ∈ range m, f i) + (∑ j ∈ range m, h j) := by
  let S (r : ℕ) := (range m).filter fun i => i%2=r
  have sub (r : ℕ) (hr : r ≤ 1) :
      (∑ _i ∈ S r, v) ≤ ∑ i ∈ S r, (f i + h i) := by
    rw [sum_const,nsmul_eq_mul,sum_add_distrib]
    exact row_parity hr small f h v edge
  have part (p : ℕ → ℤ) :
      (∑ i ∈ S 0, p i) + (∑ i ∈ S 1, p i) = ∑ i ∈ range m, p i := by
    have e : S 1 = (range m).filter fun i => ¬ i%2=0 := by
      ext i; simp only [S,mem_filter,show i%2=1 ↔ ¬ i%2=0 by omega]
    rw [e]
    exact sum_filter_add_sum_filter_not _ _ _
  have le := add_le_add (sub 0 (by decide)) (sub 1 (by decide))
  rw [part (fun _ => v),part (fun i => f i+h i),sum_const,nsmul_eq_mul,card_range,
      sum_add_distrib] at le
  exact le

/-- A triangular sum centred at z, with integer mass m². -/
def tent (f : ℕ → ℤ) (m z : ℕ) : ℤ := box (box f m) m (z+1-m)

theorem box_as_sum (f : ℕ → ℤ) (m i : ℕ) :
    box f m i = ∑ k ∈ range m, f (i+k) := by
  induction m with
  | zero => simp [box]
  | succ m ih => rw [box,ih,sum_range_succ]

theorem tent_as_sum (f : ℕ → ℤ) (m z : ℕ) :
    tent f m z = ∑ i ∈ range m, ∑ j ∈ range m, f (z+1-m+i+j) := by
  simp only [tent,box_as_sum]

theorem tent_reflect (f : ℕ → ℤ) {m z : ℕ} (hz : m ≤ z+1) :
    tent f m z = ∑ i ∈ range m, ∑ j ∈ range m, f (z+m-1-i-j) := by
  rw [tent_as_sum]
  rw [← sum_range_reflect (fun i => ∑ j ∈ range m, f (z+1-m+i+j)) m]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← sum_range_reflect (fun j => f (z+1-m+(m-1-i)+j)) m]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  congr 1
  omega

def score (f : ℕ → ℤ) (z e : ℕ) : ℤ := f (z-e)+f (z+e)

theorem score_sum (f : ℕ → ℤ) {m z s : ℕ} (hm : 0 < m)
    (hz : s+m ≤ z) (hs : m ≤ s) :
    (∑ t ∈ range m, ∑ i ∈ range m, score f z (s+1-m+t+i)) =
      tent f m (z-s) + tent f m (z+s) := by
  rw [tent_reflect f (m:=m) (z:=z-s) (by omega),tent_as_sum]
  simp only [score,sum_add_distrib]
  congr 1
  all_goals
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1
    omega

theorem pair_edge {f : ℕ → ℤ} {m z : ℕ} {v : ℤ} {B : Finset ℕ}
    (hz : 5*m ≤ z)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+5*m → i+d ≤ z+5*m →
      2*f i ≤ f (i-d)+f (i+d))
    (at_z : ∀ d, 0 < d → d ≤ 4*m → d ∉ B → 2*v ≤ f (z-d)+f (z+d))
    {t i j : ℕ} (ht : t < m) (hi : i < m) (hj : j < m)
    (par : i%2=j%2) (a : inner m i j ∉ B) (b : outer m t i j ∉ B) :
    4*v ≤ score f z (m+1+t+i) + score f z (3*m+1+t+j) := by
  let p := inner m i j
  let q := outer m t i j
  have key : 0 < p ∧ 0 < q ∧ p+q = 3*m+1+t+j ∧ q = m+1+t+i+p := by
    unfold p q inner outer
    omega
  have h := at_z p (by omega) (by omega) a
  have l := mid (z-p) q (by omega) (by omega) b (by omega) (by omega)
  have r := mid (z+p) q (by omega) (by omega) b (by omega) (by omega)
  rw [show z-p-q=z-(3*m+1+t+j) by omega, show z-p+q=z+(m+1+t+i) by omega] at l
  rw [show z+p-q=z-(m+1+t+i) by omega, show z+p+q=z+(3*m+1+t+j) by omega] at r
  unfold score
  omega

/-- The four smoothed heights control the value at the centre, even if
one in ten widths is unavailable among the first m tests and those same
exceptions are also allowed for larger tests. -/
theorem average_upper {f : ℕ → ℤ} {m z : ℕ} {v : ℤ} {B : Finset ℕ}
    (hm : 0 < m) (hz : 5*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+5*m → i+d ≤ z+5*m →
      2*f i ≤ f (i-d)+f (i+d))
    (at_z : ∀ d, 0 < d → d ≤ 4*m → d ∉ B → 2*v ≤ f (z-d)+f (z+d)) :
    (m:ℤ)*(m:ℤ)*(4*v) ≤ tent f m (z-4*m) + tent f m (z-2*m) +
      tent f m (z+2*m) + tent f m (z+4*m) := by
  have row (t : ℕ) (ht : t ∈ range m) :
      (m:ℤ)*(4*v) ≤ (∑ i ∈ range m, score f z (m+1+t+i)) +
        (∑ i ∈ range m, score f z (3*m+1+t+i)) := by
    apply row_avg (t:=t) small
    intro i j hi hj par a b
    exact pair_edge hz mid at_z (mem_range.mp ht) hi hj par a b
  have allRows := sum_le_sum row
  rw [sum_const,card_range,nsmul_eq_mul,←mul_assoc,sum_add_distrib] at allRows
  have l := score_sum f hm (s:=2*m) (z:=z) (by omega) (by omega)
  have r := score_sum f hm (s:=4*m) (z:=z) (by omega) (by omega)
  rw [show 2*m+1-m=m+1 by omega] at l
  rw [show 4*m+1-m=3*m+1 by omega] at r
  rw [l,r] at allRows
  omega

/-- Choose one midpoint width avoiding three exceptional sets. -/
theorem good_shift {B : Finset ℕ} {m e : ℕ} (hm : 0 < m)
    (small : 10*B.card ≤ m) (em : m ≤ e) :
    ∃ b, 1 ≤ b ∧ b ≤ m ∧ b ∉ B ∧ e-b ∉ B ∧ e+b ∉ B := by
  let S := Icc 1 m
  let X := S.filter fun i => i ∈ B
  let Y := S.filter fun i => e-i ∈ B
  let Z := S.filter fun i => e+i ∈ B
  have size : S.card = m := by unfold S; rw [Nat.card_Icc]; omega
  have x : X.card ≤ B.card := exception_card (p:=fun i => i) (by intros; assumption)
  have y : Y.card ≤ B.card := by
    apply exception_card (p:=fun i => e-i)
    intro i hi j hj eq
    have := (mem_Icc.mp hi).2
    have := (mem_Icc.mp hj).2
    omega
  have z : Z.card ≤ B.card := exception_card (p:=fun i => e+i) (by intros; omega)
  have exists_b : ∃ b ∈ S, b ∉ X ∪ (Y ∪ Z) := by
    by_contra! none
    have := card_le_card (show S ⊆ X ∪ (Y ∪ Z) from fun i hi => none i hi)
    have := card_union_le X (Y ∪ Z)
    have := card_union_le Y Z
    omega
  obtain ⟨b,hb,clean⟩ := exists_b
  simp only [mem_union,X,Y,Z,mem_filter,hb,true_and,not_or] at clean
  exact ⟨b,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2,clean⟩

theorem box_bound_two {f : ℕ → ℤ} {m j : ℕ} {u : ℤ}
    (bound : ∀ k, j ≤ k → k < j+m → 2*f k ≤ u) :
    2*box f m j ≤ (m : ℤ)*u := by
  induction m with
  | zero => simp [box]
  | succ m ih =>
    have init := ih fun k lo hi => bound k lo (by omega)
    have last := bound (j+m) (by omega) (by omega)
    rw [box,mul_add,Nat.cast_succ,add_mul,one_mul]; omega

theorem tent_bound_two {f : ℕ → ℤ} {m z : ℕ} {u : ℤ} (hz : m ≤ z+1)
    (bound : ∀ i, z ≤ i+m → i ≤ z+m → 2*f i ≤ u) :
    2*tent f m z ≤ (m : ℤ)*(m : ℤ)*u := by
  unfold tent
  rw [mul_assoc (m : ℤ) (m : ℤ)]
  apply box_bound_two
  intro j lo hi
  apply box_bound_two
  intro i l h
  exact bound i (by omega) (by omega)

/-- A given height at z controls a smoothed value to its left, using
an upper bound on reference values between 16m and 24m to the left. -/
theorem average_lower {f : ℕ → ℤ} {m z : ℕ} {u v : ℤ} {B : Finset ℕ}
    (hm : 0 < m) (hz : 24*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+24*m → i+d ≤ z →
      2*f i ≤ f (i-d)+f (i+d))
    (end_z : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B → 2*f (z-d) ≤ f (z-2*d)+v)
    (bound : ∀ i, z ≤ i+24*m → i+16*m ≤ z → f i ≤ u) :
    2*tent f m (z-10*m) ≤ (m:ℤ)*(m:ℤ)*(v+u) := by
  apply tent_bound_two (by omega)
  intro i lo hi
  let e := z-i
  have size : 9*m ≤ e ∧ e ≤ 11*m := by unfold e; omega
  obtain ⟨b,hb,le,g,l,r⟩ := good_shift hm small (show m ≤ e by omega)
  have centre := mid i b hb (by omega) g (by omega) (by omega)
  have left := end_z (e+b) (by omega) (by omega) r
  have right := end_z (e-b) (by omega) (by omega) l
  have vl := bound (z-2*(e+b)) (by omega) (by omega)
  have vr := bound (z-2*(e-b)) (by omega) (by omega)
  rw [show z-(e+b)=i-b by unfold e; omega] at left
  rw [show z-(e-b)=i+b by unfold e; omega] at right
  omega

/-- The same argument with the reference values in the opposite order. -/
theorem average_lower_rev {f : ℕ → ℤ} {m z : ℕ} {u v : ℤ} {B : Finset ℕ}
    (hm : 0 < m) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i → i+d ≤ z+24*m →
      2*f i ≤ f (i-d)+f (i+d))
    (end_z : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B → 2*f (z+d) ≤ f (z+2*d)+v)
    (bound : ∀ i, z+16*m ≤ i → i ≤ z+24*m → f i ≤ u) :
    2*tent f m (z+10*m) ≤ (m:ℤ)*(m:ℤ)*(v+u) := by
  apply tent_bound_two (by omega)
  intro i lo hi
  let e := i-z
  have size : 9*m ≤ e ∧ e ≤ 11*m := by unfold e; omega
  obtain ⟨b,hb,le,g,l,r⟩ := good_shift hm small (show m ≤ e by omega)
  have centre := mid i b hb (by omega) g (by omega) (by omega)
  have left := end_z (e-b) (by omega) (by omega) l
  have right := end_z (e+b) (by omega) (by omega) r
  have vl := bound (z+2*(e-b)) (by omega) (by omega)
  have vr := bound (z+2*(e+b)) (by omega) (by omega)
  rw [show z+(e-b)=i-b by unfold e; omega] at left
  rw [show z+(e+b)=i+b by unfold e; omega] at right
  omega

end Extremal.Projection

/-! ## Secants, descent and counting -/

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- A slope is measured here by prefix length divided by projected letter count.
It is one plus the slope in letter-count coordinates. -/
structure Band where
  lo : ℚ
  hi : ℚ

def Band.accept (B : Band) (d e : ℕ) : Prop :=
  B.lo*d ≤ e ∧ (e : ℚ) ≤ B.hi*d

theorem Band.half {B : Band} {d e : ℕ} (cov : B.accept (2*d) (2*e)) :
    B.accept d e := by
  unfold Band.accept at *
  simp only [two_mul,Nat.cast_add,mul_add] at cov
  constructor <;> linarith [cov.1, cov.2]

theorem Band.middle {B : Band} {a b c d : ℕ}
    (left : B.accept (2*d) (a+b)) (right : B.accept (2*d) (b+c))
    (ord : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    B.accept d b := by
  apply Band.half
  unfold Band.accept at *
  rcases ord with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨left.1.trans (Nat.cast_le.mpr (by omega)), (Nat.cast_le.mpr (by omega)).trans right.2⟩
  · exact ⟨right.1.trans (Nat.cast_le.mpr (by omega)), (Nat.cast_le.mpr (by omega)).trans left.2⟩

/-- A band covers every secant of width d in columns L through U-1. -/
def Covers (g : ℕ → ℕ) (B : Band) (L U d : ℕ) : Prop :=
  ∀ i u v, L ≤ i → i+d < U → On g i u → On g (i+d) v → B.accept d (v-u)

def Captured (g : ℕ → ℕ) (B : Band) (L U d : ℕ) : Prop :=
  ∃ j u v z, L ≤ j ∧ j+2*d < U ∧ On g j u ∧ On g (j+d) v ∧
    On g (j+2*d) z ∧ u+z=2*v ∧ B.accept d (v-u)

theorem capture {g : ℕ → ℕ} {B : Band} {L U d : ℕ}
    (cov : Covers g B L U (2*d)) (hit : Hit g L U d) : Captured g B L U d := by
  obtain ⟨j,u,v,z,left,right,hu,hv,hz,eq⟩ := hit
  have c := cov _ _ _ left right hu hz
  rw [show z-u=2*(v-u) by omega] at c
  exact ⟨j,u,v,z,left,right,hu,hv,hz,eq,Band.half c⟩

theorem ordered {g : ℕ → ℕ} {U x y i j : ℕ}
    (full : ∀ k, k < U → g k < g (k+1))
    (hi : On g i x) (hj : On g j y) (lt : i < j) (hjU : j < U) :
    x < y := by
  have aux (k : ℕ) (a : i+1 ≤ k) (b : k < U) : g (i+1) ≤ g k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : i+1 = k+1
      · rw [h]
      have := ih (by omega) (by omega)
      have := full k (by omega)
      omega
  exact lt_of_lt_of_le hi.2 ((aux j lt hjU).trans hj.1)

/-- The orientation condition only concerns first positions. No assumption
on signs for arbitrary choices of endpoints is needed here. -/
def Turns (g : ℕ → ℕ) (L U d r : ℕ) : Prop :=
  (∀ j, L+r ≤ j → j+2*d+r < U → 2*g (j+d+1) ≤ g (j+1)+g (j+2*d+1)) ∨
  (∀ j, L+r ≤ j → j+2*d+r < U → g j+g (j+2*d) ≤ 2*g (j+d))

theorem halve {g : ℕ → ℕ} {B : Band} {L U d r : ℕ}
    (full : ∀ k, k < U → g k < g (k+1)) (hd : 0 < d)
    (cov : Covers g B L U (2*d)) (no : ¬ Hit g L U d) (turns : Turns g L U d r) :
    Covers g B (L+(d+r)) (U-(d+r)) d := by
  intro i u v li iu hu hv
  let j := i-d
  have ej : j+d=i := by unfold j; omega
  let w := g j
  let z := g (i+2*d)
  have hw : On g j w := ⟨le_rfl,full j (by omega)⟩
  have hz : On g (i+2*d) z := ⟨le_rfl,full _ (by omega)⟩
  have hu' : On g (j+d) u := by rw [ej]; exact hu
  have hv' : On g (j+2*d) v := by rw [show j+2*d=i+d by omega]; exact hv
  have a := ordered full hw hu (by omega) (by omega)
  have b := ordered full hu hv (by omega) (by omega)
  have c := ordered full hv hz (by omega) (by omega)
  have left := cov j w v (by omega) (by omega) hw hv'
  have right := cov i u z (by omega) (by omega) hu hz
  rw [show v-w=(u-w)+(v-u) by omega] at left
  rw [show z-u=(v-u)+(z-v) by omega] at right
  apply Band.middle left right
  rcases turns with up|down
  · have := pos_sign no (by omega : L ≤ j) (by omega) hw hu' hv' (up _ (by omega) (by omega))
    have := pos_sign no (by omega : L ≤ i) (by omega) hu hv hz (up _ (by omega) (by omega))
    omega
  · have := neg_sign no (by omega : L ≤ j) (by omega) hw hu' hv' (down _ (by omega) (by omega))
    have := neg_sign no (by omega : L ≤ i) (by omega) hu hv hz (down _ (by omega) (by omega))
    omega

end Extremal.Projection

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- A single stride gives a strict orientation over the range.
The signs here use the *lower* endpoints of the columns. -/
def Curve (g : ℕ → ℕ) (m L U : ℕ) : Prop :=
  (∀ i, L ≤ i → i+2*m ≤ U → 2*g (i+m) < g i+g (i+2*m)) ∨
  (∀ i, L ≤ i → i+2*m ≤ U → g i+g (i+2*m) < 2*g (i+m))

theorem Curve.restrict {g : ℕ → ℕ} {m L U L' U' : ℕ} (h : Curve g m L U)
    (l : L ≤ L') (u : U' ≤ U) : Curve g m L' U' := by
  rcases h with h|h
  · exact .inl fun i p q => h i (by omega) (by omega)
  · exact .inr fun i p q => h i (by omega) (by omega)

/-- If a width is missing, its orientation agrees with that at stride m
away from the ends. The sign at the upper endpoints in the increasing
case is the one needed to handle all choices of prefix positions. -/
theorem inherit_curve {g : ℕ → ℕ} {m d L U : ℕ}
    (full : ∀ k, k < U → g k < g (k+1))
    (hm : 0 < m) (hd : 0 < d) (h : Curve g m L U) (no : ¬Hit g L U d) :
    Turns g L U d (2*m+1) := by
  rcases h with pos|neg
  · left
    intro j lo hi
    by_contra! bad
    have bad' : g (j+1) + g (j+1+2*d) ≤ 2*g (j+1+d) := by
      rw [show j+1+2*d=j+2*d+1 by omega, show j+1+d=j+d+1 by omega]
      omega
    apply incompatible (j:=j+2) hm hd
    · intro k a b
      exact pos k (by omega) (by omega)
    · intro k a b
      have p := no_valley full no (i:=j+1) (j:=k-1) (by omega) (by omega) (by omega) bad'
      rw [show k-1+1=k by omega,show k-1+2*d+1=k+2*d by omega,show k-1+d+1=k+d by omega] at p
      exact p
  · right
    intro j lo hi
    by_contra! bad
    apply incompatible (j:=j-2*m) hd hm
    · intro k a b
      by_contra! wrong
      have p := no_valley full no (i:=k) (j:=j-1) (by omega) (by omega) (by omega) wrong
      rw [show j-1+1=j by omega,show j-1+2*d+1=j+2*d by omega,show j-1+d+1=j+d by omega] at p
      omega
    · intro k a b
      exact neg k (by omega) (by omega)

def trim (m d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2^(j+1)*d + (2*m+1) + trim m d j

theorem trim_eq (m d j : ℕ) :
    trim m d j + 2*d = 2*(2^j*d) + j*(2*m+1) := by
  induction j with
  | zero => simp [trim]
  | succ j ih =>
    rw [trim,pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc 2 (2^j) d,Nat.succ_mul j (2*m+1)]
    omega

theorem Hit.extend {g : ℕ → ℕ} {L U L' U' d : ℕ} (h : Hit g L U d)
    (ll : L' ≤ L) (uu : U ≤ U') : Hit g L' U' d := by
  obtain ⟨i,u,v,z,lo,hi,p⟩ := h
  exact ⟨i,u,v,z,by omega,by omega,p⟩

theorem Captured.extend {g : ℕ → ℕ} {B : Band} {L U L' U' d : ℕ}
    (h : Captured g B L U d) (ll : L' ≤ L) (uu : U ≤ U') : Captured g B L' U' d := by
  obtain ⟨i,u,v,z,lo,hi,p⟩ := h
  exact ⟨i,u,v,z,by omega,by omega,p⟩

/-- Dyadic descent. Each starting width with a witness well inside the
interval maps to a realized type in the prescribed band. -/
theorem descend {g : ℕ → ℕ} {m d L U : ℕ} {B : Band} (j : ℕ)
    (full : ∀ k, k < U → g k < g (k+1))
    (hm : 0 < m) (hd : 0 < d) (h : Curve g m L U)
    (cov : Covers g B L U (2*(2^j*d)))
    (hit : Hit g (L+trim m d j) (U-trim m d j) d) :
    ∃ i ≤ j, Captured g B L U (2^i*d) := by
  induction j generalizing L U with
  | zero =>
    simp only [pow_zero,one_mul,trim,Nat.add_zero,Nat.sub_zero] at cov hit ⊢
    exact ⟨0,le_rfl,by simpa only [pow_zero,one_mul] using capture cov hit⟩
  | succ j ih =>
    let s := 2^(j+1)*d
    by_cases hh : Hit g L U s
    · exact ⟨j+1,le_rfl,capture cov hh⟩
    have hs : 0 < s := Nat.mul_pos (Nat.pow_pos (by decide)) hd
    let a := s+(2*m+1)
    have small := halve full hs cov hh (inherit_curve full hm hs h hh)
    have eq : s=2*(2^j*d) := by
      unfold s
      rw [pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc]
    change Covers g B (L+a) (U-a) s at small
    rw [eq] at small
    have t : trim m d (j+1)=a+trim m d j := rfl
    rw [t,←Nat.add_assoc L a (trim m d j),←Nat.sub_sub] at hit
    obtain ⟨i,ii,seen⟩ := ih (L:=L+a) (U:=U-a) (fun k hk => full k (by omega))
      (h.restrict (by omega) (by omega)) small hit
    exact ⟨i,by omega,seen.extend (by omega) (by omega)⟩

end Extremal.Projection

/-!
# A268084. Counting separated centres and powers of two

A greedy packing retains centres whose radii add up to at least 1/201
of the number of input centres. If each retained centre certifies many
square types disjoint from those at every well-separated centre, this
gives a lower bound on the population of types. The final lemma bounds
the multiplicity of the map sending a width d to a type of width 2^j d.
-/

namespace Extremal.Projection

theorem pack (S : Finset ℕ) (r : ℕ → ℕ) (hr : ∀ x ∈ S, 0 < r x) :
    ∃ A : Finset ℕ, A ⊆ S ∧ S.card ≤ 201 * (∑ x ∈ A, r x) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        x+100*max (r x) (r y)<y ∨ y+100*max (r x) (r y)<x := by
  induction S using (measure (fun T : Finset ℕ => T.card)).wf.induction with
  | h S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,mx⟩ := Finset.exists_max_image S r hs
      let I := Finset.Icc (x-100*r x) (x+100*r x)
      let T := S \ I
      have sub : T ⊆ S := Finset.sdiff_subset
      have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have n : x ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hxI
      have small : T.card < S.card :=
        Finset.card_lt_card ⟨sub,fun h => n (h hx)⟩
      obtain ⟨A,a,b,c⟩ := ih T small (fun j hj => hr j (sub hj))
      have sep (y : ℕ) (hy : y ∈ A) :
          x+100*r x<y ∨ y+100*r x<x := by
        have h := (Finset.mem_sdiff.mp (a hy)).2
        rw [Finset.mem_Icc] at h
        omega
      refine ⟨insert x A,Finset.insert_subset hx (a.trans sub),?_,?_⟩
      · rw [Finset.sum_insert (fun h => n (a h))]
        have bound : I.card ≤ 201*r x := by
          have := hr x hx
          unfold I
          rw [Nat.card_Icc]
          omega
        have card : T.card+I.card = (S ∪ I).card := Finset.card_sdiff_add_card S I
        have := Finset.card_le_card (show S ⊆ S ∪ I from Finset.subset_union_left)
        omega
      intro y hy z hz ne
      rcases Finset.mem_insert.mp hy with rfl|u
      · rcases Finset.mem_insert.mp hz with eq|v
        · exact False.elim (ne eq.symm)
        rw [max_eq_left (mx z (sub (a v)))]
        exact sep z v
      rcases Finset.mem_insert.mp hz with rfl|v
      · rw [max_eq_right (mx y (sub (a u)))]
        exact (sep y u).symm
      exact c y u z v ne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅,by simp⟩

/-- A witness set may be chosen separately for each centre. Only sets
at sufficiently separated centres need to be disjoint. -/
theorem packing_bound {S : Finset ℕ} {r : ℕ → ℕ}
    {W : ℕ → Set (ℕ × ℕ)} {types : Set (ℕ × ℕ)} {c : ℕ}
    (fin : types.Finite) (hr : ∀ x ∈ S, 0 < r x)
    (sub : ∀ x ∈ S, W x ⊆ types)
    (mass : ∀ x ∈ S, r x ≤ c * (W x).ncard)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x+100*r x<y → x+100*r y<y → Disjoint (W x) (W y)) :
    S.card ≤ 201*c*types.ncard := by
  classical
  obtain ⟨A,hA,bound,far⟩ := pack S r hr
  let V := fun x => fin.toFinset.filter (fun i => i ∈ W x)
  have mem (x : ℕ) (hx : x ∈ S) (i : ℕ × ℕ) : i ∈ V x ↔ i ∈ W x := by
    rw [show V x = _ from rfl,Finset.mem_filter,Set.Finite.mem_toFinset]
    exact ⟨And.right, fun h => ⟨sub x hx h,h⟩⟩
  have dj : (A : Set ℕ).PairwiseDisjoint V := by
    intro x hx y hy ne
    have i := hA hx
    have j := hA hy
    have d : Disjoint (W x) (W y) := by
      rcases far x hx y hy ne with l|l
      · exact sep x i y j (by omega) (by omega)
      · exact (sep y j x i (by omega) (by omega)).symm
    exact Finset.disjoint_left.mpr fun {k} f g =>
      Set.disjoint_left.mp d ((mem x i k).mp f) ((mem y j k).mp g)
  have inc : (↑(A.biUnion V) : Set (ℕ × ℕ)) ⊆ types := by
    intro k hk
    obtain ⟨x,hx,f⟩ := Finset.mem_biUnion.mp hk
    exact sub x (hA hx) ((mem x (hA hx) k).mp f)
  have count := Set.ncard_le_ncard inc fin
  rw [Set.ncard_coe_finset,Finset.card_biUnion dj] at count
  rw [Nat.mul_assoc]
  refine bound.trans (Nat.mul_le_mul_left _ ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left c count)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have eq : (↑(V i) : Set (ℕ × ℕ)) = W i := Set.ext (mem i (hA hi))
  have h := mass i (hA hi)
  rw [←eq,Set.ncard_coe_finset] at h
  exact h

/-- Each type can represent at most fourteen widths when the number
of doublings is bounded by thirteen. -/
theorem scale_bound {P : Finset ℕ} {W : Set (ℕ × ℕ)} (fin : W.Finite)
    (hit : ∀ d ∈ P, ∃ w ∈ W, ∃ j : ℕ, j ≤ 13 ∧ w.2=2^j*d) :
    P.card ≤ 14 * W.ncard := by
  let J := (↑(Finset.range 14) : Set ℕ)
  let f := fun p : ℕ × (ℕ × ℕ) => p.2.2 / 2^p.1
  have jf : J.Finite := Finset.finite_toSet _
  have sub : (↑P : Set ℕ) ⊆ f '' (J ×ˢ W) := by
    intro d hd
    obtain ⟨w,hw,j,hj,eq⟩ := hit d hd
    refine ⟨(j,w),⟨Finset.mem_range.mpr (by omega : j < 14),hw⟩,?_⟩
    change w.2 / 2^j = d
    rw [eq,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have h := (Set.ncard_le_ncard sub ((jf.prod fin).image f)).trans
    (Set.ncard_image_le (jf.prod fin))
  rw [Set.ncard_coe_finset,Set.ncard_prod] at h
  simpa only [J,Set.ncard_coe_finset,Finset.card_range] using h

end Extremal.Projection

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- All hypotheses on the inverse of the prefix-count walk in one place. -/
structure Path (f g : ℕ → ℕ) (n : ℕ) : Prop where
  inc : ∀ i, i<n → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+1
  fin : ∀ j, j ≤ f n + 1 → g j ≤ n+1 ∧ g j + f n ≤ n+j
  adv : ∀ j k, j ≤ k → k ≤ f n + 1 → g j + (k-j) ≤ g k
  flat : ∀ j i, j ≤ f n → g j ≤ i → i < g (j+1) → f i = j

theorem Path.full {f g : ℕ → ℕ} {n : ℕ} (p : Path f g n) :
    ∀ k, k < f n+1 → g k < g (k+1) := by
  intro k hk
  have := p.adv k (k+1) (by omega) (by omega)
  omega

theorem Path.finite {f g : ℕ → ℕ} {n : ℕ} (p : Path f g n) :
    (steps f n).Finite := finite_steps p.inc _ (fun _ _ => Iff.rfl)

def bandTypes (f : ℕ → ℕ) (n : ℕ) (B : Band) :=
  {z ∈ steps f n | 0 < z.2 ∧ B.accept z.2 z.1}

theorem Captured.realize {f g : ℕ → ℕ} {n L U d : ℕ} {B : Band}
    (h : Captured g B L U d) (p : Path f g n) (hi : U ≤ f n+1) (hd : 0<d) :
    ∃ w ∈ bandTypes f n B, w.2=d := by
  obtain ⟨j,u,v,z,_,fit,a,b,c,eq,bd⟩ := h
  have s := steps_of_on p.fin p.adv p.flat hd (by omega : j+2*d ≤ f n) a b c eq
  exact ⟨(v-u,d),⟨s,hd,bd⟩,rfl⟩

theorem choose_depth {m R d : ℕ} (r : 131072 ≤ R) (cap : 262144*m ≤ 4*R)
    (sm : R ≤ 26214400*d) (lg : 262144*d ≤ 32*R) :
    ∃ j ≤ 13, 20*m ≤ 2*(2^j*d) ∧ trim m d j ≤ R := by
  by_cases l : 20*m ≤ 2*d
  · exact ⟨0,by decide,by simpa using l,by simp [trim]⟩
  by_cases u : 20*m ≤ 4096*d
  · have t := trim_eq m d 11
    rw [show (2:ℕ)^11=2048 by decide] at t
    refine ⟨11,by decide,?_,by omega⟩
    rw [show (2:ℕ)^11=2048 by decide]; omega
  have t := trim_eq m d 12
  rw [show (2:ℕ)^12=4096 by decide] at t
  refine ⟨12,by decide,?_,by omega⟩
  rw [show (2:ℕ)^12=4096 by decide]; omega

def Supply (g : ℕ → ℕ) (c R : ℕ) : Prop :=
  ∃ D : Finset ℕ, R ≤ 26214400*D.card ∧ ∀ d ∈ D, 0<d ∧ R ≤ 26214400*d ∧
    262144*d ≤ 32*R ∧ Hit g (c-8*R) (c+8*R) d

def LongBand (g : ℕ → ℕ) (B : Band) (c R m : ℕ) : Prop :=
  ∀ d, 20*m ≤ d → Covers g B (c-9*R) (c+9*R) d

theorem cell_mass {f g : ℕ → ℕ} {n m R c : ℕ} {B : Band} (p : Path f g n)
    (l : 9*R ≤ c) (u : c+9*R ≤ f n+1) (r : 131072 ≤ R)
    (hm : 0 < m) (cap : 262144*m ≤ 4*R) (curve : Curve g m (c-9*R) (c+9*R))
    (cov : LongBand g B c R m) (supply : Supply g c R) :
    R ≤ 367001600 * (bandTypes f n B).ncard := by
  obtain ⟨D,sz,hD⟩ := supply
  have key (d : ℕ) (hd : d ∈ D) :
      ∃ w ∈ bandTypes f n B, ∃ i : ℕ, i ≤ 13 ∧ w.2=2^i*d := by
    obtain ⟨pos,sm,lg,hit⟩ := hD d hd
    obtain ⟨j,jb,wide,cost⟩ := choose_depth r cap sm lg
    obtain ⟨i,ii,seen⟩ := descend j (fun k h => p.full k (by omega)) hm pos curve
      (cov _ wide) (hit.extend (by omega) (by omega))
    obtain ⟨w,hw,e⟩ := seen.realize p u (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
    exact ⟨w,hw,i,by omega,e⟩
  have fin : (bandTypes f n B).Finite := p.finite.subset fun _ h => h.1
  have := scale_bound fin key
  omega

end Extremal.Projection

/-! ## Compatible orientations on a range of scales -/

/-!
# A268084. Consistent signs throughout the interior of a column interval

A strict orientation at one spacing forces the same orientation for every
missing spacing away from the ends. The orientation then applies to
arbitrary choices of positions in three equally spaced columns.
-/

namespace Extremal.Projection

def signed (g : ℕ → ℕ) (b : Bool) (i : ℕ) : ℤ :=
  if b then (g i : ℤ) else -(g i : ℤ)

def Bends (g : ℕ → ℕ) (b : Bool) (d L U : ℕ) : Prop :=
  ∀ i, L ≤ i → i+2*d ≤ U → 2*signed g b (i+d) < signed g b i + signed g b (i+2*d)

theorem Bends.curve {g : ℕ → ℕ} {b : Bool} {d L U : ℕ} (h : Bends g b d L U) :
    Curve g d L U := by
  cases b
  · right
    intro i lo hi
    have := h i lo hi
    simp only [signed,Bool.false_eq_true,if_false] at this
    omega
  · left
    intro i lo hi
    have := h i lo hi
    simp only [signed,if_true] at this
    omega

theorem align {g : ℕ → ℕ} {b : Bool} {L U m d : ℕ}
    (full : ∀ k, k < U → g k < g (k+1)) (hm : 0 < m) (hd : 0 < d)
    (big : Bends g b m L U) (no : ¬Hit g L U d) :
    Bends g b d (L+2*m+1) (U-(2*m+1)) := by
  intro j lo hi
  cases b
  · simp only [signed,Bool.false_eq_true,if_false]
    by_contra! bad
    apply incompatible (g:=g) (j:=j-2*m) hd hm
    · intro k a c
      by_contra! wrong
      have p := no_valley full no (i:=k) (j:=j-1) (by omega) (by omega) (by omega) wrong
      rw [show j-1+1=j by omega,show j-1+2*d+1=j+2*d by omega,show j-1+d+1=j+d by omega] at p
      omega
    · intro k a c
      have := big k (by omega) (by omega)
      simp only [signed,Bool.false_eq_true,if_false] at this
      omega
  · simp only [signed,if_true]
    by_contra! bad
    apply incompatible (g:=g) (j:=j+1) hm hd
    · intro k a c
      have := big k (by omega) (by omega)
      simp only [signed,if_true] at this
      omega
    · intro k a c
      have down : g j + g (j+2*d) ≤ 2*g (j+d) := by omega
      have p := no_valley full no (i:=j) (j:=k-1) (by omega) (by omega) (by omega) down
      rw [show k-1+1=k by omega,show k-1+2*d+1=k+2*d by omega,show k-1+d+1=k+d by omega] at p
      exact p

theorem arbitrary {g : ℕ → ℕ} {b : Bool} {L U d i u v z : ℕ}
    (h : Bends g b d L U) (no : ¬Hit g L U d)
    (lo : L ≤ i) (hi : i+2*d < U)
    (hu : On g i u) (hv : On g (i+d) v) (hz : On g (i+2*d) z) :
    2*(if b then (v:ℤ) else -(v:ℤ)) <
      (if b then (u:ℤ) else -(u:ℤ)) + (if b then (z:ℤ) else -(z:ℤ)) := by
  cases b
  · have a := h i lo hi.le
    simp only [signed,Bool.false_eq_true,if_false] at a ⊢
    have := neg_sign no lo hi hu hv hz (by omega)
    omega
  · have a := h (i+1) (by omega) (by omega)
    simp only [signed,if_true] at a ⊢
    rw [show i+1+2*d=i+2*d+1 by omega,show i+1+d=i+d+1 by omega] at a
    have := pos_sign no lo hi hu hv hz (by omega)
    omega

end Extremal.Projection

/-!
# A268084. Initial long interval with a strict orientation

A missing stride admits at most one sign change, and that change must
be from positive to negative. Either the initial test interval already
has strict positive sign, or a second interval farther right has strict
negative sign. The retained interval leaves the required window margins.
-/

namespace Extremal.Projection

theorem seed {g : ℕ → ℕ} {U P m : ℕ}
    (full : ∀ i, i < U → g i < g (i+1))
    (hp : 262144 ≤ P) (big : 256*P ≤ U)
    (hm : 0 < m) (cap : 262144*m ≤ 2*P)
    (no : ¬ Hit g 0 U m) :
    ∃ (b : Bool) (t : ℕ), 8*P ≤ t ∧ t+9*P ≤ U ∧
      Bends g b m (t-8*P) (t+9*P) := by
  by_cases pos : ∀ i, i+2*m ≤ 18*P → 2*g (i+m) < g i + g (i+2*m)
  · refine ⟨true,8*P,by omega,by omega,?_⟩
    intro i _ hi
    have := pos i (by omega)
    simp only [signed,if_true]
    omega
  push Not at pos
  obtain ⟨i,fit,bad⟩ := pos
  refine ⟨false,40*P+2*m,by omega,by omega,?_⟩
  intro j lo hi
  have p := no_valley full no (i:=i) (j:=j-1) (by omega) (by omega) (by omega) bad
  rw [show j-1+1=j by omega,show j-1+2*m+1=j+2*m by omega,show j-1+m+1=j+m by omega] at p
  simp only [signed,Bool.false_eq_true,if_false]
  omega

end Extremal.Projection

/-!
# A268084. Choosing the projected scale at each centre

Choose the largest radius R whose window realizes projected widths with
a fixed positive density. The whole-word hypothesis bounds R from above.
All windows of radius at least twice R have sparse width sets. Removing
very small widths retains at least R / 26214400 widths. If no dense
window occurs, use the initial width-one witness instead.
-/

namespace Extremal.Projection

noncomputable def projWidths (g : ℕ → ℕ) (L U M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (32*M)).filter (fun d => Hit g L U d)

theorem mem_projWidths {g : ℕ → ℕ} {L U M d : ℕ} :
    d ∈ projWidths g L U M ↔ 0 < d ∧ d ≤ 32*M ∧ Hit g L U d := by
  classical
  unfold projWidths
  rw [Finset.mem_filter,Finset.mem_Icc,and_assoc]
  rfl

theorem projWidths_subset {g : ℕ → ℕ} {L U M L' U' M' : ℕ}
    (l : L' ≤ L) (u : U ≤ U') (m : M ≤ M') :
    projWidths g L U M ⊆ projWidths g L' U' M' := by
  intro d hd
  obtain ⟨pos,up,j,a,b,c,i,k,w⟩ := mem_projWidths.mp hd
  exact mem_projWidths.mpr ⟨pos,by omega,j,a,b,c,by omega,by omega,w⟩

theorem missing_choice {g : ℕ → ℕ} {L U M : ℕ} (pos : 0<M)
    (few : 10*(projWidths g L U M).card ≤ M) :
    ∃ m, M ≤ m ∧ m ≤ 2*M ∧ ¬ Hit g L U m := by
  by_contra! all
  have inc : Finset.Icc M (2*M) ⊆ projWidths g L U M := by
    intro d hd
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hd
    exact mem_projWidths.mpr ⟨by omega,by omega,all d a b⟩
  have := Finset.card_le_card inc
  rw [Nat.card_Icc] at this
  omega

theorem radius_mass {g : ℕ → ℕ} {L U R : ℕ} (hR : 0 < R)
    (dense : R ≤ 50*262144*(projWidths g L U (R/262144)).card) :
    ∃ D : Finset ℕ, R ≤ 26214400*D.card ∧
      ∀ d ∈ D, 0<d ∧ R ≤ 26214400*d ∧ 262144*d ≤ 32*R ∧ Hit g L U d := by
  let P := projWidths g L U (R/262144)
  let J := Finset.Icc 1 ((R-1)/26214400)
  refine ⟨P \ J,?_,?_⟩
  · have bound : J.card = (R-1)/26214400 := by
      unfold J
      rw [Nat.card_Icc]
      omega
    have card := Finset.card_sdiff_add_card P J
    have le := Finset.card_le_card (show P ⊆ P ∪ J from Finset.subset_union_left)
    change R ≤ 50*262144*P.card at dense
    omega
  intro d hd
  obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨a,b,q⟩ := mem_projWidths.mp h
  rw [Finset.mem_Icc] at k
  exact ⟨a,by omega,by omega,q⟩

theorem choose_radius {g : ℕ → ℕ} {P t U c : ℕ}
    (hp : 262144 ≤ P) (_lt : 8*P ≤ t) (rt : t+9*P ≤ U)
    (_lc : t ≤ c) (rc : c < t+P)
    (few : 100*262144*(projWidths g 0 U (P/262144)).card < P)
    (hit : Hit g (c-131072) (c+131072) 1) :
    ∃ R, 131072 ≤ R ∧ 2*R ≤ P ∧
      (∀ S, 2*R ≤ S → S ≤ P →
        10*(projWidths g (c-8*S) (c+8*S) (S/262144)).card ≤ S/262144) ∧
      (∃ D : Finset ℕ, R ≤ 26214400*D.card ∧
        ∀ d ∈ D, 0<d ∧ R ≤ 26214400*d ∧ 262144*d ≤ 32*R ∧ Hit g (c-8*R) (c+8*R) d) := by
  let count (S : ℕ) := (projWidths g (c-8*S) (c+8*S) (S/262144)).card
  let A := (Finset.Icc 262144 P).filter (fun S => S ≤ 50*262144*count S)
  have small (S : ℕ) (hS : 262144 ≤ S) (bound : S ≤ P) (no : S ∉ A) :
      10*(projWidths g (c-8*S) (c+8*S) (S/262144)).card ≤ S/262144 := by
    have h : ¬ S ≤ 50*262144*count S :=
      fun den => no (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS,bound⟩,den⟩)
    change 10*count S ≤ S/262144
    omega
  by_cases ha : A.Nonempty
  · let R := A.max' ha
    have hR : R ∈ A := Finset.max'_mem _ ha
    obtain ⟨i,dense⟩ := Finset.mem_filter.mp hR
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp i
    have ge : 262144 ≤ R := l
    have le : R ≤ P := u
    have inc : count R ≤ (projWidths g 0 U (P/262144)).card := by
      apply Finset.card_le_card
      exact projWidths_subset (by omega) (by omega) (by omega)
    refine ⟨R,by omega,by omega,?_,radius_mass (by omega) dense⟩
    intro S lo hi
    apply small S (by omega) hi
    intro h
    have : S ≤ R := Finset.le_max' A S h
    omega
  refine ⟨131072,le_rfl,by omega,?_,{1},by simp,?_⟩
  · intro S lo hi
    exact small S lo hi (fun h => ha ⟨S,h⟩)
  intro d hd
  have step := Finset.mem_singleton.mp hd
  subst d
  obtain ⟨j,a,b,z,hj,hk,w⟩ := hit
  have gap : 131072 ≤ 8*131072 := by decide
  exact ⟨by omega,by omega,by omega,j,a,b,z,
    (Nat.sub_le_sub_left gap c).trans hj,lt_of_lt_of_le hk (Nat.add_le_add_left gap c),w⟩

end Extremal.Projection

/-!
# A268084. Discarding centres with no short witness

If width one is missing around a centre c, consecutive column spacings
rise and then fall strictly. The central spacing is at least the distance
to the nearer edge. Each bad centre therefore contributes a large term
to a single telescoping sum, even when the search windows overlap.
-/

namespace Extremal.Projection

theorem large_spacing {g : ℕ → ℕ} {c s R U : ℕ}
    (fit : s+2 ≤ R) (left : R ≤ c) (right : c+R ≤ U)
    (full : ∀ k, k < U → g k < g (k+1))
    (no : ¬ Hit g (c-R) (c+R) 1) :
    s+1 ≤ g (c+1)-g c := by
  let a := c-s
  have ha : a+s=c := by unfold a; omega
  let b (i : ℕ) := g (a+i+1)-g (a+i)
  have fl (i : ℕ) (hi : i ≤ 2*s) : 1 ≤ b i := by
    have := full (a+i) (by omega)
    unfold b; omega
  have valley (i j : ℕ) (le : i ≤ j) (lt : j < 2*s)
      (low : b (i+1) ≤ b i) : b (j+1) < b j := by
    have mi := full (a+i) (by omega)
    have ni := full (a+i+1) (by omega)
    have mj := full (a+j) (by omega)
    have nj := full (a+j+1) (by omega)
    unfold b at low ⊢
    rw [←Nat.add_assoc a i 1] at low
    rw [←Nat.add_assoc a j 1]
    have bad : g (a+i) + g (a+i+2*1) ≤ 2*g (a+i+1) := by
      rw [show a+i+2*1=a+i+1+1 by omega]
      omega
    have drop : g (a+j)+g (a+j+1+1) < 2*g (a+j+1) := by
      rcases Nat.eq_or_lt_of_le le with rfl|less
      · have one : On g (a+i) (g (a+i)) := ⟨le_rfl,mi⟩
        have two : On g (a+i+1) (g (a+i+1)) := ⟨le_rfl,ni⟩
        have three : On g (a+i+2*1) (g (a+i+2*1)) :=
          ⟨le_rfl,full _ (by omega)⟩
        have d := neg_sign no (by omega : c-R ≤ a+i) (by omega) one two three bad
        rwa [show a+i+2*1=a+i+1+1 by omega] at d
      have d := no_valley (fun k h => full k (by omega)) no
        (by omega : c-R ≤ a+i) (by omega : a+i ≤ a+j-1) (by omega) bad
      rw [show a+j-1+2*1+1=a+j+1+1 by omega,show a+j-1+1=a+j by omega] at d
      exact d
    omega
  have central := cone b (2*s) 1 fl valley s (by omega)
  unfold b at central
  rw [ha] at central
  omega

theorem plentiful {g : ℕ → ℕ} {n t P U : ℕ}
    (hP : 262144 ≤ P) (lt : 8*P ≤ t) (rt : t+9*P ≤ U)
    (full : ∀ k, k < U → g k < g (k+1)) (cap : g U ≤ n+1) (hn : n ≤ 2048*P) :
    ∃ S : Finset ℕ, S ⊆ Finset.Ico t (t+P) ∧ P ≤ 2*S.card ∧
      ∀ c ∈ S, Hit g (c-131072) (c+131072) 1 := by
  classical
  let I := Finset.Ico t (t+P)
  let S := I.filter (fun c => Hit g (c-131072) (c+131072) 1)
  have sub : S ⊆ I := Finset.filter_subset _ _
  refine ⟨S,sub,?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  let bad := I \ S
  have row (i : ℕ) (hi : i ∈ bad) : 65536 ≤ g (i+1)-g i := by
    obtain ⟨h,m⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
    exact large_spacing (s:=65535) (R:=131072) (by omega) (by omega) (by omega)
      full (fun e => m (Finset.mem_filter.mpr ⟨h,e⟩))
  have inc : bad ⊆ Finset.range U := by
    intro x hx
    have := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).2
    exact Finset.mem_range.mpr (by omega)
  have tel (k : ℕ) (hk : k ≤ U) :
      (∑ i ∈ Finset.range k, (g (i+1)-g i)) ≤ g k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have := full k hk
      omega
  have total : (∑ _i ∈ bad, (65536:ℕ)) ≤ g U := by
    refine (Finset.sum_le_sum row).trans ?_
    refine le_trans ?_ (tel U le_rfl)
    exact Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at total
  have count : bad.card + S.card = P := by
    rw [show bad.card+S.card=I.card from Finset.card_sdiff_add_card_eq_card sub]
    unfold I
    rw [Nat.card_Ico]
    omega
  omega

end Extremal.Projection

namespace Extremal.Projection

theorem Bends.restrict {g : ℕ → ℕ} {b : Bool} {m L U l u : ℕ}
    (h : Bends g b m L U) (low : L ≤ l) (high : u ≤ U) : Bends g b m l u :=
  fun i h1 h2 => h i (by omega) (by omega)

/-- One smoothing stride at scale S, with consistent midpoint inequalities
for all but at most one tenth of m exceptional widths. -/
structure Oriented (g : ℕ → ℕ) (b : Bool) (c S m : ℕ) : Prop where
  pos : 0 < m
  size : 262144*m ≤ 2*S
  bend : Bends g b m (c-7*S) (c+7*S)
  good : ∃ E : Finset ℕ, 10*E.card ≤ m ∧
    ∀ d : ℕ, 0<d → d ≤ 12*m → d ∉ E →
      Bends g b d (c-7*S) (c+7*S) ∧ ¬Hit g (c-7*S) (c+7*S) d

theorem orient_step {g : ℕ → ℕ} {b : Bool} {U c S k : ℕ}
    (full : ∀ j, j < U → g j < g (j+1))
    (l : 8*S ≤ c) (u : c+8*S ≤ U)
    (hs : 262144 ≤ S) (big : Bends g b k (c-8*S) (c+8*S))
    (hk : 0 < k) (cap : 262144*k ≤ 4*S)
    (few : 10*(projWidths g (c-8*S) (c+8*S) (S/262144)).card ≤ S/262144) :
    ∃ m, Oriented g b c S m := by
  obtain ⟨m,lo,hi,no⟩ := missing_choice (by omega) few
  have agree (d : ℕ) (hd : 0 < d) (miss : ¬Hit g (c-8*S) (c+8*S) d) :
      Bends g b d (c-7*S) (c+7*S) :=
    (align (fun j h => full j (by omega)) hk hd big miss).restrict (by omega) (by omega)
  refine ⟨m,by omega,by omega,agree m (by omega) no,_,few.trans lo,?_⟩
  intro d pos n bad
  have miss : ¬Hit g (c-8*S) (c+8*S) d :=
    fun w => bad (mem_projWidths.mpr ⟨pos,by omega,w⟩)
  exact ⟨agree d pos miss, fun hit => miss (hit.extend (by omega) (by omega))⟩

/-- At every scale from twice the chosen radius through P, the window
is sparse. At larger scales we use the initial stride. For smaller ones
the stride at twice the scale fixes the orientation. -/
theorem all_scales {g : ℕ → ℕ} {b : Bool} {U c P R k : ℕ}
    (full : ∀ j, j < U → g j < g (j+1))
    (l : 8*P ≤ c) (u : c+8*P ≤ U) (r : 131072 ≤ R)
    (root : Bends g b k (c-8*P) (c+8*P)) (hk : 0 < k) (cap : 262144*k ≤ 2*P)
    (few : ∀ S, 2*R ≤ S → S ≤ P →
      10*(projWidths g (c-8*S) (c+8*S) (S/262144)).card ≤ S/262144) :
    ∃ m : ℕ → ℕ, ∀ S, 2*R ≤ S → S ≤ P → Oriented g b c S (m S) := by
  have at_scale (S : ℕ) (low : 2*R ≤ S) (high : S ≤ P) : ∃ x, Oriented g b c S x := by
    induction S using (measure (fun s : ℕ => P-s)).wf.induction with
    | h S ih =>
      by_cases reach : 2*S ≤ P
      · obtain ⟨x,hx⟩ := ih (2*S) (show P-2*S < P-S by omega) (by omega) reach
        have := hx.size
        exact orient_step full (by omega) (by omega) (by omega)
          (hx.bend.restrict (by omega) (by omega)) hx.pos (by omega) (few S low high)
      · exact orient_step full (by omega) (by omega) (by omega)
          (root.restrict (by omega) (by omega)) hk (by omega) (few S low high)
  classical
  refine ⟨fun S => if h : 2*R ≤ S ∧ S ≤ P then (at_scale S h.1 h.2).choose else 0,?_⟩
  intro S lo hi
  dsimp only
  rw [dif_pos (And.intro lo hi)]
  exact (at_scale S lo hi).choose_spec

structure Center (g : ℕ → ℕ) (b : Bool) (c P R : ℕ) (m : ℕ → ℕ) : Prop where
  min : 131072 ≤ R
  max : 2*R ≤ P
  supply : Supply g c R
  scales : ∀ S, 2*R ≤ S → S ≤ P → Oriented g b c S (m S)

theorem center_exists {g : ℕ → ℕ} {b : Bool} {U P c t k : ℕ}
    (full : ∀ j, j < U → g j < g (j+1))
    (hp : 262144 ≤ P) (lt : 8*P ≤ t) (rt : t+9*P ≤ U)
    (lc : t ≤ c) (rc : c < t+P)
    (root : Bends g b k (t-8*P) (t+9*P))
    (hk : 0 < k) (cap : 262144*k ≤ 2*P)
    (few : 100*262144*(projWidths g 0 U (P/262144)).card < P)
    (hit : Hit g (c-131072) (c+131072) 1) :
    ∃ R m, Center g b c P R m := by
  obtain ⟨R,r,hR,sparse,supply⟩ := choose_radius hp lt rt lc rc few hit
  obtain ⟨m,hm⟩ := all_scales full (by omega : 8*P ≤ c) (by omega) r
    (root.restrict (by omega) (by omega)) hk cap sparse
  exact ⟨R,m,r,hR,supply,hm⟩

end Extremal.Projection

/-! ## Smoothing and separation -/

namespace Extremal.Projection

def slope (f : ℕ → ℤ) (m i : ℕ) : ℚ :=
  ((tent f m i - tent f m (i-1) : ℤ) : ℚ) / (m:ℚ)^2

end Extremal.Projection

namespace Extremal.Projection
open Finset

/-- The numerator of the slope is a triangular sum of adjacent differences. -/
theorem slope_as_boxes (f : ℕ → ℤ) {m i : ℕ} (hm : 0 < m) (hi : m ≤ i) :
    slope f m i = (box (box (diff f 1) m) m (i-m) : ℚ) / (m:ℚ)^2 := by
  rw [←diff_box,←diff_box]
  unfold slope tent diff
  rw [show i-1+1-m = i-m by omega,show i+1-m = i-m+1 by omega]

/-- The second difference of the triangular average is the
second difference at the corresponding stride, up to normalization. -/
theorem tent_second (f : ℕ → ℤ) {m i : ℕ} (hm : 0 < m) (hi : m ≤ i) :
    (tent f m (i+1)-tent f m i) - (tent f m i-tent f m (i-1)) =
      f (i-m)+f (i+m)-2*f i := by
  have t := congrFun (triangular_commute f 1 m) (i-m)
  rw [←diff_box,←diff_box,←diff_box,←diff_box] at t
  simp only [diff,box,Nat.add_zero,zero_add] at t
  unfold tent
  rw [show i-1+1-m=i-m by omega,show i+1+1-m=i-m+1+1 by omega,
    show i+1-m=i-m+1 by omega]
  rw [show i-m+m=i by omega] at t
  omega

theorem slope_step {f : ℕ → ℤ} {m i : ℕ} (hm : 0 < m) (hi : m ≤ i)
    (pos : 2*f i < f (i-m)+f (i+m)) :
    slope f m i < slope f m (i+1) := by
  have dpos : 0 < (m : ℚ)^2 := pow_pos (by exact_mod_cast hm) _
  unfold slope
  rw [Nat.add_sub_cancel]
  apply (div_lt_div_iff_of_pos_right dpos).mpr
  have := tent_second f hm hi
  exact Int.cast_lt.mpr (by omega)

theorem slope_strict {f : ℕ → ℤ} {m L U : ℕ} (hm : 0 < m) (hL : m ≤ L)
    (pos : ∀ i, L ≤ i → i < U → 2*f i < f (i-m)+f (i+m))
    {x y : ℕ} (lo : L ≤ x) (lt : x < y) (hi : y ≤ U) :
    slope f m x < slope f m y := by
  induction y with
  | zero => omega
  | succ y ih =>
    have st := slope_step hm (show m ≤ y by omega) (pos y (by omega) (by omega))
    rcases Nat.eq_or_lt_of_le (show x ≤ y by omega) with rfl|l
    · exact st
    exact (ih l (by omega)).trans st

theorem commute_box (f : ℕ → ℤ) (m d : ℕ) :
    box (box f m) d = box (box f d) m := by
  funext i
  simp only [box_as_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [show i+y+x=i+x+y by omega]

theorem commute_two_boxes (f : ℕ → ℤ) (m d : ℕ) :
    box (box (box (box f m) m) d) d = box (box (box (box f d) d) m) m := by
  rw [commute_box (box f m) m d,commute_box f m d,
    commute_box (box (box f d) m) m d,commute_box (box f d) m d]

theorem two_boxes_lower {f : ℕ → ℤ} {m i : ℕ} {b : ℤ}
    (lower : ∀ j, i ≤ j → j+2 ≤ i+2*m → b ≤ f j) :
    b * (m:ℤ)^2 ≤ box (box f m) m i := by
  have bound : (∑ _j ∈ range m, ∑ _k ∈ range m, b) ≤
      ∑ j ∈ range m, ∑ k ∈ range m, f (i+j+k) := by
    refine sum_le_sum fun j hj => sum_le_sum fun k hk => lower _ (by omega) ?_
    have := mem_range.mp hj
    have := mem_range.mp hk
    omega
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,
    ←mul_assoc,←sq,mul_comm] at bound
  simpa only [box_as_sum] using bound

theorem two_boxes_upper {f : ℕ → ℤ} {m i : ℕ} {b : ℤ}
    (upper : ∀ j, i ≤ j → j+2 ≤ i+2*m → f j ≤ b) :
    box (box f m) m i ≤ b * (m:ℤ)^2 := by
  have bound : (∑ j ∈ range m, ∑ k ∈ range m, f (i+j+k)) ≤
      ∑ _j ∈ range m, ∑ _k ∈ range m, b := by
    refine sum_le_sum fun j hj => sum_le_sum fun k hk => upper _ (by omega) ?_
    have := mem_range.mp hj
    have := mem_range.mp hk
    omega
  rw [sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,
    ←mul_assoc,←sq,mul_comm] at bound
  simpa only [box_as_sum] using bound

/-- Compare normalized slopes using the same double average at both scales.
The interval bounds allow every point in both averaging windows. -/
theorem slope_compare {f : ℕ → ℤ} {m d x y : ℕ} (hm : 0 < m) (hd : 0 < d)
    (lo : m+d ≤ x) (hi : x+m+d ≤ y)
    (mono : ∀ i j, x-(m+d) ≤ i → i ≤ j → j ≤ y+2*(m+d) →
      slope f m i ≤ slope f m j ∧ slope f d i ≤ slope f d j) :
    slope f m x ≤ slope f d y := by
  let H (s : ℕ) := box (box (diff f 1) s) s
  have pm : 0 < (m : ℚ)^2 := pow_pos (by exact_mod_cast hm) _
  have pd : 0 < (d : ℚ)^2 := pow_pos (by exact_mod_cast hd) _
  have left : H m (x-m) * (d:ℤ)^2 ≤ box (box (H m) d) d (x+1-m) := by
    apply two_boxes_lower
    intro j lj hj
    have a := (mono x (j+m) (by omega) (by omega) (by omega)).1
    rw [slope_as_boxes f hm (by omega),slope_as_boxes f hm (by omega),Nat.add_sub_cancel,
      div_le_div_iff_of_pos_right pm] at a
    exact Int.cast_le.mp a
  have right : box (box (H d) m) m (x+1-m) ≤ H d (y-d) * (m:ℤ)^2 := by
    apply two_boxes_upper
    intro j lj hj
    have a := (mono (j+d) y (by omega) (by omega) (by omega)).2
    rw [slope_as_boxes f hd (by omega),slope_as_boxes f hd (by omega),Nat.add_sub_cancel,
      div_le_div_iff_of_pos_right pd] at a
    exact Int.cast_le.mp a
  have commute : box (box (H m) d) d = box (box (H d) m) m :=
    commute_two_boxes _ _ _
  rw [commute] at left
  rw [slope_as_boxes f hm (by omega),slope_as_boxes f hd (by omega),div_le_div_iff₀ pm pd]
  exact_mod_cast left.trans right

end Extremal.Projection

namespace Extremal.Projection

/-- Transform a slope interval back to the original orientation. -/
def directed (b : Bool) (l h : ℚ) : Band :=
  if b then ⟨l,h⟩ else ⟨-h,-l⟩

def rate (b : Bool) (d e : ℕ) : ℚ :=
  if b then (e:ℚ)/d else -((e:ℚ)/d)

theorem directed_iff {b : Bool} {l h : ℚ} {d e : ℕ} (hd : 0 < d) :
    (directed b l h).accept d e ↔ l ≤ rate b d e ∧ rate b d e ≤ h := by
  have hp : 0 < (d:ℚ) := by exact_mod_cast hd
  have pos (a c : ℚ) : Band.accept ⟨a,c⟩ d e ↔ a ≤ (e:ℚ)/d ∧ (e:ℚ)/d ≤ c := by
    rw [Band.accept, le_div_iff₀ hp, div_le_iff₀ hp]
  cases b
  · simp only [directed, rate, Bool.false_eq_true, if_false, pos]
    constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith
  · exact pos l h

theorem rate_eq {b : Bool} {d u v : ℕ} (h : u ≤ v) :
    rate b d (v-u) =
      (((if b then (v:ℤ) else -(v:ℤ)) - (if b then (u:ℤ) else -(u:ℤ)) : ℤ) : ℚ) / (d:ℚ) := by
  cases b <;> simp [rate, Nat.cast_sub h, sub_eq_add_neg, add_comm]
  rw [← neg_div, neg_add_rev, neg_neg]

theorem disjoint_band {f : ℕ → ℕ} {n : ℕ} {b : Bool} {l h l' h' : ℚ}
    (sep : h < l') :
    Disjoint (bandTypes f n (directed b l h)) (bandTypes f n (directed b l' h')) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have upper := ((directed_iff hz.2.1).mp hz.2.2).2
  have lower := ((directed_iff hz'.2.1).mp hz'.2.2).1
  exact sep.not_ge (lower.trans upper)

end Extremal.Projection

/-!
# Separating slope intervals at unequal scales

An abstract version of Section 8 of the linear lower bound for A268084.
The ordered quantities can be signed slopes. The proof needs only
strict monotonicity and bounds comparing nearby smoothing scales.

For every scale S between 2R and P choose a representative slope
function. For example, in a dyadic tree one can round S up to its next
dyadic ancestor. The inequalities below allow slack for rounding.
The theorem is conditional on those inequalities, independent of how
the representatives are obtained.
-/

namespace Extremal.Projection

/-- A family of increasing functions indexed by scale. The spatial
margin permits natural-number subtraction at all the indices used.
The comparison is needed only for scale ratios between one and two. -/
structure ScaleWindow {α : Type*} [LinearOrder α]
    (p : ℕ → ℕ → α) (x R P : ℕ) : Prop where
  pos : 0 < R
  margin : 8*P ≤ x
  strict : ∀ S, 2*R ≤ S → S ≤ P → ∀ i j,
    x ≤ i+6*S → j ≤ x+6*S → i < j → p S i < p S j
  grow : ∀ S T, 2*R ≤ S → S ≤ T → T ≤ 2*S → T ≤ P → ∀ i,
    2*x ≤ 2*i+11*S → 2*i ≤ 2*x+11*S →
    p T (i-S/1000) ≤ p S i ∧ p S i ≤ p T (i+S/1000)

variable {α : Type*} [LinearOrder α]
variable {p q : ℕ → ℕ → α} {x y R U P : ℕ}

/-- Transport both endpoints from scale 2R to S. The radius at the
larger scale exceeds 10R by at most 3S/1000. -/
theorem ScaleWindow.enclose (a : ScaleWindow p x R P)
    (S : ℕ) (lo : 2*R ≤ S) (hi : S ≤ P) :
    ∃ r : ℕ, 1000*r ≤ 10000*R + 3*S ∧
      p S (x-r) ≤ p (2*R) (x-10*R) ∧
      p (2*R) (x+10*R) ≤ p S (x+r) := by
  have pos := a.pos
  have margin := a.margin
  induction S using Nat.strongRecOn with
  | ind S ih =>
    have step (T r : ℕ) (ht : 2*R ≤ T) (ts : T ≤ S) (st : S ≤ 2*T)
        (hr : 1000*r ≤ 10000*R + 3*T)
        (hr' : 1000*(r+T/1000) ≤ 10000*R + 3*S)
        (l : p T (x-r) ≤ p (2*R) (x-10*R))
        (u : p (2*R) (x+10*R) ≤ p T (x+r)) :
        ∃ z : ℕ, 1000*z ≤ 10000*R + 3*S ∧
          p S (x-z) ≤ p (2*R) (x-10*R) ∧
          p (2*R) (x+10*R) ≤ p S (x+z) := by
      have g := a.grow T S ht ts st hi
      have bl := (g (x-r) (by omega) (by omega)).1
      have bu := (g (x+r) (by omega) (by omega)).2
      refine ⟨r+T/1000,hr',?_,?_⟩
      · rw [←Nat.sub_sub]
        exact bl.trans l
      · rw [←Nat.add_assoc]
        exact u.trans bu
    by_cases small : S ≤ 4*R
    · exact step (2*R) (10*R) (Nat.le_refl _) lo (by omega) (by omega) (by omega) le_rfl le_rfl
    obtain ⟨r,hr,l,u⟩ := ih ((S+1)/2) (by omega) (by omega) (by omega)
    exact step ((S+1)/2) r (by omega) (by omega) (by omega) hr (by omega) l u

/-- A cross-comparison at the common scale S = y - x separates the
original slope intervals, irrespective of the two starting scales.
For closed intervals the strict inequality rules out shared endpoints. -/
theorem separate_scales (a : ScaleWindow p x R P) (b : ScaleWindow q y U P)
    (far : x+100*max R U < y) (room : y ≤ x+P)
    (compare : ∀ S, 2*R ≤ S → 2*U ≤ S → S ≤ P → ∀ i,
      2*x ≤ 2*i+11*S → 2*i ≤ 2*x+11*S →
      2*y ≤ 2*i+11*S → 2*i ≤ 2*y+11*S →
      p S i ≤ q S (i+S/1000)) :
    p (2*R) (x+10*R) < q (2*U) (y-10*U) := by
  let S := y-x
  have es : y = x+S := by unfold S; omega
  have ra : 2*R ≤ S := by omega
  have rb : 2*U ≤ S := by omega
  have sp : S ≤ P := by omega
  obtain ⟨r,hr,_,upper⟩ := a.enclose S ra sp
  obtain ⟨s,hs,lower,_⟩ := b.enclose S rb sp
  have cross := compare S ra rb sp (x+r) (by omega) (by omega) (by omega) (by omega)
  have order := b.strict S rb sp (x+r+S/1000) (y-s) (by omega) (by omega) (by omega)
  exact lt_of_le_of_lt (upper.trans cross) (lt_of_lt_of_le order lower)

end Extremal.Projection

/-!
# Disjointness for slopes of triangular averages

Apply the abstract scale comparison to the actual triangular smoothing
of a fixed integer-valued function, using positive second differences
at each of a family of available widths. The bounds on the widths are
those of Section 4 of the linear lower bound for A268084.
-/

namespace Extremal.Projection

theorem scale_increase {f : ℕ → ℤ} {m x S : ℕ}
    (margin : 8*S ≤ x)
    (good : 0 < m ∧ 262144*m ≤ 2*S ∧ ∀ i, x ≤ i+6*S → i < x+6*S →
      2*f i < f (i-m)+f (i+m))
    (i j : ℕ) (lo : x ≤ i+6*S) (hi : j ≤ x+6*S) (lt : i < j) :
    slope f m i < slope f m j := by
  obtain ⟨pos,small,curved⟩ := good
  apply slope_strict pos (L:=x-6*S) (U:=x+6*S) (by omega) _ (by omega) lt hi
  exact fun k low up => curved k (by omega) up


/-- One comparison accommodates changes of centre as well as scale.
The two scales are both in the range from s to 2s, and a is any
point between the two evaluation indices. -/
theorem scale_nearby {f : ℕ → ℤ} {m n x y s S T i a : ℕ}
    (mx : 8*S ≤ x) (my : 8*T ≤ y)
    (cs : s ≤ S) (ds : S ≤ 2*s)
    (ct : s ≤ T) (dt : T ≤ 2*s)
    (left : 0 < m ∧ 262144*m ≤ 2*S ∧ ∀ k, x ≤ k+6*S → k < x+6*S →
      2*f k < f (k-m)+f (k+m))
    (right : 0 < n ∧ 262144*n ≤ 2*T ∧ ∀ k, y ≤ k+6*T → k < y+6*T →
      2*f k < f (k-n)+f (k+n))
    (l : i ≤ a) (u : a ≤ i+s/1000)
    (xl : 2*x ≤ 2*a+11*s) (xu : 2*a ≤ 2*x+11*s)
    (yl : 2*y ≤ 2*a+11*s) (yu : 2*a ≤ 2*y+11*s) :
    slope f m i ≤ slope f n (i+s/1000) := by
  have a₁ := left.2.1
  have a₂ := right.2.1
  have small : 1000*(m+n) ≤ s := by omega
  refine slope_compare left.1 right.1 (by omega) (by omega) ?_
  intro j k low le high
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact ⟨le_rfl,le_rfl⟩
  exact ⟨(scale_increase mx left j k (by omega) (by omega) lt).le,
    (scale_increase my right j k (by omega) (by omega) lt).le⟩

theorem slope_window {f : ℕ → ℤ} {m : ℕ → ℕ} {x R P : ℕ}
    (rpos : 0 < R) (margin : 8*P ≤ x)
    (good : ∀ S, 2*R ≤ S → S ≤ P →
      0 < m S ∧ 262144*m S ≤ 2*S ∧ ∀ i, x ≤ i+6*S → i < x+6*S →
        2*f i < f (i-m S)+f (i+m S)) :
    ScaleWindow (fun S => slope f (m S)) x R P := by
  refine ⟨rpos,margin,?_,?_⟩
  · intro S lo hi
    exact scale_increase (by omega) (good S lo hi)
  intro S T lo st ts hi i lower upper
  have gs := good S lo (by omega)
  have gt := good T (by omega) hi
  constructor
  · have e : i-S/1000+S/1000 = i := by omega
    have h := scale_nearby (s:=S) (i:=i-S/1000) (a:=i) (by omega) (by omega)
      st ts (Nat.le_refl _) (by omega) gt gs (by omega) (by omega) lower upper lower upper
    rw [e] at h
    exact h
  · exact scale_nearby (s:=S) (i:=i) (a:=i) (by omega) (by omega)
      (Nat.le_refl _) (by omega) st ts gs gt (by omega) (by omega) lower upper lower upper

/-- Smoothed slope ranges of separated terminal windows are disjoint.
The radii m(S), n(S) need not be equal at any common scale. -/
theorem separate_slopes {f : ℕ → ℤ} {m n : ℕ → ℕ} {x y R U P : ℕ}
    (rpos : 0 < R) (upos : 0 < U) (margin : 8*P ≤ x)
    (far : x+100*max R U < y) (room : y ≤ x+P)
    (left : ∀ S, 2*R ≤ S → S ≤ P →
      0 < m S ∧ 262144*m S ≤ 2*S ∧ ∀ i, x ≤ i+6*S → i < x+6*S →
        2*f i < f (i-m S)+f (i+m S))
    (right : ∀ S, 2*U ≤ S → S ≤ P →
      0 < n S ∧ 262144*n S ≤ 2*S ∧ ∀ i, y ≤ i+6*S → i < y+6*S →
        2*f i < f (i-n S)+f (i+n S)) :
    slope f (m (2*R)) (x+10*R) < slope f (n (2*U)) (y-10*U) := by
  have wx := slope_window rpos margin left
  have wy := slope_window upos (by omega : 8*P ≤ y) right
  apply separate_scales wx wy far room
  intro S sr su hi i xl xu yl yu
  exact scale_nearby (s:=S) (i:=i) (a:=i) (by omega) (by omega)
    (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega)
    (left S sr hi) (right S su hi) (by omega) (by omega) xl xu yl yu

end Extremal.Projection

/-! ## Long secants and their rational bounds -/

/-!
# A268084. One-sided bounds for arbitrary heights and long secants

The slope of the normalized tent is compared with p / m². For a height v
at index i, the corrected height is m² v - p i. Its smoothed value is
tent f m i - p i. The midpoint estimates therefore need only integer sums.
-/

namespace Extremal.Projection

open Finset

private theorem tent_id {m z : ℕ} (hz : m ≤ z+1) :
    tent (fun i => (i:ℤ)) m z = (m:ℤ)*m*z := by
  let g := fun i : ℕ => (i:ℤ)
  have h : tent g m z + tent g m z = (m:ℤ)*m*z + (m:ℤ)*m*z := by
    calc
      _ = (∑ i ∈ range m, ∑ j ∈ range m, g (z+1-m+i+j)) +
            ∑ i ∈ range m, ∑ j ∈ range m, g (z+m-1-i-j) :=
          congrArg₂ (· + ·) (tent_as_sum g m z) (tent_reflect g hz)
      _ = ∑ _i ∈ range m, ∑ _j ∈ range m, ((z:ℤ)+z) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro j hj
          have := mem_range.mp hj
          unfold g
          omega
      _ = _ := by rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]; ring
  change tent g m z = _
  omega

/-- Tilt a single ordinate by the chosen rational slope and clear its denominator. -/
def tilt (m : ℕ) (p : ℤ) (i : ℕ) (v : ℤ) : ℤ := (m:ℤ)*m*v - p*i

/-- Correct the triangular mean by the same slope. -/
def corrected (f : ℕ → ℤ) (m : ℕ) (p : ℤ) (i : ℕ) : ℤ := tent f m i - p*i

private theorem tent_tilt (f : ℕ → ℤ) (p : ℤ) {m z : ℕ} (hz : m ≤ z+1) :
    tent (fun i => tilt m p i (f i)) m z = (m:ℤ)*m*corrected f m p z := by
  calc
    _ = (m:ℤ)*m*tent f m z - p * tent (fun i => (i:ℤ)) m z := by
      simp only [tent_as_sum, tilt, sum_sub_distrib, mul_sum]
    _ = _ := by rw [tent_id hz,corrected]; ring

private theorem tilt_mid {m l i r : ℕ} {a b c : ℤ} (p : ℤ)
    (idx : l+r = i+i) (mid : 2*b ≤ a+c) :
    2*tilt m p i b ≤ tilt m p l a + tilt m p r c := by
  have eq : (l:ℤ)+r = i+i := by omega
  unfold tilt
  calc
    _ = (m:ℤ)*m*(2*b) - p*((i:ℤ)+i) := by ring
    _ ≤ (m:ℤ)*m*(a+c) - p*((l:ℤ)+r) := by
      rw [eq]
      exact sub_le_sub (mul_le_mul_of_nonneg_left mid (by positivity)) le_rfl
    _ = _ := by ring

section Monotonicity

variable {f : ℕ → ℤ} {m a b : ℕ} {p : ℤ}

theorem corrected_mono (hm : 0 < m) (ab : a ≤ b)
    (sl : ∀ i, a < i → i ≤ b → (p:ℚ)/(m:ℚ)^2 ≤ slope f m i) :
    corrected f m p a ≤ corrected f m p b := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans (ih fun j l r => sl j l (by omega))
    have h := sl (i+1) (by omega) le_rfl
    rw [slope, Nat.add_sub_cancel, div_le_div_iff_of_pos_right (by positivity), Int.cast_le] at h
    unfold corrected
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

theorem corrected_anti (hm : 0 < m) (ab : a ≤ b)
    (sl : ∀ i, a < i → i ≤ b → slope f m i ≤ (p:ℚ)/(m:ℚ)^2) :
    corrected f m p b ≤ corrected f m p a := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ (ih fun j l r => sl j l (by omega))
    have h := sl (i+1) (by omega) le_rfl
    rw [slope, Nat.add_sub_cancel, div_le_div_iff_of_pos_right (by positivity), Int.cast_le] at h
    unfold corrected
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

end Monotonicity

section Bounds

variable {f : ℕ → ℤ} {m z : ℕ} {v p : ℤ} {B : Finset ℕ}

/-- The forward estimate applies at any point within 24m of z. -/
private theorem forward {x y : ℕ} (hm : 0 < m) (hz : 30*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+30*m → i+d ≤ z+30*m →
      2*f i ≤ f (i-d)+f (i+d))
    (lo : z ≤ x+24*m) (hi : x ≤ z+24*m)
    (at_x : ∀ d, 0 < d → d ≤ 4*m → d ∉ B → 2*v ≤ f (x-d)+f (x+d))
    (bound : ∀ j, x ≤ j+4*m → j ≤ x+4*m → corrected f m p j ≤ corrected f m p y) :
    tilt m p x v ≤ corrected f m p y := by
  let g := fun i => tilt m p i (f i)
  have mid' : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → x+d ≤ i+5*m → i+d ≤ x+5*m →
      2*g i ≤ g (i-d)+g (i+d) := by
    intro i d hd hs good l r
    exact tilt_mid p (by omega) (mid i d hd hs good (by omega) (by omega))
  have x' : ∀ d, 0 < d → d ≤ 4*m → d ∉ B → 2*tilt m p x v ≤ g (x-d)+g (x+d) := by
    intro d hd hs good
    exact tilt_mid p (by omega) (at_x d hd hs good)
  have avg := average_upper hm (z:=x) (by omega) small mid' x'
  have row (j : ℕ) (l : x ≤ j+4*m) (r : j ≤ x+4*m) :
      tent g m j ≤ (m:ℤ)*m*corrected f m p y := by
    rw [show tent g m j = _ from tent_tilt f p (by omega)]
    exact mul_le_mul_of_nonneg_left (bound j l r) (by positivity)
  have h := le_trans avg (add_le_add (add_le_add (add_le_add
    (row (x-4*m) (by omega) (by omega)) (row (x-2*m) (by omega) (by omega)))
    (row (x+2*m) (by omega) (by omega))) (row (x+4*m) (by omega) (by omega)))
  have h' : (m:ℤ)*m*(4*tilt m p x v) ≤ (m:ℤ)*m*(4*corrected f m p y) := by
    refine le_trans h (le_of_eq ?_)
    ring
  have h'' := le_of_mul_le_mul_left h' (by positivity)
  omega

private theorem inverse (hm : 0 < m) (hz : 30*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+30*m → i+d ≤ z+30*m →
      2*f i ≤ f (i-d)+f (i+d))
    (end_z : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B → 2*f (z-d) ≤ f (z-2*d)+v)
    (sl : ∀ i, z ≤ i+30*m → i ≤ z+30*m → (p:ℚ)/(m:ℚ)^2 ≤ slope f m i) :
    corrected f m p (z-10*m) ≤ tilt m p z v := by
  let g := fun i => tilt m p i (f i)
  have mid' : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+24*m → i+d ≤ z →
      2*g i ≤ g (i-d)+g (i+d) := by
    intro i d hd hs good l r
    exact tilt_mid p (by omega) (mid i d hd hs good (by omega) (by omega))
  have end' : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B →
      2*g (z-d) ≤ g (z-2*d)+tilt m p z v := by
    intro d hd hs good
    exact tilt_mid p (by omega) (end_z d hd hs good)
  have bound : ∀ i, z ≤ i+24*m → i+16*m ≤ z → g i ≤ corrected f m p (z-10*m) := by
    intro i l r
    apply forward hm hz small mid l (by omega)
    · exact fun d hd hs good => mid i d hd (by omega) good (by omega) (by omega)
    · intro j jl jr
      exact corrected_mono hm (by omega) fun k kl kr => sl k (by omega) (by omega)
  have avg := average_lower hm (z:=z) (by omega) small mid' end' bound
  rw [show tent g m (z-10*m) = _ from tent_tilt f p (by omega), ← mul_assoc,
    mul_comm 2, mul_assoc] at avg
  have h := le_of_mul_le_mul_left avg (by positivity)
  omega

private theorem inverse_rev (hm : 0 < m) (hz : 30*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+30*m → i+d ≤ z+30*m →
      2*f i ≤ f (i-d)+f (i+d))
    (end_z : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B → 2*f (z+d) ≤ f (z+2*d)+v)
    (sl : ∀ i, z ≤ i+30*m → i ≤ z+30*m → slope f m i ≤ (p:ℚ)/(m:ℚ)^2) :
    corrected f m p (z+10*m) ≤ tilt m p z v := by
  let g := fun i => tilt m p i (f i)
  have mid' : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i → i+d ≤ z+24*m →
      2*g i ≤ g (i-d)+g (i+d) := by
    intro i d hd hs good l r
    exact tilt_mid p (by omega) (mid i d hd hs good (by omega) (by omega))
  have end' : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B →
      2*g (z+d) ≤ g (z+2*d)+tilt m p z v := by
    intro d hd hs good
    exact tilt_mid p (by omega) (end_z d hd hs good)
  have bound : ∀ i, z+16*m ≤ i → i ≤ z+24*m → g i ≤ corrected f m p (z+10*m) := by
    intro i l r
    apply forward hm hz small mid (by omega) r
    · exact fun d hd hs good => mid i d hd (by omega) good (by omega) (by omega)
    · intro j jl jr
      exact corrected_anti hm (by omega) fun k kl kr => sl k (by omega) (by omega)
  have avg := average_lower_rev hm (z:=z) small mid' end' bound
  rw [show tent g m (z+10*m) = _ from tent_tilt f p (by omega), ← mul_assoc,
    mul_comm 2, mul_assoc] at avg
  have h := le_of_mul_le_mul_left avg (by positivity)
  omega

/-- The one-sided estimates at a point, for a lower slope bound. -/
theorem sandwich_lower (hm : 0 < m) (hz : 30*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+30*m → i+d ≤ z+30*m →
      2*f i ≤ f (i-d)+f (i+d))
    (at_z : ∀ d, 0 < d → d ≤ 4*m → d ∉ B → 2*v ≤ f (z-d)+f (z+d))
    (end_z : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B → 2*f (z-d) ≤ f (z-2*d)+v)
    (sl : ∀ i, z ≤ i+30*m → i ≤ z+30*m → (p:ℚ)/(m:ℚ)^2 ≤ slope f m i) :
    tent f m (z-10*m) - p*(↑(z-10*m):ℤ) ≤ (m:ℤ)*m*v - p*z ∧
    (m:ℤ)*m*v - p*z ≤ tent f m (z+4*m) - p*(↑(z+4*m):ℤ) := by
  refine ⟨inverse hm hz small mid end_z sl,
    forward (y:=z+4*m) (p:=p) hm hz small mid (by omega) (by omega) at_z ?_⟩
  intro j jl jr
  exact corrected_mono hm jr fun k kl kr => sl k (by omega) (by omega)

/-- The one-sided estimates at a point, for an upper slope bound. -/
theorem sandwich_upper (hm : 0 < m) (hz : 30*m ≤ z) (small : 10*B.card ≤ m)
    (mid : ∀ i d, 0 < d → d ≤ 12*m → d ∉ B → z+d ≤ i+30*m → i+d ≤ z+30*m →
      2*f i ≤ f (i-d)+f (i+d))
    (at_z : ∀ d, 0 < d → d ≤ 4*m → d ∉ B → 2*v ≤ f (z-d)+f (z+d))
    (end_z : ∀ d, 8*m ≤ d → d ≤ 12*m → d ∉ B → 2*f (z+d) ≤ f (z+2*d)+v)
    (sl : ∀ i, z ≤ i+30*m → i ≤ z+30*m → slope f m i ≤ (p:ℚ)/(m:ℚ)^2) :
    tent f m (z+10*m) - p*(↑(z+10*m):ℤ) ≤ (m:ℤ)*m*v - p*z ∧
    (m:ℤ)*m*v - p*z ≤ tent f m (z-4*m) - p*(↑(z-4*m):ℤ) := by
  refine ⟨inverse_rev hm hz small mid end_z sl,
    forward (y:=z-4*m) (p:=p) hm hz small mid (by omega) (by omega) at_z ?_⟩
  intro j jl jr
  exact corrected_anti hm (by omega) fun k kl kr => sl k (by omega) (by omega)

end Bounds

section Secant

variable {f : ℕ → ℤ} {m x y d : ℕ} {v₁ v₂ p : ℤ} {B : Finset ℕ}

/-- Long secants lie above every lower bound on the local smoothed slopes. -/
theorem secant_lower (hm : 0 < m) (hx : 30*m ≤ x) (hd : 20*m ≤ d) (hy : x+d = y)
    (small : 10*B.card ≤ m)
    (mid : ∀ i t, 0 < t → t ≤ 12*m → t ∉ B → x+t ≤ i+30*m → i+t ≤ y+30*m →
      2*f i ≤ f (i-t)+f (i+t))
    (at_x : ∀ t, 0 < t → t ≤ 4*m → t ∉ B → 2*v₁ ≤ f (x-t)+f (x+t))
    (end_y : ∀ t, 8*m ≤ t → t ≤ 12*m → t ∉ B → 2*f (y-t) ≤ f (y-2*t)+v₂)
    (sl : ∀ i, x ≤ i+30*m → i ≤ y+30*m → (p:ℚ)/(m:ℚ)^2 ≤ slope f m i) :
    (p:ℚ)/(m:ℚ)^2 ≤ ((v₂-v₁:ℤ):ℚ)/(d:ℚ) := by
  have h : tilt m p x v₁ ≤ tilt m p y v₂ := by
    apply le_trans (b:=corrected f m p (y-10*m))
    · refine forward hm hx small ?_ (by omega) (by omega) at_x ?_
      · exact fun i t ht hb good l r => mid i t ht hb good l (by omega)
      · intro j l r
        exact corrected_mono hm (by omega) fun k kl kr => sl k (by omega) (by omega)
    · refine inverse hm (by omega) small ?_ end_y ?_
      · exact fun i t ht hb good l r => mid i t ht hb good (by omega) r
      · exact fun i l r => sl i (by omega) r
  have goal : p*(d:ℤ) ≤ (v₂-v₁:ℤ)*(m:ℤ)^2 := by
    unfold tilt at h
    rw [←hy,Nat.cast_add,mul_add] at h
    rw [pow_two,mul_comm (v₂-v₁),mul_sub]
    omega
  have dp : 0 < d := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast goal

/-- Long secants lie below every upper bound on the local smoothed slopes. -/
theorem secant_upper (hm : 0 < m) (hx : 30*m ≤ x) (hd : 20*m ≤ d) (hy : x+d = y)
    (small : 10*B.card ≤ m)
    (mid : ∀ i t, 0 < t → t ≤ 12*m → t ∉ B → x+t ≤ i+30*m → i+t ≤ y+30*m →
      2*f i ≤ f (i-t)+f (i+t))
    (at_y : ∀ t, 0 < t → t ≤ 4*m → t ∉ B → 2*v₂ ≤ f (y-t)+f (y+t))
    (end_x : ∀ t, 8*m ≤ t → t ≤ 12*m → t ∉ B → 2*f (x+t) ≤ f (x+2*t)+v₁)
    (sl : ∀ i, x ≤ i+30*m → i ≤ y+30*m → slope f m i ≤ (p:ℚ)/(m:ℚ)^2) :
    ((v₂-v₁:ℤ):ℚ)/(d:ℚ) ≤ (p:ℚ)/(m:ℚ)^2 := by
  have h : tilt m p y v₂ ≤ tilt m p x v₁ := by
    apply le_trans (b:=corrected f m p (x+10*m))
    · refine forward hm (z:=y) (by omega) small ?_ (by omega) (by omega) at_y ?_
      · exact fun i t ht hb good l r => mid i t ht hb good (by omega) r
      · intro j l r
        exact corrected_anti hm (by omega) fun k kl kr => sl k (by omega) (by omega)
    · refine inverse_rev hm hx small ?_ end_x ?_
      · exact fun i t ht hb good l r => mid i t ht hb good l (by omega)
      · exact fun i l r => sl i l (by omega)
  have goal : (v₂-v₁:ℤ)*(m:ℤ)^2 ≤ p*(d:ℤ) := by
    unfold tilt at h
    rw [←hy,Nat.cast_add,mul_add] at h
    rw [pow_two,mul_comm (v₂-v₁),mul_sub]
    omega
  have dp : 0 < d := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast goal

end Secant

end Extremal.Projection

namespace Extremal.Projection

def signVal (b : Bool) (u : ℕ) : ℤ := if b then (u:ℤ) else -(u:ℤ)

theorem Bends.central {g : ℕ → ℕ} {b : Bool} {d L U i : ℕ}
    (h : Bends g b d L U) (l : L+d ≤ i) (u : i+d ≤ U) :
    2*signed g b i < signed g b (i-d) + signed g b (i+d) := by
  have a := h (i-d) (by omega) (by omega)
  rwa [show i-d+d=i by omega,show i-d+2*d=i+d by omega] at a

theorem Oriented.middle {g : ℕ → ℕ} {b : Bool} {c S m : ℕ}
    (h : Oriented g b c S m) (margin : 8*S ≤ c) (i : ℕ) (l : c ≤ i+6*S) (u : i<c+6*S) :
    2*signed g b i < signed g b (i-m)+signed g b (i+m) := by
  have := h.size
  by_cases a : m ≤ i
  · exact h.bend.central (by omega) (by omega)
  · omega

theorem Oriented.rise {g : ℕ → ℕ} {b : Bool} {c S m : ℕ}
    (h : Oriented g b c S m) (margin : 8*S ≤ c)
    {i j : ℕ} (l : c ≤ i+6*S) (ij : i ≤ j) (u : j ≤ c+6*S) :
    slope (signed g b) m i ≤ slope (signed g b) m j := by
  rcases ij.eq_or_lt with e|lt
  · rw [e]
  have := h.size
  exact (slope_strict (L:=c-6*S) (U:=c+6*S) h.pos (by omega)
    (fun k lk ku => h.middle margin k (by omega) ku) (by omega) lt u).le

/-- Any interior position may occupy the middle of the triple. -/
theorem middle_pos {g : ℕ → ℕ} {b : Bool} {t L U z v : ℕ}
    (full : ∀ i, i < U → g i < g (i+1))
    (curve : Bends g b t L U) (miss : ¬ Hit g L U t)
    (l : L+t ≤ z) (u : z+t < U) (hz : On g z v) :
    2*signVal b v ≤ signed g b (z-t)+signed g b (z+t) := by
  have a : On g (z-t) (g (z-t)) := ⟨le_rfl,full _ (by omega)⟩
  have m : On g (z-t+t) v := by rw [show z-t+t=z by omega]; exact hz
  have c : On g (z-t+2*t) (g (z+t)) := by
    rw [show z-t+2*t=z+t by omega]
    exact ⟨le_rfl,full _ u⟩
  exact (arbitrary curve miss (by omega) (by omega) a m c).le

theorem right_pos {g : ℕ → ℕ} {b : Bool} {t L U z v : ℕ}
    (full : ∀ i, i < U → g i < g (i+1))
    (curve : Bends g b t L U) (miss : ¬ Hit g L U t)
    (l : L+2*t ≤ z) (u : z < U) (hz : On g z v) :
    2*signed g b (z-t) ≤ signed g b (z-2*t)+signVal b v := by
  have a : On g (z-2*t) (g (z-2*t)) := ⟨le_rfl,full _ (by omega)⟩
  have m : On g (z-2*t+t) (g (z-t)) := by
    rw [show z-2*t+t=z-t by omega]
    exact ⟨le_rfl,full _ (by omega)⟩
  have c : On g (z-2*t+2*t) v := by rw [show z-2*t+2*t=z by omega]; exact hz
  exact (arbitrary curve miss (by omega) (by omega) a m c).le

theorem left_pos {g : ℕ → ℕ} {b : Bool} {t L U z v : ℕ}
    (full : ∀ i, i < U → g i < g (i+1))
    (curve : Bends g b t L U) (miss : ¬ Hit g L U t)
    (l : L ≤ z) (u : z+2*t < U) (hz : On g z v) :
    2*signed g b (z+t) ≤ signed g b (z+2*t)+signVal b v := by
  have m : On g (z+t) (g (z+t)) := ⟨le_rfl,full _ (by omega)⟩
  have c : On g (z+2*t) (g (z+2*t)) := ⟨le_rfl,full _ u⟩
  rw [add_comm (signed g b (z+2*t))]
  exact (arbitrary curve miss l u hz m c).le

end Extremal.Projection

/-!
# A268084. From local secants to separated sets of square types

The orientation and the derivative of a triangular average determine
an interval at twice the selected radius. This interval contains every
long secant in the smaller column window. Halving then gives many
square types inside it, and comparison across scales separates those
types from the types counted at sufficiently distant centres.
-/

namespace Extremal.Projection

def lane (g : ℕ → ℕ) (b : Bool) (c R m : ℕ) : Band :=
  directed b (slope (signed g b) m (c-10*R)) (slope (signed g b) m (c+10*R))

theorem cover_long {g : ℕ → ℕ} {b : Bool} {c R m : ℕ}
    (full : ∀ k, k < c+14*R → g k < g (k+1)) (l : 16*R ≤ c)
    (h : Oriented g b c (2*R) m) :
    LongBand g (lane g b c R m) c R m := by
  intro d wit x u v low high hu hv
  have hm := h.pos
  have cap := h.size
  have order : u ≤ v := (ordered full hu hv (by omega) (by omega)).le
  unfold lane
  rw [directed_iff (by omega), rate_eq order]
  obtain ⟨E,small,good⟩ := h.good
  have mid (i t : ℕ) (lo : 0 < t) (hi : t ≤ 12*m) (ok : t ∉ E)
      (left : x+t ≤ i+30*m) (right : i+t ≤ x+d+30*m) :
      2*signed g b i ≤ signed g b (i-t)+signed g b (i+t) :=
    ((good t lo hi ok).1.central (by omega) (by omega)).le
  have bottom : ∀ i, i < c+7*(2*R) → g i < g (i+1) := fun i hi => full i (by omega)
  constructor
  · refine secant_lower hm (by omega) wit rfl small mid ?_ ?_ ?_
    · intro t a z e
      obtain ⟨bend,miss⟩ := good t a (by omega) e
      exact middle_pos bottom bend miss (by omega) (by omega) hu
    · intro t a z e
      obtain ⟨bend,miss⟩ := good t (by omega) z e
      exact right_pos bottom bend miss (by omega) (by omega) hv
    · intro i a z
      exact h.rise (by omega) (by omega) (by omega) (by omega)
  · refine secant_upper hm (by omega) wit rfl small mid ?_ ?_ ?_
    · intro t a z e
      obtain ⟨bend,miss⟩ := good t a (by omega) e
      exact middle_pos bottom bend miss (by omega) (by omega) hv
    · intro t a z e
      obtain ⟨bend,miss⟩ := good t (by omega) z e
      exact left_pos bottom bend miss (by omega) (by omega) hu
    · intro i a z
      exact h.rise (by omega) (by omega) (by omega) (by omega)

theorem mass {f g : ℕ → ℕ} {n P c R : ℕ} {m : ℕ → ℕ} {b : Bool}
    (p : Path f g n) (l : 8*P ≤ c) (u : c+8*P ≤ f n+1) (C : Center g b c P R m) :
    R ≤ 367001600 * (bandTypes f n (lane g b c R (m (2*R)))).ncard := by
  have bound := C.max
  have h := C.scales (2*R) le_rfl bound
  have size := h.size
  have cov := cover_long (fun i hi => p.full i (by omega)) (by omega) h
  exact cell_mass p (by omega) (by omega) C.min h.pos (by omega)
    (h.bend.restrict (by omega) (by omega)).curve cov C.supply

theorem apart {f g : ℕ → ℕ} {n P c y R U : ℕ} {m k : ℕ → ℕ} {b : Bool}
    (l : 8*P ≤ c) (a : c+100*R<y) (e : c+100*U<y) (s : y≤c+P)
    (A : Center g b c P R m) (B : Center g b y P U k) :
    Disjoint (bandTypes f n (lane g b c R (m (2*R))))
      (bandTypes f n (lane g b y U (k (2*U)))) := by
  have := A.min
  have := B.min
  apply disjoint_band
  refine separate_slopes (m:=m) (n:=k) (by omega) (by omega) l (by omega) s ?_ ?_
  · intro S lo hi
    have h := A.scales S lo hi
    exact ⟨h.pos,h.size,h.middle (by omega)⟩
  · intro S lo hi
    have h := B.scales S lo hi
    exact ⟨h.pos,h.size,h.middle (by omega)⟩

end Extremal.Projection

/-! ## The two minima -/

/-!
# A268084. From column bounds to both extremal functions

Track a majority letter, so the number of columns is at least half
the word length. For short words the index-zero case of extend_bound
provides one anagram class. For long words we group the columns into
blocks of size one 256th of the total, rounded down.
-/

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

theorem from_columns
    (bound : ∀ {f g : ℕ → ℕ} {n P : ℕ}, Path f g n → 262144 ≤ P →
      256*P ≤ f n+1 → n ≤ 1024*P → P ≤ 147534643200 * (steps f n).ncard)
    (w : Word) (len : 4 ≤ w.length) :
    w.length ≤ 2^48 * numNonequiv w ∧ w.length ≤ 2^48 * numDistinct w := by
  suffices low : w.length ≤ 2^48 * numNonequiv w from
    ⟨low,low.trans (Nat.mul_le_mul_left _ (Set.ncard_image_le (squareSet_finite w)))⟩
  rw [show (2:ℕ)^48 = 281474976710656 by decide]
  by_cases long : 1099511627776 ≤ w.length
  · obtain ⟨a,maj⟩ : ∃ a : Bool, w.count (!a) ≤ w.count a := by
      rcases le_total (w.count true) (w.count false) with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    have sums := total w a
    have last : wt w a w.length = w.count a := by simp [wt]
    obtain ⟨g,fin,adv,flat⟩ := columns (show wt w a 0 = 0 by simp [wt]) (inc w a)
    have walk : Path (wt w a) g w.length := ⟨inc w a,fin,adv,flat⟩
    let P := (wt w a w.length+1)/256
    have size : 262144 ≤ P := by unfold P; omega
    have fit : 256*P ≤ wt w a w.length+1 := by unfold P; omega
    have span : w.length ≤ 1024*P := by unfold P; omega
    have projectedBound := bound walk size fit span
    have encoded := steps_le w a
    omega
  · have none : ∀ x, ¬ candidate 0 x := by
      rintro x ⟨_,low,mixed,broken⟩
      have := at_least_two broken mixed
      omega
    have one := extend_bound none (v:=w) len
    omega

theorem minima_from_columns
    (bound : ∀ {f g : ℕ → ℕ} {n P : ℕ}, Path f g n → 262144 ≤ P →
      256*P ≤ f n+1 → n ≤ 1024*P → P ≤ 147534643200 * (steps f n).ncard)
    (n : ℕ) (hn : 4 ≤ n) :
    n ≤ 2^48 * minNonequiv n ∧ n ≤ 2^48 * minDistinct n ∧
    minNonequiv n ≤ n/4 ∧ minDistinct n ≤ n/4 := by
  have minimum (F : Word → ℕ) (lower : ∀ w, 4 ≤ w.length → w.length ≤ 2^48 * F w) :
      n ≤ 2^48 * sInf {v : ℕ | ∃ w : Word, w.length = n ∧ F w = v} := by
    let X := {v : ℕ | ∃ w : Word, w.length = n ∧ F w = v}
    have ne : X.Nonempty := ⟨_,List.replicate n false,List.length_replicate,rfl⟩
    obtain ⟨w,hw,he⟩ := Nat.sInf_mem ne
    have low := lower w (hw.symm ▸ hn)
    rw [hw,he] at low
    exact low
  have high := upper n (by omega)
  exact ⟨minimum numNonequiv (fun w h => (from_columns bound w h).1),
    minimum numDistinct (fun w h => (from_columns bound w h).2),high.2,high.1⟩

end Extremal.Projection

namespace Extremal.Projection
open OMA.S_oeis_a268084 AbelianSquareObstruction

/- If there are few different projected widths, pack separated centers with
disjoint sets of types. Otherwise the widths themselves suffice. -/
set_option maxHeartbeats 1400000 in
theorem columns_bound {f g : ℕ → ℕ} {n P : ℕ}
    (p : Path f g n) (hp : 262144 ≤ P) (big : 256*P ≤ f n+1) (hn : n ≤ 1024*P) :
    P ≤ 147534643200 * (steps f n).ncard := by
  classical
  by_cases few : 100*262144*(projWidths g 0 (f n+1) (P/262144)).card < P
  · obtain ⟨k,hk,khi,no⟩ := missing_choice (by omega : 0<P/262144)
      (by omega : 10*(projWidths g 0 (f n+1) (P/262144)).card ≤ P/262144)
    obtain ⟨b,t,l,u,root⟩ := seed p.full hp big (by omega : 0<k) (by omega) no
    obtain ⟨S,sub,sz,ok⟩ := plentiful hp l u p.full (p.fin _ le_rfl).1 (by omega : n ≤ 2048*P)
    have chooseC (c : ℕ) : ∃ R m, c ∈ S → Center g b c P R m := by
      by_cases hc : c ∈ S
      · obtain ⟨lc,rc⟩ := Finset.mem_Ico.mp (sub hc)
        obtain ⟨R,m,H⟩ := center_exists p.full hp l u lc rc root (by omega) (by omega) few (ok c hc)
        exact ⟨R,m,fun _ => H⟩
      · exact ⟨0,fun _ => 0,fun h => False.elim (hc h)⟩
    let r := fun c => (chooseC c).choose
    let m := fun c => (chooseC c).choose_spec.choose
    have hc (c : ℕ) (h : c ∈ S) : Center g b c P (r c) (m c) :=
      (chooseC c).choose_spec.choose_spec h
    let W := fun c => bandTypes f n (lane g b c (r c) (m c (2*r c)))
    have count : S.card ≤ 201*367001600*(steps f n).ncard := by
      refine packing_bound (r:=r) (W:=W) (S:=S) (c:=367001600) p.finite ?_ ?_ ?_ ?_
      · intro x hx
        have := (hc x hx).min
        omega
      · exact fun _ _ _ h => h.1
      · intro x hx
        obtain ⟨lx,rx⟩ := Finset.mem_Ico.mp (sub hx)
        exact mass p (by omega) (by omega) (hc x hx)
      · intro x hx y hy a e
        obtain ⟨lx,rx⟩ := Finset.mem_Ico.mp (sub hx)
        obtain ⟨ly,ry⟩ := Finset.mem_Ico.mp (sub hy)
        exact apart (by omega) a e (by omega) (hc x hx) (hc y hy)
    omega
  · have count := scale_bound (P:=projWidths g 0 (f n+1) (P/262144)) p.finite (by
      intro d hd
      obtain ⟨pos,_,j,u,v,z,_,fit,a,b,c,eq⟩ := mem_projWidths.mp hd
      have st := steps_of_on p.fin p.adv p.flat pos (by omega : j+2*d ≤ f n) a b c eq
      exact ⟨(v-u,d),st,0,by decide,by simp⟩)
    omega

/-- Every binary word of length at least four has linearly many
inequivalent abelian squares, hence also linearly many distinct ones. -/
theorem linear_word (w : Word) (len : 4 ≤ w.length) :
    w.length ≤ 2^48 * numNonequiv w ∧ w.length ≤ 2^48 * numDistinct w :=
  from_columns columns_bound w len

/-- The two extremal functions in OEIS A268084 have linear growth. -/
theorem linear_minima (n : ℕ) (hn : 4 ≤ n) :
    n ≤ 2^48 * minNonequiv n ∧ n ≤ 2^48 * minDistinct n ∧
    minNonequiv n ≤ n/4 ∧ minDistinct n ≤ n/4 :=
  minima_from_columns columns_bound n hn

end Extremal.Projection
