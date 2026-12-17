import A268084Even

/-!
# A268084. Testing one parity of the starting position

For a fixed starting parity, colour prefix positions s+2i by the parity
of their number of ones. Among two complementary distances d and
2k+1−d at least one has same-colour endpoints, by an odd cycle argument.

Theorem phase_lower gives both lower bounds whenever each same-colour
distance in the first 4k letters (or a shift) is a realized half-length
somewhere in the word. Theorem phase_witness gives the strict version
needed for the mixed classification. Any mixed nonalternating exception
of length 4k+3 must violate this property for each parity separately
when all 2k+1 possible half-lengths are tested.

A sufficient open condition remains in criterion_phase.
-/

namespace Extremal.Parity
open OMA.S_oeis_a268084 AbelianSquareObstruction

/-- A two-colouring cannot flip along every edge of an odd cycle.
Here we use steps forward by x or backward by y on x+y positions. -/
theorem flip_pair (g : ℕ → ℕ) {x y k : ℕ} (_hx : 0 < x) (hy : 0 < y)
    (sum : x+y = 2*k+1) :
    (∃ i, i+x ≤ 2*k ∧ g (i+x)%2 = g i%2) ∨
    (∃ i, i+y ≤ 2*k ∧ g (i+y)%2 = g i%2) := by
  by_contra! h
  let m := 2*k+1
  have hm : 0 < m := by unfold m; omega
  have flip (i : ℕ) (hi : i < m) : g ((i+x)%m)%2 ≠ g i%2 := by
    by_cases le : i+x < m
    · rw [Nat.mod_eq_of_lt le]
      exact h.1 i (by unfold m at le; omega)
    have e : (i+x)%m = i-y := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      unfold m; omega
    have q := h.2 (i-y) (by unfold m at *; omega)
    rw [Nat.sub_add_cancel (by unfold m at *; omega)] at q
    rw [e]
    exact Ne.symm q
  have step (j : ℕ) : g ((j*x)%m)%2 = (g 0 + j)%2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have f := flip _ (Nat.mod_lt (j*x) hm)
      rw [Nat.mod_add_mod] at f
      rw [Nat.succ_mul]
      omega
  have h' := step m
  rw [Nat.mul_mod_right,Nat.add_mod] at h'
  unfold m at h'
  omega

/-- A half-length is charged only if it is missing and has at least
one even-weight window starting at the chosen parity of position. -/
noncomputable def phaseMiss (w : Word) (s k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (2*k)).filter (fun d => d ∉ realized w ∧
    ∃ i, i+d ≤ 2*k ∧ wt w true (s+2*(i+d))%2 = wt w true (s+2*i)%2)

theorem phase_cover (w : Word) (s k : ℕ) :
    k ≤ (realized w).card + (phaseMiss w s k).card := by
  classical
  let D := realized w ∪ phaseMiss w s k
  let f (d : ℕ) := min d (2*k+1-d)
  have good (d : ℕ) (ld : 1 ≤ d) (hd : d ≤ 2*k)
      (hit : ∃ i, i+d ≤ 2*k ∧ wt w true (s+2*(i+d))%2 = wt w true (s+2*i)%2) :
      d ∈ D := by
    by_cases e : d ∈ realized w
    · exact Finset.mem_union.mpr (.inl e)
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ld,hd⟩,e,hit⟩))
  have cover : Finset.Icc 1 k ⊆ D.image f := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    apply Finset.mem_image.mpr
    rcases flip_pair (fun i => wt w true (s+2*i)) (x:=d) (y:=2*k+1-d)
      (k:=k) lo (by omega) (by omega) with u|v
    · exact ⟨d,good _ lo (by omega) u,by unfold f; omega⟩
    · exact ⟨2*k+1-d,good _ (by omega) (by omega) v,by unfold f; omega⟩
  have h := (Finset.card_le_card cover).trans Finset.card_image_le
  rw [Nat.card_Icc] at h
  exact le_trans (by omega : k ≤ D.card) (Finset.card_union_le _ _)

/-- An extremal colouring with no unaccounted same-colour difference.
If 1 is represented, all positions from 0 to k have the same colour. -/
theorem rigid_colour (g : ℕ → ℕ) {A : Finset ℕ} {k : ℕ}
    (cap : A.card ≤ k) (one : 1 ∈ A)
    (hit : ∀ d, 1 ≤ d → ∀ i, i+d ≤ 2*k+1 → g (i+d)%2 = g i%2 → d ∈ A) :
    A.card = k ∧ ∀ i ≤ k, g i%2 = g 0%2 := by
  let f (d : ℕ) := min d (2*k+1-d)
  have cover : Finset.Icc 1 k ⊆ A.image f := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    apply Finset.mem_image.mpr
    rcases flip_pair g (x:=d) (y:=2*k+1-d) (k:=k) lo (by omega) (by omega) with
      ⟨i,l,e⟩|⟨i,l,e⟩
    · exact ⟨d,hit _ lo i (by omega) e,by unfold f; omega⟩
    · exact ⟨2*k+1-d,hit _ (by omega) i (by omega) e,by unfold f; omega⟩
  have l := Finset.card_le_card cover
  rw [Nat.card_Icc] at l
  have r : (A.image f).card ≤ A.card := Finset.card_image_le
  have all := Finset.eq_of_subset_of_card_le cover (by rw [Nat.card_Icc]; omega)
  have inj : Set.InjOn f ↑A := Finset.card_image_iff.mp (by omega)
  have span (d : ℕ) (hd : d ∈ A) : 1 ≤ d ∧ d ≤ 2*k := by
    have u := Finset.mem_image_of_mem f hd
    rw [←all] at u
    have v := Finset.mem_Icc.mp u
    unfold f at v; omega
  have endpt : g (2*k+1)%2 ≠ g 0%2 := by
    intro e
    have := span _ (hit (2*k+1) (by omega) 0 (by omega) (by simpa using e))
    omega
  have anti (d : ℕ) (hd : 0<d) (na : d ∉ A) (i : ℕ) (fit : i+d ≤ 2*k+1) :
      g (i+d)%2 ≠ g i%2 := fun he => na (hit d hd i fit he)
  have colour (d : ℕ) (hd : d ∈ A) : g d%2 = g 0%2 := by
    have fit := span d hd
    have opp : 2*k+1-d ∉ A := by
      intro h
      have := inj (x₁:=d) (x₂:=2*k+1-d) hd h (by unfold f; omega)
      omega
    have t := anti (2*k+1-d) (by omega) opp d (by omega)
    rw [show d+(2*k+1-d)=2*k+1 by omega] at t
    omega
  refine ⟨by omega,?_⟩
  intro d hd
  by_contra! diff
  have pos : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e] at diff; contradiction)
  have na : d ∉ A := fun h => diff (colour d h)
  have fst := colour _ one
  have flip := anti d pos na 1 (by omega)
  rw [Nat.add_comm 1 d] at flip
  have nb : d+1 ∉ A := by
    intro h
    have := colour _ h
    omega
  have same (j : ℕ) (hj : j ≤ d) : g j%2 = g 0%2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have a := anti d pos na (j+1) (by omega)
      have b := anti (d+1) (by omega) nb j (by omega)
      rw [show j+1+d=j+(d+1) by omega] at a
      specialize ih (by omega)
      omega
  exact diff (same d le_rfl)

theorem uniform_types {w : Word} (tight : numNonequiv w ≤ (realized w).card) :
    Set.InjOn (fun m : Multiset Bool => m.card/2) (types w) := by
  classical
  let f := fun m : Multiset Bool => m.card/2
  have sub : (↑(realized w) : Set ℕ) ⊆ f '' types w := by
    intro d hd
    obtain ⟨_,v,hv,ev⟩ := Finset.mem_filter.mp (show d ∈ realized w from hd)
    exact ⟨↑v,⟨v,hv,rfl⟩,by simp only [f,Multiset.coe_card,ev]; omega⟩
  have lb := Set.ncard_le_ncard sub ((types_finite w).image f)
  rw [Set.ncard_coe_finset] at lb
  exact Set.injOn_of_ncard_image_eq
    (le_antisymm (Set.ncard_image_le (types_finite w)) (tight.trans lb)) (types_finite w)

theorem rigid_pairs {w : Word} (tight : numNonequiv w ≤ (realized w).card)
    {a : Bool} (aa : [a,a] <:+: w) (i : ℕ) (fit : i+2 ≤ w.length)
    (eq : wt w true (i+2)%2 = wt w true i%2) :
    wt w (!a) (i+2) = wt w (!a) i := by
  have h := inc w true i (by omega)
  have g := inc w true (i+1) (by omega)
  rw [show i+1+1=i+2 by omega] at g
  let x := wt w true (i+1) - wt w true i
  obtain ⟨z,hz,lz,cz⟩ := tally (w:=w) (a:=true) (i:=i) (d:=1) (x:=x)
    (by decide) fit (by unfold x; omega) (by change wt w true (i+2) = _; unfold x; omega)
  have t : (↑([a,a] : Word) : Multiset Bool) ∈ types w :=
    ⟨[a,a],⟨aa,joined (s:=[a]) (by simp) (.refl _)⟩,rfl⟩
  have tz : (↑z : Multiset Bool) ∈ types w := ⟨z,hz,rfl⟩
  have e : (↑z : Multiset Bool) = ↑([a,a] : Word) :=
    uniform_types tight tz t (by simp [lz])
  have p : z.Perm ([a,a] : Word) := Multiset.coe_eq_coe.mp e
  rw [p.count_eq] at cz
  have := weights w fit
  have := weights (i:=i) w (by omega)
  unfold x at cz
  cases a <;> simp at cz ⊢ <;> omega

/-- In either phase separately, every mixed nonalternating exception
would have a missing half-length with an even-total window. -/
theorem phase_witness {w : Word} {k : ℕ} (h : candidate k w) (s : ℕ) (hs : s ≤ 1) :
    ∃ d i, 1 ≤ d ∧ i+d ≤ 2*k+1 ∧ d ∉ realized w ∧
       wt w true (s+2*(i+d))%2 = wt w true (s+2*i)%2 := by
  classical
  obtain ⟨len,low,mix,nonalt⟩ := h
  obtain ⟨a,aa⟩ := double_of_break nonalt
  have one : 1 ∈ realized w := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),[a,a],
      ⟨aa,joined (s:=[a]) (by simp) (.refl _)⟩,rfl⟩
  by_contra! miss
  have cover (d : ℕ) (hd : 1 ≤ d) (i : ℕ) (hi : i+d ≤ 2*k+1)
      (eq : wt w true (s+2*(i+d))%2 = wt w true (s+2*i)%2) : d ∈ realized w := by
    by_contra n
    exact miss d i hd hi n eq
  obtain ⟨size,col⟩ := rigid_colour (fun j => wt w true (s+2*j)) ((realized_le w).trans low) one cover
  have wt0 (j : ℕ) (hj : j ≤ k) : wt w (!a) (s+2*j) = wt w (!a) s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := (col _ hj).trans (col j (by omega)).symm
      rw [show s+2*(j+1)=s+2*j+2 by omega] at e ⊢
      exact (rigid_pairs (low.trans size.symm.le) aa _ (by omega) e).trans (ih (by omega))
  let v := (w.drop s).take (2*k)
  have lv : v.length = 2*k := by
    simp only [v,List.length_take,List.length_drop]; omega
  have vz : v.count (!a) = 0 := by
    have := wt0 k le_rfl
    unfold wt at this
    rw [List.take_add,List.count_append] at this
    unfold v; omega
  have vi : v <:+: w := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have pv : v = R a (2*k) := by simpa [lv] using outside_constant v vz
  rw [pv] at vi
  have b := budget a vi (s:=0) ⟨[],w,by simp [R]⟩
  have := pos_m mix
  omega

/-- A sufficient condition for the lower bounds at any length.
Here it is enough to inspect a single phase of the first 4k letters. -/
theorem phase_lower {w : Word} {s k : ℕ} (h : phaseMiss w s k = ∅) :
    k ≤ numNonequiv w ∧ k ≤ numDistinct w := by
  have b := phase_cover w s k
  rw [h,Finset.card_empty,Nat.add_zero] at b
  have c := b.trans (realized_le w)
  exact ⟨c,c.trans (Set.ncard_image_le (squareSet_finite w))⟩

theorem criterion_phase
    (h : ∀ k w, critical k w →
      (∀ s ≤ 1, ∃ d i, 1 ≤ d ∧ i+d ≤ 2*k+1 ∧ d ∉ realized w ∧
       wt w true (s+2*(i+d))%2 = wt w true (s+2*i)%2) → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply criterion
  intro k w bad
  apply h k w bad
  obtain ⟨_,len,ct,mix,na,_⟩ := bad
  exact phase_witness ⟨len,ct.le,mix,na⟩
end Extremal.Parity
