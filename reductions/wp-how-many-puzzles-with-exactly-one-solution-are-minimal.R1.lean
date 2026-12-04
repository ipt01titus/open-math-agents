import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

-- Reduction of the labelled minimal Sudoku count. Credit: @ipt01titus
namespace OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R1

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- Count the central layers after fixing the first row of the completion.
The factor restores all digit labels. Both inequalities are open subgoals. -/
def H1 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let central := Nat.card {p : Normal //
    Nat.card {x : Cell // p.val x ≠ none} ∈ Set.Icc 23 30}
  30 * 10 ^ 36 ≤ 362880 * central ∧ 362880 * central ≤ 318 * 10 ^ 35

/-- The sparse layers, counted with all digit labels. An integer enumeration bounds
them by 174959326352586055447470400186176000. Its formalization is this step.
For each digit multiplicity, enumerate placements using distinct rows, columns
and boxes. Count by the chosen boxes and the independent choices of local rows
within bands and local columns within stacks. For j = 0,...,9 the counts are
F = [1,81,2430,34506,247860,901044,1586304,1259712,419904,46656].
For placements containing a prescribed cell they are
A = [0,1,60,1278,12240,55620,117504,108864,41472,5184].
For a prescribed nonpeer pair the maxima are
B = [0,0,1,45,678,4266,11664,13392,6048,864]; compare pairs in the same band
or stack with pairs in different bands and stacks. If t cells are occupied,
write t = 9q+r, with r<9. At least P = 2(9*choose(q,2)+rq) pairs are peers.
The first two inclusion-exclusion terms bound the number of placements hitting
the occupied cells below by max(0,t*A[j]-(choose(t,2)-P)*B[j]). Subtract this
from F[j], also cap by choose(81-t,j), and multiply the successive bounds in
decreasing order of digit multiplicity. Sum over labelled multiplicity profiles
of weight at most 20 with at most one zero. Swapping two absent digits would
violate uniqueness. See the project note for the cumulative totals. -/
def H2 : Prop :=
  Nat.card {p : Puzzle // IsMinimal p ∧ Nat.card {x : Cell // p x ≠ none} ≤ 20} ≤ 175 * 10 ^ 33

/-- Only two small intermediate layers and the dense layers through sixty remain. -/
def H3 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let rest := Nat.card {p : Normal //
    let k := Nat.card {x : Cell // p.val x ≠ none}
    k ∈ Set.Icc 21 22 ∨ k ∈ Set.Icc 31 60}
  362880 * rest ≤ 25 * 10 ^ 33

lemma relabel_solution (e : Equiv.Perm Digit) {p : Puzzle} {g : Grid}
    (hg : IsSolution p g) :
    IsSolution (fun x => e.optionCongr (p x)) (fun x => e (g x)) := by
  refine ⟨fun x y hxy hgroup => e.injective.ne (hg.1 x y hxy hgroup), ?_⟩
  intro x d hx
  have hc : p x = some (e.symm d) := e.optionCongr.injective (by simpa using hx)
  change e (g x) = d
  rw [hg.2 x _ hc, e.apply_symm_apply]

lemma relabel_proper (e : Equiv.Perm Digit) {p : Puzzle} (hp : IsProper p) :
    IsProper (fun x => e.optionCongr (p x)) := by
  obtain ⟨g, hg, hu⟩ := hp
  refine ⟨fun x => e (g x), relabel_solution e hg, ?_⟩
  intro k hk
  have hk' : IsSolution p (fun x => e.symm (k x)) := by
    simpa only [Equiv.optionCongr_symm, Equiv.symm_apply_apply] using relabel_solution e.symm hk
  have h := hu _ hk'
  funext x
  exact e.symm_apply_eq.mp (congrFun h x)

lemma relabel_erase (e : Equiv.Perm Digit) (p : Puzzle) (x : Cell) :
    eraseClue (fun y => e.optionCongr (p y)) x =
      fun y => e.optionCongr (eraseClue p x y) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [eraseClue]
  · simp [eraseClue, Function.update_of_ne h]

lemma relabel_minimal (e : Equiv.Perm Digit) {p : Puzzle} (hp : IsMinimal p) :
    IsMinimal (fun x => e.optionCongr (p x)) := by
  refine ⟨relabel_proper e hp.1, ?_⟩
  intro x hx he
  have hx' : p x ≠ none := fun h => hx (by simp [h])
  rw [relabel_erase] at he
  apply hp.2 x hx'
  simpa only [Equiv.optionCongr_symm, Equiv.symm_apply_apply] using relabel_proper e.symm he

lemma relabel_clue_count (e : Equiv.Perm Digit) (p : Puzzle) :
    Nat.card {x : Cell // e.optionCongr (p x) ≠ none} = Nat.card {x : Cell // p x ≠ none} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  cases h : p x <;> simp

/-- The first row of the completed grid distinguishes all digit relabelings,
even when the puzzle itself contains no clues in that row. -/
lemma count_normalized_by_size (P : ℕ → Prop) :
    Nat.card {p : Puzzle // IsMinimal p ∧ P (Nat.card {x : Cell // p x ≠ none})} =
      362880 * Nat.card {p : {q : Puzzle // IsMinimal q ∧
        ∃ g, IsSolution q g ∧ ∀ j : Digit, g (0, j) = j} //
          P (Nat.card {x : Cell // p.val x ≠ none})} := by
  classical
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let Restricted := {p : Normal // P (Nat.card {x : Cell // p.val x ≠ none})}
  let expand : Equiv.Perm Digit × Restricted →
      {p : Puzzle // IsMinimal p ∧ P (Nat.card {x : Cell // p x ≠ none})} :=
    fun ⟨e, p⟩ => ⟨fun x => e.optionCongr (p.val.val x), relabel_minimal e p.val.property.1,
      by rw [relabel_clue_count]; exact p.property⟩
  have inj : Function.Injective expand := by
    rintro ⟨e, p⟩ ⟨f, q⟩ heq
    have same : (fun x => e.optionCongr (p.val.val x)) = (fun x => f.optionCongr (q.val.val x)) :=
      congrArg Subtype.val heq
    obtain ⟨g, hg, hrow⟩ := p.val.property.2
    obtain ⟨k, hk, krow⟩ := q.val.property.2
    have hg' := relabel_solution e hg
    rw [same] at hg'
    have hsol := (relabel_proper f q.val.property.1.1).unique hg' (relabel_solution f hk)
    have hef : e = f := by
      apply Equiv.ext
      intro j
      simpa only [hrow, krow] using congrFun hsol (0, j)
    subst f
    have hpq : p = q := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact e.optionCongr.injective (congrFun same x)
    subst q
    rfl
  have surj : Function.Surjective expand := by
    intro p
    obtain ⟨g, hg, _⟩ := p.property.1.1
    have hi : Function.Injective (fun j : Digit => g (0, j)) := by
      intro i j h
      by_contra hij
      exact hg.1 (0, i) (0, j) (fun he => hij (congrArg Prod.snd he)) (Or.inl rfl) h
    let e : Equiv.Perm Digit := Equiv.ofBijective (fun j : Digit => g (0, j))
      ⟨hi, Finite.surjective_of_injective hi⟩
    let q : Normal := ⟨fun x => e.symm.optionCongr (p.val x),
      relabel_minimal e.symm p.property.1, fun x => e.symm (g x),
      relabel_solution e.symm hg, fun j => e.symm_apply_apply j⟩
    have hq : P (Nat.card {x : Cell // q.val x ≠ none}) := by
      change P (Nat.card {x : Cell // e.symm.optionCongr (p.val x) ≠ none})
      rw [relabel_clue_count]
      exact p.property.2
    refine ⟨(e, ⟨q, hq⟩), Subtype.ext ?_⟩
    funext x
    exact e.optionCongr.apply_symm_apply (p.val x)
  have hc := Nat.card_congr (Equiv.ofBijective expand ⟨inj, surj⟩)
  have hperm : Nat.card (Equiv.Perm Digit) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Nat.card_prod, hperm] at hc
  exact hc.symm

lemma count_normalized :
    minimalCount = 362880 * Nat.card {p : Puzzle // IsMinimal p ∧
      ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j} := by
  have h := count_normalized_by_size (fun _ => True)
  simpa only [and_true, Nat.card_subtype_true, minimalCount] using h

lemma deletion_witness {p : Puzzle} {g : Grid} (hp : IsMinimal p) (hg : IsSolution p g)
    (x : Cell) (hx : p x ≠ none) :
    ∃ h, IsSolution (eraseClue p x) h ∧ h x ≠ g x := by
  by_contra! h
  apply hp.2 x hx
  have he : IsSolution (eraseClue p x) g := by
    refine ⟨hg.1, ?_⟩
    intro y d hy
    by_cases hxy : y = x
    · subst y
      simp [eraseClue] at hy
    · exact hg.2 y d (by simpa [eraseClue, Function.update_of_ne hxy] using hy)
  refine ⟨g, he, ?_⟩
  intro k hk
  apply hp.1.unique _ hg
  refine ⟨hk.1, ?_⟩
  intro y d hy
  by_cases hxy : y = x
  · subst y
    exact (h k hk).trans (hg.2 x d hy)
  · exact hk.2 y d (by simpa [eraseClue, Function.update_of_ne hxy] using hy)

lemma unit_digit_sum {g : Grid} (hg : IsValidGrid g) (u : Digit → Cell)
    (hu : Function.Injective u) (hs : ∀ i j, SameGroup (u i) (u j)) :
    ∑ i, ((g (u i)).val : ℚ) = ∑ d : Digit, (d.val : ℚ) := by
  have hi : Function.Injective (fun i => g (u i)) := by
    intro i j h
    by_contra hne
    exact hg _ _ (hu.ne hne) (hs i j) h
  exact (Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩).sum_comp
    (fun d : Digit => (d.val : ℚ))

/- Witness differences have zero sums on Sudoku units. The last row, the
last column, and four corners of boxes can be reconstructed from sixty cells. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma sixty_coordinates :
    ∃ E : Finset Cell, E.card = 60 ∧ ∀ z : Cell → ℚ,
      (∀ u : Digit → Cell, Function.Injective u →
        (∀ i j, SameGroup (u i) (u j)) → ∑ i, z (u i) = 0) →
      (∀ x ∈ E, z x = 0) → ∀ x, z x = 0 := by
  let level (x : Cell) : ℕ :=
    if x.1 = 8 then 3 else if x.2 = 8 then 2 else
      if (x.1 = 2 ∨ x.1 = 5) ∧ (x.2 = 2 ∨ x.2 = 5) then 1 else 0
  let unitAt (x : Cell) (t : Digit) : Cell :=
    if x.1 = 8 then (t, x.2) else if x.2 = 8 then (x.1, t) else
      (Fin.ofNat 9 (3 * (x.1.val / 3) + t.val / 3),
       Fin.ofNat 9 (3 * (x.2.val / 3) + t.val % 3))
  let E := Finset.univ.filter (fun x => level x = 0)
  have size : E.card = 60 := by decide +revert
  have cert : ∀ x : Cell, level x ≠ 0 →
      unitAt x 8 = x ∧ Function.Injective (unitAt x) ∧
      (∀ i j, SameGroup (unitAt x i) (unitAt x j)) ∧
      ∀ j : Digit, j ≠ 8 → level (unitAt x j) < level x := by
    unfold SameGroup
    decide +revert
  refine ⟨E, size, ?_⟩
  intro z hu hz
  have go : ∀ n : ℕ, ∀ x : Cell, level x = n → z x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases h0 : level x = 0
      · exact hz x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      obtain ⟨hpos, hi, hs, hlt⟩ := cert x h0
      have one : ∑ j, z (unitAt x j) = z (unitAt x 8) :=
        Finset.sum_eq_single_of_mem 8 (Finset.mem_univ _) (fun j _ hj =>
          ih _ (hx ▸ hlt j hj) _ rfl)
      rw [← hpos, ← one]
      exact hu _ hi hs
  exact fun x => go _ x rfl

lemma minimal_clues_le_sixty (p : Puzzle) (hp : IsMinimal p) :
    Nat.card {x : Cell // p x ≠ none} ≤ 60 := by
  classical
  obtain ⟨g, hg, _⟩ := hp.1
  let Clue := {x : Cell // p x ≠ none}
  have hw (i : Clue) := deletion_witness hp hg i.val i.property
  choose alt ha hd using hw
  let w (i : Clue) (x : Cell) : ℚ := ((alt i x).val : ℚ) - ((g x).val : ℚ)
  have diag (i : Clue) : w i i.val ≠ 0 := by
    simpa [w, sub_ne_zero, Fin.val_inj] using hd i
  have off (i j : Clue) (hne : i ≠ j) : w i j.val = 0 := by
    have hij : j.val ≠ i.val := fun h => hne (Subtype.ext h.symm)
    obtain ⟨d, h⟩ := Option.ne_none_iff_exists'.mp j.property
    have h' : eraseClue p i.val j.val = some d := by
      simpa only [eraseClue, Function.update_of_ne hij] using h
    simp only [w, (ha i).2 _ _ h', hg.2 _ _ h, sub_self]
  obtain ⟨E, hsize, determine⟩ := sixty_coordinates
  let v (i : Clue) (x : E) : ℚ := w i x.val
  have ind : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h i
    let z (x : Cell) := ∑ j : Clue, a j * w j x
    have van : ∀ x, z x = 0 := by
      apply determine _
      · intro u hi hs
        simp only [z, w]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        rw [← Finset.mul_sum, Finset.sum_sub_distrib,
          unit_digit_sum (ha j).1 u hi hs, unit_digit_sum hg.1 u hi hs, sub_self, mul_zero]
      · intro x hx
        have h' := congrFun h (⟨x, hx⟩ : E)
        simpa [z, v, Finset.sum_apply] using h'
    have one : z i.val = a i * w i i.val :=
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji => by rw [off j i hji, mul_zero])
    exact (mul_eq_zero.mp (one.symm.trans (van i.val))).resolve_right (diag i)
  have bound := ind.fintype_card_le_finrank
  simpa [Clue, Nat.card_eq_fintype_card, Module.finrank_pi, hsize] using bound


theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal.main := by
  classical
  intro hcentral hsparse hrest
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let k (p : Normal) := Nat.card {x : Cell // p.val x ≠ none}
  let central (p : Normal) := k p ∈ Set.Icc 23 30
  let low (p : Normal) := k p ≤ 20
  let rest (p : Normal) := k p ∈ Set.Icc 21 22 ∨ k p ∈ Set.Icc 31 60
  have cap (p : Normal) : k p ≤ 60 := minimal_clues_le_sixty _ p.property.1
  let Tail := {p : Normal // ¬ central p}
  have split := Nat.card_congr (Equiv.sumCompl central)
  have tail := Nat.card_congr (Equiv.sumCompl (fun p : Tail => low p.val))
  rw [Nat.card_sum] at split tail
  have heLow : Nat.card {p : Tail // low p.val} = Nat.card {p : Normal // low p} := by
    apply Nat.card_congr
    apply Equiv.subtypeSubtypeEquivSubtype
    intro x h
    simp only [low, central, Set.mem_Icc] at *
    omega
  have heRest : Nat.card {p : Tail // ¬ low p.val} = Nat.card {p : Normal // rest p} := by
    apply Nat.card_congr
    refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun p => ¬ central p) (fun p => ¬ low p)).trans ?_
    apply Equiv.subtypeEquivRight
    intro p
    have := cap p
    simp only [central, low, rest, Set.mem_Icc]
    omega
  rw [heLow, heRest] at tail
  change 30 * 10 ^ 36 ≤ 362880 * Nat.card {p : Normal // central p} ∧
    362880 * Nat.card {p : Normal // central p} ≤ 318 * 10 ^ 35 at hcentral
  change 362880 * Nat.card {p : Normal // rest p} ≤ 25 * 10 ^ 33 at hrest
  unfold H2 at hsparse
  rw [count_normalized_by_size (fun n => n ≤ 20)] at hsparse
  change 362880 * Nat.card {p : Normal // low p} ≤ 175 * 10 ^ 33 at hsparse
  rw [count_normalized]
  change 30 * 10 ^ 36 ≤ 362880 * Nat.card Normal ∧ 362880 * Nat.card Normal ≤ 32 * 10 ^ 36
  change Nat.card {p : Normal // central p} + Nat.card Tail = Nat.card Normal at split
  rw [← split, ← tail, Nat.mul_add, Nat.mul_add]
  omega

end OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R1
