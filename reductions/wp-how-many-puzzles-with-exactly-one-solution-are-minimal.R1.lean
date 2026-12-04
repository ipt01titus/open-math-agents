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

/-- Only two small intermediate layers and the dense layers through fifty remain. -/
def H3 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let rest := Nat.card {p : Normal //
    let k := Nat.card {x : Cell // p.val x ≠ none}
    k ∈ Set.Icc 21 22 ∨ k ∈ Set.Icc 31 50}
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

lemma digit_in_unit {g : Grid} (hg : IsValidGrid g) (u : Digit → Cell)
    (hu : Function.Injective u) (hs : ∀ i j, SameGroup (u i) (u j)) (d : Digit) :
    ∃ i, g (u i) = d := by
  apply Finite.surjective_of_injective (f := fun i => g (u i)) _ d
  intro i j h
  by_contra hn
  exact hg _ _ (hu.ne hn) (hs i j) h

lemma digit_in_box {g : Grid} (hg : IsValidGrid g) (b s : Fin 3) (d : Digit) :
    ∃ x : Cell, g x = d ∧ x.1.val / 3 = b.val ∧ x.2.val / 3 = s.val := by
  let u (t : Digit) : Cell :=
    (⟨3*b.val + t.val/3, by omega⟩, ⟨3*s.val + t.val%3, by omega⟩)
  have band (i : Digit) : (u i).1.val / 3 = b.val := by dsimp [u]; omega
  have stack (i : Digit) : (u i).2.val / 3 = s.val := by dsimp [u]; omega
  have hi : Function.Injective u := by
    intro i j h
    have hr := congrArg (fun x : Cell => x.1.val) h
    have hc := congrArg (fun x : Cell => x.2.val) h
    dsimp [u] at hr hc
    apply Fin.ext
    omega
  obtain ⟨i,h⟩ := digit_in_unit hg u hi
    (fun i j => Or.inr (Or.inr ⟨(band i).trans (band j).symm, (stack i).trans (stack j).symm⟩)) d
  exact ⟨_,h,band i,stack i⟩

/-- For each digit a minimal puzzle leaves an occurrence blank in all three
bands or in all three stacks. A full band and a full stack for that digit
would force the clue in their intersection even after it was removed. -/
lemma missing_in_strips {p : Puzzle} {g : Grid} (hp : IsMinimal p) (hg : IsSolution p g) (d : Digit) :
    (∀ b : Fin 3, ∃ x : Cell, g x = d ∧ p x = none ∧ x.1.val / 3 = b.val) ∨
    (∀ s : Fin 3, ∃ x : Cell, g x = d ∧ p x = none ∧ x.2.val / 3 = s.val) := by
  by_contra! bad
  obtain ⟨⟨b, hb⟩, ⟨s, hs⟩⟩ := bad
  obtain ⟨x, hx, xb, xs⟩ := digit_in_box hg.1 b s d
  have clue : p x ≠ none := fun h => hb x hx h xb
  obtain ⟨h,hh,hd⟩ := deletion_witness hp hg x clue
  obtain ⟨z, hz, zb, zs⟩ := digit_in_box hh.1 b s d
  have agree (y : Cell) (hy : g y = d) (hne : y ≠ x) (hcl : p y ≠ none) : h y = d := by
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hcl
    have orig := hg.2 y v hv
    have after := hh.2 y v (by simpa [eraseClue, Function.update_of_ne hne] using hv)
    exact after.trans (orig.symm.trans hy)
  have same (y : Cell) (hy : g y = d) (hne : y ≠ x) (hcl : p y ≠ none)
      (peer : SameGroup z y) : False := by
    have hzy : z = y := by
      by_contra hn
      exact hh.1 _ _ hn peer (hz.trans (agree y hy hne hcl).symm)
    subst y
    exact hg.1 _ _ hne (Or.inr (Or.inr ⟨zb.trans xb.symm,zs.trans xs.symm⟩)) (hy.trans hx.symm)
  have row : z.1 = x.1 := by
    by_contra hne
    obtain ⟨j,hj⟩ := digit_in_unit hg.1 (fun j => (z.1,j))
      (fun _ _ h => congrArg Prod.snd h) (fun _ _ => Or.inl rfl) d
    exact same (z.1,j) hj (fun he => by
      have hr := congrArg (fun t : Cell => t.1) he
      exact hne hr)
      (fun hn => hb _ hj hn zb) (Or.inl rfl)
  have col : z.2 = x.2 := by
    by_contra hne
    obtain ⟨i,hi⟩ := digit_in_unit hg.1 (fun i => (i,z.2))
      (fun _ _ h => congrArg Prod.fst h) (fun _ _ => Or.inr (Or.inl rfl)) d
    exact same (i,z.2) hi (fun he => by
      have hc := congrArg (fun t : Cell => t.2) he
      exact hne hc)
      (fun hn => hs _ hi hn zs) (Or.inr (Or.inl rfl))
  have zx : z = x := Prod.ext row col
  rw [zx] at hz
  exact hd (hz.trans hx.symm)

lemma minimal_clues_le_fifty_four (p : Puzzle) (hp : IsMinimal p) :
    Nat.card {x : Cell // p x ≠ none} ≤ 54 := by
  classical
  obtain ⟨g, hg, _⟩ := hp.1
  have picks (d : Digit) : ∃ f : Fin 3 → Cell, Function.Injective f ∧
      ∀ i, g (f i) = d ∧ p (f i) = none := by
    rcases missing_in_strips hp hg d with h | h <;> choose f hv hn hs using h <;>
      exact ⟨f, fun i j he => Fin.ext (by rw [← hs i, he, hs j]), fun i => ⟨hv i,hn i⟩⟩
  choose f hi hv using picks
  let F (z : Digit × Fin 3) : {x : Cell // p x = none} := ⟨f z.1 z.2, (hv _ _).2⟩
  have inj : Function.Injective F := by
    rintro ⟨d,i⟩ ⟨e,j⟩ h
    have heq : f d i = f e j := congrArg Subtype.val h
    have deq : d = e := (hv d i).1.symm.trans ((congrArg g heq).trans (hv e j).1)
    subst e
    exact Prod.ext rfl (hi d heq)
  have hb := Fintype.card_le_of_injective F inj
  have hall := Fintype.card_subtype_compl (fun x : Cell => p x = none)
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hb hall ⊢
  omega

/-- A replacement arc is accompanied by a free arc entering its first
vertex and a free arc leaving its second vertex. When only three original
occurrences are blank this allows at most three replacement arcs. -/
lemma replacement_arc_budget (H : Finset Digit) (W O : Finset Cell)
    (hlo : 3 ≤ H.card) (hhi : H.card ≤ 6)
    (hw : W ⊆ H.offDiag) (ho : O ⊆ H.offDiag) (hd : Disjoint W O)
    (path : ∀ x ∈ W, x.1 ∈ O.image Prod.snd ∧ x.2 ∈ O.image Prod.fst) :
    3 * W.card + 60 ≤ 23 * H.card := by
  classical
  let A := O.image Prod.snd
  let B := O.image Prod.fst
  have ha : A ⊆ H := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_offDiag.mp (ho hz)).2.1
  have hb : B ⊆ H := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_offDiag.mp (ho hz)).1
  have free := Finset.card_le_card (Finset.union_subset hw ho)
  rw [Finset.card_union_of_disjoint hd, Finset.offDiag_card] at free
  have ac : A.card ≤ O.card := Finset.card_image_le
  have bc : B.card ≤ O.card := Finset.card_image_le
  have sub : W ∪ (A ∩ B).diag ⊆ A ×ˢ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_product.mpr (path x hx)
    · obtain ⟨hi, he⟩ := Finset.mem_diag.mp hx
      exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hi).1, he ▸ (Finset.mem_inter.mp hi).2⟩
  have dis : Disjoint W (A ∩ B).diag := Finset.disjoint_left.mpr (fun x hx hh =>
    (Finset.mem_offDiag.mp (hw hx)).2.2 (Finset.mem_diag.mp hh).2)
  have size := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.diag_card, Finset.card_product] at size
  have ov := Finset.card_union_add_card_inter A B
  have un := Finset.card_le_card (Finset.union_subset ha hb)
  have small (t : ℕ) (ht : O.card ≤ t) : W.card ≤ t*t :=
    (Nat.le_add_right _ _).trans (size.trans (Nat.mul_le_mul (ac.trans ht) (bc.trans ht)))
  rcases (show H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 by omega)
    with hh | hh | hh | hh <;> rw [hh] at free ⊢
  · have w : W.card ≤ 3 := by
      by_contra! h
      have t : O.card ≤ 2 := by omega
      have aa : A.card ≤ 2 := ac.trans t
      have bb : B.card ≤ 2 := bc.trans t
      by_cases a : A.card ≤ 1
      · have := Nat.mul_le_mul a bb
        omega
      by_cases b : B.card ≤ 1
      · have := Nat.mul_le_mul aa b
        omega
      have ae : A.card = 2 := by omega
      have be : B.card = 2 := by omega
      rw [ae,be] at size
      omega
    omega
  · by_cases h : O.card ≤ 2
    · have := small 2 h; omega
    · omega
  · by_cases h : O.card ≤ 2
    · have := small 2 h; omega
    · omega
  · by_cases h : O.card ≤ 3
    · have := small 3 h; omega
    · omega

/-- In a valid grid the columns containing one specific digit form a
permutation of the rows. -/
lemma permutation_for_digit {g : Grid} (hg : IsValidGrid g) (d : Digit) :
    ∃ e : Equiv.Perm Digit, ∀ (i j : Digit), g (i,j) = d ↔ e i = j := by
  have ex (i : Digit) := digit_in_unit hg (fun j => (i,j))
    (fun _ _ h => congrArg Prod.snd h) (fun _ _ => Or.inl rfl) d
  choose col hc using ex
  have inj : Function.Injective col := by
    intro i j h
    by_contra hn
    exact hg (i,col i) (j,col j) (fun he => hn (congrArg Prod.fst he))
      (Or.inr (Or.inl h)) ((hc i).trans (hc j).symm)
  refine ⟨Equiv.ofBijective col ⟨inj,Finite.surjective_of_injective inj⟩, ?_⟩
  intro i j
  change g (i,j) = d ↔ col i = j
  constructor
  · intro h
    by_contra hn
    exact hg (i,col i) (i,j) (fun he => hn (congrArg Prod.snd he))
      (Or.inl rfl) ((hc i).trans h.symm)
  · rintro rfl
    exact hc i

/-- For a fixed incoming digit, normalize the columns so its original
occurrences lie on the diagonal. Every nontrivial cycle in an alternative
placement supplies the two free arcs needed by the counting lemma. -/
lemma incoming_digit_budget {p : Puzzle} {g : Grid} (hg : IsSolution p g)
    (d : Digit) (S : Finset Cell)
    (hw : ∀ x ∈ S, p x ≠ none ∧ g x ≠ d ∧
      ∃ h, IsSolution (eraseClue p x) h ∧ h x = d)
    (D : Finset Cell) (hD : ∀ x, x ∈ D ↔ g x = d ∧ p x = none)
    (hlo : 3 ≤ D.card) (hhi : D.card ≤ 6) :
    3 * S.card + 60 ≤ 23 * D.card := by
  classical
  obtain ⟨e, he⟩ := permutation_for_digit hg.1 d
  let H := Finset.univ.filter (fun i : Digit => p (i,e i) = none)
  have hH (i : Digit) : i ∈ H ↔ p (i,e i) = none := by simp [H]
  have diag (i : Digit) : g (i,e i) = d := (he _ _).mpr rfl
  have eqD : H.image (fun i => (i,e i)) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (hD _).mpr ⟨diag _,(hH _).mp hi⟩
    · intro hx
      obtain ⟨hv,hp⟩ := (hD _).mp hx
      have hh := (he x.1 x.2).mp hv
      apply Finset.mem_image.mpr
      exact ⟨x.1, (hH _).mpr (by simpa [hh] using hp), Prod.ext rfl hh⟩
  have cardH : H.card = D.card := by
    rw [← eqD, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  let norm (x : Cell) : Cell := (x.1,e.symm x.2)
  let undo (x : Cell) : Cell := (x.1,e x.2)
  have back (x : Cell) : undo (norm x) = x := by simp [undo,norm]
  let W := S.image norm
  let O := H.offDiag.filter (fun z => p (undo z) = none)
  have cardW : W.card = S.card := Finset.card_image_of_injective _ (fun x y h =>
    (back x).symm.trans ((congrArg undo h).trans (back y)))
  have raw (x : Cell) (hx : x ∈ S) :
      norm x ∈ H.offDiag ∧ (norm x).1 ∈ O.image Prod.snd ∧ (norm x).2 ∈ O.image Prod.fst := by
    obtain ⟨hc, hdiff, u, hu, ux⟩ := hw x hx
    obtain ⟨f, hf⟩ := permutation_for_digit hu.1 d
    let π := f.trans e.symm
    let i := x.1
    let j := e.symm x.2
    have ij : π i = j := by
      change e.symm (f x.1) = e.symm x.2
      rw [(hf x.1 x.2).mp ux]
    have ne : i ≠ j := by
      intro h
      apply hdiff ((he x.1 x.2).mpr ?_)
      exact (e.symm_apply_eq.mp h.symm).symm
    have diffblank (y : Cell) (hn : y ≠ x) (hd : u y ≠ g y) : p y = none := by
      by_contra h
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp h
      have huv := hu.2 y v (by simpa [eraseClue, Function.update_of_ne hn] using hv)
      exact hd (huv.trans (hg.2 y v hv).symm)
    have moved (a : Digit) (ha : π a ≠ a) : a ∈ H := by
      apply (hH _).mpr
      apply diffblank
      · intro same
        exact hdiff (same ▸ diag a)
      · intro same
        have hfa := (hf a (e a)).mp (same.trans (diag a))
        apply ha
        change e.symm (f a) = a
        simp [hfa]
    have off (a : Digit) (ha : π a ≠ a) : (a,π a) ∈ H.offDiag :=
      Finset.mem_offDiag.mpr ⟨moved a ha, moved (π a) (fun h => ha (π.injective h)), Ne.symm ha⟩
    have edge (a : Digit) (ha : π a ≠ a) (hna : a ≠ i) : (a,π a) ∈ O := by
      apply Finset.mem_filter.mpr
      refine ⟨off a ha, diffblank _ (fun h => hna (congrArg Prod.fst h)) ?_⟩
      have hh : e (π a) = f a := e.apply_symm_apply _
      have hv : u (a,e (π a)) = d := (hf _ _).mpr hh.symm
      intro same
      have orig : g (a,e (π a)) = d := same.symm.trans hv
      exact ha (e.injective ((he a _).mp orig)).symm
    have hi : π i ≠ i := ij ▸ ne.symm
    have hj : π j ≠ j := fun h => ne (π.injective (ij.trans h.symm))
    have pred : π.symm i ≠ i := fun h => hi (by simpa [h] using (π.apply_symm_apply i))
    have mp : π (π.symm i) ≠ π.symm i := by simpa using pred.symm
    have hxoff : norm x ∈ H.offDiag := by
      change (i,j) ∈ H.offDiag
      simpa only [ij] using off i hi
    refine ⟨hxoff, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨_,edge (π.symm i) mp pred,π.apply_symm_apply i⟩
    · exact Finset.mem_image.mpr ⟨_,edge j hj ne.symm,rfl⟩
  have wsub : W ⊆ H.offDiag := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (raw y hy).1
  have sep : Disjoint W O := Finset.disjoint_left.mpr (by
    intro x hx ho
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (hw y hy).1 (by simpa only [back] using (Finset.mem_filter.mp ho).2))
  have paths : ∀ x ∈ W, x.1 ∈ O.image Prod.snd ∧ x.2 ∈ O.image Prod.fst := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (raw y hy).2
  rw [← cardH, ← cardW]
  exact replacement_arc_budget H W O (cardH ▸ hlo) (cardH ▸ hhi) wsub (Finset.filter_subset _ _) sep paths

/-- A minimal grid has at most fifty clues. For a putative grid with at
least 51 clues there are 3 to 6 blanks of each digit. Partition the clues
by the incoming digit in one alternative completion of each deletion. -/
lemma minimal_clues_le_fifty (p : Puzzle) (hp : IsMinimal p) :
    Nat.card {x : Cell // p x ≠ none} ≤ 50 := by
  classical
  obtain ⟨g,hg,_⟩ := hp.1
  let clues := Finset.univ.filter (fun x : Cell => p x ≠ none)
  let blanks := Finset.univ.filter (fun x : Cell => p x = none)
  have size : Nat.card {x : Cell // p x ≠ none} = clues.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [size]
  by_contra! large
  have full : clues.card + blanks.card = 81 := by
    simpa [clues, blanks, Fintype.card_prod] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Cell))
        (fun x => p x ≠ none))
  let D (d : Digit) := blanks.filter (fun x => g x = d)
  have memD (d : Digit) (x : Cell) : x ∈ D d ↔ g x = d ∧ p x = none := by
    simp [D,blanks,and_comm]
  have sumD : blanks.card = ∑ d, (D d).card :=
    Finset.card_eq_sum_card_fiberwise (f := g) (fun _ _ => Finset.mem_univ _)
  have lo (d : Digit) : 3 ≤ (D d).card := by
    have picks : ∃ f : Fin 3 → Cell, Function.Injective f ∧ ∀ i, f i ∈ D d := by
      rcases missing_in_strips hp hg d with h | h <;> choose f hv hn hs using h <;>
        exact ⟨f, fun i j he => Fin.ext (by rw [← hs i, he, hs j]),
          fun i => (memD d _).mpr ⟨hv i,hn i⟩⟩
    obtain ⟨f,hi,hm⟩ := picks
    have sub : Finset.univ.image f ⊆ D d := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hm i
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card sub
  have hi (d : Digit) : (D d).card ≤ 6 := by
    have rest := Finset.sum_le_sum (s := Finset.univ.erase d) (fun i _ => lo i)
    have add := Finset.sum_erase_add (Finset.univ : Finset Digit) (fun e => (D e).card) (Finset.mem_univ d)
    simp at rest
    omega
  let alt (x : Cell) : Grid := if h : p x ≠ none then (deletion_witness hp hg x h).choose else g
  let incoming (x : Cell) := alt x x
  let S (d : Digit) := clues.filter (fun x => incoming x = d)
  have sumS : clues.card = ∑ d, (S d).card :=
    Finset.card_eq_sum_card_fiberwise (f := incoming) (fun _ _ => Finset.mem_univ _)
  have per (d : Digit) : 3 * (S d).card + 60 ≤ 23 * (D d).card := by
    apply incoming_digit_budget hg d (S d) _ (D d) (memD d) (lo d) (hi d)
    intro x hx
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hx
    have hcl := (Finset.mem_filter.mp hc).2
    have good : IsSolution (eraseClue p x) (alt x) ∧ alt x x ≠ g x := by
      simpa only [alt,dif_pos hcl] using (deletion_witness hp hg x hcl).choose_spec
    exact ⟨hcl, fun h => good.2 (he.trans h.symm), alt x, good.1, he⟩
  have all := Finset.sum_le_sum (s := (Finset.univ : Finset Digit)) (fun d _ => per d)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← sumS, ← sumD,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at all
  omega

lemma free_moves_dvd {A M : Type} [Finite A] [Finite M] (act : M → A → A)
    (hid : ∃ i, ∀ a, act i a = a)
    (hmul : ∀ i j, ∃ k, ∀ a, act i (act j a) = act k a)
    (hinv : ∀ i, ∃ j, ∀ a, act j (act i a) = a)
    (hfree : ∀ a, Function.Injective (fun i => act i a)) : Nat.card M ∣ Nat.card A := by
  classical
  let s : Setoid A := {
    r := fun a b => ∃ i, act i a = b
    iseqv := {
      refl := fun a => ⟨hid.choose, hid.choose_spec a⟩
      symm := by
        rintro a b ⟨i, rfl⟩
        exact ⟨(hinv i).choose, (hinv i).choose_spec a⟩
      trans := by
        rintro a b c ⟨j, rfl⟩ ⟨i, rfl⟩
        exact ⟨(hmul i j).choose, ((hmul i j).choose_spec a).symm⟩ } }
  let q := Quotient.mk s
  let : Fintype (Quotient s) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  apply Finset.dvd_sum
  intro b _
  obtain ⟨a, rfl⟩ := Quotient.exists_rep b
  let f (i : M) : {x // q x = q a} := ⟨act i a,
    (Quotient.sound (s := s) (show s.r a (act i a) from ⟨i, rfl⟩)).symm⟩
  have hi : Function.Injective f := fun _ _ h => hfree a (congrArg Subtype.val h)
  have ho : Function.Surjective f := by
    intro x
    obtain ⟨i, h⟩ := (show s.r a x.val from Quotient.exact x.property.symm)
    exact ⟨i, Subtype.ext h⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, ho⟩)).symm ▸ dvd_refl _

/-- Row motions are encoded by permutations of the two remaining rows of the
top band, the two lower bands and the three rows in each lower band. -/
lemma legal_row_moves :
    ∃ (M : Type) (_ : Finite M) (row : M → Equiv.Perm Digit),
      Nat.card M = 144 ∧ Function.Injective row ∧
      (∀ a, row a 0 = 0) ∧
      (∀ a (i j : Digit), (row a i).val / 3 = (row a j).val / 3 ↔ i.val / 3 = j.val / 3) ∧
      (∃ i, row i = Equiv.refl Digit) ∧
      (∀ i j, ∃ k, (row i).trans (row j) = row k) ∧
      (∀ i, ∃ j, (row i).symm = row j) := by
  let R := Option (Fin 2) ⊕ (Fin 2 × Fin 3)
  let coord : R → Digit
    | .inl none => 0
    | .inl (some i) => ⟨1 + i.val, by omega⟩
    | .inr (i,j) => ⟨3 + 3*i.val + j.val, by omega⟩
  have bij : Function.Bijective coord := by decide +revert
  let e := Equiv.ofBijective coord bij
  let M := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 3))
  let raw (a : M) : R ≃ R := Equiv.sumCongr a.1.optionCongr
    ((Equiv.prodCongrRight (fun i => a.2.2 i)).trans (Equiv.prodCongr a.2.1 (Equiv.refl _)))
  let row (a : M) : Equiv.Perm Digit := (e.symm.trans (raw a)).trans e
  have move (a : M) (x : R) : row a (e x) = e (raw a x) := by simp [row]
  have atZero (a : M) : row a 0 = 0 := move a (.inl none)
  have band (a : M) (i j : Digit) :
      (row a i).val / 3 = (row a j).val / 3 ↔ i.val / 3 = j.val / 3 := by
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rw [move, move]
    have top (v : Option (Fin 2)) : (e (.inl v)).val / 3 = 0 := by
      cases v with
      | none => change 0 / 3 = 0; decide
      | some z => change (1 + z.val) / 3 = 0; omega
    have lower (i : Fin 2) (j : Fin 3) : (e (.inr (i,j))).val / 3 = 1+i.val := by
      change (3 + 3*i.val + j.val) / 3 = 1+i.val
      omega
    rcases x with x | ⟨i,k⟩ <;> rcases y with y | ⟨j,l⟩
    · change (e (.inl _)).val / 3 = (e (.inl _)).val / 3 ↔ _
      simp only [top]
    · change (e (.inl _)).val / 3 = (e (.inr (_, _))).val / 3 ↔ _
      simp only [top, lower]
      omega
    · change (e (.inr (_, _))).val / 3 = (e (.inl _)).val / 3 ↔ _
      simp only [top, lower]
      omega
    · change (e (.inr (_, _))).val / 3 = (e (.inr (_, _))).val / 3 ↔ _
      simp [lower, Fin.val_inj]
  have hinj : Function.Injective row := by
    intro a b hab
    have point (x : R) : raw a x = raw b x := by
      apply e.injective
      simp only [← move, hab]
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact Option.some.inj (Sum.inl.inj (point (.inl (some i))))
    · apply Prod.ext
      · apply Equiv.ext
        intro i
        exact congrArg Prod.fst (Sum.inr.inj (point (.inr (i,0))))
      · funext i
        apply Equiv.ext
        intro j
        exact congrArg Prod.snd (Sum.inr.inj (point (.inr (i,j))))
  have extRow (a b : Equiv.Perm Digit) (h : ∀ x : R, a (e x) = b (e x)) : a = b :=
    Equiv.ext (fun j => (e.surjective j).elim (fun x hx => hx ▸ h x))
  have card : Nat.card M = 144 := by
    simp [M, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨M, inferInstance, row, card, hinj, atZero, band, ?_, ?_, ?_⟩
  · refine ⟨(Equiv.refl _, Equiv.refl _, fun _ => Equiv.refl _), extRow _ _ ?_⟩
    intro x
    rw [move]
    rcases x with (_ | i) | ⟨i,j⟩ <;> rfl
  · intro a b
    refine ⟨(a.1.trans b.1, a.2.1.trans b.2.1, fun i => (a.2.2 i).trans (b.2.2 (a.2.1 i))),
      extRow _ _ ?_⟩
    intro x
    simp only [Equiv.trans_apply, move]
    rcases x with (_ | i) | ⟨i,j⟩ <;> rfl
  · intro a
    refine ⟨(a.1.symm, a.2.1.symm, fun i => (a.2.2 (a.2.1.symm i)).symm),
      extRow _ _ ?_⟩
    intro x
    apply (row a).injective
    simp only [Equiv.apply_symm_apply, move]
    apply congrArg e
    rcases x with (_ | i) | ⟨i,j⟩
    · rfl
    · change Sum.inl (some i) = (Sum.inl (some (a.1 (a.1.symm i))) : R)
      rw [Equiv.apply_symm_apply]
    · change Sum.inr (i,j) = (Sum.inr (a.2.1 (a.2.1.symm i),
        a.2.2 (a.2.1.symm i) ((a.2.2 (a.2.1.symm i)).symm j)) : R)
      simp

lemma reindex_solution {p : Puzzle} {g : Grid} (e : Equiv.Perm Cell)
    (he : ∀ x y, SameGroup (e x) (e y) ↔ SameGroup x y) (hg : IsSolution p g) :
    IsSolution (fun x => p (e x)) (fun x => g (e x)) :=
  ⟨fun x y h hs => hg.1 _ _ (e.injective.ne h) ((he x y).mpr hs),
    fun x => hg.2 (e x)⟩

lemma reindex_minimal (p : Puzzle) (e : Equiv.Perm Cell)
    (he : ∀ x y, SameGroup (e x) (e y) ↔ SameGroup x y) (hp : IsMinimal p) :
    IsMinimal (fun x => p (e x)) := by
  have inv (x y : Cell) : SameGroup (e.symm x) (e.symm y) ↔ SameGroup x y := by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  have proper (q : Puzzle) : IsProper (fun y => q (e y)) ↔ IsProper q := by
    constructor
    · rintro ⟨g, hg, hu⟩
      refine ⟨fun x => g (e.symm x), ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using reindex_solution e.symm inv hg
      · intro k hk
        have h := hu _ (reindex_solution e he hk)
        funext x
        simpa only [Equiv.apply_symm_apply] using congrFun h (e.symm x)
    · rintro ⟨g, hg, hu⟩
      refine ⟨fun x => g (e x), reindex_solution e he hg, ?_⟩
      intro k hk
      have hk' : IsSolution q (fun x => k (e.symm x)) := by
        simpa only [Equiv.apply_symm_apply] using reindex_solution e.symm inv hk
      funext x
      simpa only [Equiv.symm_apply_apply] using congrFun (hu _ hk') (e x)
  refine ⟨(proper p).mpr hp.1, ?_⟩
  intro x hx hproper
  apply hp.2 (e x) hx
  apply (proper _).mp
  have erase : (fun y => eraseClue p (e x) (e y)) = eraseClue (fun y => p (e y)) x := by
    funext y
    by_cases h : y = x
    · subst y
      simp [eraseClue]
    · simp [eraseClue, Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]
  rwa [erase]

lemma row_factor_by_size (P : ℕ → Prop) :
    144 ∣ Nat.card {p : {q : Puzzle // IsMinimal q ∧
      ∃ g, IsSolution q g ∧ ∀ j : Digit, g (0, j) = j} //
      P (Nat.card {x : Cell // p.val x ≠ none})} := by
  classical
  obtain ⟨M, hM, row, card, hinj, top, band, identity, comp, inverse⟩ := legal_row_moves
  let : Finite M := hM
  let Normal := {q : Puzzle // IsMinimal q ∧ ∃ g, IsSolution q g ∧ ∀ j : Digit, g (0,j) = j}
  let A := {p : Normal // P (Nat.card {x : Cell // p.val x ≠ none})}
  let cells (a : M) := Equiv.prodCongr (row a) (Equiv.refl Digit)
  have valid (a : M) (x y : Cell) : SameGroup (cells a x) (cells a y) ↔ SameGroup x y := by
    simp [SameGroup, cells, band]
  let act (a : M) (p : A) : A := by
    let q : Puzzle := fun x => p.val.val (cells a x)
    have hmin : IsMinimal q := reindex_minimal _ _ (valid a) p.val.property.1
    have norm : ∃ k, IsSolution q k ∧ ∀ j : Digit, k (0, j) = j := by
      obtain ⟨g, hg, hr⟩ := p.val.property.2
      exact ⟨_, reindex_solution _ (valid a) hg, fun j => by simpa [cells, top] using hr j⟩
    have eq : Nat.card {x : Cell // q x ≠ none} = Nat.card {x : Cell // p.val.val x ≠ none} :=
      Nat.card_congr ((cells a).subtypeEquiv (fun _ => Iff.rfl))
    exact ⟨⟨q,hmin,norm⟩, by rw [eq]; exact p.property⟩
  have atCell (a : M) (p : A) (x : Cell) :
      (act a p).val.val x = p.val.val (row a x.1, x.2) := rfl
  rw [← card]
  apply free_moves_dvd act
  · obtain ⟨i, hi⟩ := identity
    refine ⟨i, fun p => Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    simp [atCell, hi]
  · intro a b
    obtain ⟨k, hk⟩ := comp a b
    refine ⟨k, fun p => Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    simp only [atCell, ← hk, Equiv.trans_apply]
  · intro a
    obtain ⟨b, hb⟩ := inverse a
    refine ⟨b, fun p => Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    simp [atCell, ← hb]
  · intro p a b h
    obtain ⟨g, hg, _⟩ := p.val.property.2
    have ha := reindex_solution (cells a) (valid a) hg
    have hb := reindex_solution (cells b) (valid b) hg
    have heq : (fun x => p.val.val (cells a x)) = (fun x => p.val.val (cells b x)) :=
      congrArg (fun t : A => t.val.val) h
    rw [heq] at ha
    have hgrid := ((act b p).val.property.1.1).unique ha hb
    apply hinj
    apply Equiv.ext
    intro i
    have hval : g (row a i, 0) = g (row b i, 0) := congrFun hgrid (i,0)
    by_contra hn
    exact hg.1 (row a i, 0) (row b i, 0) (fun h => hn (congrArg Prod.fst h)) (Or.inr (Or.inl rfl)) hval

/-- Each layer of labelled minimal puzzles is a multiple of 9! times 144. -/
lemma labelled_multiple_by_size (P : ℕ → Prop) :
    52254720 ∣ Nat.card {p : Puzzle // IsMinimal p ∧ P (Nat.card {x : Cell // p x ≠ none})} := by
  rw [count_normalized_by_size]
  obtain ⟨k, hk⟩ := row_factor_by_size P
  rw [hk]
  exact ⟨k, by ring⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal.main := by
  classical
  intro hcentral hsparse hrest
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let k (p : Normal) := Nat.card {x : Cell // p.val x ≠ none}
  let central (p : Normal) := k p ∈ Set.Icc 23 30
  let low (p : Normal) := k p ≤ 20
  let rest (p : Normal) := k p ∈ Set.Icc 21 22 ∨ k p ∈ Set.Icc 31 50
  have cap (p : Normal) : k p ≤ 50 := minimal_clues_le_fifty _ p.property.1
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
