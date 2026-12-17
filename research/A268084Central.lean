import A268084Seven

/-!
# A268084. New types across a long run

Write the word as reverse(s) ++ a^r ++ u, reading each side outwards.
Suppose s starts with the other letter, has fewer than r copies of a and
has at most as many copies of the other letter as u. Suppose u has at most
r copies of a. For the (2i+1)-st copy of a in s, match the prefix before it
with a chosen prefix on the right having the same number of other letters.
Taking or omitting that copy adjusts parity. The midpoint lies in the run.
The resulting square type determines i and cannot occur in s.

Applying this to a shortest counterexample excludes a constant run that
is at least as long as each of the two sides. There is no bound here on
the number of runs or on their lengths. The theorem criterion_central
still needs a proof that the remaining class is empty.
-/

namespace Extremal
open OMA.S_oeis_a268084 AbelianSquareObstruction

theorem select_occurrence (a : Bool) (v : Word) (j : ℕ) (h : j < v.count a) :
    ∃ x y : Word, v = x ++ a :: y ∧ x.count a = j := by
  induction v generalizing j with
  | nil => simp at h
  | cons b v ih =>
    by_cases hb : b = a
    · subst b
      cases j with
      | zero => exact ⟨[],v,rfl,rfl⟩
      | succ j =>
        obtain ⟨x,y,e,hx⟩ := ih j (by simpa using h)
        exact ⟨a::x,y,by simp [e],by simp [hx]⟩
    · obtain ⟨x,y,e,hx⟩ := ih j (by simpa [List.count_cons,hb,Ne.symm hb] using h)
      exact ⟨b::x,y,by simp [e],by simp [hx,hb]⟩

theorem prefix_select (a : Bool) (u : Word) :
    ∃ t : ℕ → Word, ∀ i, i ≤ u.count a → t i <+: u ∧ (t i).count a = i := by
  have h (i : ℕ) : ∃ v : Word, i ≤ u.count a → v <+: u ∧ v.count a = i := by
    by_cases hi : i < u.count a
    · obtain ⟨x,y,e,eq⟩ := select_occurrence a u i hi
      exact ⟨x,fun _ => ⟨⟨a :: y,e.symm⟩,eq⟩⟩
    · exact ⟨u,fun h => ⟨⟨[],by simp⟩,by omega⟩⟩
  choose t ht using h
  exact ⟨t,ht⟩

/-- Count mixed types meeting a central run. The other letter is denoted by !a.
Each of the left and right words is read outwards, starting at the run. -/
theorem crossing_gain {a : Bool} {s u : Word} {r : ℕ}
    (start : ∃ v, s = (!a)::v) (small : s.count a < r) (cap : u.count a ≤ r)
    (few : s.count (!a) ≤ u.count (!a)) :
    (s.count a+1)/2 + mcount s ≤ mcount (s.reverse ++ R a r ++ u) := by
  let w := s.reverse ++ R a r ++ u
  let C := {t ∈ mt w | r ≤ t.count a}
  have fc : C.Finite := (mf w).subset (fun _ h => h.1)
  obtain ⟨t,ht⟩ := prefix_select (!a) u
  let code (v : Multiset Bool) := (v.count a - r - (t (v.count (!a)/2)).count a)/2
  let D := (↑(Finset.range ((s.count a+1)/2)) : Set ℕ)
  have cover : D ⊆ code '' C := by
    intro i hi
    have lt := Finset.mem_range.mp hi
    obtain ⟨x,y,hx,ex⟩ := select_occurrence a s (2*i) (by omega)
    let b := x.count (!a)
    have hb : 0 < b := by
      obtain ⟨v,ev⟩ := start
      rw [ev] at hx
      cases x with
      | nil => cases a <;> simp at hx
      | cons c xs =>
        have h : c = !a := (List.cons.inj hx).1.symm
        exact List.count_pos_iff.mpr (by simp [h])
    have xb : b ≤ s.count (!a) := (show x <+: s from ⟨a::y,hx.symm⟩).isInfix.count_le _
    obtain ⟨tp,eb⟩ := ht b (xb.trans few)
    have bt := tp.isInfix.count_le a
    let z := (t b).count a
    let d := (2*i+z+r+1)/2
    have sub : frame a 1 r 0 x.reverse (t b) <:+: w := by
      obtain ⟨v,hv⟩ := tp
      refine ⟨y.reverse,v,?_⟩
      unfold w
      rw [hx,←hv]
      simp [frame,R]
    have box : segment w a b d d := by
      refine span (x:=2*i) (y:=z) sub ?_ eb ?_ rfl hb ?_ ?_
      · simp [b]
      · simpa using ex
      · unfold d z; omega
      · unfold d z; omega
    obtain ⟨v,hv,ea,ec⟩ := box d le_rfl le_rfl
    have eq : v.count (!a)/2 = b := by omega
    refine ⟨v,⟨hv,by unfold d at ea; omega⟩,?_⟩
    unfold code
    rw [eq,ea]
    change (2*d-r-z)/2=i
    unfold d; omega
  have lc := (Set.ncard_le_ncard cover (fc.image _)).trans (Set.ncard_image_le fc)
  rw [show D.ncard = (s.count a+1)/2 by unfold D; rw [Set.ncard_coe_finset,Finset.card_range]] at lc
  have ss : s.reverse <:+: w := ⟨[],R a r ++ u,by simp [w]⟩
  have sb : C ∪ mt s.reverse ⊆ mt w := by
    rintro v (h|⟨h,g⟩)
    · exact h.1
    · exact ⟨sub ss h,g⟩
  have dj : Disjoint C (mt s.reverse) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,hi⟩ ⟨⟨x,⟨hx,_⟩,rfl⟩,_⟩
    have le := hx.count_le a
    rw [List.count_reverse] at le
    rw [Multiset.coe_count] at hi
    omega
  have totalBound := Set.ncard_le_ncard sb (mf w)
  rw [Set.ncard_union_eq dj fc (mf _)] at totalBound
  have sr := rev_m s.reverse
  rw [List.reverse_reverse] at sr
  exact (Nat.add_le_add lc sr).trans totalBound

def unarySet (a : Bool) (r : ℕ) : Set (Multiset Bool) :=
  (fun i => Multiset.replicate (2*i) a) '' (↑(Finset.Icc 1 (r/2)) : Set ℕ)

theorem unarySize (a : Bool) (r : ℕ) :
    (unarySet a r).Finite ∧ (unarySet a r).ncard ≤ r/2 := by
  have f := (Finset.Icc 1 (r/2)).finite_toSet
  refine ⟨f.image _, (Set.ncard_image_le f).trans ?_⟩
  rw [Set.ncard_coe_finset,Nat.card_Icc]; omega

theorem monoType {a : Bool} {u w : Word} {r : ℕ} (hu : u ∈ abSq w)
    (cap : ∀ i, R a i <:+: w → i ≤ r) (no : (!a) ∉ u) :
    (↑u : Multiset Bool) ∈ unarySet a r := by
  obtain ⟨hi,k,hk,l,_⟩ := hu
  have e : u = R a (2*k) := List.eq_replicate_iff.mpr ⟨l,by
    intro b hb
    rcases (show b=a ∨ b=(!a) by cases a <;> cases b <;> decide) with h|h
    · exact h
    · exact (no (h ▸ hb)).elim⟩
  rw [e] at hi ⊢
  have := cap _ hi
  exact ⟨k,Finset.mem_Icc.mpr (by omega),rfl⟩

theorem upperBudget {s : Word} {a : Bool} {h b : ℕ}
    (ha : ∀ i, R a i <:+: s → i ≤ h) (hb : ∀ i, R (!a) i <:+: s → i ≤ b) :
    numNonequiv s ≤ h/2 + b/2 + mcount s := by
  have sub : types s ⊆ unarySet a h ∪ unarySet (!a) b ∪ mt s := by
    rintro _ ⟨u,hu,rfl⟩
    by_cases x : (!a) ∈ u
    · by_cases y : a ∈ u
      · exact .inr ⟨⟨u,hu,rfl⟩,by cases a <;> simp_all⟩
      · exact .inl (.inr (monoType hu hb (by simpa using y)))
    · exact .inl (.inl (monoType hu ha x))
  obtain ⟨f1,c1⟩ := unarySize a h
  obtain ⟨f2,c2⟩ := unarySize (!a) b
  exact (Set.ncard_le_ncard sub ((f1.union f2).union (mf s))).trans
    ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add c1 c2)) _))

theorem outside_constant {a : Bool} (x : Word) (h : x.count a = 0) :
    x = R (!a) x.length := by
  apply List.eq_replicate_of_mem
  intro b hb
  rcases (show b=a ∨ b=(!a) by cases a <;> cases b <;> decide) with e|e
  · have := List.count_pos_iff.mpr (show a ∈ x from e ▸ hb)
    omega
  · exact e

theorem two_sides {s : Word} {a : Bool} {b : ℕ}
    (hi : R a (s.count a) <:+: s) (hb : ∀ i, R (!a) i <:+: s → i ≤ b) :
    s.length ≤ s.count a + 2*b := by
  obtain ⟨x,y,e⟩ := hi
  have nx : x.count a = 0 ∧ y.count a = 0 := by
    have := congrArg (List.count a) e
    simp only [List.count_append,R,List.count_replicate,beq_self_eq_true,if_true] at this
    omega
  have lx := hb x.length ⟨[],R a (s.count a) ++ y,by
    rw [←outside_constant x nx.1]; simpa using e⟩
  have ly := hb y.length ⟨x ++ R a (s.count a),[],by
    rw [←outside_constant y nx.2,List.append_nil]; exact e⟩
  have := congrArg List.length e
  simp only [List.length_append,R,List.length_replicate] at this
  omega

/-- Count pure and mixed types together. In the exceptional case where the
side's pure types absorb all of the gain, the side itself must be short. -/
theorem central_dichotomy {a : Bool} {s u w : Word} {r : ℕ}
    (hw : w = s.reverse ++ R a r ++ u)
    (start : ∃ v, s = (!a)::v) (small : s.count a < r) (cap : u.count a ≤ r)
    (few : s.count (!a) ≤ u.count (!a)) (mix : 1 ≤ mcount w) :
    r/2 + numNonequiv s + 1 ≤ numNonequiv w ∨
      4*(r/2) + s.length ≤ 4*numNonequiv w := by
  obtain ⟨h,ih,ha⟩ := maximum_run s a
  obtain ⟨b,ib,hb⟩ := maximum_run s (!a)
  have hle : h ≤ s.count a := by
    have := ih.count_le a
    simpa [R] using this
  have hs : s.reverse <:+: w := ⟨[],R a r++u,by simp [hw]⟩
  have hr : R a r <:+: w := ⟨s.reverse,u,hw.symm⟩
  have hi : R (!a) b <:+: w := by
    have q := ib.reverse
    simp only [R,List.reverse_replicate] at q
    exact q.trans hs
  have whole := budget a hr hi
  have part := upperBudget ha hb
  have gain := crossing_gain start small cap few
  rw [←hw] at gain
  by_cases hh : h = s.count a
  · rw [hh] at ih
    by_cases zero : s.count a = 0
    · have := hb s.length ⟨[],[],by simp [←outside_constant s zero]⟩
      omega
    have := two_sides ih hb
    omega
  omega

/-- An oriented test. Only the counts on the side s are restricted, and
the other side can even exceed r by two letters when r is even. -/
theorem central_exclusion {a : Bool} {s u w : Word} {r k : ℕ}
    (minimal : ∀ j, j < k → ∀ v, ¬ candidate j v)
    (len : w.length = 4*k+3) (low : numNonequiv w ≤ k) (mix : 1 ≤ mcount w)
    (hw : w = s.reverse ++ R a r ++ u)
    (start : s = [] ∨ ∃ v, s = (!a)::v) (small : s.count a < r) (cap : u.count a ≤ r)
    (few : s.count (!a) ≤ u.count (!a)) (short : u.length+r ≤ 4*(r/2)+2) : False := by
  have l : s.length + r + u.length = 4*k+3 := by
    simpa only [hw,List.length_append,List.length_reverse,R,List.length_replicate] using len
  rcases start with emp|start
  · have hr : R a r <:+: w := ⟨s.reverse,u,hw.symm⟩
    have := budget a hr (s:=0) ⟨[],w,by simp [R]⟩
    simp only [emp,List.length_nil] at l
    omega
  rcases central_dichotomy hw start small cap few mix with more|done
  · have := extend_bound (v:=s) (minimal (k-r/2-1) (by omega)) (by omega)
    omega
  omega

/-- A constant run with at most its length on each side. -/
def dominant (w : Word) : Prop :=
  ∃ (a : Bool) (r : ℕ) (s u : Word), w = s.reverse ++ R a r ++ u ∧
    s.length ≤ r ∧ u.length ≤ r ∧
    (s = [] ∨ ∃ v, s = (!a)::v) ∧ (u = [] ∨ ∃ v, u = (!a)::v)

theorem no_dominant {k : ℕ} {w : Word} (hw : candidate k w)
    (minimal : ∀ j, j < k → ∀ v, ¬ candidate j v) : ¬dominant w := by
  rintro ⟨a,r,s,u,eq,ls,lu,ps,pu⟩
  obtain ⟨len,low,mix,_⟩ := hw
  have pos : 0 < r := by
    rw [eq,List.length_append,List.length_append,List.length_reverse,R,List.length_replicate] at len
    omega
  have bound (v : Word) (l : v.length ≤ r) (p : v = [] ∨ ∃ x, v = (!a)::x) :
      v.count a < r := by
    rcases p with e | ⟨x,e⟩
    · simpa [e] using pos
    have cp := List.count_pos_iff.mpr (show (!a) ∈ v by simp [e])
    have := total v a
    omega
  have cs := bound s ls ps
  have cu := bound u lu pu
  rcases le_total (s.count (!a)) (u.count (!a)) with l|l
  · exact central_exclusion minimal len low (pos_m mix) eq ps cs cu.le l (by omega)
  have rev : w.reverse = u.reverse ++ R a r ++ s := by simp [eq,R]
  have m := rev_m w.reverse
  rw [List.reverse_reverse] at m
  exact central_exclusion minimal (by simpa using len) ((rev_bound w).trans low)
    ((pos_m mix).trans m) rev pu cu cs.le l (by omega)

/-- Reduction of both minima to a class with at least eight runs,
excluding dominant runs without any bound on the number of runs. -/
theorem criterion_central
    (h : ∀ k w, critical k w → ¬seven w → ¬dominant w → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  classical
  apply criterion
  intro i v bad
  have ex := critical_iff.mp ⟨i,v,bad⟩
  let k := Nat.find ex
  obtain ⟨w,hw⟩ := Nat.find_spec ex
  have minimal (j : ℕ) (hj : j < k) (x : Word) : ¬ candidate j x :=
    fun g => Nat.find_min ex hj ⟨x,g⟩
  apply h k w _ (fun hs => seven_not_candidate hs hw) (no_dominant hw minimal)
  have q := local_bound hw minimal
  have eq := stable hw q
  refine ⟨(at_least_two hw.2.2.2 hw.2.2.1).trans hw.2.1,hw.1,eq.1,hw.2.2.1,
    hw.2.2.2,q,eq.2,forbid_period hw q minimal,?_⟩
  intro sixw
  have le := six_bound sixw hw.2.2.1
  have len := hw.1
  have card := eq.1
  omega

end Extremal
