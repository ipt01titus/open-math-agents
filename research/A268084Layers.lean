import A268084Central

/-!
# A268084. Counting across a sequence of gaps

Fix a letter a and a positive central run length r. Write the other
letter as b. The list L describes paired a-gaps outside the run, with
the outermost pair first. Each new pair (X,Y) replaces v by

  a^X b v b a^Y.

For example, [(1,0),(0,2)] with r=3 represents a b b aaa b aa b.
At the t-th expansion the new types have t copies of b per half.
Their half-counts of a range from lo of the old configuration to hi
of the new configuration. They cannot occur in the smaller configuration.

Theorem layers_budget sums all these contributions in an arbitrary host.
If after every expansion the cumulative left and right a-counts differ
by at most r+1, the sum telescopes. Theorem aligned_bound gives at least
half the total a-count, rounded down, plus a bonus for every expansion
whose inner word has an even a-count. Pure types can give further gains.

Theorem moving_bound also allows independent intervals at different
levels, without a fixed centre. Restricting each level to one group of
consecutive b's need not suffice. See A268084Quadratic.py.

Theorem criterion_layers records a sufficient remaining exclusion for
the original two minima. It does not prove that exclusion.
-/

namespace Extremal.Layers
open OMA.S_oeis_a268084 AbelianSquareObstruction

abbrev Gaps := List (ℕ × ℕ)

def arm (a : Bool) (f : ℕ × ℕ → ℕ) : Gaps → Word
  | [] => []
  | p::L => R a (f p) ++ [!a] ++ arm a f L

def mass (f : ℕ × ℕ → ℕ) : Gaps → ℕ
  | [] => 0
  | p::L => mass f L + f p

def shell (a : Bool) (r : ℕ) (L : Gaps) : Word :=
  arm a Prod.fst L ++ R a r ++ (arm a Prod.snd L).reverse

theorem counts (a : Bool) (f : ℕ × ℕ → ℕ) (L : Gaps) :
    (arm a f L).count a = mass f L ∧ (arm a f L).count (!a) = L.length := by
  induction L with
  | nil => simp [arm,mass]
  | cons p L ih =>
    simp [arm,R,mass,List.count_replicate,ih]
    omega

theorem totals (a : Bool) (r : ℕ) (L : Gaps) :
    (shell a r L).count a = mass Prod.fst L + mass Prod.snd L + r ∧
    (shell a r L).count (!a) = 2*L.length := by
  have h := counts a Prod.fst L
  have k := counts a Prod.snd L
  simp [shell,R,List.count_replicate,h,k]
  omega

def lo (r : ℕ) (L : Gaps) : ℕ :=
  let x := mass Prod.fst L
  let y := mass Prod.snd L
  max (max x y) ((x+y+r+1)/2)

def hi (r : ℕ) (L : Gaps) : ℕ :=
  let x := mass Prod.fst L
  let y := mass Prod.snd L
  min (min (x+r) (y+r)) ((x+y+r)/2)

theorem outer {r : ℕ} (hr : 0 < r) (a : Bool) (p : ℕ × ℕ) (L : Gaps) :
    segment (shell a r (p::L)) a (L.length+1) (lo r L) (hi r (p::L)) := by
  have h := counts a Prod.fst L
  have k := counts a Prod.snd L
  let u := [!a] ++ arm a Prod.fst L
  let v := (arm a Prod.snd L).reverse ++ [!a]
  have hiw : frame a p.1 r p.2 u v <:+: shell a r (p::L) := by
    exact ⟨[],[],by simp [shell,arm,frame,R,u,v]⟩
  refine span (x:=mass Prod.fst L) (y:=mass Prod.snd L) hiw ?_ ?_ ?_ ?_ (by omega) ?_ ?_
  · simp [u,h]
  · simp [v,k]
  · simp [u,h]
  · simp [v,k]
  · unfold lo; dsimp; omega
  · unfold hi; dsimp [mass]; omega

/-- The new types use all occurrences of the other letter. Even types
arising away from the centre in the old word can be retained. -/
theorem layer_gain {r : ℕ} (hr : 0 < r) (a : Bool) (p : ℕ × ℕ) (L : Gaps) :
    mcount (shell a r L) + (hi r (p::L)+1-lo r L) ≤ mcount (shell a r (p::L)) := by
  let w := shell a r (p::L)
  let v := shell a r L
  let D := lineSet w a (L.length+1) (lo r L) (hi r (p::L))
  have inj : v <:+: w := by
    exact ⟨R a p.1 ++ [!a],[!a] ++ R a p.2,by simp [v,w,shell,arm,R]⟩
  have incl : mt v ∪ D ⊆ mt w := by
    rintro t (⟨h,f⟩|g)
    · exact ⟨sub inj h,f⟩
    · exact g.1
  have dis : Disjoint (mt v) D := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s,⟨hs,_⟩,rfl⟩,_⟩ ⟨_,eq,_⟩
    have l := hs.count_le (!a)
    rw [Multiset.coe_count] at eq
    unfold v at l
    rw [(totals a r L).2] at l
    omega
  have b := Set.ncard_le_ncard incl (mf w)
  rw [Set.ncard_union_eq dis (mf v) (ls_fin _ _ _ _ _)] at b
  exact le_trans (Nat.add_le_add_left (outer hr a p L).size _) b

/-- Sum of the contributions of all layers around one central run. -/
def gain (r : ℕ) : Gaps → ℕ
  | [] => 0
  | p::L => gain r L + (hi r (p::L)+1-lo r L)

theorem count_all {r : ℕ} (hr : 0 < r) (a : Bool) (L : Gaps) :
    gain r L ≤ mcount (shell a r L) := by
  induction L with
  | nil => simp [gain]
  | cons p L ih =>
    exact (Nat.add_le_add_right ih _).trans (layer_gain hr a p L)

def aligned (r : ℕ) (L : Gaps) : Prop :=
  ∀ K : Gaps, K <:+ L →
    mass Prod.fst K ≤ mass Prod.snd K + r + 1 ∧
    mass Prod.snd K ≤ mass Prod.fst K + r + 1

/-- At a balanced boundary with even total the two neighbouring layers
each produce a type with the same a-count and different other counts. -/
def bonus (r : ℕ) : Gaps → ℕ
  | [] => 0
  | _::L => bonus r L + (if (mass Prod.fst L + mass Prod.snd L + r)%2=0 then 1 else 0)

theorem telescope {r : ℕ} {L : Gaps} (ok : aligned r L) :
    (mass Prod.fst L + mass Prod.snd L + r)/2 + bonus r L ≤ r/2 + gain r L := by
  induction L with
  | nil => simp [bonus,gain,mass]
  | cons p L ih =>
    have old : aligned r L := by
      intro K h
      exact ok K (h.trans ⟨[p],rfl⟩)
    have h := old L ⟨[],rfl⟩
    have h' := ok (p::L) ⟨[],rfl⟩
    specialize ih old
    rw [bonus,gain]
    unfold hi lo
    dsimp
    split <;> omega

/-- In any host word, add the contributions from the two pure runs. -/
theorem layers_budget {a : Bool} {r A B : ℕ} {L : Gaps} {w : Word}
    (hr : 0 < r) (hw : shell a r L <:+: w)
    (ha : R a A <:+: w) (hb : R (!a) B <:+: w) :
    A/2 + B/2 + gain r L ≤ numNonequiv w := by
  have inc : mt (shell a r L) ⊆ mt w := fun _ h => ⟨sub hw h.1,h.2⟩
  have le : mcount (shell a r L) ≤ mcount w := Set.ncard_le_ncard inc (mf w)
  have c := budget a ha hb
  have := count_all hr a L
  omega

theorem aligned_bound {a : Bool} {r A B : ℕ} {L : Gaps} {w : Word}
    (hr : 0 < r) (ok : aligned r L) (hw : shell a r L <:+: w)
    (ha : R a A <:+: w) (hb : R (!a) B <:+: w) :
    (shell a r L).count a / 2 + bonus r L + A/2 + B/2 ≤ numNonequiv w + r/2 := by
  rw [(totals a r L).1]
  have := telescope ok
  have := layers_budget hr hw ha hb
  omega

/-- No restriction on gaps except the discrepancy at equal distances
measured by the number of copies of the opposite letter. -/
theorem half_mass {a : Bool} {r : ℕ} {L : Gaps} {w : Word}
    (hr : 0 < r) (ok : aligned r L) (hw : shell a r L <:+: w) :
    (shell a r L).count a / 2 + bonus r L ≤ numNonequiv w := by
  have ha : R a r <:+: shell a r L := ⟨arm a Prod.fst L,(arm a Prod.snd L).reverse,rfl⟩
  have hb : R (!a) 0 <:+: w := ⟨[],w,by simp [R]⟩
  have := aligned_bound hr ok hw (ha.trans hw) hb
  omega

theorem heavy_excluded {k : ℕ} {w : Word} (hw : candidate k w)
    {a : Bool} {r : ℕ} {L : Gaps} (hr : 0 < r) (ok : aligned r L)
    (h : shell a r L <:+: w) :
    (shell a r L).count a + 2*bonus r L ≤ 2*k+1 := by
  have := half_mass hr ok h
  have := hw.2.1
  omega

/-- A choice of intervals may come from a different centre at every level. -/
def choices (w : Word) (a : Bool) (lo' hi' : ℕ → ℕ) : Prop :=
  ∀ t, 0 < t → segment w a t (lo' t) (hi' t)

def score (l h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => score l h t + (h (t+1) + 1 - l (t+1))

theorem band_count {w : Word} {a : Bool} {l h : ℕ → ℕ}
    (q : choices w a l h) (n : ℕ) :
    score l h n ≤ {v ∈ mt w | v.count (!a) ≤ 2*n}.ncard := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let I := {v ∈ mt w | v.count (!a) ≤ 2*n}
    let J := lineSet w a (n+1) (l (n+1)) (h (n+1))
    let K := {v ∈ mt w | v.count (!a) ≤ 2*(n+1)}
    have fi : I.Finite := (mf w).subset (fun _ u => u.1)
    have fk : K.Finite := (mf w).subset (fun _ u => u.1)
    have inc : I ∪ J ⊆ K := by
      rintro v (⟨f,x⟩|⟨f,x,_⟩) <;> exact ⟨f,by omega⟩
    have dis : Disjoint I J := by
      rw [Set.disjoint_left]
      rintro v ⟨_,x⟩ ⟨_,y,_⟩
      omega
    have le := Set.ncard_le_ncard inc fk
    rw [Set.ncard_union_eq dis fi (ls_fin _ _ _ _ _)] at le
    exact (Nat.add_le_add ih (q (n+1) (by omega)).size).trans le

theorem moving_bound {w : Word} {a : Bool} {l h : ℕ → ℕ} {A B : ℕ}
    (ha : R a A <:+: w) (hb : R (!a) B <:+: w) (q : choices w a l h) (n : ℕ) :
    A/2 + B/2 + score l h n ≤ numNonequiv w := by
  have sub : {v ∈ mt w | v.count (!a) ≤ 2*n} ⊆ mt w := fun _ h => h.1
  have le : score l h n ≤ mcount w := (band_count q n).trans (Set.ncard_le_ncard sub (mf w))
  exact (Nat.add_le_add_left le _).trans (budget a ha hb)

def restricted (k : ℕ) (w : Word) : Prop :=
  ∀ (a : Bool) (r A B : ℕ) (L : Gaps), 0 < r → shell a r L <:+: w →
    R a A <:+: w → R (!a) B <:+: w →
    A/2 + B/2 + gain r L ≤ k ∧
    (aligned r L → (shell a r L).count a + 2*bonus r L + 2*(A/2) + 2*(B/2)
        ≤ 2*k + 2*(r/2) + 1)

/-- The two minima follow from eliminating the remaining restricted class. -/
theorem criterion_layers
    (h : ∀ k w, critical k w → ¬seven w → ¬dominant w → restricted k w → False) :
    ∀ n : ℕ, 1 ≤ n → minDistinct n = n / 4 ∧ minNonequiv n = n / 4 := by
  apply criterion_central
  intro k w bad sev dom
  apply h k w bad sev dom
  intro a r A B L hr hw ha hb
  have eq := bad.2.2.1
  refine ⟨(layers_budget hr hw ha hb).trans eq.le,?_⟩
  intro ok
  have := aligned_bound hr ok hw ha hb
  omega

end Extremal.Layers
