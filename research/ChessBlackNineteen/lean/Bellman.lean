import StaticEquivalence

/-! Unique time-independent Bellman labels. Unlike finite-horizon
proof search, the scalar equations have one answer for every raw position.
The irreversible board measure orders the clock-indexed recurrence. -/
namespace ChessStaticThreshold
open ChessB7Rules

def ExactSpec (T : Position → Nat) : Prop :=
  (∀ p, T p ≤ 101) ∧
  ∀ p c, c ≤ 100 → (T p ≤ c ↔ NotLost p ∧ (c < 100 →
    if p.turn = .black then (∃ m, Legal p m) →
      ∃ m, Legal p m ∧ T (play p m) ≤ afterClock p c m
    else ∀ m, Legal p m → T (play p m) ≤ afterClock p c m))

theorem exact_spec_exists : ∃ T : Position → Nat, ExactSpec T ∧
    ∀ p c, c ≤ 100 → (T p ≤ c ↔ Safe p c) := by
  obtain ⟨T,cert,char⟩ := exact_labels
  refine ⟨T,⟨cert.1,?_⟩,char⟩
  intro p c hc
  rw [char p c hc,safe_iff]
  constructor <;> rintro ⟨mate,next⟩ <;> refine ⟨mate,fun small => ?_⟩
  all_goals
    have bound (m : Move) : afterClock p c m ≤ 100 := by
      simp only [afterClock,Game.next]; split <;> omega
    have h := next small
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at h ⊢
  · intro has
    obtain ⟨m,hm,ok⟩ := h has
    exact ⟨m,hm,(char _ _ (bound m)).mpr ok⟩
  · exact fun m hm => (char _ _ (bound m)).mpr (h m hm)
  · intro has
    obtain ⟨m,hm,ok⟩ := h has
    exact ⟨m,hm,(char _ _ (bound m)).mp ok⟩
  · exact fun m hm => (char _ _ (bound m)).mp (h m hm)

def reset (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
instance (p : Position) (m : Move) : Decidable (reset p m) := by unfold reset; infer_instance

theorem ranked_edges : ∃ R : Position → Nat → Nat,
    ∀ p c m, c < 100 → Legal p m → R (play p m) (afterClock p c m) < R p c := by
  obtain ⟨B,desc⟩ := board_descent
  refine ⟨fun p c => 101 * B p.board + (100-c),?_⟩
  intro p c m small legal
  obtain ⟨down,keep⟩ := desc ⟨p,1,[]⟩ m legal
  change B (play p m).board ≤ B p.board at down
  have K : B (play p m).board = B p.board → 1 ≤ afterClock p 1 m := fun e => (keep e).1
  by_cases h : reset p m
  · have drop : B (play p m).board < B p.board := by
      apply Classical.byContradiction
      intro nd
      have eq : B (play p m).board = B p.board := by omega
      have k := K eq
      unfold reset at h
      simp [afterClock,Game.next,h] at k
    unfold reset at h
    simp only [afterClock,Game.next, h,↓reduceIte]
    omega
  · simp only [reset] at h
    simp only [afterClock,Game.next,h,↓reduceIte]
    omega

theorem exact_spec_unique (A B : Position → Nat) (a : ExactSpec A) (b : ExactSpec B) : A = B := by
  obtain ⟨R,down⟩ := ranked_edges
  have comp (r : Nat) : ∀ p c, R p c = r → c ≤ 100 → (A p ≤ c ↔ B p ≤ c) := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro p c hr hc
      rw [a.2 p c hc,b.2 p c hc]
      have child (m : Move) (hm : Legal p m) (small : c < 100) :
          A (play p m) ≤ afterClock p c m ↔ B (play p m) ≤ afterClock p c m := by
        have lt := down p c m small hm
        rw [hr] at lt
        apply ih _ lt _ _ rfl
        simp only [afterClock,Game.next]; split <;> omega
      constructor <;> rintro ⟨mate,next⟩ <;> refine ⟨mate,fun small => ?_⟩
      all_goals
        have mv := next small
        by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at mv ⊢
      · intro has
        obtain ⟨m,hm,ok⟩ := mv has
        exact ⟨m,hm,(child m hm small).mp ok⟩
      · exact fun m hm => (child m hm small).mp (mv m hm)
      · intro has
        obtain ⟨m,hm,ok⟩ := mv has
        exact ⟨m,hm,(child m hm small).mpr ok⟩
      · exact fun m hm => (child m hm small).mpr (mv m hm)
  funext p
  have Aup := a.1 p
  have Bup := b.1 p
  apply Nat.le_antisymm
  · by_cases h : B p ≤ 100
    · exact (comp _ _ _ rfl h).mpr (Nat.le_refl _)
    · omega
  · by_cases h : A p ≤ 100
    · exact (comp _ _ _ rfl h).mp (Nat.le_refl _)
    · omega

def required (T : Position → Nat) (p : Position) (m : Move) : Nat :=
  if reset p m then (if T (play p m) = 0 then 0 else 100)
  else T (play p m) - 1

theorem required_iff (T : Position → Nat) (p : Position) (m : Move) {c : Nat} (hc : c < 100) :
    required T p m ≤ c ↔ T (play p m) ≤ afterClock p c m := by
  by_cases h : reset p m
  · have hh := h
    unfold reset at hh
    simp only [required,h,↓reduceIte,afterClock,Game.next,hh]
    split <;> omega
  · have hh := h
    unfold reset at hh
    simp only [required,h,↓reduceIte,afterClock,Game.next,hh]
    omega

theorem min_threshold (xs : List Nat) (c : Nat) (hc : c < 100) :
    xs.foldr min 100 ≤ c ↔ ∃ x ∈ xs, x ≤ c := by
  induction xs with
  | nil => simp; omega
  | cons x xs ih =>
    simp only [List.foldr_cons,List.mem_cons]
    have splitMin : min x (xs.foldr min 100) ≤ c ↔ x ≤ c ∨ xs.foldr min 100 ≤ c := by omega
    rw [splitMin,ih]
    constructor
    · rintro (h|⟨y,hy,h⟩)
      · exact ⟨x,.inl rfl,h⟩
      · exact ⟨y,.inr hy,h⟩
    · rintro ⟨y,rfl|hy,h⟩
      · exact .inl h
      · exact .inr ⟨y,hy,h⟩

theorem max_threshold (xs : List Nat) (c : Nat) :
    xs.foldr max 0 ≤ c ↔ ∀ x ∈ xs, x ≤ c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons,Nat.max_le,List.mem_cons,ih]
    constructor
    · rintro ⟨h,hs⟩ y (rfl|hy)
      · exact h
      · exact hs y hy
    · intro h
      exact ⟨h x (.inl rfl),fun y hy => h y (.inr hy)⟩

noncomputable def costs (T : Position → Nat) (p : Position) : List Nat := by
  classical
  exact ((moves.filter fun m => decide (Legal p m)).map (required T p))

theorem mem_costs (T : Position → Nat) (p : Position) (x : Nat) :
    x ∈ costs T p ↔ ∃ m, Legal p m ∧ required T p m = x := by
  classical
  unfold costs
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨m,⟨_,hm⟩,eq⟩; exact ⟨m,hm,eq⟩
  · rintro ⟨m,hm,eq⟩; exact ⟨m,⟨moves_all m,hm⟩,eq⟩

noncomputable def rootCost (T : Position → Nat) (p : Position) : Nat := if p.turn = .black
  then (costs T p).foldr min 100 else (costs T p).foldr max 0

noncomputable def bellman (T : Position → Nat) (p : Position) : Nat := by
  classical
  exact if NotLost p then
    if ∃ m, Legal p m then rootCost T p else 0
    else 101

-- The exact table satisfies the explicit min/max recurrence. Pawns,
-- captures, and a quiet move have different threshold costs.
theorem exact_bellman (T : Position → Nat) (spec : ExactSpec T) (p : Position) : T p = bellman T p := by
  classical
  unfold bellman
  have form (c : Nat) (hc : c < 100) (safe : NotLost p) :
      T p ≤ c ↔ (if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧ required T p m ≤ c
        else ∀ m, Legal p m → required T p m ≤ c) := by
    rw [spec.2 p c (by omega)]
    simp only [safe,true_and,hc,true_implies]
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte]
    · constructor <;> intro h existsM <;> obtain ⟨m,hm,ok⟩ := h existsM
      · exact ⟨m,hm,(required_iff T p m hc).mpr ok⟩
      · exact ⟨m,hm,(required_iff T p m hc).mp ok⟩
    · exact ⟨fun h m hm => (required_iff T p m hc).mpr (h m hm),
        fun h m hm => (required_iff T p m hc).mp (h m hm)⟩
  by_cases safe : NotLost p
  · rw [if_pos safe]
    have upper : T p ≤ 100 := (spec.2 p 100 (by decide)).mpr ⟨safe,by omega⟩
    by_cases has : ∃ m, Legal p m
    · rw [if_pos has]
      have cmp (c : Nat) (hc : c < 100) : T p ≤ c ↔ rootCost T p ≤ c := by
        rw [form c hc safe]
        unfold rootCost
        by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte]
        · rw [min_threshold _ _ hc]
          constructor
          · intro h
            obtain ⟨m,hm,ok⟩ := h has
            exact ⟨_,(mem_costs T p _).mpr ⟨m,hm,rfl⟩,ok⟩
          · rintro ⟨x,hx,ok⟩ _
            obtain ⟨m,hm,rfl⟩ := (mem_costs T p x).mp hx
            exact ⟨m,hm,ok⟩
        · rw [max_threshold]
          constructor
          · intro h x hx
            obtain ⟨m,hm,rfl⟩ := (mem_costs T p x).mp hx
            exact h m hm
          · exact fun h m hm => h _ ((mem_costs T p _).mpr ⟨m,hm,rfl⟩)
      have costBound (x : Nat) (hx : x ∈ costs T p) : x ≤ 100 := by
        obtain ⟨m,hm,rfl⟩ := (mem_costs T p x).mp hx
        have b := spec.1 (play p m)
        unfold required; split <;> (try split) <;> omega
      have cu : rootCost T p ≤ 100 := by
        unfold rootCost
        split
        · generalize costs T p = xs
          induction xs with
          | nil => decide
          | cons x xs ih => simp only [List.foldr_cons]; exact Nat.le_trans (Nat.min_le_right _ _) ih
        · exact (max_threshold _ _).mpr costBound
      apply Nat.le_antisymm
      · by_cases h : rootCost T p < 100
        · exact (cmp _ h).mpr (Nat.le_refl _)
        · omega
      · by_cases h : T p < 100
        · exact (cmp _ h).mp (Nat.le_refl _)
        · omega
    · rw [if_neg has]
      apply Nat.eq_zero_of_le_zero
      apply (form 0 (by decide) safe).mpr
      split
      · exact fun ex => (has ex).elim
      · exact fun m hm => (has ⟨m,hm⟩).elim
  · rw [if_neg safe]
    have upper := spec.1 p
    have h : ¬ T p ≤ 100 := fun ok => safe ((spec.2 p 100 (by decide)).mp ok).1
    omega

theorem rootCost_le (T : Position → Nat) (bounded : ∀ p, T p ≤ 101) (p : Position) :
    rootCost T p ≤ 100 := by
  have costBound (x : Nat) (hx : x ∈ costs T p) : x ≤ 100 := by
    obtain ⟨m,hm,rfl⟩ := (mem_costs T p x).mp hx
    have b := bounded (play p m)
    unfold required; split <;> (try split) <;> omega
  unfold rootCost
  split
  · generalize costs T p = xs
    induction xs with
    | nil => decide
    | cons x xs ih => simp only [List.foldr_cons]; exact Nat.le_trans (Nat.min_le_right _ _) ih
  · exact (max_threshold _ _).mpr costBound

theorem rootCost_character (T : Position → Nat) (p : Position) (c : Nat) (hc : c < 100)
    (has : ∃ m, Legal p m) : rootCost T p ≤ c ↔
    (if p.turn = .black then (∃ m, Legal p m) →
      ∃ m, Legal p m ∧ T (play p m) ≤ afterClock p c m
    else ∀ m, Legal p m → T (play p m) ≤ afterClock p c m) := by
  unfold rootCost
  by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte]
  · rw [min_threshold _ _ hc]
    constructor
    · rintro ⟨x,hx,ok⟩ _
      obtain ⟨m,hm,rfl⟩ := (mem_costs T p x).mp hx
      exact ⟨m,hm,(required_iff T p m hc).mp ok⟩
    · intro h
      obtain ⟨m,hm,ok⟩ := h has
      exact ⟨_,(mem_costs T p _).mpr ⟨m,hm,rfl⟩,(required_iff T p m hc).mpr ok⟩
  · rw [max_threshold]
    constructor
    · exact fun h m hm => (required_iff T p m hc).mp (h _ ((mem_costs T p _).mpr ⟨m,hm,rfl⟩))
    · intro h x hx
      obtain ⟨m,hm,rfl⟩ := (mem_costs T p x).mp hx
      exact (required_iff T p m hc).mpr (h m hm)

theorem bellman_spec (T : Position → Nat) (bounded : ∀ p, T p ≤ 101)
    (eq : ∀ p, T p = bellman T p) : ExactSpec T := by
  classical
  refine ⟨bounded,?_⟩
  intro p c hc
  -- Rewrite only the lefthand occurrence; the recurrence's rhs uses T.
  have eql : (T p ≤ c) = (bellman T p ≤ c) := congrArg (fun n => n ≤ c) (eq p)
  rw [eql]
  unfold bellman
  by_cases safe : NotLost p
  · simp only [safe,if_pos,true_and]
    by_cases has : ∃ m, Legal p m
    · rw [if_pos has]
      by_cases small : c < 100
      · simp only [small,true_implies]
        exact rootCost_character T p c small has
      · have h : c = 100 := by omega
        subst c
        simp only [Nat.lt_irrefl,false_implies,iff_true]
        exact rootCost_le T bounded p
    · rw [if_neg has]
      constructor
      · intro _ _
        split
        · exact fun ex => (has ex).elim
        · exact fun m hm => (has ⟨m,hm⟩).elim
      · exact fun _ => Nat.zero_le _
  · rw [if_neg safe]
    simp only [safe,false_and,iff_false]
    omega

-- The entire nonlinear system is uniquely solvable in the range 0..101.
-- H2 is TRUE if and only if its unique solution has initial value zero.
theorem unique_bellman : ∃ T : Position → Nat,
    (∀ p, T p ≤ 101) ∧ (∀ p, T p = bellman T p) ∧
    ∀ U : Position → Nat, (∀ p, U p ≤ 101) → (∀ p, U p = bellman U p) → U = T := by
  obtain ⟨T,sp,_⟩ := exact_spec_exists
  exact ⟨T,sp.1,exact_bellman T sp,fun U b eq => exact_spec_unique U T (bellman_spec U b eq) sp⟩

theorem bellman_H2 (bounds : H3) (T : Position → Nat) (bounded : ∀ p, T p ≤ 101)
    (eq : ∀ p, T p = bellman T p) : H2 ↔ T initial.pos = 0 := by
  obtain ⟨U,sp,char⟩ := exact_spec_exists
  have same := exact_spec_unique T U (bellman_spec T bounded eq) sp
  rw [same]
  constructor
  · intro h
    exact Nat.eq_zero_of_le_zero ((char initial.pos 0 (by decide)).mpr
      (safe_of_guarantee (guarantee_of_H2 bounds h)))
  · intro h
    have ok := (char initial.pos 0 (by decide)).mp (by rw [h]; decide)
    obtain ⟨V,lab,root⟩ := (all_depths_iff initial.pos 0 (by decide)).mp ok
    exact sufficient V lab (Nat.eq_zero_of_le_zero root)

#print axioms ranked_edges
#print axioms exact_spec_unique
#print axioms exact_bellman
#print axioms bellman_spec
#print axioms unique_bellman
#print axioms bellman_H2
end ChessStaticThreshold
