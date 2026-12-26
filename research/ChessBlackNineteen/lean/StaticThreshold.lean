import Rules

/-! Removal of the horizon coordinate from the clock-region certificate.
    Uses the exact Position, Legal, Game.next, Ended and CanClaimDraw
    definitions of the standalone copy of the OMA statement.
    Based on R2.H2.R1 by @winsid96, itself building on R2 and R3.
    No existence of a safe starting label is assumed/proved here. -/
namespace ChessStaticThreshold
open ChessB7Rules

abbrev afterClock (p : Position) (c : Nat) (m : Move) : Nat :=
  (Game.next ⟨p,c,[]⟩ m).clock

def NotLost (p : Position) : Prop := Checkmate p → p.turn ≠ .black

def SafeN : Nat → Position → Nat → Prop
  | 0, _, _ => True
  | n+1, p, c => NotLost p ∧ (c < 100 →
      if p.turn = .black then
        (∃ m, Legal p m) → ∃ m, Legal p m ∧ SafeN n (play p m) (afterClock p c m)
      else ∀ m, Legal p m → SafeN n (play p m) (afterClock p c m))

theorem safeN_zero (p : Position) (c : Nat) : SafeN 0 p c := trivial

theorem safeN_step (n : Nat) (p : Position) (c : Nat) : SafeN (n+1) p c ↔
    NotLost p ∧ (c < 100 → if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ SafeN n (play p m) (afterClock p c m)
    else ∀ m, Legal p m → SafeN n (play p m) (afterClock p c m)) := Iff.rfl

theorem clock_mono (p : Position) (m : Move) {a b : Nat} (h : a ≤ b) :
    afterClock p a m ≤ afterClock p b m := by
  simp only [afterClock,Game.next]
  split <;> omega

theorem depth_step (n : Nat) (p : Position) (c : Nat) : SafeN (n+1) p c → SafeN n p c := by
  induction n generalizing p c with
  | zero => intro _; trivial
  | succ n ih =>
    intro h
    obtain ⟨mate,next⟩ := (safeN_step _ _ _).mp h
    refine (safeN_step _ _ _).mpr ⟨mate,fun small => ?_⟩
    have mv := next small
    by_cases turn : p.turn = .black <;> simp only [turn, ↓reduceIte] at mv ⊢
    · intro has
      obtain ⟨m,legal,ok⟩ := mv has
      exact ⟨m,legal,ih _ _ ok⟩
    · exact fun m hm => ih _ _ (mv m hm)

theorem depth_mono {a b : Nat} (h : a ≤ b) (p : Position) (c : Nat) :
    SafeN b p c → SafeN a p c := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact id
  | succ b ih =>
    by_cases ha : a = b+1
    · subst a; exact id
    · exact fun h0 => ih (by omega) (depth_step _ _ _ h0)

theorem clock_safe_mono (n : Nat) (p : Position) {a b : Nat} (h : a ≤ b) :
    SafeN n p a → SafeN n p b := by
  induction n generalizing p a b with
  | zero => intro _; trivial
  | succ n ih =>
    intro h0
    obtain ⟨mate,next⟩ := (safeN_step _ _ _).mp h0
    refine (safeN_step _ _ _).mpr ⟨mate,fun small => ?_⟩
    have mv := next (by omega)
    by_cases turn : p.turn = .black <;> simp only [turn, ↓reduceIte] at mv ⊢
    · intro has
      obtain ⟨m,legal,ok⟩ := mv has
      exact ⟨m,legal,ih _ (clock_mono p m h) ok⟩
    · exact fun m hm => ih _ (clock_mono p m h) (mv m hm)

def squares : List Square := (List.finRange 8).flatMap fun f =>
  (List.finRange 8).map fun r => (f,r)
def promotions : List (Option Kind) := [none,some .king,some .queen,some .rook,some .bishop,some .knight,some .pawn]
def moves : List Move := squares.flatMap fun s => squares.flatMap fun t => promotions.map fun k => ⟨s,t,k⟩

theorem squares_all (s : Square) : s ∈ squares := by
  cases s with
  | mk f r => exact List.mem_flatMap.mpr ⟨f,List.mem_finRange f,List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩⟩
theorem promotions_all (k : Option Kind) : k ∈ promotions := by
  cases k with
  | none => simp [promotions]
  | some k => cases k <;> simp [promotions]
theorem moves_all (m : Move) : m ∈ moves := by
  cases m with
  | mk s t k => exact List.mem_flatMap.mpr ⟨s,squares_all s,List.mem_flatMap.mpr
      ⟨t,squares_all t,List.mem_map.mpr ⟨k,promotions_all k,rfl⟩⟩⟩

-- A finitely branching node cannot change its defending move forever
-- while every individual move fails at some finite depth.
theorem uniform_failure {α : Type} (P : Nat → α → Prop)
    (desc : ∀ a b x, a ≤ b → P b x → P a x) (xs : List α)
    (h : ∀ x ∈ xs, ∃ n, ¬ P n x) : ∃ n, ∀ x ∈ xs, ¬ P n x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := h x (by simp)
    obtain ⟨b,hb⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨max a b,fun y hy hyb => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ha (desc _ _ _ (by omega) hyb)
    · exact hb _ hy (desc _ _ _ (by omega) hyb)

def Safe (p : Position) (c : Nat) : Prop := ∀ n, SafeN n p c

theorem clock_safe {p : Position} {a b : Nat} (h : a ≤ b) (ok : Safe p a) : Safe p b :=
  fun n => clock_safe_mono n p h (ok n)

theorem safe_iff (p : Position) (c : Nat) : Safe p c ↔
    NotLost p ∧ (c < 100 → if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ Safe (play p m) (afterClock p c m)
    else ∀ m, Legal p m → Safe (play p m) (afterClock p c m)) := by
  classical
  constructor
  · intro h
    refine ⟨((safeN_step 0 p c).mp (h 1)).1, fun small => ?_⟩
    have succ (n : Nat) := ((safeN_step n p c).mp (h (n+1))).2 small
    by_cases turn : p.turn = .black
    · simp only [turn,↓reduceIte] at succ ⊢
      intro has
      apply Classical.byContradiction
      intro absent
      let Q (n : Nat) (m : Move) := Legal p m ∧ SafeN n (play p m) (afterClock p c m)
      have desc (a b : Nat) (m : Move) (le : a ≤ b) (hq : Q b m) : Q a m :=
        ⟨hq.1,depth_mono le _ _ hq.2⟩
      have every (m : Move) : ∃ n, ¬ Q n m := by
        by_cases legal : Legal p m
        · have nf : ¬ Safe (play p m) (afterClock p c m) := fun ok => absent ⟨m,legal,ok⟩
          unfold Safe at nf
          have ex : ∃ n, ¬ SafeN n (play p m) (afterClock p c m) := Classical.not_forall.mp nf
          obtain ⟨n,hn⟩ := ex
          exact ⟨n,fun h => hn h.2⟩
        · exact ⟨0,fun h => legal h.1⟩
      obtain ⟨n,hn⟩ := uniform_failure Q desc moves (fun m _ => every m)
      obtain ⟨m,hm,ok⟩ := succ n has
      exact hn m (moves_all m) ⟨hm,ok⟩
    · simp only [turn,↓reduceIte] at succ ⊢
      exact fun m hm n => succ n m hm
  · rintro ⟨mate,next⟩ n
    cases n with
    | zero => trivial
    | succ n =>
      refine (safeN_step _ _ _).mpr ⟨mate,fun small => ?_⟩
      have mv := next small
      by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at mv ⊢
      · intro has
        obtain ⟨m,hm,ok⟩ := mv has
        exact ⟨m,hm,ok n⟩
      · exact fun m hm => mv m hm n

-- Elementary least witness, independent of Mathlib's Nat.find.
theorem least_nat (P : Nat → Prop) (h : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  classical
  have aux (n : Nat) (hn : P n) : ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases lower : ∃ k, k < n ∧ P k
      · obtain ⟨k,hk,hP⟩ := lower
        exact ih k hk hP
      · exact ⟨n,hn,fun b hb => by
          apply Classical.byContradiction
          intro no
          exact lower ⟨b,by omega,hb⟩⟩
  obtain ⟨n,hn⟩ := h
  exact aux n hn

def Label (T : Position → Nat) : Prop :=
  (∀ p, T p ≤ 101) ∧
  ∀ p, T p ≤ 100 → NotLost p ∧ (T p < 100 →
    if p.turn = .black then
      (∃ m, Legal p m) → ∃ m, Legal p m ∧ T (play p m) ≤ afterClock p (T p) m
    else ∀ m, Legal p m → T (play p m) ≤ afterClock p (T p) m)

-- One threshold per raw position. 101 is the only excluded value.
theorem exact_labels : ∃ T : Position → Nat, Label T ∧
    ∀ p c, c ≤ 100 → (T p ≤ c ↔ Safe p c) := by
  classical
  have ex (p : Position) : ∃ a, (100 < a ∨ Safe p a) ∧
      ∀ b, (100 < b ∨ Safe p b) → a ≤ b :=
    least_nat (fun a => 100 < a ∨ Safe p a) ⟨101,Or.inl (by decide)⟩
  let T (p : Position) := Classical.choose (ex p)
  have prop (p : Position) := (Classical.choose_spec (ex p)).1
  have least (p : Position) := (Classical.choose_spec (ex p)).2
  have upper (p : Position) : T p ≤ 101 := least p 101 (Or.inl (by decide))
  have char (p : Position) (c : Nat) (h : c ≤ 100) : T p ≤ c ↔ Safe p c := by
    constructor
    · intro hc
      exact clock_safe hc ((prop p).resolve_left (by change ¬ 100 < T p; omega))
    · exact fun ok => least p c (Or.inr ok)
  refine ⟨T,⟨upper,?_⟩,char⟩
  intro p h
  obtain ⟨mate,next⟩ := (safe_iff _ _).mp ((char _ _ h).mp (Nat.le_refl _))
  refine ⟨mate,fun small => ?_⟩
  have mv := next small
  have lim (m : Move) : afterClock p (T p) m ≤ 100 := by
    simp only [afterClock,Game.next]; split <;> omega
  by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at mv ⊢
  · intro has
    obtain ⟨m,hm,ok⟩ := mv has
    exact ⟨m,hm,(char _ _ (lim m)).mpr ok⟩
  · exact fun m hm => (char _ _ (lim m)).mpr (mv m hm)

theorem label_sound (T : Position → Nat) (cert : Label T) (n : Nat)
    (p : Position) (c : Nat) (ok : T p ≤ c) (small : c ≤ 100) : SafeN n p c := by
  induction n generalizing p c with
  | zero => trivial
  | succ n ih =>
    obtain ⟨mate,next⟩ := cert.2 p (Nat.le_trans ok small)
    refine (safeN_step _ _ _).mpr ⟨mate,fun low => ?_⟩
    have mv := next (Nat.lt_of_le_of_lt ok low)
    have child (m : Move) (h : T (play p m) ≤ afterClock p (T p) m) :
        SafeN n (play p m) (afterClock p c m) := by
      apply ih _ _ (Nat.le_trans h (clock_mono p m ok))
      simp only [afterClock,Game.next]; split <;> omega
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at mv ⊢
    · intro has
      obtain ⟨m,hm,t⟩ := mv has
      exact ⟨m,hm,child m t⟩
    · exact fun m hm => child m (mv m hm)

theorem all_depths_iff (p : Position) (c : Nat) (hc : c ≤ 100) :
    Safe p c ↔ ∃ T : Position → Nat, Label T ∧ T p ≤ c := by
  constructor
  · intro h
    obtain ⟨T,cert,char⟩ := exact_labels
    exact ⟨T,cert,(char p c hc).mpr h⟩
  · rintro ⟨T,cert,h⟩ n
    exact label_sound T cert n p c h hc

-- Literal official H2, but in the standalone rules namespace.
def H2 : Prop := ∃ S : Nat → Game → Prop, S 11801 initial ∧
  ∀ n g, S (n+1) g → (Checkmate g.pos → g.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended g o) → if g.pos.turn = .black then
      CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
    else ∀ m, Legal g.pos m → S n (g.next m))

-- No appeal to a game-length bound, repetition lemma, or unproved
-- mathematical assertion in the sufficient direction.
theorem sufficient (T : Position → Nat) (cert : Label T) (root : T initial.pos = 0) : H2 := by
  classical
  refine ⟨fun _ g => T g.pos ≤ g.clock ∧ (g.pos.turn ≠ .black → g.clock < 100) ∧ g.clock ≤ 100,
    ⟨by rw [root]; exact Nat.zero_le _,fun _ => by decide,by decide⟩,?_⟩
  rintro n g ⟨inside,white,cap⟩
  obtain ⟨mate,next⟩ := cert.2 g.pos (Nat.le_trans inside cap)
  refine ⟨mate,fun live => ?_⟩
  by_cases turn : g.pos.turn = .black
  · rw [if_pos turn]
    by_cases large : 100 ≤ g.clock
    · exact Or.inl (Or.inr (Or.inl large))
    have has : ∃ m, Legal g.pos m := by
      apply Classical.byContradiction
      intro no
      have nm : ¬ Checkmate g.pos := fun h => mate h turn
      exact live .draw (Or.inr ⟨nm,rfl,Or.inl ⟨fun h => nm ⟨h,no⟩,no⟩⟩)
    have mv := next (by omega)
    rw [if_pos turn] at mv
    obtain ⟨m,hm,ok⟩ := mv has
    have bound : T (g.next m).pos ≤ (g.next m).clock := Nat.le_trans ok (clock_mono _ _ inside)
    by_cases claim : 100 ≤ (g.next m).clock
    · exact Or.inl (Or.inr (Or.inr ⟨m,hm,Or.inr claim⟩))
    · exact Or.inr ⟨m,hm,bound,fun _ => by omega,by omega⟩
  · rw [if_neg turn]
    have mv := next (Nat.lt_of_le_of_lt inside (white turn))
    rw [if_neg turn] at mv
    intro m hm
    have black : (g.next m).pos.turn = .black := by
      change g.pos.turn.other = .black
      cases h : g.pos.turn
      · rfl
      · exact (turn h).elim
    have cap' : (g.next m).clock ≤ 100 := by
      have lo := white turn
      simp only [Game.next]; split <;> omega
    exact ⟨Nat.le_trans (mv m hm) (clock_mono _ _ inside),fun h => (h black).elim,cap'⟩

#print axioms safe_iff
#print axioms exact_labels
#print axioms all_depths_iff
#print axioms sufficient
end ChessStaticThreshold
