import Bellman

/-! A clock-free Boolean certificate at the starts of irreversible
segments. The recursive call within a segment counts only quiet plies;
a pawn move or capture queries a set Z at its next position. -/
namespace ChessStaticThreshold
open ChessB7Rules

def Segment (Z : Position → Prop) : Nat → Position → Prop
  | 0, p => NotLost p
  | n+1, p => NotLost p ∧
    (if p.turn = .black then (∃ m, Legal p m) →
      ∃ m, Legal p m ∧ (if reset p m then Z (play p m) else Segment Z n (play p m))
    else ∀ m, Legal p m → if reset p m then Z (play p m) else Segment Z n (play p m))

def Step (Z : Position → Prop) (p : Position) : Prop := Segment Z 100 p

theorem segment_spec (T : Position → Nat) (sp : ExactSpec T) (n : Nat) (hn : n ≤ 100) :
    ∀ p, Segment (fun q => T q = 0) n p ↔ T p ≤ 100-n := by
  induction n with
  | zero =>
    intro p
    rw [sp.2 p 100 (by decide)]
    simp [Segment]
  | succ n ih =>
    intro p
    have hc : 100 - (n+1) < 100 := by omega
    rw [sp.2 p _ (by omega)]
    simp only [hc,true_implies,Segment]
    have child (m : Move) :
        (if reset p m then T (play p m) = 0 else Segment (fun q => T q = 0) n (play p m))
        ↔ T (play p m) ≤ afterClock p (100-(n+1)) m := by
      by_cases h : reset p m
      · have hr := h
        unfold reset at hr
        simp [h,afterClock,Game.next,hr]
      · have hr := h
        unfold reset at hr
        simp only [h,if_false,afterClock,Game.next,hr,ih (by omega)]
        have eq : 100 - (n+1) + 1 = 100-n := by omega
        rw [eq]
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte]
    · constructor <;> rintro ⟨nm,h⟩ <;> refine ⟨nm,fun ex => ?_⟩ <;> obtain ⟨m,hm,ok⟩ := h ex
      · exact ⟨m,hm,(child m).mp ok⟩
      · exact ⟨m,hm,(child m).mpr ok⟩
    · exact ⟨fun h => ⟨h.1,fun m hm => (child m).mp (h.2 m hm)⟩,
        fun h => ⟨h.1,fun m hm => (child m).mpr (h.2 m hm)⟩⟩

theorem segment_mono {A C : Position → Prop} (inc : ∀ p, A p → C p)
    (n : Nat) (p : Position) : Segment A n p → Segment C n p := by
  induction n generalizing p with
  | zero => exact id
  | succ n ih =>
    intro h
    obtain ⟨nm,next⟩ := h
    have child (m : Move) :
        (if reset p m then A (play p m) else Segment A n (play p m)) →
        (if reset p m then C (play p m) else Segment C n (play p m)) := by
      split
      · exact inc _
      · exact ih _
    refine ⟨nm,?_⟩
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at next ⊢
    · intro ex
      obtain ⟨m,hm,ok⟩ := next ex
      exact ⟨m,hm,child m ok⟩
    · exact fun m hm => child m (next m hm)

-- Segment preservation at any pair of consecutive positions. True
-- only of resets for the strict inequality.
theorem reset_rank : ∃ B : Board → Nat, ∀ p m, Legal p m →
    B (play p m).board ≤ B p.board ∧
      (reset p m → B (play p m).board < B p.board) := by
  obtain ⟨B,h⟩ := board_descent
  refine ⟨B,fun p m hm => ?_⟩
  obtain ⟨down,keep⟩ := h ⟨p,1,[]⟩ m hm
  refine ⟨down,fun resetM => ?_⟩
  change B (play p m).board ≤ B p.board at down
  have neq : B (play p m).board ≠ B p.board := by
    intro eq
    have keepClock := (keep eq).1
    unfold reset at resetM
    simp [Game.next,resetM] at keepClock
  omega

def Ranked (B : Board → Nat) : Prop := ∀ p m, Legal p m →
    B (play p m).board ≤ B p.board ∧
      (reset p m → B (play p m).board < B p.board)

-- All queries of Z made anywhere inside one segment refer to strictly
-- smaller board ranks than the rank of the starting position.
theorem segment_local {B : Board → Nat} (rank : Ranked B)
    {A C : Position → Prop} {b : Nat} (inc : ∀ q, B q.board < b → A q → C q)
    (n : Nat) (p : Position) (bp : B p.board ≤ b) :
    Segment A n p → Segment C n p := by
  induction n generalizing p with
  | zero => exact id
  | succ n ih =>
    intro h
    obtain ⟨nm,next⟩ := h
    have child (m : Move) (hm : Legal p m) :
        (if reset p m then A (play p m) else Segment A n (play p m)) →
        (if reset p m then C (play p m) else Segment C n (play p m)) := by
      obtain ⟨le,lt⟩ := rank p m hm
      by_cases r : reset p m <;> simp only [r,↓reduceIte]
      · exact inc _ (Nat.lt_of_lt_of_le (lt r) bp)
      · exact ih _ (Nat.le_trans le bp)
    refine ⟨nm,?_⟩
    by_cases turn : p.turn = .black <;> simp only [turn,↓reduceIte] at next ⊢
    · intro ex
      obtain ⟨m,hm,ok⟩ := next ex
      exact ⟨m,hm,child m hm ok⟩
    · exact fun m hm => child m hm (next m hm)

theorem step_local {B : Board → Nat} (rank : Ranked B)
    {A C : Position → Prop} (p : Position)
    (inc : ∀ q, B q.board < B p.board → (A q ↔ C q)) :
    Step A p ↔ Step C p :=
  ⟨segment_local rank (fun q h => (inc q h).mp) _ _ (Nat.le_refl _),
    segment_local rank (fun q h => (inc q h).mpr) _ _ (Nat.le_refl _)⟩

theorem fixed_exists : ∃ Z : Position → Prop, ∀ p, Z p ↔ Step Z p := by
  obtain ⟨T,sp,_⟩ := exact_spec_exists
  refine ⟨fun p => T p = 0,?_⟩
  intro p
  unfold Step
  rw [segment_spec T sp 100 (by decide)]
  simp

-- Any two fixed points agree by induction only on the BOARD rank,
-- not on the rank 101*B+(100-clock).
theorem fixed_unique {A C : Position → Prop}
    (a : ∀ p, A p ↔ Step A p) (c : ∀ p, C p ↔ Step C p) :
    ∀ p, A p ↔ C p := by
  obtain ⟨B,rank⟩ := reset_rank
  have same (b : Nat) : ∀ p, B p.board = b → (A p ↔ C p) := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro p hp
      rw [a p,c p]
      apply step_local rank
      intro q hq
      exact ih _ (by omega) _ rfl
  exact fun p => same _ _ rfl

-- Any postfixed set is a valid subset of the unique fixed point.
-- The dual prefixed-set theorem also yields refutation certificates.
theorem postfixed_subset {A C : Position → Prop}
    (a : ∀ p, A p → Step A p) (c : ∀ p, Step C p → C p) :
    ∀ p, A p → C p := by
  obtain ⟨B,rank⟩ := reset_rank
  have go (b : Nat) : ∀ p, B p.board = b → A p → C p := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro p hp h
      apply c
      exact segment_local rank (b:=b) (fun q hq => ih _ hq _ rfl) 100 p (by omega) (a p h)
  exact fun p => go _ _ rfl

theorem segment_H2 (bounds : H3) (Z : Position → Prop)
    (fixed : ∀ p, Z p ↔ Step Z p) : H2 ↔ Z initial.pos := by
  obtain ⟨T,sp,_⟩ := exact_spec_exists
  have b : ∀ p, (T p = 0) ↔ Step (fun q => T q = 0) p := by
    intro p
    unfold Step
    rw [segment_spec T sp 100 (by decide)]
    simp
  exact (bellman_H2 bounds T sp.1 (exact_bellman T sp)).trans (fixed_unique b fixed _)

-- Sufficiency needs NO H3 or repetition lemma.
theorem segment_certificate (A : Position → Prop) (root : A initial.pos)
    (cert : ∀ p, A p → Step A p) : H2 := by
  obtain ⟨T,sp,char⟩ := exact_spec_exists
  have pref (p : Position) : Step (fun q => T q = 0) p → T p = 0 := by
    unfold Step
    rw [segment_spec T sp 100 (by decide)]
    simp
  have z : T initial.pos = 0 := postfixed_subset cert pref _ root
  have s : Safe initial.pos 0 := (char _ _ (by decide)).mp (by omega)
  obtain ⟨V,lab,atRoot⟩ := (all_depths_iff initial.pos 0 (by decide)).mp s
  exact sufficient V lab (Nat.eq_zero_of_le_zero atRoot)

theorem segment_refutation (bounds : H3) (C : Position → Prop) (root : ¬ C initial.pos)
    (cert : ∀ p, Step C p → C p) : ¬ H2 := by
  obtain ⟨Z,h⟩ := fixed_exists
  exact fun ok => root (postfixed_subset (fun p => (h p).mp) cert _
    ((segment_H2 bounds Z h).mp ok))

#print axioms segment_spec
#print axioms reset_rank
#print axioms segment_local
#print axioms fixed_unique
#print axioms segment_H2
#print axioms segment_certificate
#print axioms segment_refutation
end ChessStaticThreshold
