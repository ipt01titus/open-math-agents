import OMAStatements.S_wp_first_move_advantage_in_chess

/-! Conditional bridge from a local leaf lower bound to all unfolded
prefixes of White winning strategies. No numerical evaluation is assumed. -/
namespace WhitePrefix
open OMA.S_wp_first_move_advantage_in_chess
open scoped Classical

structure MoveSet where
  moves : Position → Finset Move
  exact_moves : ∀ p m, m ∈ moves p ↔ Legal p m

def Wins (g : Game) := Guarantees .white (· = .whiteWins) g

/-- Count a terminal or a horizon as one leaf. Every edge out of a
Black node represents a different move, even if later positions coincide. -/
inductive Tree (E : MoveSet) : Game → ℕ → ℕ → Prop where
  | horizon {g} (win : Wins g) : Tree E g 0 1
  | terminal {g h} (mate : Checkmate g.pos) (turn : g.pos.turn = .black) :
      Tree E g (h+1) 1
  | white {g h n} (m : Move) (live : ∀ o, ¬ Ended g o)
      (turn : g.pos.turn = .white) (legal : Legal g.pos m)
      (child : Tree E (g.next m) h n) : Tree E g (h+1) n
  | black {g h} (f : Move → ℕ) (live : ∀ o, ¬ Ended g o)
      (turn : g.pos.turn = .black) (claim : ¬ CanClaimDraw g)
      (children : ∀ m, Legal g.pos m → Tree E (g.next m) h (f m)) :
      Tree E g (h+1) (∑ m ∈ E.moves g.pos, f m)

theorem from_win (E : MoveSet) (h : ℕ) (g : Game) (w : Wins g) :
    ∃ n, Tree E g h n := by
  induction h generalizing g with
  | zero => exact ⟨1,.horizon w⟩
  | succ h ih =>
    cases w with
    | ended finish goal =>
      rcases finish with ⟨mate,rfl⟩ | ⟨_,rfl,_⟩
      · refine ⟨1,.terminal mate ?_⟩
        cases t : g.pos.turn <;> simp_all [Color.other, winOf]
      · cases goal
    | claim _ _ _ goal => cases goal
    | move m live turn legal child =>
      obtain ⟨n,t⟩ := ih _ child
      exact ⟨n,.white m live turn legal t⟩
    | reply live turn claim children =>
      have each (m : Move) : ∃ n, Legal g.pos m → Tree E (g.next m) h n := by
        by_cases ok : Legal g.pos m
        · obtain ⟨n,t⟩ := ih _ (children m ok)
          exact ⟨n,fun _ => t⟩
        · exact ⟨1,fun legal => (ok legal).elim⟩
      choose f hf using each
      have black : g.pos.turn = .black := by cases t : g.pos.turn <;> simp_all
      exact ⟨_,.black f live black (fun c => by cases claim c) hf⟩

/-- The non-strict inequalities allow saturation of the computed costs. -/
structure Bound (E : MoveSet) (L : Position → ℕ → ℕ) : Prop where
  horizon : ∀ p, L p 0 ≤ 1
  terminal : ∀ p h, (¬ ∃ m, Legal p m) → L p (h+1) ≤ 1
  white : ∀ p h, p.turn = .white → ∀ m, Legal p m → L p (h+1) ≤ L (play p m) h
  black : ∀ p h, p.turn = .black → (∃ m, Legal p m) →
    L p (h+1) ≤ ∑ m ∈ E.moves p, L (play p m) h

theorem lower {E L g h n} (b : Bound E L) (t : Tree E g h n) : L g.pos h ≤ n := by
  induction t with
  | horizon => exact b.horizon _
  | terminal mate _ => exact b.terminal _ _ mate.2
  | white m _ turn legal _ ih => exact (b.white _ _ turn m legal).trans ih
  | @black g h f live turn _ _ ih =>
    have has : ∃ m, Legal g.pos m := by
      by_contra no
      by_cases check : InCheck g.pos.board g.pos.turn
      · exact live _ (.inl ⟨⟨check,no⟩,rfl⟩)
      · exact live _ (.inr ⟨fun m => check m.1,rfl,.inl ⟨check,no⟩⟩)
    exact (b.black _ _ turn has).trans (Finset.sum_le_sum (fun m mem =>
      ih m ((E.exact_moves _ _).mp mem)))

private noncomputable def promotions : Finset (Option Kind) :=
  { none, some .queen, some .rook, some .knight, some .bishop, some .king, some .pawn }

private theorem promotions_all (q : Option Kind) : q ∈ promotions := by
  cases q with
  | none => simp [promotions]
  | some k => cases k <;> simp [promotions]

private noncomputable def candidates : Finset Move :=
  (Finset.univ : Finset Square).biUnion fun a =>
    (Finset.univ : Finset Square).biUnion fun b =>
      promotions.image fun q => ⟨a,b,q⟩

private theorem candidates_all (m : Move) : m ∈ candidates := by
  simp only [candidates, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨m.src, Finset.mem_univ _, m.dst, Finset.mem_univ _,
    m.promotion, promotions_all _, rfl⟩

noncomputable def canonical : MoveSet where
  moves p := candidates.filter (Legal p)
  exact_moves p m := by simp [candidates_all]

private theorem costExists (p : Position) (f : Move → ℕ) (has : ∃ m, Legal p m) :
    ∃ k, ∃ m, Legal p m ∧ f m = k := by
  obtain ⟨m,hm⟩ := has
  exact ⟨_,m,hm,rfl⟩

noncomputable def cost (E : MoveSet) : ℕ → Position → ℕ
  | 0, _ => 1
  | h+1, p =>
    if has : ∃ m, Legal p m then
      if p.turn = .white then Nat.find (costExists p (fun m => cost E h (play p m)) has)
      else ∑ m ∈ E.moves p, cost E h (play p m)
    else 1

theorem cost_bound (E : MoveSet) : Bound E (fun p h => cost E h p) := by
  constructor
  · intro p
    exact le_rfl
  · intro p h empty
    simp [cost,empty]
  · intro p h white m legal
    have has : ∃ m, Legal p m := ⟨m,legal⟩
    rw [cost, dif_pos has, if_pos white]
    exact Nat.find_min' _ ⟨m,legal,rfl⟩
  · intro p h black has
    simp [cost,has,black]

theorem necessary (h : ℕ) (g : Game) (w : Wins g) :
    ∃ n, Tree canonical g h n ∧ cost canonical h g.pos ≤ n := by
  obtain ⟨n,t⟩ := from_win canonical h g w
  exact ⟨n,t,lower (cost_bound canonical) t⟩

theorem nondecreasing (E : MoveSet) (h : ℕ) (p : Position) :
    cost E h p ≤ cost E (h+1) p := by
  induction h generalizing p with
  | zero =>
    rw [cost, cost]
    split
    next has =>
      split
      · obtain ⟨_,_,eq⟩ := Nat.find_spec (costExists p (fun m => cost E 0 (play p m)) has)
        exact eq.le
      · obtain ⟨m,legal⟩ := has
        exact Finset.single_le_sum (f := fun m => cost E 0 (play p m))
          (fun _ _ => Nat.zero_le _) ((E.exact_moves _ _).mpr legal)
    next => exact le_rfl
  | succ h ih =>
    conv_rhs => rw [cost]
    by_cases has : ∃ m, Legal p m
    · rw [dif_pos has]
      by_cases turn : p.turn = .white
      · rw [if_pos turn]
        obtain ⟨m,legal,eq⟩ := Nat.find_spec
          (costExists p (fun m => cost E (h+1) (play p m)) has)
        exact ((cost_bound E).white p h turn m legal).trans ((ih _).trans eq.le)
      · rw [if_neg turn]
        have black : p.turn = .black := by cases t : p.turn <;> simp_all
        exact ((cost_bound E).black p h black has).trans
          (Finset.sum_le_sum (fun m _ => ih _))
    · rw [dif_neg has]
      exact (cost_bound E).terminal _ _ has

#print axioms nondecreasing
#print axioms necessary

#print axioms from_win
#print axioms lower
end WhitePrefix
