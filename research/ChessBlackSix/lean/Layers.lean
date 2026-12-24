import Crossings
import FirstLanding

namespace BlackCrossings
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

/-- A sufficient criterion on positions only. It can ignore draws, but
must exhibit a real legal reply whenever play continues before the cut.
It allows cycles between successive arrivals. -/
def Closed (r : Nat) : Prop :=
  ∃ V : Nat → Position → Prop, V r initial.pos ∧
   ∀ n p, V n p → 0 < n → p.turn = .white → ∀ m, Legal p m →
     ¬ Checkmate (play p m) ∧
     (charge m < n → (∃ s, Legal (play p m) s) →
      ∃ s, Legal (play p m) s ∧ V (n - charge m) (play (play p m) s))

theorem closed_sound {r : Nat} (h : Closed r) : Crossings r false := by
  obtain ⟨V,root,step⟩ := h
  let W (n : Nat) (p : Position) := n = 0 ∨ V n p
  let B (n : Nat) (p : Position) :=
    ¬ Checkmate p ∧ ((∃ s, Legal p s) → ∃ s, Legal p s ∧ W n (play p s))
  refine ⟨fun n g => if g.pos.turn = .black then B n g.pos else W n g.pos,
    show W r initial.pos from .inr root,?_⟩
  intro n g here
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at here
    refine ⟨fun mat => (here.1 mat).elim,?_⟩
    intro live
    rw [if_pos t]
    have has : ∃ s, Legal g.pos s := by
      by_contra absent
      have nc : ¬ InCheck g.pos.board g.pos.turn := fun c => here.1 ⟨c,absent⟩
      exact live .draw (Or.inr ⟨here.1,rfl,Or.inl ⟨nc,absent⟩⟩)
    obtain ⟨s,ls,next⟩ := here.2 has
    have swap : (g.next s).pos.turn = .white := congrArg Color.other t
    refine .inr ⟨s,ls,?_⟩
    dsimp only
    rw [if_neg (show (g.next s).pos.turn ≠ .black by rw [swap]; decide)]
    exact next
  rw [if_neg t] at here
  refine ⟨fun _ => t,?_⟩
  intro _
  rw [if_neg t]
  intro m l can
  have pos : 0 < n := by simpa using can
  have turn := FirstCapture.opposite t
  have swap : (g.next m).pos.turn = .black := congrArg Color.other turn
  rw [if_pos swap]
  obtain ⟨safe,cont⟩ := step _ _ (here.resolve_left (by omega)) pos turn m l
  refine ⟨safe,fun has => ?_⟩
  by_cases funds : charge m < n
  · obtain ⟨s,ls,next⟩ := cont funds has
    exact ⟨s,ls,.inr next⟩
  · obtain ⟨s,ls⟩ := has
    exact ⟨s,ls,.inl (by omega)⟩

theorem before_next {n : Nat} (h : Crossings (n+1) false) : Crossings n true := by
  obtain ⟨S,root,step⟩ := h
  refine ⟨fun k => S (k+1),root,?_⟩
  intro k g here
  obtain ⟨safe,next⟩ := step _ _ here
  refine ⟨safe,fun live => ?_⟩
  specialize next live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at next ⊢
    exact next
  rw [if_neg t] at next ⊢
  intro m lm can
  have eq : k - charge m + 1 = k + 1 - charge m := by
    have small : charge m ≤ 1 := by unfold charge; split <;> decide
    omega
  rw [eq]
  exact next m lm (.inl (by omega))

def Outside (b : Board) := ∀ s pc, b s = some pc → pc.color = .white → s.2.val < 4

theorem home : Outside initial.pos.board := by unfold Outside; decide +kernel

theorem place {b : Board} (h : Outside b) (s : Square) (v : Option Piece)
    (ok : ∀ pc, v = some pc → pc.color = .white → s.2.val < 4) :
    Outside (Function.update b s v) := by
  intro a pc eq col
  by_cases same : a = s
  · subst a
    exact ok pc (by simpa using eq) col
  rw [Function.update_of_ne same] at eq
  exact h a pc eq col

theorem clearHome {b : Board} (h : Outside b) (s : Square) :
    Outside (Function.update b s none) :=
  place h s none (by simp)

theorem no_entry {p : Position} {m : Move} (h : Outside p.board) (l : Legal p m)
    (skip : p.turn = .black ∨ m.dst.2.val < 4) : Outside (play p m).board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, turn, _⟩ := l.1
  have base : Outside b₁ := by
    apply place (clearHome h _) _ _
    intro x eq col
    rcases skip with black|low
    · cases pr : m.promotion <;> simp [moved,pr,hs] at eq <;> subst x <;>
        simp [turn,black] at col
    exact low
  have ep : Outside b₂ := by
    unfold b₂
    split
    · exact clearHome base _
    · exact base
  change Outside (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂))
  split
  · apply place (clearHome ep _)
    cases p.turn <;> simp [homeRank]
  · split
    · apply place (clearHome ep _)
      cases p.turn <;> simp [homeRank]
    · exact ep

/-- Until the first arrival there is no possible internal White move. -/
theorem first : Crossings 1 false := by
  obtain ⟨S,root,step⟩ := BlackFour.first_landing
  refine ⟨fun n g => S n g ∧ n ≤ 1 ∧ (0 < n → Outside g.pos.board), ⟨root,le_rfl,fun _ => home⟩,?_⟩
  rintro n g ⟨here,bound,noneIn⟩
  obtain ⟨safe,next⟩ := step _ _ here
  refine ⟨safe,fun live => ?_⟩
  specialize next live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at next ⊢
    rcases next with claim|⟨m,l,r⟩
    · exact .inl claim
    · exact .inr ⟨m,l,r,bound,fun pos => no_entry (noneIn pos) l (.inl t)⟩
  rw [if_neg t] at next ⊢
  intro m l can
  have pos : 0 < n := by simpa using can
  obtain ⟨pc,src,col,_⟩ := l.1
  have low := noneIn pos _ pc src (col.trans (FirstCapture.opposite t))
  have ok := next pos m l
  have same : n - charge m = BlackFour.spend n m := by
    simp [charge,BlackFour.spend,low]; split <;> simp
  refine ⟨same.symm ▸ ok,by omega,?_⟩
  intro more
  by_cases high : 4 ≤ m.dst.2.val
  · simp [charge,low,high] at more
    omega
  · exact no_entry (noneIn pos) l (.inr (by omega))

#print axioms closed_sound
#print axioms before_next
#print axioms first
end BlackCrossings
