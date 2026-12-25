import FifthSplit

/-! Composition at the *first* landing. A policy may be replaced
immediately after a distinguishable entry, before Black must reply. -/
namespace BlackGate
open OMA.S_wp_first_move_advantage_in_chess BlackFour BlackFive

def Opening (V : Game → Prop) : Prop :=
  V initial ∧
  ∀ g, V g →
    (Checkmate g.pos → g.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended g o) →
      if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ V (g.next m)
      else ∀ m, Legal g.pos m → m.dst.2.val < 4 → V (g.next m))

def Entry (V : Game → Prop) (g : Game) (m : Move) : Prop :=
  V g ∧ (∀ o, ¬ Ended g o) ∧ g.pos.turn ≠ .black ∧
    Legal g.pos m ∧ 4 ≤ m.dst.2.val

def Covers (n : Nat) (V : Game → Prop) (tag : Game → Move → Prop) : Prop :=
  ∀ g m, Entry V g m → tag g m → Tail n (g.next m)

/-- The same opening must work for both classes. After the entry, the
two continuations need not choose compatible moves. -/
theorem first_split (n : Nat) (tag : Game → Move → Prop) :
    Landings (n+1) ↔ ∃ V, Opening V ∧ Covers n V tag ∧
      Covers n V (fun g m => ¬ tag g m) := by
  constructor
  · rintro ⟨S,root,step⟩
    let V := S (n+1)
    have all : ∀ g m, Entry V g m → Tail n (g.next m) := by
      rintro g m ⟨x,live,t,l,hi⟩
      have next := (step _ _ x).2 live
      rw [if_neg t] at next
      have here := next (by omega) m l
      rw [spend,if_pos hi,Nat.add_sub_cancel] at here
      exact ⟨S,here,step⟩
    refine ⟨V,⟨root,?_⟩,fun g m e _ => all g m e,fun g m e _ => all g m e⟩
    intro g x
    obtain ⟨safe,w⟩ := step _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      exact w
    rw [if_neg t] at w ⊢
    intro m l lo
    have := w (by omega) m l
    rw [spend,if_neg (by omega)] at this
    exact this
  · rintro ⟨V,⟨root,step⟩,yes,no⟩
    let I (r : Nat) (g : Game) := Tail r g ∨ r = n+1 ∧ V g
    refine ⟨I,Or.inr ⟨rfl,root⟩,?_⟩
    rintro r g (⟨S,x,close⟩|⟨rfl,x⟩)
    · obtain ⟨safe,w⟩ := close _ _ x
      refine ⟨safe,fun live => ?_⟩
      specialize w live
      by_cases t : g.pos.turn = .black
      · rw [if_pos t] at w ⊢
        rcases w with claim|⟨m,l,s⟩
        · exact .inl claim
        exact .inr ⟨m,l,.inl ⟨S,s,close⟩⟩
      rw [if_neg t] at w ⊢
      exact fun pos m l => .inl ⟨S,w pos m l,close⟩
    obtain ⟨safe,w⟩ := step _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,s⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inr ⟨rfl,s⟩⟩
    rw [if_neg t] at w ⊢
    intro _ m l
    by_cases hi : 4 ≤ m.dst.2.val
    · rw [spend,if_pos hi,Nat.add_sub_cancel]
      have e : Entry V g m := ⟨x,live,t,l,hi⟩
      by_cases a : tag g m
      · exact .inl (yes g m e a)
      exact .inl (no g m e a)
    rw [spend,if_neg hi]
    exact .inr ⟨rfl,w m l (by omega)⟩

def e6 (g : Game) (m : Move) : Prop :=
  m.dst = (4,5) ∧ (g.pos.board m.src = some ⟨.white,.rook⟩ ∨
    (g.pos.board m.src = some ⟨.white,.knight⟩ ∧
      g.pos.board (2,7) = some ⟨.black,.rook⟩))

theorem combine {V : Game → Prop} (start : Opening V) (new : Covers 4 V e6)
    (previous : Covers 4 V (fun g m => ¬ e6 g m)) :
    Landings 5 ∧ Region 13 := by
  have full : Landings 5 := (first_split 4 e6).mpr ⟨V,start,new,previous⟩
  exact ⟨full,to_region (r:=5) (by decide) full⟩

#print axioms first_split
#print axioms combine
end BlackGate
