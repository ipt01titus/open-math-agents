import FifthSplit

/-! The second charged capture is a cut, not an assertion of mate.
The first landing costs nothing unless it captures on e6 or f7.
All later landing captures are charged, including the sixth. -/
namespace BlackSixth
open OMA.S_wp_first_move_advantage_in_chess BlackFour BlackFive FirstCapture

def bill (n : Nat) (p : Position) (m : Move) : Nat :=
  if 4 ≤ m.dst.2.val ∧ capture p m ∧ (n ≠ 6 ∨ m.dst = (4,5) ∨ m.dst = (5,6))
    then 1 else 0

def hit (p : Position) (m : Move) : Nat :=
  if 4 ≤ m.dst.2.val ∧ capture p m then 1 else 0

abbrev Table := Nat → Nat → Game → Prop

def Policy (cost : Nat → Position → Move → Nat) (S : Table) :=
  S 6 1 initial ∧
  ∀ n c g, S n c g →
    (Checkmate g.pos → g.pos.turn ≠ .black) ∧
    ((∀ o, ¬ Ended g o) →
      if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n c (g.next m)
      else 0 < n → ∀ m, Legal g.pos m → cost n g.pos m ≤ c →
        S (spend n m) (c - cost n g.pos m) (g.next m))

def Escapes (S : Table) :=
  ∀ n g m, S n 0 g → 1 ≤ n → n ≤ 5 → (∀ o, ¬ Ended g o) →
    g.pos.turn ≠ .black → Legal g.pos m → 4 ≤ m.dst.2.val → capture g.pos m →
    Tail (n-1) (g.next m)

theorem basic (n : Nat) (p : Position) (m : Move) :
    bill n p m ≤ hit p m ∧ hit p m ≤ 1 := by
  unfold bill hit
  split <;> split <;> simp_all

theorem one_capture {S : Table} (h : Policy bill S) :
    ∃ V, Policy (fun _ => hit) V := by
  refine ⟨fun n c g => ∃ a, c ≤ a ∧ S n a g,⟨1,le_rfl,h.1⟩,?_⟩
  rintro n c g ⟨a,le,v⟩
  obtain ⟨safe,w⟩ := h.2 _ _ _ v
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,r⟩
    · exact .inl claim
    exact .inr ⟨m,l,a,le,r⟩
  rw [if_neg t] at w ⊢
  intro pos m l paid
  dsimp only at paid ⊢
  have cmp := (basic n g.pos m).1
  refine ⟨_,?_,w pos m l (by omega)⟩
  omega

/-- On every play compatible with the table, a breach is on landings
2 through 6. Only the continuation *after* that capture remains to prove. -/
theorem finish {S : Table} (h : Policy bill S) (extra : Escapes S) :
    Landings 6 := by
  let I (r : Nat) (g : Game) := Tail r g ∨
    ∃ c, r ≤ 6 ∧ (r = 6 → c = 1) ∧ S r c g
  refine ⟨I,Or.inr ⟨1,le_rfl,fun _ => rfl,h.1⟩,?_⟩
  rintro r g (⟨V,x,close⟩|⟨c,bound,start,x⟩)
  · obtain ⟨safe,w⟩ := close _ _ x
    refine ⟨safe,fun live => ?_⟩
    specialize w live
    by_cases t : g.pos.turn = .black
    · rw [if_pos t] at w ⊢
      rcases w with claim|⟨m,l,s⟩
      · exact .inl claim
      exact .inr ⟨m,l,.inl ⟨V,s,close⟩⟩
    rw [if_neg t] at w ⊢
    exact fun pos m l => .inl ⟨V,w pos m l,close⟩
  obtain ⟨safe,w⟩ := h.2 _ _ _ x
  refine ⟨safe,fun live => ?_⟩
  specialize w live
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at w ⊢
    rcases w with claim|⟨m,l,s⟩
    · exact .inl claim
    exact .inr ⟨m,l,.inr ⟨c,bound,start,s⟩⟩
  rw [if_neg t] at w ⊢
  intro pos m l
  by_cases paid : bill r g.pos m ≤ c
  · refine .inr ⟨_,?_,?_,w pos m l paid⟩
    · unfold spend
      split <;> omega
    · unfold spend bill
      split <;> split <;> simp_all <;> omega
  unfold bill at paid
  split at paid
  · rename_i h
    obtain ⟨high,cap,_⟩ := h
    have z : c = 0 := by omega
    subst c
    rw [spend,if_pos high]
    exact .inl (extra r g m x pos (by omega) live t l high cap)
  omega

theorem exact_six : Landings 6 ↔ ∃ S, Policy bill S ∧ Escapes S := by
  constructor
  · rintro ⟨V,root,step⟩
    refine ⟨fun n _ g => V n g,⟨root,?_⟩,?_⟩
    · intro n c g v
      obtain ⟨a,w⟩ := step n g v
      refine ⟨a,fun live => ?_⟩
      specialize w live
      by_cases t : g.pos.turn = .black
      · rw [if_pos t] at w ⊢
        exact w
      rw [if_neg t] at w ⊢
      exact fun pos m l _ => w pos m l
    · intro n g m v pos _ live t l high _
      have w := (step n g v).2 live
      rw [if_neg t] at w
      have s := w pos m l
      rw [spend,if_pos high] at s
      exact ⟨V,s,step⟩
  · rintro ⟨S,policy,extra⟩
    exact finish policy extra

theorem region15 {S : Table} (h : Policy bill S) (extra : Escapes S) :
    Region 15 := to_region (r:=6) (by decide) (finish h extra)

#print axioms one_capture
#print axioms finish
#print axioms exact_six
#print axioms region15
end BlackSixth
