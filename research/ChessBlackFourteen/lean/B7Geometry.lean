import Decisions

/-! Geometrical part of the adaptive defense after
Qxb7 Rb8 Qxb8+.  The numerical search results are separate hypotheses;
this file proves the exhaustive knight split and the b4 blockage. -/
namespace ChessB7Geometry
open ChessB7Rules ChessB7Decisions
abbrev b4 : Square := (1,3)
abbrev e4 : Square := (4,3)
abbrev f3 : Square := (5,2)
abbrev h3 : Square := (7,2)
abbrev a6 : Square := (0,5)
abbrev a5 : Square := (0,4)
abbrev c5 : Square := (2,4)
abbrev g5 : Square := (6,4)
abbrev b8 : Square := (1,7)
def exterior (a : Square) : Prop := a.2.val < 4
instance (a : Square) : Decidable (exterior a) := by unfold exterior; infer_instance

def g5Source (a : Square) : Prop := a = e4 ∨ a = f3 ∨ a = h3
instance (a : Square) : Decidable (g5Source a) := by unfold g5Source; infer_instance

def chooseC8 (a b : Square) : Prop :=
  (a = b4 ∧ g5Source b) ∨ (b = b4 ∧ g5Source a)

instance (a b : Square) : Decidable (KnightJump a b) := by unfold KnightJump; infer_instance

set_option maxHeartbeats 6000000

theorem a6_source : ∀ a : Square, exterior a → KnightJump a a6 → a = b4 := by
  decide

theorem g5_sources : ∀ a : Square, exterior a → (KnightJump a g5 ↔ g5Source a) := by
  decide

theorem b4_not_g5 : ¬ g5Source b4 := by decide

theorem c8_possible : ∀ a : Square, (a = b4 ∨ g5Source a) →
    (KnightJump a a5 ∨ KnightJump a c5) → a = e4 := by
  decide

theorem ec5 : KnightJump e4 c5 ∧ ¬ KnightJump e4 a5 := by decide

theorem d8_excludes_chain {a b : Square} (ha : exterior a) (hb : exterior b)
    (h : ¬ chooseC8 a b) :
    ¬ ((KnightJump a a6 ∧ KnightJump b g5) ∨
       (KnightJump b a6 ∧ KnightJump a g5)) := by
  intro t
  apply h
  rcases t with ⟨ta,tb⟩ | ⟨tb,ta⟩
  · exact Or.inl ⟨a6_source a ha ta,(g5_sources b hb).mp tb⟩
  · exact Or.inr ⟨a6_source b hb tb,(g5_sources a ha).mp ta⟩

theorem c8_remaining_b4 {a b : Square} (h : chooseC8 a b)
    (j : KnightJump a a5 ∨ KnightJump a c5) :
    a = e4 ∧ b = b4 := by
  rcases h with ⟨rfl, _⟩ | ⟨hb, ha⟩
  · have hh := c8_possible b4 (Or.inl rfl) j
    contradiction
  · exact ⟨c8_possible a (Or.inr ha) j,hb⟩

theorem chooseC8_swap {a b : Square} : chooseC8 a b ↔ chooseC8 b a := by
  unfold chooseC8
  exact or_comm

theorem c8_remaining_b4' {a b : Square} (h : chooseC8 a b)
    (j : KnightJump b a5 ∨ KnightJump b c5) :
    b = e4 ∧ a = b4 :=
  c8_remaining_b4 (chooseC8_swap.mp h) j

-- A rook outside ranks 5--8 cannot capture on b8 when another white
-- knight still occupies b4. Its source cannot be b4.
theorem b4_between {s : Square} (he : exterior s) (hn : s ≠ b4)
    (hr : RookLine s b8) : Between s b4 b8 := by
  rcases s with ⟨f,r⟩
  have H : r.val < 4 := he
  have F : f = (1 : Fin 8) := by
    rcases hr.2 with hf | hr
    · apply Fin.ext
      simp [fileOf] at hf
      omega
    · simp [rankOf] at hr; omega
  subst f
  have R : r.val < 3 := by
    have H' : r.val ≠ 3 := by
      intro h; apply hn
      have hh : r = (3 : Fin 8) := Fin.ext h
      rw [hh]
    omega
  refine ⟨0, 1, 3 - (r.val : Int), 7 - (r.val : Int), ?_⟩
  simp [fileOf,rankOf] <;> omega

theorem b4_blocks (board : Board) (s : Square)
    (he : exterior s) (hn : s ≠ b4) (occ : board b4 ≠ none) :
    ¬ Reaches board ⟨.white,.rook⟩ s b8 := by
  intro h
  exact occ (h.2 b4 (b4_between he hn h.1))

-- This is the exhaustive observation split. It uses no premise
-- concerning the actual chess search beyond the geometric move labels.
theorem observation_split (a b : Square) (ha : exterior a) (hb : exterior b) :
    (¬ ((KnightJump a a6 ∧ KnightJump b g5) ∨
        (KnightJump b a6 ∧ KnightJump a g5))) ∨
    (((KnightJump a a5 ∨ KnightJump a c5) → a = e4 ∧ b = b4) ∧
     ((KnightJump b a5 ∨ KnightJump b c5) → b = e4 ∧ a = b4)) := by
  by_cases h : chooseC8 a b
  · exact Or.inr ⟨c8_remaining_b4 h,c8_remaining_b4' h⟩
  · exact Or.inl (d8_excludes_chain ha hb h)

#print axioms a6_source
#print axioms g5_sources
#print axioms c8_possible
#print axioms d8_excludes_chain
#print axioms b4_blocks
#print axioms observation_split
end ChessB7Geometry
