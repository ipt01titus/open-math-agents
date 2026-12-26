import B7Retreat

/-!
The observer's negative information is needed only while it is valid.
A white move into the upper half can delete, but cannot create or
relocate a lower occupant. In particular a forbidden lower threat
source remains forbidden across that move. This is false for an
arbitrary uncharged White move, so the C++ checker drops all negative
information before testing that branch.
-/
namespace ChessObservation
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper)
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem no_white_castle_to_upper (p : Position) (m : Move)
    (ht : p.turn = .white) (hu : upper m.dst) :
    ¬ (m.dst = (6,homeRank p.turn)) ∧ ¬ (m.dst = (2,homeRank p.turn)) := by
  rw [ht]
  constructor <;> intro h <;> rw [h] at hu <;> contradiction

theorem lower_after_upper (p : Position) (m : Move) (ht : p.turn = .white)
    (hu : upper m.dst) (s : Square) (hl : ¬ upper s) :
    (play p m).board s = p.board s ∨ (play p m).board s = none := by
  have hn : s ≠ m.dst := fun e => hl (e ▸ hu)
  obtain ⟨hc₁,hc₂⟩ := no_white_castle_to_upper p m ht hu
  have nc₁ : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧
        m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) :=
    fun h => hc₁ h.2.2
  have nc₂ : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧
        m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) :=
    fun h => hc₂ h.2.2
  simp only [play,if_neg nc₁,if_neg nc₂]
  split
  · by_cases h₁ : s = (m.dst.1,m.src.2)
    · right; simp only [boardUpdate,if_pos h₁]
    · simp only [boardUpdate,if_neg h₁,if_neg hn]
      by_cases h₂ : s = m.src
      · right; simp only [if_pos h₂]
      · left; simp only [if_neg h₂]
  · simp only [boardUpdate,if_neg hn]
    by_cases h₂ : s = m.src
    · right; simp only [if_pos h₂]
    · left; simp only [if_neg h₂]

theorem source_after_upper (p : Position) (m : Move)
    (ht : p.turn = .white) (hu : upper m.dst) (hl : ¬ upper m.src) :
    (play p m).board m.src = none := by
  have hn : m.src ≠ m.dst := fun e => hl (e ▸ hu)
  obtain ⟨hc₁,hc₂⟩ := no_white_castle_to_upper p m ht hu
  have nc₁ : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧
        m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) :=
    fun h => hc₁ h.2.2
  have nc₂ : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧
        m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) :=
    fun h => hc₂ h.2.2
  simp only [play,if_neg nc₁,if_neg nc₂]
  split
  · simp [boardUpdate,hn]
  · simp [boardUpdate,hn]

/-- Every unobserved, occupied lower square avoids its piece-class
    forbidden set. The caller can observe an actual square exactly. -/
def Allowed (b : Board) (known : Square → Prop) (denied : Piece → Square → Prop) : Prop :=
  ∀ s pc, ¬ upper s → ¬ known s → b s = some pc → ¬ denied pc s

/-- Discharging the one observed source on entry does not invalidate
    any negative observation about the remaining lower pieces. -/
theorem negative_observation_survives (p : Position) (m : Move)
    (ht : p.turn = .white) (hu : upper m.dst)
    (known : Square → Prop) (denied : Piece → Square → Prop)
    (h : Allowed p.board known denied) :
    Allowed (play p m).board (fun s => known s ∧ s ≠ m.src) denied := by
  intro s pc hl hk hp
  have hnot : s ≠ m.src := by
    intro he
    subst s
    rw [source_after_upper p m ht hu hl] at hp
    contradiction
  have hunknown : ¬ known s := fun hs => hk ⟨hs,hnot⟩
  rcases lower_after_upper p m ht hu s hl with he | he
  · exact h s pc hl hunknown (he ▸ hp)
  · rw [he] at hp
    contradiction

#print axioms lower_after_upper
#print axioms negative_observation_survives
end ChessObservation
