import B7Sources

/-!
The earlier king evasion in the Rxb7 branch, and the later Kd8
reply after Rxb7 ...Rb8 Qxc6 ...Rxb7 Rxb7. These are actual legal
moves for every exterior board compatible with the indicated core.
-/
namespace ChessB7King
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite shell b7 b8 e8)
open ChessB7Sixteen (upperMatches emptyLower reaches_project)
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000

abbrev d8 : Square := (3,7)
abbrev c6 : Square := (2,5)
abbrev wR : Piece := ⟨.white,.rook⟩
abbrev bK : Piece := ⟨.black,.king⟩
abbrev bR : Piece := ⟨.black,.rook⟩
abbrev Phase := Fin 3
def rookOrigin (p : Phase) : Square := if p = 2 then (2,7) else (0,7)

-- Phase 0: the third charged capture Rxb7 after Qxc6.
-- Phases 1 and 2: the FIRST capture Rxb7 in either old rook phase.
def prior (p : Phase) : Board :=
  let v := boardUpdate (boardUpdate (shell 0) b8 none) b7 (some wR)
  if p = 0 then boardUpdate v c6 (some ⟨.white,.queen⟩)
  else boardUpdate v (rookOrigin p) (some bR)

def shifted (p : Phase) : Board :=
  boardUpdate (boardUpdate (prior p) e8 none) d8 (some bK)

-- Phases 1 and 2: White then moves R from b7 to the EMPTY b8.
def rookPrior (p : Phase) : Board :=
  boardUpdate (boardUpdate (shifted p) b7 none) b8 (some wR)

def rookAfter (p : Phase) : Board :=
  boardUpdate (boardUpdate (rookPrior p) (rookOrigin p) none) b8 (some bR)

theorem shifted_empty (p : Phase) : emptyLower (shifted p) := by
  exact (by decide : ∀ (p : Phase) (s : Square), ¬ upper s → shifted p s = none) p

theorem shifted_king : ∀ (p : Phase) (s : Square), shifted p s = some bK → s = d8 := by decide
theorem shifted_no_outer (k : Kind) : ∀ (p : Phase) (s : Square),
    ¬ upper s → ¬ Reaches (shifted p) ⟨.white,k⟩ s d8 := by
  cases k <;> decide
theorem shifted_no_inner (k : Kind) : ∀ (p : Phase) (s : Square),
    upper s → shifted p s = some ⟨.white,k⟩ → ¬ Reaches (shifted p) ⟨.white,k⟩ s d8 := by
  cases k <;> decide

theorem projected_safe (b localBoard : Board) (king : Square)
    (hm : upperMatches b localBoard) (hl : emptyLower localBoard)
    (hw : exteriorWhite b)
    (unique : ∀ s, localBoard s = some bK → s = king)
    (outer : ∀ (k : Kind) s, ¬ upper s → ¬ Reaches localBoard ⟨.white,k⟩ s king)
    (inner : ∀ (k : Kind) s, upper s → localBoard s = some ⟨.white,k⟩ →
      ¬ Reaches localBoard ⟨.white,k⟩ s king) : ¬ InCheck b .black := by
  rintro ⟨kk,hkk,a,pc,ha,hcol,hr⟩
  have ku : upper kk := by
    by_cases h : upper kk
    · exact h
    · have hbad := hw kk bK h hkk
      contradiction
  have he := unique kk ((hm kk ku).symm.trans hkk)
  subst kk
  cases pc with
  | mk col kind =>
    have hc : col = .white := hcol
    subst col
    have rr := reaches_project hm hl hr
    by_cases hu : upper a
    · exact inner kind a hu ((hm a hu).symm.trans ha) rr
    · exact outer kind a hu rr

theorem shifted_safe (b : Board) (p : Phase) (hm : upperMatches b (shifted p))
    (hw : exteriorWhite b) : ¬ InCheck b .black :=
  projected_safe b (shifted p) d8 hm (shifted_empty p) hw
    (shifted_king p) (fun k s => shifted_no_outer k p s)
    (fun k s => shifted_no_inner k p s)

def kingMove : Move := ⟨e8,d8,none⟩
theorem king_src : ∀ p : Phase, prior p e8 = some bK := by decide
theorem king_dst : ∀ p : Phase, prior p d8 = none := by decide

theorem king_reply (g : Position) (p : Phase) (ht : g.turn = .black)
    (hm : upperMatches g.board (prior p)) (hw : exteriorWhite g.board) :
    Legal g kingMove ∧ upperMatches (play g kingMove).board (shifted p) := by
  have hs := (hm e8 (by decide)).trans (king_src p)
  have hd := (hm d8 (by decide)).trans (king_dst p)
  have hb : (play g kingMove).board =
      boardUpdate (boardUpdate g.board e8 none) d8 (some bK) := by
    simp [play,kingMove,hs,ht,bK,homeRank]
  have hnext : upperMatches (play g kingMove).board (shifted p) := by
    intro s hu
    rw [hb]
    simp [shifted,boardUpdate,hm s hu]
  refine ⟨⟨?_,?_⟩,hnext⟩
  · refine ⟨bK,hs,ht.symm,?_,?_⟩
    · intro pc h
      change g.board d8 = some pc at h
      rw [hd] at h; contradiction
    · refine ⟨rfl,Or.inl ?_⟩
      change KingStep e8 d8
      unfold KingStep
      decide
  · rw [ht]
    apply shifted_safe _ p hnext
    intro s pc hu hp
    have h₁ : s ≠ e8 := fun e => hu (e ▸ (by decide : upper e8))
    have h₂ : s ≠ d8 := fun e => hu (e ▸ (by decide : upper d8))
    rw [hb] at hp
    simp [boardUpdate,h₁,h₂] at hp
    exact hw s pc hu hp

#print axioms king_reply
end ChessB7King
