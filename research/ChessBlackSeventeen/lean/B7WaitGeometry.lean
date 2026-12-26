import EarlyPlan

/-! Source geometry of the newly split post-Qc8 wait branch.
The recursive two/three-landing certificates remain external. -/
namespace ChessB7WaitSeventeen
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite)
open ChessB7Sixteen (upperMatches emptyLower reaches_project)
open ChessEarlySeventeen (black white relocate)
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev a4 : Square := (0,3)
abbrev b2 : Square := (1,1)
abbrev b3 : Square := (1,2)
abbrev b4 : Square := (1,3)
abbrev d4 : Square := (3,3)
abbrev g4 : Square := (6,3)
abbrev h3 : Square := (7,2)
abbrev c6 : Square := (2,5)
abbrev c8 : Square := (2,7)
abbrev d8 : Square := (3,7)

/-- Qc8 has blocked the second rook check; after exactly one White
    exterior wait Black has played Kd8. Then White captures on c8. -/
def before : Board :=
  let p := boardUpdate (ChessB7Retreat.shell 0) (1,7) none
  let p := relocate p (3,6) c8 .queen
  let p := relocate p (4,7) d8 .king
  boardUpdate p c8 (white .rook)
def kingBoard : Board := relocate before d8 c8 .king
def bishopBoard : Board := relocate before (4,5) c8 .bishop

theorem king_empty : emptyLower kingBoard := by unfold emptyLower; decide
theorem bishop_empty : emptyLower bishopBoard := by unfold emptyLower; decide
theorem knight_local : ∀ s : Square, ¬ upper s →
    Reaches kingBoard ⟨.white,.knight⟩ s c6 → s = b4 ∨ s = d4 := by decide
theorem queen_local : ∀ s : Square, ¬ upper s →
    Reaches bishopBoard ⟨.white,.queen⟩ s c8 → s = g4 ∨ s = h3 := by decide
theorem knight_source {b : Board} {s : Square}
    (hm : upperMatches b kingBoard) (hl : ¬ upper s)
    (hr : Reaches b ⟨.white,.knight⟩ s c6) : s = b4 ∨ s = d4 :=
  knight_local s hl (reaches_project hm king_empty hr)
theorem queen_source {b : Board} {s : Square}
    (hm : upperMatches b bishopBoard) (hl : ¬ upper s)
    (hr : Reaches b ⟨.white,.queen⟩ s c8) : s = g4 ∨ s = h3 :=
  queen_local s hl (reaches_project hm bishop_empty hr)

theorem a4_lower_ray : ∀ s : Square, ¬ upper s → BishopLine a4 s →
    s = b3 ∨ Between a4 b3 s := by
  unfold BishopLine
  decide

/-- A white bishop on a4 cannot make a lower-destination move if
    another white piece occupies b3. -/
theorem bishop_cannot_depart (g : Position) (m : Move) (piece : Piece)
    (ht : g.turn = .white) (hb : g.board a4 = white .bishop)
    (h3 : g.board b3 = some piece) (hc : piece.color = .white)
    (hs : m.src = a4) (hd : ¬ upper m.dst) : ¬ PseudoLegal g m := by
  intro hl
  obtain ⟨pc,hp,_,hopp,hr⟩ := hl
  rw [hs,hb] at hp
  have he : pc = ⟨.white,.bishop⟩ := (Option.some.inj hp).symm
  subst pc
  simp only [reduceCtorEq,if_false] at hr
  rcases hr.2 with reach | bad
  · have hh : BishopLine a4 m.dst ∧ Clear g.board a4 m.dst := by
      simpa only [hs,Reaches] using reach
    rcases a4_lower_ray m.dst hd hh.1 with h | h
    · rw [h] at hopp
      exact hopp piece h3 (hc.trans ht.symm)
    · have hnone := hh.2 b3 h
      rw [h3] at hnone
      contradiction
  · exact bad.1

/-- A queen cannot move from a4 to h3 at all, nor from a4 to g4
    across the occupied d4. -/
theorem queen_relocation (b : Board) (s : Square) (hc : b d4 ≠ none)
    (hs : s = g4 ∨ s = h3) :
    ¬ Reaches b ⟨.white,.queen⟩ a4 s := by
  rcases hs with rfl | rfl
  · intro h
    exact hc (h.2 d4 (by decide : Between a4 d4 g4))
  · intro h
    have hh : ¬ (RookLine a4 h3 ∨ BishopLine a4 h3) := by
      unfold RookLine BishopLine
      decide
    exact hh h.1

theorem rook_lower_destinations : ∀ s : Square, ¬ upper s → RookLine b3 s →
    s = b2 ∨ Between b3 b2 s ∨
    s = b4 ∨ s.2 = (2 : Fin 8) := by
  unfold RookLine
  decide

#print axioms knight_source
#print axioms queen_source
#print axioms bishop_cannot_depart
#print axioms queen_relocation
#print axioms rook_lower_destinations

end ChessB7WaitSeventeen
