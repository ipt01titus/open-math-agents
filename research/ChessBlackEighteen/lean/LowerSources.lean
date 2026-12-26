import B7WaitGeometry
import Observations

/-! A charged upper arrival empties its lower source and its entire
    lower slider path.  In the residual b7 stack this rules out a
    further rook entry after Ba5, whenever b3 has no white rook.
    All chess rules here are the standalone OMA-derived rules;
    the recursive covering certificates are separate. -/
namespace ChessLowerEighteen
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper)
open ChessObservation
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev a5 : Square := (0,4)
abbrev b1 : Square := (1,0)
abbrev b2 : Square := (1,1)
abbrev b3 : Square := (1,2)
abbrev b4 : Square := (1,3)
abbrev b8 : Square := (1,7)
def w (k : Kind) : Option Piece := some ⟨.white,k⟩

theorem clear_lower_survives (p : Position) (m : Move)
    (ht : p.turn = .white) (hu : upper m.dst)
    (s : Square) (hl : ¬ upper s) (h : p.board s = none) :
    (play p m).board s = none := by
  rcases lower_after_upper p m ht hu s hl with he | he
  · exact he.trans h
  · exact he

theorem empty_path_after_arrival (p : Position) (m : Move)
    (ht : p.turn = .white) (hu : upper m.dst)
    (hc : Clear p.board m.src m.dst) (s : Square)
    (hl : ¬ upper s) (hb : Between m.src s m.dst) :
    (play p m).board s = none :=
  clear_lower_survives p m ht hu s hl (hc s hb)

theorem a5_diagonal : ∀ s : Square, ¬ upper s →
    BishopLine s a5 → s = b4 ∨ Between s b4 a5 := by
  unfold BishopLine
  decide

/-- Independent of every other piece on the board, a legal arrival
    of a bishop onto a5 from below leaves b4 empty. -/
theorem b4_empty_after_Ba5 (p : Position) (m : Move)
    (ht : p.turn = .white) (hs : ¬ upper m.src)
    (hd : m.dst = a5) (hp : p.board m.src = w .bishop)
    (hm : Legal p m) : (play p m).board b4 = none := by
  have hu : upper m.dst := by rw [hd]; decide
  obtain ⟨pc,hpc,_,_,hr⟩ := hm.1
  rw [hp] at hpc
  have he : pc = ⟨.white,.bishop⟩ := (Option.some.inj hpc).symm
  subst pc
  simp only [reduceCtorEq,if_false] at hr
  rcases hr.2 with reach | bad
  · have line : BishopLine m.src m.dst ∧ Clear p.board m.src m.dst := reach
    have rr : BishopLine m.src a5 := hd ▸ line.1
    rcases a5_diagonal m.src hs rr with e | e
    · rw [← e]
      exact source_after_upper p m ht hu hs
    · apply empty_path_after_arrival p m ht hu line.2 b4 (by decide)
      simpa only [hd] using e
  · exact False.elim bad.1

theorem rook_sources : ∀ s : Square, ¬ upper s →
    RookLine s b8 → s = b1 ∨ s = b2 ∨ s = b3 ∨ s = b4 := by
  unfold RookLine
  decide

/-- The extra Rxb8 event is geometrically impossible after Ba5
    and the black queen's recapture on b8 in this subcase. -/
theorem no_rook_from_below (b : Board) (h2 : b b2 = w .pawn)
    (h3 : b b3 ≠ w .rook) (h4 : b b4 = none) :
    ∀ s : Square, ¬ upper s → b s = w .rook →
      ¬ Reaches b ⟨.white,.rook⟩ s b8 := by
  intro s hs hp hr
  rcases rook_sources s hs hr.1 with rfl | rfl | rfl | rfl
  · have hh := hr.2 b2 (by decide : Between b1 b2 b8)
    rw [h2] at hh
    contradiction
  · rw [h2] at hp
    contradiction
  · exact h3 hp
  · rw [h4] at hp
    contradiction

/-- The same argument applies to a known b-file pawn blocker
    at b2 with no heavy below b4 available as rook. -/
theorem Rxb8_excluded (p : Position) (m : Move)
    (h2 : p.board b2 = w .pawn) (h3 : p.board b3 ≠ w .rook)
    (h4 : p.board b4 = none) (ht : p.turn = .white)
    (hs : ¬ upper m.src) (hd : m.dst = b8)
    (hp : p.board m.src = w .rook) : ¬ Legal p m := by
  intro h
  obtain ⟨pc,hpc,_,_,hr⟩ := h.1
  rw [hp] at hpc
  have he : pc = ⟨.white,.rook⟩ := (Option.some.inj hpc).symm
  subst pc
  simp only [reduceCtorEq,if_false] at hr
  rcases hr.2 with reach | bad
  · rw [hd] at reach
    exact no_rook_from_below p.board h2 h3 h4 _ hs hp reach
  · exact bad.1

/-- The only possible lower square of origin of Na6 is b4. -/
theorem Na6_source : ∀ s : Square, ¬ upper s →
    KnightJump s (0,5) → s = b4 := by
  unfold KnightJump
  decide

theorem Na6_excluded (p : Position) (m : Move)
    (ht : p.turn = .white) (hs : ¬ upper m.src)
    (hd : m.dst = (0,5)) (hp : p.board m.src = w .knight)
    (h4 : p.board b4 = none) : ¬ Legal p m := by
  intro hl
  obtain ⟨pc,hpc,_,_,hm⟩ := hl.1
  rw [hp] at hpc
  have he : pc = ⟨.white,.knight⟩ := (Option.some.inj hpc).symm
  subst pc
  simp only [reduceCtorEq,if_false] at hm
  rcases hm.2 with reach | bad
  · have jump : KnightJump m.src (0,5) := by simpa [Reaches,hd] using reach
    have h := Na6_source m.src hs jump
    rw [h,h4] at hp
    contradiction
  · exact bad.1

#print axioms Na6_excluded
#print axioms empty_path_after_arrival
#print axioms b4_empty_after_Ba5
#print axioms Rxb8_excluded
end ChessLowerEighteen
