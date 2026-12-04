import ChessPawnRoomLine

/-! When Black repeats Nc6/Nb8, White can threaten mate from a reachable opening position.
The classification below covers every legal Black move at that decision. -/
namespace ChessKnightReplyTrap
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def e4 : Move := ⟨(4,1), (4,3), none⟩
def nc6 : Move := ⟨(1,7), (2,5), none⟩
def bc4 : Move := ⟨(5,0), (2,3), none⟩
def nb8 : Move := ⟨(2,5), (1,7), none⟩
def qh5 : Move := ⟨(3,0), (7,4), none⟩
def qxf7 : Move := ⟨(7,4), (5,6), none⟩

def g1 := initial.next e4
def g2 := g1.next nc6
def g3 := g2.next bc4
def g4 := g3.next nb8
def g5 := g4.next qh5
def g6 := g5.next nc6
def g7 := g6.next qxf7

/-- Nh6, g6, e6, d6, d5. -/
def defences : List (Square × Square) := [
  ((6,7),(7,5)), ((6,6),(6,5)), ((4,6),(4,5)), ((3,6),(3,5)), ((3,6),(3,4))]

def MateInOne (p : Position) := ∃ m, Legal p m ∧ Checkmate (play p m)
private instance (p : Position) : Decidable (MateInOne p) := by
  unfold MateInOne
  infer_instance

/-- Four explicit legal evasions suffice for all checks in the five defensive branches. -/
private def parries : List Move :=
  [⟨(7,5),(5,6),none⟩, ⟨(4,7),(5,6),none⟩, ⟨(4,7),(3,6),none⟩, nc6]

private def defended (p : Position) : Bool :=
  ChessPrunedSearch.allMoves p fun m =>
    let q := play p m
    !decide (InCheck q.board q.turn) || parries.any (fun r => decide (Legal q r))

private theorem defended_sound {p : Position} (h : defended p = true) : ¬ MateInOne p := by
  rintro ⟨m, hm, ck, no⟩
  rw [defended, ChessPrunedSearch.all_spec, List.all_eq_true] at h
  have act := h m ((ChessCompactSearch.mem_moves _ _).mpr hm)
  simp only [ck, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    decide_eq_true_eq] at act
  obtain ⟨r, _, legal⟩ := act
  exact no ⟨r, legal⟩

private def classified (m : Move) : Bool :=
  if (m.src,m.dst) ∈ defences then defended (play g5.pos m)
  else decide (Legal (play g5.pos m) qxf7 ∧ Checkmate (play (play g5.pos m) qxf7))

private def replies : List Move := [
  ⟨(6,7),(7,5),none⟩,
  ⟨(6,7),(5,5),none⟩,
  ⟨(1,7),(2,5),none⟩,
  ⟨(1,7),(0,5),none⟩,
  ⟨(7,6),(7,5),none⟩,
  ⟨(6,6),(6,5),none⟩,
  ⟨(4,6),(4,5),none⟩,
  ⟨(3,6),(3,5),none⟩,
  ⟨(2,6),(2,5),none⟩,
  ⟨(1,6),(1,5),none⟩,
  ⟨(0,6),(0,5),none⟩,
  ⟨(6,6),(6,4),none⟩,
  ⟨(4,6),(4,4),none⟩,
  ⟨(3,6),(3,4),none⟩,
  ⟨(2,6),(2,4),none⟩,
  ⟨(1,6),(1,4),none⟩,
  ⟨(0,6),(0,4),none⟩]

private def encode (m : Move) := (m.src,m.dst,m.promotion)
private theorem encode_inj {m n : Move} (e : encode m = encode n) : m = n := by
  cases m
  cases n
  simpa [encode] using e

private theorem covers_replies {m : Move} (hm : Legal g5.pos m) : m ∈ replies := by
  have covers : ChessPrunedSearch.allMoves g5.pos (fun x => decide (encode x ∈ replies.map encode)) = true := by decide
  rw [ChessPrunedSearch.all_spec, List.all_eq_true] at covers
  have hit := of_decide_eq_true (covers m ((ChessCompactSearch.mem_moves _ _).mpr hm))
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp hit
  exact encode_inj eq ▸ hr

private theorem case0 : classified ⟨(6,7),(7,5),none⟩ = true := by decide
private theorem case1 : classified ⟨(6,7),(5,5),none⟩ = true := by decide
private theorem case2 : classified ⟨(1,7),(2,5),none⟩ = true := by decide
private theorem case3 : classified ⟨(1,7),(0,5),none⟩ = true := by decide
private theorem case4 : classified ⟨(7,6),(7,5),none⟩ = true := by decide
private theorem case5 : classified ⟨(6,6),(6,5),none⟩ = true := by decide
private theorem case6 : classified ⟨(4,6),(4,5),none⟩ = true := by decide
private theorem case7 : classified ⟨(3,6),(3,5),none⟩ = true := by decide
private theorem case8 : classified ⟨(2,6),(2,5),none⟩ = true := by decide
private theorem case9 : classified ⟨(1,6),(1,5),none⟩ = true := by decide
private theorem case10 : classified ⟨(0,6),(0,5),none⟩ = true := by decide
private theorem case11 : classified ⟨(6,6),(6,4),none⟩ = true := by decide
private theorem case12 : classified ⟨(4,6),(4,4),none⟩ = true := by decide
private theorem case13 : classified ⟨(3,6),(3,4),none⟩ = true := by decide
private theorem case14 : classified ⟨(2,6),(2,4),none⟩ = true := by decide
private theorem case15 : classified ⟨(1,6),(1,4),none⟩ = true := by decide
private theorem case16 : classified ⟨(0,6),(0,4),none⟩ = true := by decide

private theorem all_classified {m : Move} (hm : Legal g5.pos m) : classified m = true := by
  have cases' := covers_replies hm
  simp only [replies, List.mem_cons, List.not_mem_nil, or_false] at cases'
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16

theorem classify {m : Move} (hm : Legal g5.pos m) :
    ¬ MateInOne (play g5.pos m) ↔ (m.src,m.dst) ∈ defences := by
  have here := all_classified hm
  by_cases ok : (m.src,m.dst) ∈ defences
  · have no : ¬ MateInOne (play g5.pos m) := defended_sound (by simpa [classified,ok] using here)
    exact ⟨fun _ => ok,fun _ => no⟩
  · have lose : Legal (play g5.pos m) qxf7 ∧ Checkmate (play (play g5.pos m) qxf7) := by
      simpa [classified,ok] using here
    exact ⟨fun no => (no ⟨_,lose⟩).elim,fun mem => (ok mem).elim⟩

theorem counts : (ChessCompactSearch.moves g5.pos).length = 17 ∧
    ((ChessCompactSearch.moves g5.pos).filter (fun m => decide ((m.src,m.dst) ∈ defences))).length = 5 := by
  decide

theorem line : Legal initial.pos e4 ∧ Legal g1.pos nc6 ∧ Legal g2.pos bc4 ∧
    Legal g3.pos nb8 ∧ Legal g4.pos qh5 ∧ Legal g5.pos nc6 ∧ Legal g6.pos qxf7 ∧
    Checkmate g7.pos := by decide

private theorem live_back {g : Game} {m : Move} (legal : Legal g.pos m)
    (after : ¬ Dead (g.next m).pos) (rep : ¬ Repeated 5 g) (clock : g.clock < 150) :
    (¬ Dead g.pos) ∧ ∀ o, ¬ Ended g o := by
  have here : ¬ Dead g.pos := fun h => after (((ChessBishopRetro.dead_iff _).mp h).2 _ legal)
  refine ⟨here, ?_⟩
  intro o end'
  rcases end' with ⟨mat,_⟩ | ⟨_,_,st|dead|five|time⟩
  · exact mat.2 ⟨m,legal⟩
  · exact st.2 ⟨m,legal⟩
  · exact here dead
  · exact rep five
  · omega

/-- The opening line is playable under the complete rules and ends in a White win. -/
theorem actual_mate : ChessPawnRoomLine.Played initial 7 g7 ∧ Ended g7 .whiteWins := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,mate⟩ := line
  have nd7 : ¬ Dead g7.pos := fun d => d ⟨_,.refl,mate⟩
  have h6' := live_back h7 nd7 (by decide) (by decide)
  have h5' := live_back h6 h6'.1 (by decide) (by decide)
  have h4' := live_back h5 h5'.1 (by decide) (by decide)
  have h3' := live_back h4 h4'.1 (by decide) (by decide)
  have h2' := live_back h3 h3'.1 (by decide) (by decide)
  have h1' := live_back h2 h2'.1 (by decide) (by decide)
  have h0' := live_back h1 h1'.1 (by decide) (by decide)
  exact ⟨.move e4 h0'.2 h1 (.move nc6 h1'.2 h2 (.move bc4 h2'.2 h3
    (.move nb8 h3'.2 h4 (.move qh5 h4'.2 h5 (.move nc6 h5'.2 h6
      (.move qxf7 h6'.2 h7 (.stop _))))))), .inl ⟨mate,rfl⟩⟩

#print axioms classify
#print axioms counts
#print axioms actual_mate
end ChessKnightReplyTrap
