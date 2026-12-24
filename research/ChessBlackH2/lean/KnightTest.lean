import Lines

/-! A concrete set of branches pruned by the cover test. All sixteen
pairs of opening knight moves are included. -/
namespace BlackH2.Knights
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2
open ChessMoveDecisions ChessExecutable

def jump (c : Color) (i : Fin 4) : Move :=
  let file : Fin 8 := if i.val < 2 then 1 else 6
  let dst : Fin 8 := if i.val % 2 = 0 then file - 1 else file + 1
  ⟨(file,homeRank c),(dst,if c = .white then 2 else 5),none⟩

def back (m : Move) : Move := ⟨m.dst,m.src,none⟩

def afterOne (i : Fin 4) := initial.next (jump .white i)
def afterPair (i j : Fin 4) := (afterOne i).next (jump .black j)
def afterReturn (i j : Fin 4) := (afterPair i j).next (back (jump .white i))

private def data (i j : Fin 4) : Prop :=
  Legal initial.pos (jump .white i) ∧ Legal (afterOne i).pos (jump .black j) ∧
  Legal (afterPair i j).pos (back (jump .white i)) ∧
  Legal (afterReturn i j).pos (back (jump .black j)) ∧
  Repeated 2 ((afterReturn i j).next (back (jump .black j))) ∧
  ¬ Repeated 3 ((afterReturn i j).next (back (jump .black j)))

private instance (i j : Fin 4) : Decidable (data i j) := by unfold data; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem facts : ∀ i j, data i j := by decide +kernel

/-- A fixed White book that returns its opening knight against any one
knight reply allows Black to end the test after only three plies. -/
def Retreat (W : Book) : Prop :=
  ∃ i j, W.pick initial.pos = jump .white i ∧
    W.pick (afterPair i j).pos = back (jump .white i)

private def Found (W : Book) (n : Nat) (g : Game) (k : Nat) :=
  ∃ ms, Line n g ms ∧ Agrees W g ms ∧ ms.length ≤ k

private theorem prepend {W n g k m} (legal : Legal (Game.pos g) m)
    (pick : g.pos.turn ≠ .black → Book.pick W g.pos = m)
    (next : Found W n (g.next m) k) : Found W (n+1) g (k+1) := by
  classical
  by_cases esc : Escape g
  · exact ⟨[],.stop (fun _ mat => mat.2 ⟨_,legal⟩) (.inl esc),trivial,Nat.zero_le _⟩
  · obtain ⟨ms,h,a,s⟩ := next
    exact ⟨m::ms,.more esc legal h,⟨pick,a⟩,Nat.succ_le_succ s⟩

theorem short_line (W : Book) (h : Retreat W) :
    ∃ ms, Line 11799 initial ms ∧ Agrees W initial ms ∧ ms.length ≤ 3 := by
  obtain ⟨i,j,hi,hj⟩ := h
  obtain ⟨l1,l2,l3,l4,two,_⟩ := facts i j
  have esc : Escape (afterReturn i j) :=
    .inr (.inr ⟨rfl,.inr ⟨_,l4,.inl two⟩⟩)
  have last : Found W 11796 (afterReturn i j) 0 :=
    ⟨[],.stop (fun _ mat => mat.2 ⟨_,l4⟩) (.inl esc),trivial,Nat.le_refl _⟩
  exact prepend l1 (fun _ => hi) (prepend l2 (fun t => (t rfl).elim) (prepend l3 (fun _ => hj) last))

theorem restrict_white :
    H2 ↔ ∀ W, ¬ Retreat W → ∃ ms, Line 11799 initial ms ∧ Agrees W initial ms := by
  classical
  rw [single_lines]
  refine ⟨fun h W _ => h W,?_⟩
  intro remaining W
  by_cases h : Retreat W
  · obtain ⟨ms,valid,ok,_⟩ := short_line W h
    exact ⟨ms,valid,ok⟩
  · exact remaining W h

#print axioms short_line
#print axioms restrict_white
end BlackH2.Knights
