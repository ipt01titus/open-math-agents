import ChessPawnRoomEntry

/-! The exact White non-loss problem after 26.a4 has eight legal Black replies.
The five-ply entry certificate closes 26...f5, leaving seven continuation goals
with their full histories. -/
namespace ChessPawnRoomFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessMoveDecisions ChessExecutable ChessCompactSearch ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private instance : DecidableEq Move := fun m n =>
  decidable_of_iff (m.src = n.src ∧ m.dst = n.dst ∧ m.promotion = n.promotion)
    ⟨fun h => by cases m; cases n; simp_all, fun h => h ▸ ⟨rfl,rfl,rfl⟩⟩

private def kingTo (s : Square) : Move := ⟨(4,7),s,none⟩

/-- Kf8, Kd8, Kf7, Ke7, Kd7, fxg5 and c4, respectively. -/
def remaining : List Move :=
  [kingTo (5,7), kingTo (3,7), kingTo (5,6), kingTo (4,6), kingTo (3,6),
   ChessPawnRoomEntry.earlyCapture, ChessPawnRoomEntry.counter]

theorem seven : remaining.Nodup ∧ remaining.length = 7 ∧ m52 ∉ remaining := by decide

/-- Exactly the seven listed moves and 26...f5 are legal. -/
theorem replies (m : Move) : Legal p51 m ↔ m = m52 ∨ m ∈ remaining := by
  have covers : (moves p51).all (fun m => decide (m = m52 ∨ m ∈ remaining)) = true := by decide
  have legal : (m52 :: remaining).all (fun m => decide (Legal p51 m)) = true := by decide
  constructor
  · intro hm
    exact of_decide_eq_true (List.all_eq_true.mp covers m ((mem_moves p51 m).mpr hm))
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp legal m (List.mem_cons.mpr h))

private theorem pos_eq {p q : Position} (board : ∀ s, p.board s = q.board s)
    (turn : p.turn = q.turn) (ws : p.castleShort .white = q.castleShort .white)
    (bs : p.castleShort .black = q.castleShort .black) (wl : p.castleLong .white = q.castleLong .white)
    (bl : p.castleLong .black = q.castleLong .black) (ep : p.enPassant = q.enPassant) : p = q := by
  have b := funext board
  have sh : p.castleShort = q.castleShort := funext (fun c => by cases c <;> assumption)
  have lo : p.castleLong = q.castleLong := funext (fun c => by cases c <;> assumption)
  cases p; cases q; congr

private theorem to52 : play p51 m52 = p52 := by apply pos_eq <;> decide
private theorem to53 : play p52 m53 = p53 := by apply pos_eq <;> decide
private theorem to54 : play p53 m54 = p54 := by apply pos_eq <;> decide
private theorem to55 : play p54 m55 = p55 := by apply pos_eq <;> decide

private theorem nondead51 : ¬ Dead p51 := by
  intro dead
  apply ChessPawnRoomLine.nondead
  have d52 : Dead p52 := to52 ▸ ((ChessBishopRetro.dead_iff _).mp dead).2 m52 (by decide)
  have d53 : Dead p53 := to53 ▸ ((ChessBishopRetro.dead_iff _).mp d52).2 m53 (by decide)
  have d54 : Dead p54 := to54 ▸ ((ChessBishopRetro.dead_iff _).mp d53).2 m54 (by decide)
  exact to55 ▸ ((ChessBishopRetro.dead_iff _).mp d54).2 m55 (by decide)

theorem live51 : ∀ o, ¬ Ended g51 o := by
  have hm : Legal g51.pos m52 := by decide
  have rep : ¬ Repeated 5 g51 := by decide
  have clk : g51.clock < 150 := by decide
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|r|limit⟩)
  · exact mate.2 ⟨_,hm⟩
  · exact st.2 ⟨_,hm⟩
  · exact nondead51 d
  · exact rep r
  · omega

/-- 26...f5 has an unbounded non-loss guarantee for White even with the actual prior history. -/
theorem f5_closed : Guarantees .white (nonloss .white) (g51.next m52) :=
  ChessPawnRoomEntry.route_nonloss ChessPawnRoomEntry.forced_entry _ to52

/-- White's full non-loss guarantee in the actual game after 26.a4 is equivalent
to seven explicit, independently addressable continuations. -/
theorem seven_remaining : Guarantees .white (nonloss .white) g51 ↔
    ∀ m ∈ remaining, Guarantees .white (nonloss .white) (g51.next m) := by
  have turn : g51.pos.turn ≠ .white := by decide
  constructor
  · intro win m mem
    cases win with
    | ended he _ => exact (live51 _ he).elim
    | claim _ ht _ _ => exact (turn ht).elim
    | move _ _ ht _ _ => exact (turn ht).elim
    | reply _ _ _ all => exact all m ((replies m).mpr (.inr mem))
  · intro all
    apply Guarantees.reply live51 turn (fun _ => by simp [nonloss,winOf,Color.other])
    intro m hm
    rcases (replies m).mp hm with rfl | mem
    · exact f5_closed
    · exact all m mem

#print axioms seven
#print axioms replies
#print axioms live51
#print axioms f5_closed
#print axioms seven_remaining
end ChessPawnRoomFrontier
