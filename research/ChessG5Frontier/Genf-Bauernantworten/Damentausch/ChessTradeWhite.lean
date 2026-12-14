import ChessTradeRows

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessCheckingMate ChessFiniteFrontier ChessBoundedSearch ChessGenevaCover
set_option maxHeartbeats 100000000
set_option maxRecDepth 22000

def nf : Move := ⟨(6,0),(5,2),none⟩
def nc : Move := ⟨(1,0),(2,2),none⟩
def knights (p : Position) : Bool :=
  decide (Legal p nf) &&
  allLegal (play p nf) (fun z => decide (Legal (play (play p nf) z) nc))

theorem knight_legal (b : Move) (lb : Legal trade.pos b) : knights (trade.next b).pos = true := by
  have h := (recaptures b).mp lb
  simp only [captures,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [eq62]; decide +kernel
  · rw [eq61]; decide +kernel
  · rw [eq60]; decide +kernel

def KnightNeed (p : Position) (L : Position → Prop) :=
  ∀ z, Legal (play p nf) z → L (play (play (play p nf) z) nc)

private theorem holdMove {g : Game} {c : Color} {n : Nat} {m : Move}
    (t : g.pos.turn = c) (leg : Legal g.pos m) (h : Held c n (g.next m)) : Held c (n+1) g := by
  refine ⟨fun mat => (mat.2 ⟨m,leg⟩).elim,fun _ => ?_⟩
  rw [if_pos t]; exact .inr ⟨m,leg,h⟩
private theorem holdAll {g : Game} {c : Color} {n : Nat} (t : g.pos.turn ≠ c)
    (h : ∀ m, Legal g.pos m → Held c n (g.next m)) : Held c (n+1) g := by
  refine ⟨fun _ => t,fun _ => ?_⟩
  rw [if_neg t]; exact h

theorem white_short (b : Move) (lb : Legal trade.pos b)
    (h : KnightNeed (trade.next b).pos (fun p => ¬ BoardMate .white 14 p)) :
    Held .white 17 (trade.next b) := by
  obtain ⟨l,cover⟩ := Bool.and_eq_true_iff.mp (knight_legal b lb)
  apply holdMove rfl (of_decide_eq_true l)
  apply holdAll (by intro e; cases e)
  intro z lz
  apply holdMove rfl (of_decide_eq_true ((allLegal_spec ..).mp cover z lz))
  exact ChessClockBounded.holds (fun yes => h z lz (boardNecessary yes))

theorem white_full (b : Move) (lb : Legal trade.pos b)
    (h : KnightNeed (trade.next b).pos (fun p => Safe .white ⟨p,0,[]⟩)) :
    Safe .white (trade.next b) := by
  obtain ⟨l,cover⟩ := Bool.and_eq_true_iff.mp (knight_legal b lb)
  apply ChessPawnRepairs.pick (c := .white) (g := trade.next b) (m := nf) rfl (of_decide_eq_true l)
  have t : ((trade.next b).next nf).pos.turn = .black := rfl
  by_cases fin : ∃ o, Ended ((trade.next b).next nf) o
  · obtain ⟨o,e⟩ := fin
    apply Guarantees.ended e
    rcases e with ⟨_,eq⟩ | ⟨_,eq,_⟩
    · rw [eq,t]; exact fun h => by cases h
    · rw [eq]; exact ChessRestart.draw_ok _
  apply Guarantees.reply (fun o e => fin ⟨o,e⟩) (by simp [t]) (fun _ => ChessRestart.draw_ok _)
  intro z lz
  apply ChessPawnRepairs.pick (c := .white) (g := ((trade.next b).next nf).next z) (m := nc) rfl (of_decide_eq_true ((allLegal_spec ..).mp cover z lz))
  apply ChessClockDefense.safe_of_not_attack
  intro a
  exact (ChessClockRoot.fresh .white _ 0).mp (h z lz) (a.mono 0 (Nat.zero_le _))

#print axioms knight_legal
#print axioms white_short
#print axioms white_full
end ChessTrade
