import ChessHistorySearch
/-! Returning the b8 knight to its original square as a bounded Black opening policy.
The finite tests overapproximate White's replies by pseudo-legal moves. -/
namespace ChessBlackOpeningPolicy
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessMoveDecisions ChessExecutable

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def knightOut : Move := ⟨(1,7),(2,5),none⟩
def knightBack : Move := ⟨(2,5),(1,7),none⟩
private def isMove (m n : Move) : Bool :=
  decide (m.src = n.src ∧ m.dst = n.dst ∧ m.promotion = n.promotion)
private theorem isMove_eq {m n : Move} (ok : isMove m n = true) : m = n := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true ok
  cases m; cases n; congr

def opener : Fin 20 → Move
  | 0 => ⟨(0,1),(0,2),none⟩
  | 1 => ⟨(0,1),(0,3),none⟩
  | 2 => ⟨(1,1),(1,2),none⟩
  | 3 => ⟨(1,1),(1,3),none⟩
  | 4 => ⟨(2,1),(2,2),none⟩
  | 5 => ⟨(2,1),(2,3),none⟩
  | 6 => ⟨(3,1),(3,2),none⟩
  | 7 => ⟨(3,1),(3,3),none⟩
  | 8 => ⟨(4,1),(4,2),none⟩
  | 9 => ⟨(4,1),(4,3),none⟩
  | 10 => ⟨(5,1),(5,2),none⟩
  | 11 => ⟨(5,1),(5,3),none⟩
  | 12 => ⟨(6,1),(6,2),none⟩
  | 13 => ⟨(6,1),(6,3),none⟩
  | 14 => ⟨(7,1),(7,2),none⟩
  | 15 => ⟨(7,1),(7,3),none⟩
  | 16 => ⟨(1,0),(0,2),none⟩
  | 17 => ⟨(1,0),(2,2),none⟩
  | 18 => ⟨(6,0),(5,2),none⟩
  | _ => ⟨(6,0),(7,2),none⟩

theorem every_opener {m : Move} (hm : Legal initial.pos m) : ∃ i, m = opener i := by
  have check : (candidates initial.pos).all (fun m =>
    !decide (PseudoLegal initial.pos m) || (List.finRange 20).any (fun i => isMove m (opener i))) = true := by decide
  have yes := List.all_eq_true.mp check _ (covers hm)
  simp only [hm.1, decide_true, Bool.not_true, Bool.false_or,List.any_eq_true] at yes
  obtain ⟨i,_,hi⟩ := yes
  exact ⟨i,isMove_eq hi⟩

private def second (p : Position) : Bool :=
  (candidates p).all fun m =>
    !decide (PseudoLegal p m) || decide (Legal (play p m) knightBack)

private def first (i : Fin 20) : Bool :=
  let p := play initial.pos (opener i)
  decide (Legal p knightOut) && second (play p knightOut)
private theorem branch0 : first 0 = true := by decide
private theorem branch1 : first 1 = true := by decide
private theorem branch2 : first 2 = true := by decide
private theorem branch3 : first 3 = true := by decide
private theorem branch4 : first 4 = true := by decide
private theorem branch5 : first 5 = true := by decide
private theorem branch6 : first 6 = true := by decide
private theorem branch7 : first 7 = true := by decide
private theorem branch8 : first 8 = true := by decide
private theorem branch9 : first 9 = true := by decide
private theorem branch10 : first 10 = true := by decide
private theorem branch11 : first 11 = true := by decide
private theorem branch12 : first 12 = true := by decide
private theorem branch13 : first 13 = true := by decide
private theorem branch14 : first 14 = true := by decide
private theorem branch15 : first 15 = true := by decide
private theorem branch16 : first 16 = true := by decide
private theorem branch17 : first 17 = true := by decide
private theorem branch18 : first 18 = true := by decide
private theorem branch19 : first 19 = true := by decide

theorem knight_policy {a : Move} (ha : Legal initial.pos a) :
    Legal (play initial.pos a) knightOut ∧
    ∀ b, Legal (play (play initial.pos a) knightOut) b →
      Legal (play (play (play initial.pos a) knightOut) b) knightBack := by
  obtain ⟨i,rfl⟩ := every_opener ha
  have passed : first i = true := by
    fin_cases i
    · exact branch0
    · exact branch1
    · exact branch2
    · exact branch3
    · exact branch4
    · exact branch5
    · exact branch6
    · exact branch7
    · exact branch8
    · exact branch9
    · exact branch10
    · exact branch11
    · exact branch12
    · exact branch13
    · exact branch14
    · exact branch15
    · exact branch16
    · exact branch17
    · exact branch18
    · exact branch19

  obtain ⟨out,back⟩ := Bool.and_eq_true_iff.mp passed
  refine ⟨of_decide_eq_true out, ?_⟩
  intro b hb
  have valid := List.all_eq_true.mp back _ (covers hb)
  simpa only [hb.1,decide_true,Bool.not_true,Bool.false_or,decide_eq_true_eq] using valid

theorem black_pick {g : Game} {n : Nat} {m : Move} (black : g.pos.turn = .black)
    (legal : Legal g.pos m) (child : Held .black n (g.next m)) : Held .black (n+1) g := by
  refine ⟨fun h => (h.2 ⟨m,legal⟩).elim, fun _ => ?_⟩
  rw [if_pos black]
  exact .inr ⟨m,legal,child⟩

theorem white_all {g : Game} {n : Nat} (white : g.pos.turn = .white)
    (children : ∀ m, Legal g.pos m → Held .black n (g.next m)) : Held .black (n+1) g := by
  have opp : g.pos.turn ≠ .black := by simp [white]
  exact ⟨fun _ => opp,fun _ => if_neg opp ▸ children⟩

theorem black_four : Held .black 5 initial := by
  apply white_all rfl
  intro a ha
  obtain ⟨out,back⟩ := knight_policy ha
  apply black_pick rfl out
  apply white_all rfl
  intro b hb
  apply black_pick rfl (back b hb)
  apply white_all rfl
  exact fun _ _ => True.intro

#print axioms knight_policy
#print axioms black_four
end ChessBlackOpeningPolicy
