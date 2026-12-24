import LineLive
import Model

/-! The two checked games follow the knight policy even when it takes
every enemy arrival in the protected zone at once. Credit: @ipt01titus. -/
namespace ChessShuttle
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def expected (d : Color) (n : Nat) : Move :=
  if n = 0 then first d else
  let i := decide (n % 2 = 0)
  ⟨spot d i,spot d (!i),none⟩

/-- At every defending turn in the prefix the move is the expected knight
move. No opposing move enters the response zone until the final check. -/
def Follows (d t : Color) (n : Nat) : List Move → Prop
  | [] => False
  | [m] => t ≠ d ∧ m.dst = (3, passedRank d)
  | m::a::ms =>
    if t = d then
      (m.src = (expected d n).src ∧ m.dst = (expected d n).dst ∧ m.promotion = none) ∧
        Follows d t.other (n+1) (a::ms)
    else ¬ critical d m.dst ∧ Follows d t.other n (a::ms)

instance followsDec (d t : Color) (n : Nat) :
    (l : List Move) → Decidable (Follows d t n l)
  | [] => by rw [Follows]; infer_instance
  | [m] => by rw [Follows]; infer_instance
  | m::a::ms => by
    rw [Follows]
    split
    · letI := followsDec d t.other (n+1) (a::ms)
      infer_instance
    · letI := followsDec d t.other n (a::ms)
      infer_instance

set_option maxRecDepth 8192 in
theorem follows (d : Color) : Follows d initial.pos.turn 0 (path d) := by
  cases d <;> decide +kernel

theorem sharp (d : Color) :
    Follows d initial.pos.turn 0 (path d) ∧ Quiet d initial (path d) ∧
    LiveRoute initial (gameMoves d) ∧ Forced d ∧
    (∀ m, Legal (atCheck d).pos m ↔ m = reply d) ∧
    Guarantees d.other (fun o => o = winOf d.other) (atCheck d) :=
  ⟨follows d,prefix_ok d,live d,forced d,unique d,lost_at_check d⟩

#print axioms sharp
end ChessShuttle
