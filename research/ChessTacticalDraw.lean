import ChessStrategicDrawSearch

/-! A finite tactic can end in an unbounded strategy certificate.
The depth bounds the preparation, not the length of the subsequent game. -/
namespace ChessTacticalDraw
open OMA.S_wp_first_move_advantage_in_chess ChessBishopRetro

def terminal (c : Color) (p : Position) := ChessDrawSearch.deadTest p ||
  ChessControlledWallCheck.certify c p

theorem terminal_sound {c : Color} {g : Game} (yes : terminal c g.pos = true) : ForcesDraw c g := by
  rcases Bool.or_eq_true_iff.mp yes with dead | controlled
  · exact dead_draw _ (ChessDrawSearch.dead_sound dead)
  · exact ChessControlledWall.draw (ChessControlledWallCheck.certify_sound controlled)

def seek (c : Color) : Nat → Position → Bool
  | 0, p => terminal c p
  | n+1, p =>
    terminal c p ||
    let moves := ChessCompactSearch.moves p
    if moves.isEmpty then !decide (InCheck p.board p.turn)
    else if p.turn = c then moves.any (fun m => seek c n (play p m))
    else moves.all (fun m => seek c n (play p m))

theorem seek_sound (c : Color) (n : Nat) (g : Game) (yes : seek c n g.pos = true) : ForcesDraw c g := by
  induction n generalizing g with
  | zero => exact terminal_sound yes
  | succ n ih =>
    simp only [seek,Bool.or_eq_true] at yes
    rcases yes with now | later
    · exact terminal_sound now
    · split at later
      · rename_i empty
        have noMove : ¬ ∃ m, Legal g.pos m := by
          rintro ⟨m,hm⟩
          have mem := (ChessCompactSearch.mem_moves _ _).mpr hm
          simp_all
        have noCheck : ¬ InCheck g.pos.board g.pos.turn := by simpa using later
        exact .ended (Or.inr ⟨fun hm => noCheck hm.1,rfl,Or.inl ⟨noCheck,noMove⟩⟩) rfl
      · rename_i someMove
        have has : ∃ m, Legal g.pos m := by
          cases eq : ChessCompactSearch.moves g.pos with
          | nil => simp [eq] at someMove
          | cons m _ => exact ⟨m,(ChessCompactSearch.mem_moves _ _).mp (by simp [eq])⟩
        split at later
        · rename_i turn
          obtain ⟨m,mem,child⟩ := List.any_eq_true.mp later
          exact own_predecessor turn ((ChessCompactSearch.mem_moves _ _).mp mem) (ih (g.next m) child)
        · rename_i turn
          apply opponent_predecessor turn (fun ck => ck.2 has)
          exact fun m hm => ih (g.next m) (List.all_eq_true.mp later m ((ChessCompactSearch.mem_moves _ _).mpr hm))


#print axioms terminal_sound
#print axioms seek_sound
end ChessTacticalDraw
