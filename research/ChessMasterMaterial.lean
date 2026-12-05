import ChessMasterRoot
import ChessE5Line

namespace ChessMasterMaterial
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessBareKing ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Holds (p : Position) := ∀ g : Game, g.pos = p → LastSafe g.pos → Safe .black g

theorem bare {p : Position} (passed : bareTest .white p.board = true) : Holds p := by
  intro g same safe
  exact full_nonloss .black g ((bareTest_spec ..).mp (same ▸ passed)) safe

theorem terminal {p : Position} (none : ChessSparseCandidates.allLegal p (fun _ => false) = true)
    (ok : p.turn = .white ∨ ¬ InCheck p.board .black) : Holds p := by
  intro g pos _
  have impossible : ¬ ∃ m, Legal p m := by
    rintro ⟨m,legal⟩
    exact Bool.noConfusion ((ChessSparseCandidates.allLegal_spec ..).mp none m legal)
  by_cases check : InCheck p.board p.turn
  · have turn : p.turn = .white := by
      cases t : p.turn with
      | white => rfl
      | black =>
        rcases ok with impossible | quiet
        · simp [t] at impossible
        · exact (quiet (t ▸ check)).elim
    have endMate : Ended g .blackWins := .inl ⟨pos ▸ ⟨check,impossible⟩,by simp [pos,turn,winOf,Color.other]⟩
    exact .ended endMate (by simp [ChessBoundedSearch.nonloss,winOf,Color.other])
  · have st : Stalemate g.pos := pos ▸ ⟨check,impossible⟩
    exact .ended (.inr ⟨fun mat => st.1 mat.1,rfl,.inl st⟩) (draw_ok .black)

theorem pick {p q : Position} {m : Move} (turn : p.turn = .black) (legal : Legal p m)
    (board : play p m = q) (next : Holds q) : Holds p := by
  intro g pos _
  subst p
  apply ChessMasterRoot.fold (Step.pick (g := g) (c := .black) turn legal ?_)
  exact next _ board (last_safe_next legal)

theorem cover {p : Position} {sample : Move} (turn : p.turn = .white) (legal : Legal p sample)
    (all : ∀ m, Legal p m → Holds (play p m)) : Holds p := by
  intro g pos _
  subst p
  apply ChessMasterRoot.fold (Step.cover (c := .black) (g := g) (by simp [turn]) legal ?_)
  exact fun m hm => all m hm _ rfl (last_safe_next hm)

#print axioms cover
end ChessMasterMaterial
