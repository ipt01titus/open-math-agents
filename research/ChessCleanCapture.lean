import ChessDefenseAdvance
import ChessFifthMoveBranches

namespace ChessCleanCapture
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessFifthMoveBranches
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def target (x : Option Piece) := match x with
  | some ⟨.black,.rook⟩ | some ⟨.black,.knight⟩ | some ⟨.black,.bishop⟩ => true
  | _ => false

def officer (x : Option Piece) : Bool := match x with
  | some ⟨.white,k⟩ => decide (k ≠ .pawn)
  | _ => false

/-- After taking a black rook or minor piece, Black cannot recapture on that
square or capture a different white non-pawn piece on the very next move. -/
def Clean (p : Position) (a : Move) : Prop :=
  Legal p a ∧ target (p.board a.dst) = true ∧
  ∀ r, Legal (play p a) r → r.dst ≠ a.dst ∧ officer ((play p a).board r.dst) = false

def clean (p : Position) (a : Move) : Bool :=
  target (p.board a.dst) && decide (Legal p a) &&
    ChessSparseCandidates.allLegal (play p a) (fun r =>
      decide (r.dst ≠ a.dst) && !officer ((play p a).board r.dst))

theorem clean_iff (p : Position) (a : Move) : clean p a = true ↔ Clean p a := by
  simp only [clean,Clean,Bool.and_eq_true,ChessSparseCandidates.allLegal_spec,
    decide_eq_true_eq,Bool.not_eq_true']
  tauto

/-- The preparatory move also retains every white non-pawn against every
legal Black reply. A completed capture is required on a nonempty reply set. -/
def InTwo (p : Position) : Prop :=
  (∃ a, Clean p a) ∨ ∃ a, Legal p a ∧ (∃ b, Legal (play p a) b) ∧
    ∀ b, Legal (play p a) b → officer ((play p a).board b.dst) = false ∧
      ∃ last, Clean (play (play p a) b) last

def covered (q : Position) (lasts : List Move) : Bool :=
  ChessSparseCandidates.allLegal q fun b =>
    !officer (q.board b.dst) && lasts.any (fun m => clean (play q b) m)

theorem setup {p q : Position} {a sample : Move} {lasts : List Move}
    (legal : Legal p a) (board : play p a = q) (nonempty : Legal q sample)
    (yes : covered q lasts = true) : InTwo p := by
  right
  refine ⟨a,legal,?_,?_⟩
  · exact board ▸ ⟨sample,nonempty⟩
  · rw [board]
    intro b hb
    obtain ⟨protect,found⟩ := Bool.and_eq_true_iff.mp ((ChessSparseCandidates.allLegal_spec ..).mp yes b hb)
    obtain ⟨m,_,cap⟩ := List.any_eq_true.mp found
    exact ⟨by simpa only [Bool.not_eq_true'] using protect, m,(clean_iff ..).mp cap⟩

def noneClean (p : Position) := ChessSparseCandidates.allLegal p (fun m => !clean p m)

theorem noneClean_sound {p : Position} (h : noneClean p = true) : ¬∃ m, Clean p m := by
  rintro ⟨m,hm⟩
  have no := (ChessSparseCandidates.allLegal_spec ..).mp h m hm.1
  simp [(clean_iff ..).mpr hm] at no

def refutes (q : Position) (r : Move) : Bool :=
  decide (Legal q r) && (officer (q.board r.dst) || noneClean (play q r))

theorem deny {p : Position} (direct : noneClean p = true)
    (reply : ∀ a, Legal p a → ∃ r, refutes (play p a) r = true) : ¬ InTwo p := by
  rintro (good | ⟨a,legal,_,all⟩)
  · exact noneClean_sound direct good
  · obtain ⟨r,rr⟩ := reply a legal
    obtain ⟨hr,how⟩ := Bool.and_eq_true_iff.mp rr
    obtain ⟨nothing,next⟩ := all r (of_decide_eq_true hr)
    rcases Bool.or_eq_true_iff.mp how with takes | prevents
    · simp [nothing] at takes
    · exact noneClean_sound prevents next

#print axioms setup
#print axioms deny
end ChessCleanCapture
