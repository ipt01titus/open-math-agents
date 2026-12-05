import ChessRankedTactics
import ChessTacticalClaims
import ChessTacticalSearch
import Std.Data.HashMap.Basic

namespace ChessRankedCache
open OMA.S_wp_first_move_advantage_in_chess ChessRankedTactics ChessTacticalSearch
open ChessSafetyGraph ChessMoveDecisions

/-- The subsequent full comparison rejects any collision, including a difference in castling rights. -/
def key (p : Position) : Nat :=
  let word := ChessTacticalClaims.tag ChessExecutable.squares p
  let ep := match p.enPassant with
    | none => 0
    | some s => s.1.val + 8*s.2.val + 1
  65*word+ep

def makeIndex (tab : Nat → Row) (size : Nat) : Std.HashMap Nat Nat :=
  (List.range size).foldl (fun map i => map.insert (key (tab i).p) i) ∅

def hit (tab : Nat → Row) (size : Nat) (index : Std.HashMap Nat Nat) (c : Color) (p : Position) : Bool :=
  if c ≠ .black || p.castleShort .white || p.castleLong .white || p.castleShort .black || p.castleLong .black then false
  else match index.get? (key p) with
    | none => false
    | some i => decide (i < size) && posEq p (tab i).p

theorem certified {tab size} (valid : ∀ i, i < size → rowOK tab size (tab i) = true)
    (index : Std.HashMap Nat Nat) : Certified (hit tab size index) := by
  intro c g ok
  unfold hit at ok
  split at ok
  · contradiction
  · rename_i guard
    have black : c = .black := by
      by_contra ne
      apply guard; simp [ne]
    subst c
    split at ok
    · contradiction
    · obtain ⟨le,eq⟩ := Bool.and_eq_true_iff.mp ok
      exact ChessTacticalTree.safe (ChessRankedTactics.sound valid _ (of_decide_eq_true le)) g (posEq_sound eq)

theorem union {f h : Color → Position → Bool} (one : Certified f) (two : Certified h) :
    Certified (fun c p => f c p || h c p) := by
  intro c g ok
  change (f c g.pos || h c g.pos) = true at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with yes | yes
  · exact one c g yes
  · exact two c g yes

theorem original {tab size} (valid : ∀ i, i < size → rowOK tab size (tab i) = true) :
    (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    let oracle := hit tab size (makeIndex tab size)
    (search oracle .white 21751 initial [] && search oracle .black 21751 initial []) = true :=
  exact_root (certified valid _)
/-- The gate can be evaluated once when an externally generated table is loaded. -/
def audited (tab : Nat → Row) (size : Nat) : Color → Position → Bool :=
  if (List.range size).all (fun i => rowOK tab size (tab i)) then hit tab size (makeIndex tab size)
  else fun _ _ => false

theorem auditedCertified (tab : Nat → Row) (size : Nat) : Certified (audited tab size) := by
  unfold audited
  split
  · rename_i pass
    exact certified (fun i bound => List.all_eq_true.mp pass i (List.mem_range.mpr bound)) _
  · intro _ _ impossible; contradiction

#print axioms auditedCertified
#print axioms certified
#print axioms original
end ChessRankedCache
