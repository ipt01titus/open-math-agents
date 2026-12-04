import ChessBlackShield
namespace ChessBlackThreatsF6
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable ChessBlackShield

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def critical := wall ++ jumps

private def geometry (k : Kind) (a t : Square) : Prop :=
  match k with
  | .king => KingStep a t
  | .queen => RookLine a t ∨ BishopLine a t
  | .rook => RookLine a t
  | .bishop => BishopLine a t
  | .knight => KnightJump a t
  | .pawn => fileDist a t ≤ 1 ∧ (rankOf t = rankOf a + 1 ∨ rankOf t = rankOf a + 2)

private instance (k : Kind) (a t : Square) : Decidable (geometry k a t) := by
  cases k <;> unfold geometry <;> simp only [KingStep,KnightJump,RookLine,BishopLine] <;> infer_instance
/-- Empty-board geometry discards destinations the moving unit cannot reach. -/
private def targets (k : Kind) (a : Square) : List Square :=
  critical.filter (fun t => decide (geometry k a t))
private theorem complete (k : Kind) (a t : Square) (ht : t ∈ critical)
    (move : geometry k a t) : t ∈ targets k a :=
  List.mem_filter.mpr ⟨ht,decide_eq_true move⟩

private def promotions (k : Kind) (t : Square) : List (Option Kind) :=
  if k = .pawn ∧ t.2 = 7 then [some .queen,some .rook,some .bishop,some .knight] else [none]
private def reply (m : Move) : Move :=
  let s : Square :=
    if m.dst = (2,6) then (3,7) else
    if m.dst = (3,5) then (4,6) else
    if m.dst = (5,5) then (6,6) else (4,7)
  ⟨s,m.dst,none⟩
private def attempt (p : Position) (m : Move) : Bool :=
  !decide (PseudoLegal p m) ||
    (!decide (InCheck (play p m).board .black) || decide (Legal (play p m) (reply m)))

def check (p : Position) : Bool :=
  ChessBlackShield.test p.board && ChessExecutable.squares.all fun a =>
    match p.board a with
    | some ⟨.white,k⟩ => (targets k a).all fun t =>
        (promotions k t).all fun pr => attempt p ⟨a,t,pr⟩
    | _ => true

private theorem squares_mem : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
private theorem classify {p : Position} {m : Move} (turn : p.turn = .white) (hm : Legal p m)
    (crit : m.dst ∈ critical) : ∃ k, p.board m.src = some ⟨.white,k⟩ ∧
    m.dst ∈ targets k m.src ∧ m.promotion ∈ promotions k m.dst := by
  obtain ⟨⟨c,k⟩,src,col,_,how⟩ := hm.1
  change c = p.turn at col
  have eq := col.trans turn
  clear col
  subst c
  refine ⟨k,src,complete k _ _ crit ?_,?_⟩
  · cases k with
    | pawn =>
      change PawnMove p m at how
      rcases how.1 with h | h | ⟨di,_⟩
      · exact ⟨by simp [fileDist,h.1],.inl (by simpa [turn,forward] using h.2.1)⟩
      · exact ⟨by simp [fileDist,h.1],.inr (by simpa [turn,forward] using h.2.2.1)⟩
      · exact ⟨di.1.le, .inl (by simpa [turn,forward] using di.2)⟩
    | king =>
      simp only [reduceCtorEq,if_false] at how
      rcases how.2 with hit | ⟨_,short | long⟩
      · exact hit
      · have d : m.dst = (6,0) := by simpa [turn,homeRank] using short.2.1
        exact False.elim ((by decide : ((6,0) : Square) ∉ critical) (d ▸ crit))
      · have d : m.dst = (2,0) := by simpa [turn,homeRank] using long.2.1
        exact False.elim ((by decide : ((2,0) : Square) ∉ critical) (d ▸ crit))
    | knight => simpa [Reaches,geometry] using how.2
    | rook => exact (show Reaches p.board ⟨.white,.rook⟩ m.src m.dst by simpa using how.2).1
    | bishop => exact (show Reaches p.board ⟨.white,.bishop⟩ m.src m.dst by simpa using how.2).1
    | queen => exact (show Reaches p.board ⟨.white,.queen⟩ m.src m.dst by simpa using how.2).1
  · by_cases pawn : k = .pawn
    · subst k
      change PawnMove p m at how
      by_cases endRank : m.dst.2 = 7
      · simpa [promotions,lastRank,turn,endRank] using how.2
      · simpa [promotions,lastRank,turn,endRank] using how.2
    · rw [if_neg pawn] at how
      simp [promotions,pawn,how.1]

theorem check_sound {p : Position} (turn : p.turn = .white) (ep : p.enPassant = none)
    (pass : check p = true) {m : Move} (legal : Legal p m) : ¬ Checkmate (play p m) := by
  obtain ⟨safe,tactical⟩ := Bool.and_eq_true_iff.mp pass
  by_cases danger : m.dst ∈ critical
  · obtain ⟨k,src,dt,pr⟩ := classify turn legal danger
    have start :=  List.all_eq_true.mp tactical m.src (squares_mem _)
    simp only [src] at start
    have v := List.all_eq_true.mp (List.all_eq_true.mp start _ dt) _ pr
    change attempt p m = true at v
    simp only [attempt,legal.1,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq] at v
    intro mate
    rcases v with safe | escape
    · exact safe (by simpa only [play,turn,Color.other] using mate.1)
    · exact mate.2 ⟨_,escape⟩
  · have excluded := mt List.mem_append.mpr danger
    have quiet := after_quiet turn ep (test_sound safe) legal (fun w => excluded (.inl w)) (fun j => excluded (.inr j))
    exact fun mate => quiet (by simpa only [play,turn,Color.other] using mate.1)

end ChessBlackThreatsF6
