import StackRefute
open ChessB7Rules ChessStaticThreshold ChessB7Decisions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nxb1 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail1 : ¬ FiniteRounds nxb1 4 2 0 := by
  apply immediate_stack_refutes nxb1 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail1

def nxb20 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail20 : ¬ FiniteRounds nxb20 4 2 0 := by
  apply immediate_stack_refutes nxb20 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail20

def nxb39 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail39 : ¬ FiniteRounds nxb39 4 2 0 := by
  apply immediate_stack_refutes nxb39 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail39

def nxb54 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .queen⟩, none, none, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail54 : ¬ FiniteRounds nxb54 4 2 0 := by
  apply immediate_stack_refutes nxb54 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail54

def nxb65 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail65 : ¬ FiniteRounds nxb65 4 2 0 := by
  apply immediate_stack_refutes nxb65 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail65

def nxb87 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail87 : ¬ FiniteRounds nxb87 4 2 0 := by
  apply immediate_stack_refutes nxb87 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail87

def nxb102 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail102 : ¬ FiniteRounds nxb102 4 2 0 := by
  apply immediate_stack_refutes nxb102 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail102

def nxb116 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .king⟩, none, none, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail116 : ¬ FiniteRounds nxb116 4 2 0 := by
  apply immediate_stack_refutes nxb116 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail116

def nxb124 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, none, none, none, none, none, some ⟨.white, .knight⟩,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail124 : ¬ FiniteRounds nxb124 4 2 0 := by
  apply immediate_stack_refutes nxb124 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail124

def nxb139 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail139 : ¬ FiniteRounds nxb139 4 2 0 := by
  apply immediate_stack_refutes nxb139 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail139

def nxb147 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail147 : ¬ FiniteRounds nxb147 4 2 0 := by
  apply immediate_stack_refutes nxb147 (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail147

