import StackRefute
open ChessB7Rules ChessStaticThreshold ChessB7Decisions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nxb12 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail12 : ¬ FiniteRounds nxb12 4 2 0 := by
  apply immediate_stack_refutes nxb12 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail12

def nxb26 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩, none, some ⟨.white, .pawn⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail26 : ¬ FiniteRounds nxb26 4 2 0 := by
  apply immediate_stack_refutes nxb26 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail26

def nxb50 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail50 : ¬ FiniteRounds nxb50 4 2 0 := by
  apply immediate_stack_refutes nxb50 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail50

def nxb58 : Position :=
  positionN #[
  none, none, some ⟨.white, .bishop⟩, none, none, none, none, some ⟨.white, .king⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  none, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail58 : ¬ FiniteRounds nxb58 4 2 0 := by
  apply immediate_stack_refutes nxb58 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail58

def nxb84 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail84 : ¬ FiniteRounds nxb84 4 2 0 := by
  apply immediate_stack_refutes nxb84 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail84

def nxb91 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .king⟩, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail91 : ¬ FiniteRounds nxb91 4 2 0 := by
  apply immediate_stack_refutes nxb91 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail91

def nxb108 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .bishop⟩,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail108 : ¬ FiniteRounds nxb108 4 2 0 := by
  apply immediate_stack_refutes nxb108 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail108

def nxb120 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail120 : ¬ FiniteRounds nxb120 4 2 0 := by
  apply immediate_stack_refutes nxb120 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail120

def nxb131 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, some ⟨.white, .knight⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail131 : ¬ FiniteRounds nxb131 4 2 0 := by
  apply immediate_stack_refutes nxb131 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail131

def nxb142 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail142 : ¬ FiniteRounds nxb142 4 2 0 := by
  apply immediate_stack_refutes nxb142 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail142

def nxb151 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail151 : ¬ FiniteRounds nxb151 4 2 0 := by
  apply immediate_stack_refutes nxb151 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail151

