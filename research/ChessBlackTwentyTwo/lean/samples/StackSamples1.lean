import StackRefute
open ChessB7Rules ChessStaticThreshold ChessB7Decisions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nxb3 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail3 : ¬ FiniteRounds nxb3 4 2 0 := by
  apply immediate_stack_refutes nxb3 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail3

def nxb22 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail22 : ¬ FiniteRounds nxb22 4 2 0 := by
  apply immediate_stack_refutes nxb22 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail22

def nxb41 : Position :=
  positionN #[
  some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail41 : ¬ FiniteRounds nxb41 4 2 0 := by
  apply immediate_stack_refutes nxb41 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail41

def nxb56 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail56 : ¬ FiniteRounds nxb56 4 2 0 := by
  apply immediate_stack_refutes nxb56 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail56

def nxb72 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail72 : ¬ FiniteRounds nxb72 4 2 0 := by
  apply immediate_stack_refutes nxb72 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail72

def nxb88 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail88 : ¬ FiniteRounds nxb88 4 2 0 := by
  apply immediate_stack_refutes nxb88 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail88

def nxb103 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail103 : ¬ FiniteRounds nxb103 4 2 0 := by
  apply immediate_stack_refutes nxb103 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail103

def nxb117 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail117 : ¬ FiniteRounds nxb117 4 2 0 := by
  apply immediate_stack_refutes nxb117 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail117

def nxb125 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail125 : ¬ FiniteRounds nxb125 4 2 0 := by
  apply immediate_stack_refutes nxb125 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail125

def nxb140 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, none, none, some ⟨.white, .bishop⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail140 : ¬ FiniteRounds nxb140 4 2 0 := by
  apply immediate_stack_refutes nxb140 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail140

def nxb148 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .king⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail148 : ¬ FiniteRounds nxb148 4 2 0 := by
  apply immediate_stack_refutes nxb148 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail148

