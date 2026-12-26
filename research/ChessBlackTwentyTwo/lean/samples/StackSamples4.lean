import StackRefute
open ChessB7Rules ChessStaticThreshold ChessB7Decisions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nxb15 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩,
  none, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail15 : ¬ FiniteRounds nxb15 4 2 0 := by
  apply immediate_stack_refutes nxb15 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail15

def nxb28 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail28 : ¬ FiniteRounds nxb28 4 2 0 := by
  apply immediate_stack_refutes nxb28 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail28

def nxb52 : Position :=
  positionN #[
  some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail52 : ¬ FiniteRounds nxb52 4 2 0 := by
  apply immediate_stack_refutes nxb52 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail52

def nxb60 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail60 : ¬ FiniteRounds nxb60 4 2 0 := by
  apply immediate_stack_refutes nxb60 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail60

def nxb85 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail85 : ¬ FiniteRounds nxb85 4 2 0 := by
  apply immediate_stack_refutes nxb85 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail85

def nxb93 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail93 : ¬ FiniteRounds nxb93 4 2 0 := by
  apply immediate_stack_refutes nxb93 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail93

def nxb111 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail111 : ¬ FiniteRounds nxb111 4 2 0 := by
  apply immediate_stack_refutes nxb111 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail111

def nxb121 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail121 : ¬ FiniteRounds nxb121 4 2 0 := by
  apply immediate_stack_refutes nxb121 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail121

def nxb134 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .king⟩, none, none, some ⟨.white, .bishop⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail134 : ¬ FiniteRounds nxb134 4 2 0 := by
  apply immediate_stack_refutes nxb134 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail134

def nxb143 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail143 : ¬ FiniteRounds nxb143 4 2 0 := by
  apply immediate_stack_refutes nxb143 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail143

def nxb153 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
theorem nxb_fail153 : ¬ FiniteRounds nxb153 4 2 0 := by
  apply immediate_stack_refutes nxb153 (moveN 17 57) 0 4 2 0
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
#print axioms nxb_fail153

