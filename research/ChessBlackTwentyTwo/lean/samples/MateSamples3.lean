import MateChecker
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos12 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree12 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos26 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩, none, some ⟨.white, .pawn⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree26 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos50 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree50 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos58 : Position :=
  positionN #[
  none, none, some ⟨.white, .bishop⟩, none, none, none, none, some ⟨.white, .king⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  none, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree58 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos84 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree84 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos91 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .king⟩, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree91 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 11 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos108 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .bishop⟩,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree108 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos120 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree120 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 23 15, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 30 3, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 30 44, moveN 57 59, .node []), (moveN 30 39, moveN 57 59, .node []), (moveN 30 37, moveN 57 59, .node []), (moveN 30 23, moveN 57 59, .node []), (moveN 30 21, moveN 57 59, .node []), (moveN 30 12, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos131 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, some ⟨.white, .knight⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree131 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos142 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree142 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos151 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree151 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

#eval IO.println ("case 12 " ++ toString (mateCheck 3 pos12 3 2 0 tree12))
#eval IO.println ("case 26 " ++ toString (mateCheck 3 pos26 3 2 0 tree26))
#eval IO.println ("case 50 " ++ toString (mateCheck 3 pos50 3 2 0 tree50))
#eval IO.println ("case 58 " ++ toString (mateCheck 3 pos58 3 2 0 tree58))
#eval IO.println ("case 84 " ++ toString (mateCheck 3 pos84 3 1 0 tree84))
#eval IO.println ("case 91 " ++ toString (mateCheck 4 pos91 3 1 1 tree91))
#eval IO.println ("case 108 " ++ toString (mateCheck 3 pos108 3 1 0 tree108))
#eval IO.println ("case 120 " ++ toString (mateCheck 4 pos120 3 1 1 tree120))
#eval IO.println ("case 131 " ++ toString (mateCheck 3 pos131 3 1 0 tree131))
#eval IO.println ("case 142 " ++ toString (mateCheck 3 pos142 3 1 0 tree142))
#eval IO.println ("case 151 " ++ toString (mateCheck 3 pos151 3 1 0 tree151))
