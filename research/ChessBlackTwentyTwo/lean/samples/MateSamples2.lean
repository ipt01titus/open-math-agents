import MateChecker
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos5 : Position :=
  positionN #[
  none, none, none, none, none, none, none, some ⟨.white, .king⟩,
  none, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree5 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos25 : Position :=
  positionN #[
  some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none, none,
  none, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree25 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos43 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree43 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos57 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree57 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos79 : Position :=
  positionN #[
  none, none, some ⟨.white, .bishop⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .king⟩, some ⟨.white, .pawn⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree79 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos90 : Position :=
  positionN #[
  none, none, none, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .knight⟩,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree90 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 15 30, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos107 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree107 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos118 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .bishop⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree118 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos127 : Position :=
  positionN #[
  some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .king⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree127 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 0 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos141 : Position :=
  positionN #[
  some ⟨.white, .king⟩, none, none, none, none, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree141 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos150 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree150 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

#eval IO.println ("case 5 " ++ toString (mateCheck 3 pos5 3 2 0 tree5))
#eval IO.println ("case 25 " ++ toString (mateCheck 3 pos25 3 2 0 tree25))
#eval IO.println ("case 43 " ++ toString (mateCheck 3 pos43 3 2 0 tree43))
#eval IO.println ("case 57 " ++ toString (mateCheck 3 pos57 3 2 0 tree57))
#eval IO.println ("case 79 " ++ toString (mateCheck 3 pos79 3 2 0 tree79))
#eval IO.println ("case 90 " ++ toString (mateCheck 4 pos90 3 1 1 tree90))
#eval IO.println ("case 107 " ++ toString (mateCheck 3 pos107 3 1 0 tree107))
#eval IO.println ("case 118 " ++ toString (mateCheck 3 pos118 3 1 0 tree118))
#eval IO.println ("case 127 " ++ toString (mateCheck 4 pos127 3 1 1 tree127))
#eval IO.println ("case 141 " ++ toString (mateCheck 3 pos141 3 1 0 tree141))
#eval IO.println ("case 150 " ++ toString (mateCheck 3 pos150 3 1 0 tree150))
