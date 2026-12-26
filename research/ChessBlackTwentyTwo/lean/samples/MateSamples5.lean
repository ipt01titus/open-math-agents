import MateChecker
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos18 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree18 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos29 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩, none, none,
  none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree29 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos53 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree53 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos61 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree61 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos86 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .king⟩, none, none, some ⟨.white, .bishop⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree86 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 20 30, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 44 17, moveN 11 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos94 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree94 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 11 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos114 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .king⟩, none, none, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree114 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 8 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos122 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree122 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos136 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree136 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 23 15, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 30 44, moveN 57 59, .node []), (moveN 30 39, moveN 57 59, .node []), (moveN 30 37, moveN 57 59, .node []), (moveN 30 23, moveN 57 59, .node []), (moveN 30 21, moveN 57 59, .node []), (moveN 30 12, moveN 57 59, .node []), (moveN 30 3, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos144 : Position :=
  positionN #[
  none, none, some ⟨.white, .bishop⟩, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, none, none, none, none, some ⟨.white, .knight⟩, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree144 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos154 : Position :=
  positionN #[
  none, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree154 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

#eval IO.println ("case 18 " ++ toString (mateCheck 3 pos18 3 2 0 tree18))
#eval IO.println ("case 29 " ++ toString (mateCheck 3 pos29 3 2 0 tree29))
#eval IO.println ("case 53 " ++ toString (mateCheck 3 pos53 3 2 0 tree53))
#eval IO.println ("case 61 " ++ toString (mateCheck 3 pos61 3 2 0 tree61))
#eval IO.println ("case 86 " ++ toString (mateCheck 4 pos86 3 1 1 tree86))
#eval IO.println ("case 94 " ++ toString (mateCheck 4 pos94 3 1 1 tree94))
#eval IO.println ("case 114 " ++ toString (mateCheck 4 pos114 3 1 1 tree114))
#eval IO.println ("case 122 " ++ toString (mateCheck 3 pos122 3 1 0 tree122))
#eval IO.println ("case 136 " ++ toString (mateCheck 4 pos136 3 1 1 tree136))
#eval IO.println ("case 144 " ++ toString (mateCheck 3 pos144 3 1 0 tree144))
#eval IO.println ("case 154 " ++ toString (mateCheck 3 pos154 3 1 0 tree154))
