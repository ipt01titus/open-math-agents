import MateChecker
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos3 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree3 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos22 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree22 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos41 : Position :=
  positionN #[
  some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree41 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos56 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree56 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos72 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree72 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos88 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree88 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos103 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree103 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos117 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree117 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos125 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree125 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos140 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, none, none, some ⟨.white, .bishop⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree140 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos148 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .king⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree148 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 44 17, moveN 2 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

#eval IO.println ("case 3 " ++ toString (mateCheck 3 pos3 3 2 0 tree3))
#eval IO.println ("case 22 " ++ toString (mateCheck 3 pos22 3 2 0 tree22))
#eval IO.println ("case 41 " ++ toString (mateCheck 3 pos41 3 2 0 tree41))
#eval IO.println ("case 56 " ++ toString (mateCheck 3 pos56 3 2 0 tree56))
#eval IO.println ("case 72 " ++ toString (mateCheck 3 pos72 3 2 0 tree72))
#eval IO.println ("case 88 " ++ toString (mateCheck 3 pos88 3 1 0 tree88))
#eval IO.println ("case 103 " ++ toString (mateCheck 3 pos103 3 1 0 tree103))
#eval IO.println ("case 117 " ++ toString (mateCheck 3 pos117 3 1 0 tree117))
#eval IO.println ("case 125 " ++ toString (mateCheck 3 pos125 3 1 0 tree125))
#eval IO.println ("case 140 " ++ toString (mateCheck 3 pos140 3 1 0 tree140))
#eval IO.println ("case 148 " ++ toString (mateCheck 4 pos148 3 1 1 tree148))
