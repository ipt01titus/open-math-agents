import MateChecker
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos1 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree1 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos20 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree20 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos39 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree39 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos54 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree54 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 23, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos65 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  some ⟨.white, .queen⟩, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree65 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 50 42, moveN 24 42, .node [(moveN 51 42, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 50 34, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos87 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree87 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos102 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree102 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos116 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .bishop⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .king⟩, none, none, none, none, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree116 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 2 17, .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 52 44, moveN 50 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 52 36, moveN 50 59, .node []), (moveN 48 32, moveN 57 59, .node [])]), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos124 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, none, none, none, none, none, some ⟨.white, .knight⟩,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree124 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos139 : Position :=
  positionN #[
  none, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree139 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

def pos147 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .king⟩, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .bishop⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, none, some ⟨.black, .knight⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .black false false true false none
def tree147 : MateCert :=
  .node [(moveN 51 24, moveN 57 59, .node []), (moveN 45 30, moveN 57 59, .node []), (moveN 45 28, moveN 57 59, .node []), (moveN 44 30, moveN 57 59, .node []), (moveN 44 17, moveN 57 59, .node []), (moveN 63 62, moveN 57 59, .node []), (moveN 51 42, moveN 57 59, .node []), (moveN 51 33, moveN 57 59, .node []), (moveN 45 62, moveN 57 59, .node []), (moveN 45 39, moveN 57 59, .node []), (moveN 45 35, moveN 57 59, .node []), (moveN 44 37, moveN 57 59, .node []), (moveN 44 35, moveN 57 59, .node []), (moveN 44 26, moveN 57 59, .node []), (moveN 55 47, moveN 57 59, .node []), (moveN 54 46, moveN 57 59, .node []), (moveN 48 40, moveN 57 59, .node []), (moveN 43 35, moveN 57 59, .node []), (moveN 55 39, moveN 57 59, .node []), (moveN 54 38, moveN 57 59, .node []), (moveN 48 32, moveN 57 59, .node [])]

#eval IO.println ("case 1 " ++ toString (mateCheck 3 pos1 3 2 0 tree1))
#eval IO.println ("case 20 " ++ toString (mateCheck 3 pos20 3 2 0 tree20))
#eval IO.println ("case 39 " ++ toString (mateCheck 3 pos39 3 2 0 tree39))
#eval IO.println ("case 54 " ++ toString (mateCheck 3 pos54 3 2 0 tree54))
#eval IO.println ("case 65 " ++ toString (mateCheck 3 pos65 3 2 0 tree65))
#eval IO.println ("case 87 " ++ toString (mateCheck 3 pos87 3 1 0 tree87))
#eval IO.println ("case 102 " ++ toString (mateCheck 3 pos102 3 1 0 tree102))
#eval IO.println ("case 116 " ++ toString (mateCheck 4 pos116 3 1 1 tree116))
#eval IO.println ("case 124 " ++ toString (mateCheck 3 pos124 3 1 0 tree124))
#eval IO.println ("case 139 " ++ toString (mateCheck 3 pos139 3 1 0 tree139))
#eval IO.println ("case 147 " ++ toString (mateCheck 3 pos147 3 1 0 tree147))
