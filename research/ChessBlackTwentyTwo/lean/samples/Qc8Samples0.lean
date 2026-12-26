import WhiteAttack
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos32 : Position :=
  positionN #[
  none, none, some ⟨.white, .king⟩, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree32 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 32 " ++ toString (whiteAttackCheck 4 pos32 4 2 0 (moveN 28 42) tree32))

def pos122 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree122 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 4 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 122 " ++ toString (whiteAttackCheck 4 pos122 4 2 0 (moveN 28 42) tree122))

def pos182 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree182 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 182 " ++ toString (whiteAttackCheck 4 pos182 4 2 0 (moveN 28 42) tree182))

def pos222 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .knight⟩, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree222 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 222 " ++ toString (whiteAttackCheck 4 pos222 4 2 0 (moveN 28 42) tree222))

def pos392 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .king⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree392 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 392 " ++ toString (whiteAttackCheck 4 pos392 4 2 0 (moveN 28 42) tree392))

def pos502 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .knight⟩, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree502 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 502 " ++ toString (whiteAttackCheck 4 pos502 4 2 0 (moveN 28 42) tree502))

def pos652 : Position :=
  positionN #[
  none, none, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree652 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 652 " ++ toString (whiteAttackCheck 4 pos652 4 2 0 (moveN 28 42) tree652))

def pos1312 : Position :=
  positionN #[
  none, none, none, none, none, none, none, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, some ⟨.white, .knight⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree1312 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 1312 " ++ toString (whiteAttackCheck 4 pos1312 4 2 0 (moveN 26 42) tree1312))
