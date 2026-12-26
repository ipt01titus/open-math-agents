import WhiteAttack
open ChessB7Rules ChessStaticThreshold
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pos52 : Position :=
  positionN #[
  none, none, none, none, none, none, none, some ⟨.white, .king⟩,
  none, some ⟨.white, .pawn⟩, none, none, none, none, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree52 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 52 " ++ toString (whiteAttackCheck 4 pos52 4 2 0 (moveN 28 42) tree52))

def pos152 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, none, some ⟨.white, .king⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .knight⟩,
  none, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree152 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 152 " ++ toString (whiteAttackCheck 4 pos152 4 2 0 (moveN 28 42) tree152))

def pos202 : Position :=
  positionN #[
  none, none, none, some ⟨.white, .knight⟩, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree202 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 202 " ++ toString (whiteAttackCheck 4 pos202 4 2 0 (moveN 28 42) tree202))

def pos292 : Position :=
  positionN #[
  none, none, none, none, some ⟨.white, .bishop⟩, some ⟨.white, .king⟩, none, none,
  none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .knight⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree292 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 4 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 292 " ++ toString (whiteAttackCheck 4 pos292 4 2 0 (moveN 28 42) tree292))

def pos432 : Position :=
  positionN #[
  none, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, none, none, none, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree432 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 432 " ++ toString (whiteAttackCheck 4 pos432 4 2 0 (moveN 28 42) tree432))

def pos562 : Position :=
  positionN #[
  none, none, none, none, none, none, some ⟨.white, .king⟩, none,
  none, some ⟨.white, .pawn⟩, some ⟨.white, .knight⟩, some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree562 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 562 " ++ toString (whiteAttackCheck 4 pos562 4 2 0 (moveN 28 42) tree562))

def pos722 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .knight⟩, some ⟨.white, .king⟩,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, none, none, none,
  none, some ⟨.white, .rook⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .queen⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree722 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 11 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 722 " ++ toString (whiteAttackCheck 4 pos722 4 2 0 (moveN 28 42) tree722))

def pos1532 : Position :=
  positionN #[
  none, none, some ⟨.white, .knight⟩, none, some ⟨.white, .king⟩, none, none, none,
  some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none, some ⟨.white, .pawn⟩, none,
  some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, some ⟨.white, .bishop⟩, none, none, none, none, none,
  some ⟨.white, .bishop⟩, none, some ⟨.white, .queen⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩,
  none, none, none, none, none, none, none, none,
  none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
  some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
  none, some ⟨.white, .rook⟩, some ⟨.black, .queen⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩
] .white false false true false none
def tree1532 : MateCert :=
  .node [(moveN 60 59, moveN 42 50, .node [(moveN 59 50, moveN 18 32, .node [])]), (moveN 45 51, moveN 57 58, .node []), (moveN 44 51, moveN 57 58, .node [])]
#eval IO.println ("Qc8 case 1532 " ++ toString (whiteAttackCheck 4 pos1532 4 2 0 (moveN 26 42) tree1532))
