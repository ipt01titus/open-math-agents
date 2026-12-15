import Table
namespace ChessJoin.B417
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 260000000
set_option maxRecDepth 32000
def ua1a2 : Move := ⟨(0,0),(0,1),none⟩
def ua1a3 : Move := ⟨(0,0),(0,2),none⟩
def ua1b1 : Move := ⟨(0,0),(1,0),none⟩
def ua2a3 : Move := ⟨(0,1),(0,2),none⟩
def ua2a4 : Move := ⟨(0,1),(0,3),none⟩
def ua3a4 : Move := ⟨(0,2),(0,3),none⟩
def ua3b1 : Move := ⟨(0,2),(1,0),none⟩
def ua3b5 : Move := ⟨(0,2),(1,4),none⟩
def ua3c4 : Move := ⟨(0,2),(2,3),none⟩
def ua4a5 : Move := ⟨(0,3),(0,4),none⟩
def ua6b5 : Move := ⟨(0,5),(1,4),none⟩
def ua6b7 : Move := ⟨(0,5),(1,6),none⟩
def ua6c4 : Move := ⟨(0,5),(2,3),none⟩
def ua6d3 : Move := ⟨(0,5),(3,2),none⟩
def ua6e2 : Move := ⟨(0,5),(4,1),none⟩
def ua6f1 : Move := ⟨(0,5),(5,0),none⟩
def ua7a5 : Move := ⟨(0,6),(0,4),none⟩
def ub1a3 : Move := ⟨(1,0),(0,2),none⟩
def ub1c3 : Move := ⟨(1,0),(2,2),none⟩
def ub1d2 : Move := ⟨(1,0),(3,1),none⟩
def ub2b3 : Move := ⟨(1,1),(1,2),none⟩
def ub2b4 : Move := ⟨(1,1),(1,3),none⟩
def ub3b4 : Move := ⟨(1,2),(1,3),none⟩
def ub3c4 : Move := ⟨(1,2),(2,3),none⟩
def ub5a4 : Move := ⟨(1,4),(0,3),none⟩
def ub5a6 : Move := ⟨(1,4),(0,5),none⟩
def ub5c4 : Move := ⟨(1,4),(2,3),none⟩
def ub5c6 : Move := ⟨(1,4),(2,5),none⟩
def ub5d3 : Move := ⟨(1,4),(3,2),none⟩
def ub5e2 : Move := ⟨(1,4),(4,1),none⟩
def ub5f1 : Move := ⟨(1,4),(5,0),none⟩
def ub8c6 : Move := ⟨(1,7),(2,5),none⟩
def uc1a3 : Move := ⟨(2,0),(0,2),none⟩
def uc1b2 : Move := ⟨(2,0),(1,1),none⟩
def uc1d2 : Move := ⟨(2,0),(3,1),none⟩
def uc1e3 : Move := ⟨(2,0),(4,2),none⟩
def uc1f4 : Move := ⟨(2,0),(5,3),none⟩
def uc1g5 : Move := ⟨(2,0),(6,4),none⟩
def uc1h6 : Move := ⟨(2,0),(7,5),none⟩
def uc2c3 : Move := ⟨(2,1),(2,2),none⟩
def uc2c4 : Move := ⟨(2,1),(2,3),none⟩
def uc3a4 : Move := ⟨(2,2),(0,3),none⟩
def uc3b1 : Move := ⟨(2,2),(1,0),none⟩
def uc3b5 : Move := ⟨(2,2),(1,4),none⟩
def uc3c4 : Move := ⟨(2,2),(2,3),none⟩
def uc3d1 : Move := ⟨(2,2),(3,0),none⟩
def uc3d5 : Move := ⟨(2,2),(3,4),none⟩
def uc3e2 : Move := ⟨(2,2),(4,1),none⟩
def uc4a6 : Move := ⟨(2,3),(0,5),none⟩
def uc4b3 : Move := ⟨(2,3),(1,2),none⟩
def uc4b5 : Move := ⟨(2,3),(1,4),none⟩
def uc4d3 : Move := ⟨(2,3),(3,2),none⟩
def uc4d5 : Move := ⟨(2,3),(3,4),none⟩
def uc4e2 : Move := ⟨(2,3),(4,1),none⟩
def uc4e6 : Move := ⟨(2,3),(4,5),none⟩
def uc4f1 : Move := ⟨(2,3),(5,0),none⟩
def uc4f7 : Move := ⟨(2,3),(5,6),none⟩
def uc5b4 : Move := ⟨(2,4),(1,3),none⟩
def uc5c4 : Move := ⟨(2,4),(2,3),none⟩
def uc5d4 : Move := ⟨(2,4),(3,3),none⟩
def uc6b4 : Move := ⟨(2,5),(1,3),none⟩
def uc6e5 : Move := ⟨(2,5),(4,4),none⟩
def uc8b7 : Move := ⟨(2,7),(1,6),none⟩
def ud1e1 : Move := ⟨(3,0),(4,0),none⟩
def ud1e2 : Move := ⟨(3,0),(4,1),none⟩
def ud2d3 : Move := ⟨(3,1),(3,2),none⟩
def ud2d4 : Move := ⟨(3,1),(3,3),none⟩
def ud3a6 : Move := ⟨(3,2),(0,5),none⟩
def ud3b5 : Move := ⟨(3,2),(1,4),none⟩
def ud3c4 : Move := ⟨(3,2),(2,3),none⟩
def ud3d4 : Move := ⟨(3,2),(3,3),none⟩
def ud3e2 : Move := ⟨(3,2),(4,1),none⟩
def ud3f1 : Move := ⟨(3,2),(5,0),none⟩
def ud4c5 : Move := ⟨(3,3),(2,4),none⟩
def ud4d5 : Move := ⟨(3,3),(3,4),none⟩
def ud7c6 : Move := ⟨(3,6),(2,5),none⟩
def ud7d6 : Move := ⟨(3,6),(3,5),none⟩
def ue1d1 : Move := ⟨(4,0),(3,0),none⟩
def ue1d2 : Move := ⟨(4,0),(3,1),none⟩
def ue1e2 : Move := ⟨(4,0),(4,1),none⟩
def ue1f1 : Move := ⟨(4,0),(5,0),none⟩
def ue2a6 : Move := ⟨(4,1),(0,5),none⟩
def ue2b5 : Move := ⟨(4,1),(1,4),none⟩
def ue2c3 : Move := ⟨(4,1),(2,2),none⟩
def ue2c4 : Move := ⟨(4,1),(2,3),none⟩
def ue2d1 : Move := ⟨(4,1),(3,0),none⟩
def ue2d3 : Move := ⟨(4,1),(3,2),none⟩
def ue2d4 : Move := ⟨(4,1),(3,3),none⟩
def ue2e1 : Move := ⟨(4,1),(4,0),none⟩
def ue2e3 : Move := ⟨(4,1),(4,2),none⟩
def ue2f1 : Move := ⟨(4,1),(5,0),none⟩
def ue2f3 : Move := ⟨(4,1),(5,2),none⟩
def ue2f4 : Move := ⟨(4,1),(5,3),none⟩
def ue2g1 : Move := ⟨(4,1),(6,0),none⟩
def ue2g3 : Move := ⟨(4,1),(6,2),none⟩
def ue2g4 : Move := ⟨(4,1),(6,3),none⟩
def ue2h5 : Move := ⟨(4,1),(7,4),none⟩
def ue4e5 : Move := ⟨(4,3),(4,4),none⟩
def ue5e6 : Move := ⟨(4,4),(4,5),none⟩
def ue7f6 : Move := ⟨(4,6),(5,5),none⟩
def ue7f8 : Move := ⟨(4,6),(5,7),none⟩
def ue7g5 : Move := ⟨(4,6),(6,4),none⟩
def ue7h4 : Move := ⟨(4,6),(7,3),none⟩
def ue8f7 : Move := ⟨(4,7),(5,6),none⟩
def uf1a6 : Move := ⟨(5,0),(0,5),none⟩
def uf1b5 : Move := ⟨(5,0),(1,4),none⟩
def uf1c4 : Move := ⟨(5,0),(2,3),none⟩
def uf1d3 : Move := ⟨(5,0),(3,2),none⟩
def uf1e2 : Move := ⟨(5,0),(4,1),none⟩
def uf1g2 : Move := ⟨(5,0),(6,1),none⟩
def uf1h3 : Move := ⟨(5,0),(7,2),none⟩
def uf2f3 : Move := ⟨(5,1),(5,2),none⟩
def uf2f4 : Move := ⟨(5,1),(5,3),none⟩
def uf3d4 : Move := ⟨(5,2),(3,3),none⟩
def uf3e5 : Move := ⟨(5,2),(4,4),none⟩
def uf3g1 : Move := ⟨(5,2),(6,0),none⟩
def uf3g5 : Move := ⟨(5,2),(6,4),none⟩
def uf3h4 : Move := ⟨(5,2),(7,3),none⟩
def uf8d6 : Move := ⟨(5,7),(3,5),none⟩
def uf8e7 : Move := ⟨(5,7),(4,6),none⟩
def ug1e2 : Move := ⟨(6,0),(4,1),none⟩
def ug1f3 : Move := ⟨(6,0),(5,2),none⟩
def ug1h3 : Move := ⟨(6,0),(7,2),none⟩
def ug2g3 : Move := ⟨(6,1),(6,2),none⟩
def ug2g4 : Move := ⟨(6,1),(6,3),none⟩
def ug3g4 : Move := ⟨(6,2),(6,3),none⟩
def ug4g5 : Move := ⟨(6,3),(6,4),none⟩
def ug8f6 : Move := ⟨(6,7),(5,5),none⟩
def uh1g1 : Move := ⟨(7,0),(6,0),none⟩
def uh1h2 : Move := ⟨(7,0),(7,1),none⟩
def uh1h3 : Move := ⟨(7,0),(7,2),none⟩
def uh2h3 : Move := ⟨(7,1),(7,2),none⟩
def uh2h4 : Move := ⟨(7,1),(7,3),none⟩
def uh3f4 : Move := ⟨(7,2),(5,3),none⟩
def uh3g1 : Move := ⟨(7,2),(6,0),none⟩
def uh3g5 : Move := ⟨(7,2),(6,4),none⟩
def uh3h4 : Move := ⟨(7,2),(7,3),none⟩
def uh4h5 : Move := ⟨(7,3),(7,4),none⟩

def data0 : List Family := [
  ⟨⟨ua2a3,ua1a2,ug8f6⟩,[]⟩,
  ⟨⟨ua2a3,ue4e5,ue7h4⟩,[⟨ue4e5,ua2a3,ue7h4⟩]⟩,
  ⟨⟨ua2a4,ua1a3,ug8f6⟩,[]⟩,
  ⟨⟨ua2a4,ud2d4,ug8f6⟩,[⟨ud2d4,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ua1b1,ug8f6⟩,[]⟩,
  ⟨⟨ub1a3,ud2d3,ug8f6⟩,[⟨ud2d3,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uf1d3,ug8f6⟩,[⟨uf1d3,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ug2g4,ug8f6⟩,[⟨ug2g4,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uc3a4,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,ue4e5,ue7h4⟩,[⟨ue4e5,ub1c3,ue7h4⟩]⟩,
  ⟨⟨ub1c3,ug1e2,ug8f6⟩,[⟨ug1e2,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub2b3,ub1a3,uc4b3⟩,[]⟩,
  ⟨⟨ub2b3,ue1d1,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ug1f3,ue7f6⟩,[]⟩,
  ⟨⟨uc2c3,ud2d3,ug8f6⟩,[⟨ud2d3,uc2c3,ug8f6⟩]⟩,
  ⟨⟨uc2c3,uh2h4,ug8f6⟩,[⟨uh2h4,uc2c3,ug8f6⟩]⟩,
  ⟨⟨uc2c4,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,uc1d2,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ud2d4,ue1d2,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,uh2h4,ug8f6⟩,[⟨uh2h4,ud2d4,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ud2d3,ug8f6⟩,[⟨ud2d3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,uf2f3,ue7h4⟩,[]⟩,
  ⟨⟨ue1d1,uh2h4,ug8f6⟩,[⟨uh2h4,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ud2d4,ug8f6⟩,[⟨ud2d4,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ug1f3,ug8f6⟩,[⟨ug1f3,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue4e5,ue5e6,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,ua2a4,ug8f6⟩,[⟨ua2a4,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1a6,uc2c3,ug8f6⟩,[⟨uc2c3,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1a6,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ua2a3,ug8f6⟩,[⟨ua2a3,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1b5,uc2c4,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ug1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ua2a4,ug8f6⟩,[⟨ua2a4,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1c4,ud2d3,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ug1f3,ug8f6⟩,[⟨ug1f3,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨uf1d3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,ua2a3,ug8f6⟩,[⟨ua2a3,uf1e2,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ue1f1,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,ug1f3,ug8f6⟩,[⟨ug1f3,uf1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ug1e2,ue2f4,ug8f6⟩,[⟨ug1h3,uh3f4,ug8f6⟩]⟩,
  ⟨⟨ug1e2,uh2h3,ug8f6⟩,[⟨uh2h3,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1f3,ud2d3,ug8f6⟩,[⟨ud2d3,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1f3,uh1g1,ug8f6⟩,[]⟩,
  ⟨⟨ug1h3,uc2c4,ug8f6⟩,[⟨uc2c4,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,uh1g1,ug8f6⟩,[]⟩,
  ⟨⟨ug2g3,uh2h3,ub8c6⟩,[⟨uh2h3,ug2g3,ue7f8⟩]⟩,
  ⟨⟨ug2g4,ug4g5,ue7g5⟩,[]⟩,
  ⟨⟨uh2h3,uh3h4,ug8f6⟩,[]⟩,
  ⟨⟨uh2h4,uh4h5,ug8f6⟩,[]⟩]
def data1 : List Family := [
  ⟨⟨ua2a3,ua3a4,ug8f6⟩,[]⟩,
  ⟨⟨ua2a3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ua2a4,ua4a5,ug8f6⟩,[]⟩,
  ⟨⟨ua2a4,ue4e5,ue7h4⟩,[⟨ue4e5,ua2a4,ue7h4⟩]⟩,
  ⟨⟨ub1a3,ua3b1,ug8f6⟩,[⟨ub1c3,uc3b1,ug8f6⟩,⟨ue1d1,ud1e1,ug8f6⟩,⟨ue1e2,ue2e1,ug8f6⟩,⟨uf1a6,ua6f1,ug8f6⟩,⟨uf1b5,ub5f1,ug8f6⟩,⟨uf1c4,uc4f1,ug8f6⟩,⟨uf1d3,ud3f1,ug8f6⟩,⟨uf1e2,ue2f1,ug8f6⟩,⟨ug1e2,ue2g1,ug8f6⟩,⟨ug1f3,uf3g1,ug8f6⟩,⟨ug1h3,uh3g1,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ud2d4,ug8f6⟩,[⟨ud2d4,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uf1e2,ug8f6⟩,[⟨uf1e2,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uh2h3,ug8f6⟩,[⟨uh2h3,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uc3d1,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,uf1a6,ug8f6⟩,[⟨uf1a6,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ug1f3,ug8f6⟩,[⟨ug1f3,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub2b3,ub1c3,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ue1e2,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ug1h3,ud7d6⟩,[]⟩,
  ⟨⟨uc2c3,ud2d4,ug8f6⟩,[⟨ud2d4,uc2c3,ug8f6⟩]⟩,
  ⟨⟨uc2c4,ub1c3,ug8f6⟩,[]⟩,
  ⟨⟨uc2c4,ug2g3,ue7f8⟩,[⟨ug2g3,uc2c4,ub8c6⟩]⟩,
  ⟨⟨ud2d3,uc1e3,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,uc1d2,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,ue4e5,uc5d4⟩,[⟨ue4e5,ud2d4,uc5d4⟩]⟩,
  ⟨⟨ue1d1,ua2a3,ug8f6⟩,[⟨ua2a3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ud2d4,ug8f6⟩,[⟨ud2d4,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,uf2f4,ue7h4⟩,[]⟩,
  ⟨⟨ue1e2,ua2a3,ug8f6⟩,[⟨ua2a3,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ue2d1,ug8f6⟩,[]⟩,
  ⟨⟨ue1e2,ug1h3,ug8f6⟩,[⟨ug1h3,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue4e5,uf2f3,ue7h4⟩,[]⟩,
  ⟨⟨uf1a6,ua6b5,ug8f6⟩,[⟨uf1c4,uc4b5,ug8f6⟩,⟨uf1d3,ud3b5,ug8f6⟩,⟨uf1e2,ue2b5,ug8f6⟩]⟩,
  ⟨⟨uf1a6,uc2c4,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,ug1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ua2a4,ug8f6⟩,[⟨ua2a4,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ud2d3,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ug1f3,ug8f6⟩,[⟨ug1f3,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1c4,ub2b3,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ud2d4,ug8f6⟩,[⟨ud2d4,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1c4,ug1h3,ug8f6⟩,[⟨ug1h3,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uf1d3,ug1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,ua2a4,ug8f6⟩,[⟨ua2a4,uf1e2,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ue2d1,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,ug1h3,ug8f6⟩,[⟨ug1h3,uf1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ug1e2,ue2g3,ug8f6⟩,[]⟩,
  ⟨⟨ug1e2,uh2h4,ug8f6⟩,[⟨uh2h4,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1f3,ud2d4,ug8f6⟩,[⟨ud2d4,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1f3,uh2h3,ug8f6⟩,[⟨uh2h3,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,ud2d3,ug8f6⟩,[⟨ud2d3,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug2g3,ub2b3,uf8d6⟩,[]⟩,
  ⟨⟨ug2g3,uh2h4,ub8c6⟩,[⟨uh2h4,ug2g3,ue7f8⟩]⟩,
  ⟨⟨ug2g4,uh2h3,ug8f6⟩,[⟨uh2h3,ug2g4,ug8f6⟩]⟩,
  ⟨⟨uh2h4,ub2b3,uc5c4⟩,[⟨ub2b3,uh2h4,ub8c6⟩]⟩]
def data2 : List Family := [
  ⟨⟨ua2a3,ub2b3,uc5c4⟩,[⟨ub2b3,ua2a3,ub8c6⟩]⟩,
  ⟨⟨ua2a3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ua2a4,ub1a3,ug8f6⟩,[]⟩,
  ⟨⟨ua2a4,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ub1a3,ua3b5,ug8f6⟩,[⟨ub1c3,uc3b5,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ue1d1,ug8f6⟩,[⟨ue1d1,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ub1a3,uh2h4,ug8f6⟩,[⟨uh2h4,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uc3d5,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,uf1b5,ug8f6⟩,[⟨uf1b5,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ug1h3,ug8f6⟩,[⟨ug1h3,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub2b3,ub3b4,ug8f6⟩,[]⟩,
  ⟨⟨ub2b3,uf1c4,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ug2g3,ue7f6⟩,[]⟩,
  ⟨⟨uc2c3,ue4e5,ue7h4⟩,[⟨ue4e5,uc2c3,ue7h4⟩]⟩,
  ⟨⟨uc2c4,ub2b3,ug8f6⟩,[]⟩,
  ⟨⟨uc2c4,ug2g4,ug8f6⟩,[⟨ug2g4,uc2c4,ug8f6⟩]⟩,
  ⟨⟨ud2d3,uc1f4,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,ug2g3,ue7f8⟩,[⟨ug2g3,ud2d3,ub8c6⟩]⟩,
  ⟨⟨ud2d4,uc1e3,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,uf1d3,ug8f6⟩,[]⟩,
  ⟨⟨ue1d1,ua2a4,ug8f6⟩,[⟨ua2a4,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ue4e5,ue7h4⟩,[⟨ue4e5,ue1d1,ue7h4⟩]⟩,
  ⟨⟨ue1d1,ug1e2,ug8f6⟩,[⟨ug1e2,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ua2a4,ug8f6⟩,[⟨ua2a4,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ue2d3,ug8f6⟩,[]⟩,
  ⟨⟨ue1e2,ug2g3,ue7f8⟩,[⟨ug2g3,ue1e2,ub8c6⟩]⟩,
  ⟨⟨ue4e5,uf2f4,ue7h4⟩,[]⟩,
  ⟨⟨uf1a6,ua6b7,uc8b7⟩,[]⟩,
  ⟨⟨uf1a6,ud2d3,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,ug1f3,ug8f6⟩,[⟨ug1f3,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ub2b3,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ud2d4,ug8f6⟩,[⟨ud2d4,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ug1h3,ug8f6⟩,[⟨ug1h3,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1c4,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uf1c4,ue1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ug2g3,ue7f8⟩,[⟨ug2g3,uf1c4,ub8c6⟩]⟩,
  ⟨⟨uf1d3,uc2c3,ug8f6⟩,[⟨uc2c3,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ug1f3,ug8f6⟩,[⟨ug1f3,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨uf1e2,ue2f3,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,ug2g3,ue7f8⟩,[⟨ug2g3,uf1e2,ub8c6⟩]⟩,
  ⟨⟨ug1e2,uc2c3,ug8f6⟩,[⟨uc2c3,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ue4e5,ue7h4⟩,[⟨ue4e5,ug1e2,ue7h4⟩]⟩,
  ⟨⟨ug1f3,ua2a3,ug8f6⟩,[⟨ua2a3,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1f3,ue4e5,ua7a5⟩,[⟨ue4e5,ug1f3,ua7a5⟩]⟩,
  ⟨⟨ug1f3,uh2h4,ug8f6⟩,[⟨uh2h4,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,ud2d4,ug8f6⟩,[⟨ud2d4,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug2g3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ug2g4,ub2b3,ud7d6⟩,[]⟩,
  ⟨⟨ug2g4,uh2h4,ug8f6⟩,[⟨uh2h4,ug2g4,ug8f6⟩]⟩,
  ⟨⟨uh2h4,ub2b4,uc5b4⟩,[]⟩]
def data3 : List Family := [
  ⟨⟨ua2a3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ua2a3,ug2g3,ue7f8⟩,[⟨ug2g3,ua2a3,ub8c6⟩]⟩,
  ⟨⟨ua2a4,ub2b3,ue7h4⟩,[]⟩,
  ⟨⟨ua2a4,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ub1a3,ua3c4,ug8f6⟩,[]⟩,
  ⟨⟨ub1a3,ue1e2,ug8f6⟩,[⟨ue1e2,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,ua1b1,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,uc3e2,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,uf1c4,ug8f6⟩,[⟨uf1c4,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ug2g3,ue7f8⟩,[⟨ug2g3,ub1c3,ub8c6⟩]⟩,
  ⟨⟨ub2b3,ub3c4,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,uf1d3,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ug2g4,ue7f6⟩,[]⟩,
  ⟨⟨uc2c3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uc2c4,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uc2c4,uh2h3,ug8f6⟩,[⟨uh2h3,uc2c4,ug8f6⟩]⟩,
  ⟨⟨ud2d3,uc1g5,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,ug2g4,ug8f6⟩,[⟨ug2g4,ud2d3,ug8f6⟩]⟩,
  ⟨⟨ud2d4,uc1f4,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ue1d1,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ue1d1,uf1a6,ug8f6⟩,[⟨uf1a6,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ug1f3,ug8f6⟩,[⟨ug1f3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ue1e2,ue2e3,ug8f6⟩,[]⟩,
  ⟨⟨ue1e2,ug2g4,ug8f6⟩,[⟨ug2g4,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue4e5,ug2g3,ue7f8⟩,[⟨ug2g3,ue4e5,ub8c6⟩]⟩,
  ⟨⟨uf1a6,ua6c4,ug8f6⟩,[⟨uf1b5,ub5c4,ug8f6⟩,⟨uf1d3,ud3c4,ug8f6⟩,⟨uf1e2,ue2c4,ug8f6⟩]⟩,
  ⟨⟨uf1a6,ud2d4,ug8f6⟩,[⟨ud2d4,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1a6,ug1h3,ug8f6⟩,[⟨ug1h3,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uf1b5,ue1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ug2g3,ue7f8⟩,[⟨ug2g3,uf1b5,ub8c6⟩]⟩,
  ⟨⟨uf1c4,uc2c3,ug8f6⟩,[⟨uc2c3,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1c4,ue1f1,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ug2g4,ug8f6⟩,[⟨ug2g4,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1d3,uc2c4,ug8f6⟩,[⟨uc2c4,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ug1h3,ug8f6⟩,[⟨ug1h3,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uf1e2,ue2g4,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,ug2g4,ug8f6⟩,[⟨ug2g4,uf1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,uc2c4,ug8f6⟩,[⟨uc2c4,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ug1f3,ua2a4,ug8f6⟩,[⟨ua2a4,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1f3,uf3e5,ug8f6⟩,[]⟩,
  ⟨⟨ug1h3,ua2a3,ug8f6⟩,[⟨ua2a3,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,ue4e5,ud7d6⟩,[⟨ue4e5,ug1h3,ud7d6⟩]⟩,
  ⟨⟨ug2g3,uf1g2,ug8f6⟩,[]⟩,
  ⟨⟨ug2g4,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uh2h3,ub2b3,ud7d6⟩,[]⟩,
  ⟨⟨uh2h4,uf2f3,ug8f6⟩,[]⟩]
def data4 : List Family := [
  ⟨⟨ua2a3,uc2c3,ug8f6⟩,[⟨uc2c3,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a3,ug2g4,ug8f6⟩,[⟨ug2g4,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a4,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ua2a4,ug2g3,ue7f8⟩,[⟨ug2g3,ua2a4,ub8c6⟩]⟩,
  ⟨⟨ub1a3,ub2b3,ue7h4⟩,[]⟩,
  ⟨⟨ub1a3,ue4e5,ue7h4⟩,[⟨ue4e5,ub1a3,ue7h4⟩]⟩,
  ⟨⟨ub1a3,ug1e2,ug8f6⟩,[⟨ug1e2,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ua2a3,ug8f6⟩,[⟨ua2a3,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ud2d3,ug8f6⟩,[⟨ud2d3,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uf1d3,ug8f6⟩,[⟨uf1d3,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ug2g4,ug8f6⟩,[⟨ug2g4,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub2b3,uc1a3,uc4b3⟩,[]⟩,
  ⟨⟨ub2b3,uf1e2,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,uh2h3,ue7f6⟩,[]⟩,
  ⟨⟨uc2c3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uc2c4,ud2d3,ug8f6⟩,[⟨ud2d3,uc2c4,ug8f6⟩]⟩,
  ⟨⟨uc2c4,uh2h4,ug8f6⟩,[⟨uh2h4,uc2c4,ug8f6⟩]⟩,
  ⟨⟨ud2d3,uc1h6,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,uh2h3,ug8f6⟩,[⟨uh2h3,ud2d3,ug8f6⟩]⟩,
  ⟨⟨ud2d4,uc1g5,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ue1d1,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ue1d1,uf1b5,ug8f6⟩,[⟨uf1b5,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ug1h3,ug8f6⟩,[⟨ug1h3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ue1e2,ue2f3,ug8f6⟩,[]⟩,
  ⟨⟨ue1e2,uh2h3,ug8f6⟩,[⟨uh2h3,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue4e5,ug2g4,uc6e5⟩,[⟨ug2g4,ue4e5,uc6e5⟩]⟩,
  ⟨⟨uf1a6,ua6d3,ug8f6⟩,[⟨uf1b5,ub5d3,ug8f6⟩,⟨uf1c4,uc4d3,ug8f6⟩,⟨uf1e2,ue2d3,ug8f6⟩]⟩,
  ⟨⟨uf1a6,ue1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,ug2g3,ue7f8⟩,[⟨ug2g3,uf1a6,ub8c6⟩]⟩,
  ⟨⟨uf1b5,ub5a4,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ue1f1,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,ug2g4,ug8f6⟩,[⟨ug2g4,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1c4,uc4b3,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ue4e5,ue7h4⟩,[⟨ue4e5,uf1c4,ue7h4⟩]⟩,
  ⟨⟨uf1c4,uh2h3,ug8f6⟩,[⟨uh2h3,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ue1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1d3,ug2g3,ue7f8⟩,[⟨ug2g3,uf1d3,ub8c6⟩]⟩,
  ⟨⟨uf1e2,uc2c3,ug8f6⟩,[⟨uc2c3,uf1e2,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ue2h5,ug8f6⟩,[]⟩,
  ⟨⟨uf1e2,uh2h3,ug8f6⟩,[⟨uh2h3,uf1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ud2d3,ug8f6⟩,[⟨ud2d3,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ug1f3,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ug1f3,uf3g5,ug8f6⟩,[⟨ug1h3,uh3g5,ug8f6⟩]⟩,
  ⟨⟨ug1h3,ua2a4,ug8f6⟩,[⟨ua2a4,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ug2g3,uf1h3,ug8f6⟩,[]⟩,
  ⟨⟨ug2g4,uf1g2,ug8f6⟩,[]⟩,
  ⟨⟨uh2h3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uh2h4,uf2f4,ug8f6⟩,[]⟩]
def data5 : List Family := [
  ⟨⟨ua2a3,uc2c4,ug8f6⟩,[⟨uc2c4,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a3,uh2h3,ug8f6⟩,[⟨uh2h3,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a4,uc2c3,ug8f6⟩,[⟨uc2c3,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ua2a4,ug2g4,ug8f6⟩,[⟨ug2g4,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ub1a3,uf1a6,ug8f6⟩,[⟨uf1a6,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ug1f3,ug8f6⟩,[⟨ug1f3,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ua2a4,ug8f6⟩,[⟨ua2a4,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ud2d4,ug8f6⟩,[⟨ud2d4,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uf1e2,ug8f6⟩,[⟨uf1e2,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uh2h3,ug8f6⟩,[⟨uh2h3,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub2b3,uc1b2,uc4b3⟩,[]⟩,
  ⟨⟨ub2b3,uf2f3,uc4b3⟩,[]⟩,
  ⟨⟨uc2c3,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨uc2c3,ug2g3,ue7f8⟩,[⟨ug2g3,uc2c3,ub8c6⟩]⟩,
  ⟨⟨uc2c4,ud2d4,ug8f6⟩,[⟨ud2d4,uc2c4,ug8f6⟩]⟩,
  ⟨⟨ud2d3,ub1d2,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,ud3d4,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,uh2h4,ug8f6⟩,[⟨uh2h4,ud2d3,ug8f6⟩]⟩,
  ⟨⟨ud2d4,uc1h6,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,ug2g3,ue7f8⟩,[⟨ug2g3,ud2d4,ub8c6⟩]⟩,
  ⟨⟨ue1d1,uc2c3,ug8f6⟩,[⟨uc2c3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,uf1c4,ug8f6⟩,[⟨uf1c4,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ug2g3,ue7f8⟩,[⟨ug2g3,ue1d1,ub8c6⟩]⟩,
  ⟨⟨ue1e2,uc2c3,ug8f6⟩,[⟨uc2c3,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ue4e5,ue7h4⟩,[⟨ue4e5,ue1e2,ue7h4⟩]⟩,
  ⟨⟨ue1e2,uh2h4,ug8f6⟩,[⟨uh2h4,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue4e5,uh2h3,ue7h4⟩,[⟨uh2h3,ue4e5,ue7h4⟩]⟩,
  ⟨⟨uf1a6,ua6e2,ug8f6⟩,[⟨uf1b5,ub5e2,ug8f6⟩,⟨uf1c4,uc4e2,ug8f6⟩,⟨uf1d3,ud3e2,ug8f6⟩]⟩,
  ⟨⟨uf1a6,ue1f1,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,ug2g4,ug8f6⟩,[⟨ug2g4,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ub5a6,ug8f6⟩,[⟨uf1c4,uc4a6,ug8f6⟩,⟨uf1d3,ud3a6,ug8f6⟩,⟨uf1e2,ue2a6,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ue4e5,uc6b4⟩,[⟨ue4e5,uf1b5,uc6b4⟩]⟩,
  ⟨⟨uf1b5,uh2h3,ug8f6⟩,[⟨uh2h3,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1c4,uc4d5,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,uh2h4,ug8f6⟩,[⟨uh2h4,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ue1f1,ug8f6⟩,[]⟩,
  ⟨⟨uf1d3,ug2g4,ug8f6⟩,[⟨ug2g4,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1e2,uc2c4,ug8f6⟩,[⟨uc2c4,uf1e2,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ue4e5,ue7h4⟩,[⟨ue4e5,uf1e2,ue7h4⟩]⟩,
  ⟨⟨uf1e2,uh2h4,ug8f6⟩,[⟨uh2h4,uf1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ud2d4,ug8f6⟩,[⟨ud2d4,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ug2g3,ue7f8⟩,[⟨ug2g3,ug1e2,ub8c6⟩]⟩,
  ⟨⟨ug1f3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ug1f3,uf3h4,ug8f6⟩,[]⟩,
  ⟨⟨ug1h3,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ug1h3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ug2g3,uf2f3,uf8e7⟩,[]⟩,
  ⟨⟨ug2g4,uf1h3,ug8f6⟩,[]⟩,
  ⟨⟨uh2h3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uh2h4,ug1h3,ug8f6⟩,[]⟩]
def data6 : List Family := [
  ⟨⟨ua2a3,ud2d3,ug8f6⟩,[⟨ud2d3,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a3,uh2h4,ug8f6⟩,[⟨uh2h4,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a4,uc2c4,ug8f6⟩,[⟨uc2c4,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ua2a4,uh2h3,ug8f6⟩,[⟨uh2h3,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uc2c3,ug8f6⟩,[⟨uc2c3,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uf1b5,ug8f6⟩,[⟨uf1b5,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ug1h3,ug8f6⟩,[⟨ug1h3,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ub1c3,ue1d1,ug8f6⟩,[⟨ue1d1,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ub1c3,uh2h4,ug8f6⟩,[⟨uh2h4,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub2b3,uc2c3,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,uf2f4,uc4b3⟩,[]⟩,
  ⟨⟨uc2c3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uc2c3,ug2g4,ug8f6⟩,[⟨ug2g4,uc2c3,ug8f6⟩]⟩,
  ⟨⟨uc2c4,ue4e5,uc6e5⟩,[⟨ue4e5,uc2c4,uc6e5⟩]⟩,
  ⟨⟨ud2d3,ub2b3,ue7f6⟩,[]⟩,
  ⟨⟨ud2d3,ue1d2,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,ub1d2,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,ud4c5,ug8f6⟩,[]⟩,
  ⟨⟨ud2d4,ug2g4,ug8f6⟩,[⟨ug2g4,ud2d4,ug8f6⟩]⟩,
  ⟨⟨ue1d1,uc2c4,ug8f6⟩,[⟨uc2c4,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,uf1d3,ug8f6⟩,[⟨uf1d3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ug2g4,ug8f6⟩,[⟨ug2g4,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1e2,uc2c4,ug8f6⟩,[⟨uc2c4,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue1e2,uf2f3,ue7h4⟩,[]⟩,
  ⟨⟨ue4e5,ub2b3,uc5c4⟩,[⟨ub2b3,ue4e5,ub8c6⟩]⟩,
  ⟨⟨ue4e5,uh2h4,ua7a5⟩,[⟨uh2h4,ue4e5,ua7a5⟩]⟩,
  ⟨⟨uf1a6,ub2b3,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,ue4e5,ug8f6⟩,[⟨ue4e5,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1a6,uh2h3,ug8f6⟩,[⟨uh2h3,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1b5,ub5c6,ud7c6⟩,[]⟩,
  ⟨⟨uf1b5,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uf1b5,uh2h4,ug8f6⟩,[⟨uh2h4,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1c4,uc4e6,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uf1d3,ua2a3,ug8f6⟩,[⟨ua2a3,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1d3,ue4e5,ue7h4⟩,[⟨ue4e5,uf1d3,ue7h4⟩]⟩,
  ⟨⟨uf1d3,uh2h3,ug8f6⟩,[⟨uh2h3,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ud2d3,ug8f6⟩,[⟨ud2d3,uf1e2,ug8f6⟩]⟩,
  ⟨⟨uf1e2,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ug1e2,ua2a3,ug8f6⟩,[⟨ua2a3,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ue2c3,ug8f6⟩,[]⟩,
  ⟨⟨ug1e2,ug2g4,ug8f6⟩,[⟨ug2g4,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1f3,uc2c3,ug8f6⟩,[⟨uc2c3,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1f3,ug2g3,ue7f8⟩,[⟨ug2g3,ug1f3,ub8c6⟩]⟩,
  ⟨⟨ug1h3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ug1h3,ug2g3,ue7f8⟩,[⟨ug2g3,ug1h3,ub8c6⟩]⟩,
  ⟨⟨ug2g3,uf2f4,uf8e7⟩,[]⟩,
  ⟨⟨ug2g4,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uh2h3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uh2h4,uh1h2,ug8f6⟩,[]⟩]
def data7 : List Family := [
  ⟨⟨ua2a3,ud2d4,ug8f6⟩,[⟨ud2d4,ua2a3,ug8f6⟩]⟩,
  ⟨⟨ua2a4,ua1a2,ug8f6⟩,[]⟩,
  ⟨⟨ua2a4,ud2d3,ug8f6⟩,[⟨ud2d3,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ua2a4,uh2h4,ug8f6⟩,[⟨uh2h4,ua2a4,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uc2c4,ug8f6⟩,[⟨uc2c4,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,uf1c4,ug8f6⟩,[⟨uf1c4,ub1a3,ug8f6⟩]⟩,
  ⟨⟨ub1a3,ug2g3,ue7f8⟩,[⟨ug2g3,ub1a3,ub8c6⟩]⟩,
  ⟨⟨ub1c3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ub1c3,ue1e2,ug8f6⟩,[⟨ue1e2,ub1c3,ug8f6⟩]⟩,
  ⟨⟨ub1c3,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ub2b3,ua2a4,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ud2d3,ue7f6⟩,[]⟩,
  ⟨⟨ub2b3,ug1e2,ue7f6⟩,[]⟩,
  ⟨⟨uc2c3,uc3c4,ug8f6⟩,[]⟩,
  ⟨⟨uc2c3,uh2h3,ug8f6⟩,[⟨uh2h3,uc2c3,ug8f6⟩]⟩,
  ⟨⟨uc2c4,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨ud2d3,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨ud2d3,ue4e5,uc6e5⟩,[⟨ue4e5,ud2d3,uc6e5⟩]⟩,
  ⟨⟨ud2d4,ub2b3,uc5c4⟩,[⟨ub2b3,ud2d4,ub8c6⟩]⟩,
  ⟨⟨ud2d4,ud4d5,uc6b4⟩,[]⟩,
  ⟨⟨ud2d4,uh2h3,ug8f6⟩,[⟨uh2h3,ud2d4,ug8f6⟩]⟩,
  ⟨⟨ue1d1,ud1e2,ug8f6⟩,[]⟩,
  ⟨⟨ue1d1,uf1e2,ug8f6⟩,[⟨uf1e2,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1d1,uh2h3,ug8f6⟩,[⟨uh2h3,ue1d1,ug8f6⟩]⟩,
  ⟨⟨ue1e2,ud2d3,ug8f6⟩,[⟨ud2d3,ue1e2,ug8f6⟩]⟩,
  ⟨⟨ue1e2,uf2f4,ue7h4⟩,[]⟩,
  ⟨⟨ue4e5,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uf1a6,ua2a3,ug8f6⟩,[⟨ua2a3,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1a6,ub2b4,uc5b4⟩,[]⟩,
  ⟨⟨uf1a6,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uf1a6,uh2h4,ug8f6⟩,[⟨uh2h4,uf1a6,ug8f6⟩]⟩,
  ⟨⟨uf1b5,uc2c3,ug8f6⟩,[⟨uc2c3,uf1b5,ug8f6⟩]⟩,
  ⟨⟨uf1b5,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uf1c4,ua2a3,ug8f6⟩,[⟨ua2a3,uf1c4,ug8f6⟩]⟩,
  ⟨⟨uf1c4,uc4f7,ue8f7⟩,[]⟩,
  ⟨⟨uf1c4,ug1e2,ug8f6⟩,[]⟩,
  ⟨⟨uf1d3,ua2a4,ug8f6⟩,[⟨ua2a4,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1d3,uf2f3,ug8f6⟩,[]⟩,
  ⟨⟨uf1d3,uh2h4,ug8f6⟩,[⟨uh2h4,uf1d3,ug8f6⟩]⟩,
  ⟨⟨uf1e2,ud2d4,ug8f6⟩,[⟨ud2d4,uf1e2,ug8f6⟩]⟩,
  ⟨⟨uf1e2,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨ug1e2,ua2a4,ug8f6⟩,[⟨ua2a4,ug1e2,ug8f6⟩]⟩,
  ⟨⟨ug1e2,ue2d4,ug8f6⟩,[⟨ug1f3,uf3d4,ug8f6⟩]⟩,
  ⟨⟨ug1e2,uh1g1,ug8f6⟩,[]⟩,
  ⟨⟨ug1f3,uc2c4,ug8f6⟩,[⟨uc2c4,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1f3,ug2g4,ug8f6⟩,[⟨ug2g4,ug1f3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,uc2c3,ug8f6⟩,[⟨uc2c3,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug1h3,ug2g4,ug8f6⟩,[⟨ug2g4,ug1h3,ug8f6⟩]⟩,
  ⟨⟨ug2g3,ug3g4,ug8f6⟩,[]⟩,
  ⟨⟨ug2g4,uf2f4,ug8f6⟩,[]⟩,
  ⟨⟨uh2h3,uh1h2,ug8f6⟩,[]⟩,
  ⟨⟨uh2h4,uh1h3,ug8f6⟩,[]⟩]
def families := data0 ++ data1 ++ data2 ++ data3 ++ data4 ++ data5 ++ data6 ++ data7
end ChessJoin.B417
