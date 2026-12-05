import ChessMasterCornerCache
import ChessMasterTabGame

namespace ChessMasterTabResult
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterTab ChessMasterCornerCache ChessRestart
def boards : List Position := [ChessMasterTab.p145, ChessMasterTab.p146, ChessMasterTab.p147, ChessMasterTab.p148, ChessMasterTab.p149, ChessMasterTab.p150, ChessMasterTab.p151, ChessMasterTab.p152, ChessMasterTab.p153, ChessMasterTab.p154, ChessMasterTab.p155, ChessMasterTab.p156, ChessMasterTab.p157, ChessMasterTab.p158, ChessMasterTab.p159, ChessMasterTab.p160, ChessMasterTab.p161, ChessMasterTab.p162, ChessMasterTab.p163, ChessMasterTab.p164, ChessMasterTab.p165, ChessMasterTab.p166, ChessMasterTab.p167, ChessMasterTab.p168, ChessMasterTab.p169, ChessMasterTab.p170, ChessMasterTab.p171, ChessMasterTab.p172, ChessMasterTab.p173, ChessMasterTab.p174, ChessMasterTab.p175, ChessMasterTab.p176, ChessMasterTab.p177, ChessMasterTab.p178, ChessMasterTab.p179, ChessMasterTab.p180, ChessMasterTab.p181, ChessMasterTab.p182, ChessMasterTab.p183, ChessMasterTab.p184, ChessMasterTab.p185, ChessMasterTab.p186, ChessMasterTab.p187, ChessMasterTab.p188, ChessMasterTab.p189, ChessMasterTab.p190, ChessMasterTab.p191, ChessMasterTab.p192, ChessMasterTab.p193, ChessMasterTab.p194, ChessMasterTab.p195, ChessMasterTab.p196, ChessMasterTab.p197, ChessMasterTab.p198, ChessMasterTab.p199, ChessMasterTab.p200, ChessMasterTab.p201, ChessMasterTab.p202, ChessMasterTab.p203, ChessMasterTab.p204, ChessMasterTab.p205, ChessMasterTab.p206, ChessMasterTab.p207, ChessMasterTab.p208, ChessMasterTab.p209, ChessMasterTab.p210, ChessMasterTab.p211, ChessMasterTab.p212, ChessMasterTab.p213, ChessMasterTab.p214, ChessMasterTab.p215, ChessMasterTab.p216, ChessMasterTab.p217, ChessMasterTab.p218, ChessMasterTab.p219, ChessMasterTab.p220, ChessMasterTab.p221, ChessMasterTab.p222, ChessMasterTab.p223]
theorem allClassified : boards.all hit = true := by decide +kernel
theorem count : boards.length = 79 := rfl

theorem result_from_board {g : Game} (mem : g.pos ∈ boards) : Safe .white g ∧ Safe .black g :=
  ChessMasterCornerCache.nonloss (List.all_eq_true.mp allClassified _ mem)
theorem draw73 : Safe .white g145 ∧ Safe .black g145 :=
  result_from_board (by simp [boards,g145])
#print axioms draw73
end ChessMasterTabResult
