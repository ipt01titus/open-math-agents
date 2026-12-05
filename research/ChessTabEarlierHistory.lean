import ChessTabCyclicResult
namespace ChessTabEarlierHistory
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessMasterTab ChessRestart
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
def g139 : Game := ⟨p139,7,[p138, p137, p136, p135, p134, p133, p132, p131, p130, p129, p128, p127, p126, p125, p124, p123, p122, p121, p120, p119, p118, p117, p116, p115, p114, p113, p112, p111, p110, p109, p108, p107, p106, p105, p104, p103, p102, p101, p100, p99, p98, p97, p96, p95, p94, p93, p92, p91, p90, p89, p88, p87, p86, p85, p84, p83, p82, p81, p80, p79, p78, p77, p76, p75, p74, p73, p72, p71, p70, p69, p68, p67, p66, p65, p64, p63, p62, p61, p60, p59, p58, p57, p56, p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
def g140 : Game := ⟨p140,0,[p139, p138, p137, p136, p135, p134, p133, p132, p131, p130, p129, p128, p127, p126, p125, p124, p123, p122, p121, p120, p119, p118, p117, p116, p115, p114, p113, p112, p111, p110, p109, p108, p107, p106, p105, p104, p103, p102, p101, p100, p99, p98, p97, p96, p95, p94, p93, p92, p91, p90, p89, p88, p87, p86, p85, p84, p83, p82, p81, p80, p79, p78, p77, p76, p75, p74, p73, p72, p71, p70, p69, p68, p67, p66, p65, p64, p63, p62, p61, p60, p59, p58, p57, p56, p55, p54, p53, p52, p51, p50, p49, p48, p47, p46, p45, p44, p43, p42, p41, p40, p39, p38, p37, p36, p35, p34, p33, p32, p31, p30, p29, p28, p27, p26, p25, p24, p23, p22, p21, p20, p19, p18, p17, p16, p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]⟩
private def plies139 : List Ply := [⟨⟨(2,2),(1,3),none⟩,p133,1,(0,0),(0,1)⟩, ⟨⟨(3,4),(2,5),none⟩,p134,2,(0,0),(5,2)⟩, ⟨⟨(1,3),(2,3),none⟩,p135,3,(0,0),(5,2)⟩, ⟨⟨(2,5),(1,6),none⟩,p136,4,(0,0),(5,2)⟩, ⟨⟨(2,3),(1,4),none⟩,p137,5,(0,0),(5,2)⟩, ⟨⟨(1,6),(0,7),none⟩,p138,6,(0,0),(5,2)⟩, ⟨⟨(1,4),(2,5),none⟩,p139,7,(0,0),(5,2)⟩]
private theorem replay139 (can : CanMate p139) : CanMate p132 ∧ ChessPawnRoomLine.Played g132 7 g139 := replay (g := g132) (ss := plies139) (by decide +kernel) can
private def plies140 : List Ply := [⟨⟨(5,4),(7,3),none⟩,p140,0,(0,0),(5,2)⟩]
private theorem replay140 (can : CanMate p140) : CanMate p139 ∧ ChessPawnRoomLine.Played g139 1 g140 := replay (g := g139) (ss := plies140) (by decide +kernel) can
private def plies144 : List Ply := [⟨⟨(5,1),(7,3),none⟩,p141,0,(0,0),(7,3)⟩, ⟨⟨(5,2),(5,1),none⟩,p142,0,(0,0),(7,3)⟩, ⟨⟨(7,3),(5,1),none⟩,p143,0,(0,0),(5,1)⟩, ⟨⟨(7,4),(7,3),none⟩,p144,0,(0,0),(2,5)⟩]
private theorem replay144 (can : CanMate p144) : CanMate p140 ∧ ChessPawnRoomLine.Played g140 4 g144 := replay (g := g140) (ss := plies144) (by decide +kernel) can
theorem reached139 : ChessPawnRoomLine.Played initial 139 g139 := ChessGuardedLine.joinPlay reached132 (replay139 (replay140 (replay144 can144).1).1).2
theorem reached140 : ChessPawnRoomLine.Played initial 140 g140 := ChessGuardedLine.joinPlay reached139 (replay140 (replay144 can144).1).2
theorem blackBeforeCapture : Safe .black g139 := ChessCornerSpareCache.black139 rfl
theorem drawBeforeMove71 : Safe .white g140 ∧ Safe .black g140 := ChessTabCyclic.both (by simp [g140])
def boards := [p140,p141,p142,p143,p144] ++ ChessMasterTabResult.boards
theorem length : boards.length = 84 := rfl
theorem wholeInterval {g : Game} (mem : g.pos ∈ boards) : Safe .white g ∧ Safe .black g := by
  rcases List.mem_append.mp mem with early | late
  · exact ChessTabCyclic.both early
  · exact ChessMasterTabResult.result_from_board late
#print axioms reached140
#print axioms drawBeforeMove71
#print axioms wholeInterval
end ChessTabEarlierHistory
