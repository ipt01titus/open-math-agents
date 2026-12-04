import ChessKnightExchangeCheck

/-! An explicit legal line from the official initial position to the bishop draw.
The ranks below run from the first to the eighth. Every displayed snapshot is
checked square-for-square, including turn, castling rights and en passant. -/
namespace ChessKnightLine
open OMA.S_wp_first_move_advantage_in_chess ChessBishopRetro
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def piece : Char → Option Piece
  | 'P' => some ⟨.white,.pawn⟩
  | 'N' => some ⟨.white,.knight⟩
  | 'B' => some ⟨.white,.bishop⟩
  | 'R' => some ⟨.white,.rook⟩
  | 'Q' => some ⟨.white,.queen⟩
  | 'K' => some ⟨.white,.king⟩
  | 'p' => some ⟨.black,.pawn⟩
  | 'n' => some ⟨.black,.knight⟩
  | 'b' => some ⟨.black,.bishop⟩
  | 'r' => some ⟨.black,.rook⟩
  | 'q' => some ⟨.black,.queen⟩
  | 'k' => some ⟨.black,.king⟩
  | _ => none

private def snap (rows : Array String) (c : Color) (ws bs wl bl : Bool) (ep : Option Square) : Position where
  board := fun s => piece ((rows[s.2.val]!).toList[s.1.val]!)
  turn := c
  castleShort := fun t => if t = .white then ws else bs
  castleLong := fun t => if t = .white then wl else bl
  enPassant := ep

private theorem eqPosition {p q : Position} (board : ∀ s, p.board s = q.board s)
    (turn : p.turn = q.turn) (ws : p.castleShort .white = q.castleShort .white)
    (bs : p.castleShort .black = q.castleShort .black)
    (wl : p.castleLong .white = q.castleLong .white) (bl : p.castleLong .black = q.castleLong .black)
    (ep : p.enPassant = q.enPassant) : p = q := by
  have b := funext board
  have sh : p.castleShort = q.castleShort := funext (fun c => by cases c <;> assumption)
  have lo : p.castleLong = q.castleLong := funext (fun c => by cases c <;> assumption)
  cases p; cases q; congr

def p0 := initial.pos

def p1 := snap #["R.BQKBNR","PPPPPPPP","..N.....","........","........","........","pppppppp","rnbqkbnr"] .black true true true true none
def m1 : Move := ⟨(1,0),(2,2),none⟩
private theorem legal1 : Legal p0 m1 := by decide
private theorem board1 : play p0 m1 = p1 := by apply eqPosition <;> decide
private theorem step1 : Next p0 p1 := ⟨m1,legal1,board1⟩

def p2 := snap #["R.BQKBNR","PPPPPPPP","..N.....","........","........","p.......",".ppppppp","rnbqkbnr"] .white true true true true none
def m2 : Move := ⟨(0,6),(0,5),none⟩
private theorem legal2 : Legal p1 m2 := by decide
private theorem board2 : play p1 m2 = p2 := by apply eqPosition <;> decide
private theorem step2 : Next p1 p2 := ⟨m2,legal2,board2⟩

def p3 := snap #["R.BQKBNR","PPPPPPPP","........","........","...N....","p.......",".ppppppp","rnbqkbnr"] .black true true true true none
def m3 : Move := ⟨(2,2),(3,4),none⟩
private theorem legal3 : Legal p2 m3 := by decide
private theorem board3 : play p2 m3 = p3 := by apply eqPosition <;> decide
private theorem step3 : Next p2 p3 := ⟨m3,legal3,board3⟩

def p4 := snap #["R.BQKBNR","PPPPPPPP","........","........","...N....","p.......","rppppppp",".nbqkbnr"] .white true true true false none
def m4 : Move := ⟨(0,7),(0,6),none⟩
private theorem legal4 : Legal p3 m4 := by decide
private theorem board4 : play p3 m4 = p4 := by apply eqPosition <;> decide
private theorem step4 : Next p3 p4 := ⟨m4,legal4,board4⟩

def p5 := snap #["R.BQKBNR","PPPPPPPP","........",".N......","........","p.......","rppppppp",".nbqkbnr"] .black true true true false none
def m5 : Move := ⟨(3,4),(1,3),none⟩
private theorem legal5 : Legal p4 m5 := by decide
private theorem board5 : play p4 m5 = p5 := by apply eqPosition <;> decide
private theorem step5 : Next p4 p5 := ⟨m5,legal5,board5⟩

def p6 := snap #["R.BQKBNR","PPPPPPPP","........",".N......","p.......","........","rppppppp",".nbqkbnr"] .white true true true false none
def m6 : Move := ⟨(0,5),(0,4),none⟩
private theorem legal6 : Legal p5 m6 := by decide
private theorem board6 : play p5 m6 = p6 := by apply eqPosition <;> decide
private theorem step6 : Next p5 p6 := ⟨m6,legal6,board6⟩

def p7 := snap #["R.BQKBNR","PPPPPPP.",".......P",".N......","p.......","........","rppppppp",".nbqkbnr"] .black true true true false none
def m7 : Move := ⟨(7,1),(7,2),none⟩
private theorem legal7 : Legal p6 m7 := by decide
private theorem board7 : play p6 m7 = p7 := by apply eqPosition <;> decide
private theorem step7 : Next p6 p7 := ⟨m7,legal7,board7⟩

def p8 := snap #["R.BQKBNR","PPPPPPP.",".......P",".N......","p...p...","........","rppp.ppp",".nbqkbnr"] .white true true true false (some (4,5))
def m8 : Move := ⟨(4,6),(4,4),none⟩
private theorem legal8 : Legal p7 m8 := by decide
private theorem board8 : play p7 m8 = p8 := by apply eqPosition <;> decide
private theorem step8 : Next p7 p8 := ⟨m8,legal8,board8⟩

def p9 := snap #["R.BQKBNR","PPP.PPP.",".......P",".N.P....","p...p...","........","rppp.ppp",".nbqkbnr"] .black true true true false (some (3,2))
def m9 : Move := ⟨(3,1),(3,3),none⟩
private theorem legal9 : Legal p8 m9 := by decide
private theorem board9 : play p8 m9 = p9 := by apply eqPosition <;> decide
private theorem step9 : Next p8 p9 := ⟨m9,legal9,board9⟩

def p10 := snap #["R.BQKBNR","PPP.PPP.",".......P",".N.P....","p...p...",".p......","r.pp.ppp",".nbqkbnr"] .white true true true false none
def m10 : Move := ⟨(1,6),(1,5),none⟩
private theorem legal10 : Legal p9 m10 := by decide
private theorem board10 : play p9 m10 = p10 := by apply eqPosition <;> decide
private theorem step10 : Next p9 p10 := ⟨m10,legal10,board10⟩

def p11 := snap #["R..QKBNR","PPP.PPP.",".......P",".N.P....","p...p.B.",".p......","r.pp.ppp",".nbqkbnr"] .black true true true false none
def m11 : Move := ⟨(2,0),(6,4),none⟩
private theorem legal11 : Legal p10 m11 := by decide
private theorem board11 : play p10 m11 = p11 := by apply eqPosition <;> decide
private theorem step11 : Next p10 p11 := ⟨m11,legal11,board11⟩

def p12 := snap #["R..QKBNR","PPP.PPP.",".......P",".N.P....","p...p.q.",".p......","r.pp.ppp",".nb.kbnr"] .white true true true false none
def m12 : Move := ⟨(3,7),(6,4),none⟩
private theorem legal12 : Legal p11 m12 := by decide
private theorem board12 : play p11 m12 = p12 := by apply eqPosition <;> decide
private theorem step12 : Next p11 p12 := ⟨m12,legal12,board12⟩

def p13 := snap #["R..QKBNR","PPP..PP.",".......P",".N.PP...","p...p.q.",".p......","r.pp.ppp",".nb.kbnr"] .black true true true false (some (4,2))
def m13 : Move := ⟨(4,1),(4,3),none⟩
private theorem legal13 : Legal p12 m13 := by decide
private theorem board13 : play p12 m13 = p13 := by apply eqPosition <;> decide
private theorem step13 : Next p12 p13 := ⟨m13,legal13,board13⟩

def p14 := snap #["R..QKBNR","PPP..PP.",".......P",".N.PP...","p...p...",".p......","r.ppqppp",".nb.kbnr"] .white true true true false none
def m14 : Move := ⟨(6,4),(4,6),none⟩
private theorem legal14 : Legal p13 m14 := by decide
private theorem board14 : play p13 m14 = p14 := by apply eqPosition <;> decide
private theorem step14 : Next p13 p14 := ⟨m14,legal14,board14⟩

def p15 := snap #["R..QKBNR",".PP..PP.",".......P","PN.PP...","p...p...",".p......","r.ppqppp",".nb.kbnr"] .black true true true false (some (0,2))
def m15 : Move := ⟨(0,1),(0,3),none⟩
private theorem legal15 : Legal p14 m15 := by decide
private theorem board15 : play p14 m15 = p15 := by apply eqPosition <;> decide
private theorem step15 : Next p14 p15 := ⟨m15,legal15,board15⟩

def p16 := snap #["R..QKBNR",".PP..PP.",".......P","PN.PP...","p...p...",".p...n..","r.ppqppp",".nb.kb.r"] .white true true true false none
def m16 : Move := ⟨(6,7),(5,5),none⟩
private theorem legal16 : Legal p15 m16 := by decide
private theorem board16 : play p15 m16 = p16 := by apply eqPosition <;> decide
private theorem step16 : Next p15 p16 := ⟨m16,legal16,board16⟩

def p17 := snap #["R..QKBNR",".P...PP.",".......P","PNPPP...","p...p...",".p...n..","r.ppqppp",".nb.kb.r"] .black true true true false (some (2,2))
def m17 : Move := ⟨(2,1),(2,3),none⟩
private theorem legal17 : Legal p16 m17 := by decide
private theorem board17 : play p16 m17 = p17 := by apply eqPosition <;> decide
private theorem step17 : Next p16 p17 := ⟨m17,legal17,board17⟩

def p18 := snap #["R..QKBNR",".P...PP.",".......P","PNPPP...","p...p..n",".p......","r.ppqppp",".nb.kb.r"] .white true true true false none
def m18 : Move := ⟨(5,5),(7,4),none⟩
private theorem legal18 : Legal p17 m18 := by decide
private theorem board18 : play p17 m18 = p18 := by apply eqPosition <;> decide
private theorem step18 : Next p17 p18 := ⟨m18,legal18,board18⟩

def p19 := snap #["R..QKBNR",".P...PP.",".......P","PNP.P...","p..Pp..n",".p......","r.ppqppp",".nb.kb.r"] .black true true true false none
def m19 : Move := ⟨(3,3),(3,4),none⟩
private theorem legal19 : Legal p18 m19 := by decide
private theorem board19 : play p18 m19 = p19 := by apply eqPosition <;> decide
private theorem step19 : Next p18 p19 := ⟨m19,legal19,board19⟩

def p20 := snap #["R..QKBNR",".P...PP.",".......P","PNP.Pn..","p..Pp...",".p......","r.ppqppp",".nb.kb.r"] .white true true true false none
def m20 : Move := ⟨(7,4),(5,3),none⟩
private theorem legal20 : Legal p19 m20 := by decide
private theorem board20 : play p19 m20 = p20 := by apply eqPosition <;> decide
private theorem step20 : Next p19 p20 := ⟨m20,legal20,board20⟩

def p21 := snap #["R..QKB.R",".P..NPP.",".......P","PNP.Pn..","p..Pp...",".p......","r.ppqppp",".nb.kb.r"] .black true true true false none
def m21 : Move := ⟨(6,0),(4,1),none⟩
private theorem legal21 : Legal p20 m21 := by decide
private theorem board21 : play p20 m21 = p21 := by apply eqPosition <;> decide
private theorem step21 : Next p20 p21 := ⟨m21,legal21,board21⟩

def p22 := snap #["R..QKB.R",".P..NPP.",".......P","PNP.P...","p..Pp...",".p..n...","r.ppqppp",".nb.kb.r"] .white true true true false none
def m22 : Move := ⟨(5,3),(4,5),none⟩
private theorem legal22 : Legal p21 m22 := by decide
private theorem board22 : play p21 m22 = p22 := by apply eqPosition <;> decide
private theorem step22 : Next p21 p22 := ⟨m22,legal22,board22⟩

def p23 := snap #["R..QKB.R",".P...PP.",".......P","PNP.PN..","p..Pp...",".p..n...","r.ppqppp",".nb.kb.r"] .black true true true false none
def m23 : Move := ⟨(4,1),(5,3),none⟩
private theorem legal23 : Legal p22 m23 := by decide
private theorem board23 : play p22 m23 = p23 := by apply eqPosition <;> decide
private theorem step23 : Next p22 p23 := ⟨m23,legal23,board23⟩

def p24 := snap #["R..QKB.R",".P...PP.",".......P","PNP.PN..","p..Pp...",".p..n...","r.ppqppp",".nbk.b.r"] .white true false true false none
def m24 : Move := ⟨(4,7),(3,7),none⟩
private theorem legal24 : Legal p23 m24 := by decide
private theorem board24 : play p23 m24 = p24 := by apply eqPosition <;> decide
private theorem step24 : Next p23 p24 := ⟨m24,legal24,board24⟩

def p25 := snap #["R..QKB.R",".P...PP.",".......P","PNP.P...","p..Pp...",".p..n.N.","r.ppqppp",".nbk.b.r"] .black true false true false none
def m25 : Move := ⟨(5,3),(6,5),none⟩
private theorem legal25 : Legal p24 m25 := by decide
private theorem board25 : play p24 m25 = p25 := by apply eqPosition <;> decide
private theorem step25 : Next p24 p25 := ⟨m25,legal25,board25⟩

def p26 := snap #["R..QKB.R",".P...PP.",".......P","PNP.P...","p..Pp...","np..n.N.","r.ppqppp","..bk.b.r"] .white true false true false none
def m26 : Move := ⟨(1,7),(0,5),none⟩
private theorem legal26 : Legal p25 m26 := by decide
private theorem board26 : play p25 m26 = p26 := by apply eqPosition <;> decide
private theorem step26 : Next p25 p26 := ⟨m26,legal26,board26⟩

def p27 := snap #["R..QKB.R",".P...PP.",".......P","PNP.P..N","p..Pp...","np..n...","r.ppqppp","..bk.b.r"] .black true false true false none
def m27 : Move := ⟨(6,5),(7,3),none⟩
private theorem legal27 : Legal p26 m27 := by decide
private theorem board27 : play p26 m27 = p27 := by apply eqPosition <;> decide
private theorem step27 : Next p26 p27 := ⟨m27,legal27,board27⟩

def p28 := snap #["R..QKB.R",".P...PP.",".......P","PNP.P..q","p..Pp...","np..n...","r.pp.ppp","..bk.b.r"] .white true false true false none
def m28 : Move := ⟨(4,6),(7,3),none⟩
private theorem legal28 : Legal p27 m28 := by decide
private theorem board28 : play p27 m28 = p28 := by apply eqPosition <;> decide
private theorem step28 : Next p27 p28 := ⟨m28,legal28,board28⟩

def p29 := snap #["R..QKB.R",".P...P..",".......P","PNP.P.Pq","p..Pp...","np..n...","r.pp.ppp","..bk.b.r"] .black true false true false (some (6,2))
def m29 : Move := ⟨(6,1),(6,3),none⟩
private theorem legal29 : Legal p28 m29 := by decide
private theorem board29 : play p28 m29 = p29 := by apply eqPosition <;> decide
private theorem step29 : Next p28 p29 := ⟨m29,legal29,board29⟩

def p30 := snap #["R..QKB.R",".P...P..",".......P","PNP.P.P.","p..Pp...","np..n...","r.ppqppp","..bk.b.r"] .white true false true false none
def m30 : Move := ⟨(7,3),(4,6),none⟩
private theorem legal30 : Legal p29 m30 := by decide
private theorem board30 : play p29 m30 = p30 := by apply eqPosition <;> decide
private theorem step30 : Next p29 p30 := ⟨m30,legal30,board30⟩

def p31 := snap #["R..QKB.R",".P......",".....P.P","PNP.P.P.","p..Pp...","np..n...","r.ppqppp","..bk.b.r"] .black true false true false none
def m31 : Move := ⟨(5,1),(5,2),none⟩
private theorem legal31 : Legal p30 m31 := by decide
private theorem board31 : play p30 m31 = p31 := by apply eqPosition <;> decide
private theorem step31 : Next p30 p31 := ⟨m31,legal31,board31⟩

def p32 := snap #["R..QKB.R",".P......",".....P.P","PNP.P.P.","p..Pp...","np..n...",".rppqppp","..bk.b.r"] .white true false true false none
def m32 : Move := ⟨(0,6),(1,6),none⟩
private theorem legal32 : Legal p31 m32 := by decide
private theorem board32 : play p31 m32 = p32 := by apply eqPosition <;> decide
private theorem step32 : Next p31 p32 := ⟨m32,legal32,board32⟩

def p33 := snap #["R..QKB.R",".P......",".......P","PNP.PPP.","p..Pp...","np..n...",".rppqppp","..bk.b.r"] .black true false true false none
def m33 : Move := ⟨(5,2),(5,3),none⟩
private theorem legal33 : Legal p32 m33 := by decide
private theorem board33 : play p32 m33 = p33 := by apply eqPosition <;> decide
private theorem step33 : Next p32 p33 := ⟨m33,legal33,board33⟩

def p34 := snap #["R..QKB.R",".P......",".......P","PNP.PPP.","p..Pp...","np..n...","r.ppqppp","..bk.b.r"] .white true false true false none
def m34 : Move := ⟨(1,6),(0,6),none⟩
private theorem legal34 : Legal p33 m34 := by decide
private theorem board34 : play p33 m34 = p34 := by apply eqPosition <;> decide
private theorem step34 : Next p33 p34 := ⟨m34,legal34,board34⟩

def p35 := snap #["R..QKB.R",".P......",".......P","PNP.P.P.","p..PpP..","np..n...","r.ppqppp","..bk.b.r"] .black true false true false none
def m35 : Move := ⟨(5,3),(5,4),none⟩
private theorem legal35 : Legal p34 m35 := by decide
private theorem board35 : play p34 m35 = p35 := by apply eqPosition <;> decide
private theorem step35 : Next p34 p35 := ⟨m35,legal35,board35⟩

def p36 := snap #["R..QKB.R",".P......",".......P","PNP.P.P.","p..PpP..","np..n...","..ppqppp","r.bk.b.r"] .white true false true false none
def m36 : Move := ⟨(0,6),(0,7),none⟩
private theorem legal36 : Legal p35 m36 := by decide
private theorem board36 : play p35 m36 = p36 := by apply eqPosition <;> decide
private theorem step36 : Next p35 p36 := ⟨m36,legal36,board36⟩

def p37 := snap #["R..QKB.R",".P......","........","PNP.P.PP","p..PpP..","np..n...","..ppqppp","r.bk.b.r"] .black true false true false none
def m37 : Move := ⟨(7,2),(7,3),none⟩
private theorem legal37 : Legal p36 m37 := by decide
private theorem board37 : play p36 m37 = p37 := by apply eqPosition <;> decide
private theorem step37 : Next p36 p37 := ⟨m37,legal37,board37⟩

def p38 := snap #["R..QKB.R",".P......","........","PNP.P.PP","p..PpP..","np..n...","r.ppqppp","..bk.b.r"] .white true false true false none
def m38 : Move := ⟨(0,7),(0,6),none⟩
private theorem legal38 : Legal p37 m38 := by decide
private theorem board38 : play p37 m38 = p38 := by apply eqPosition <;> decide
private theorem step38 : Next p37 p38 := ⟨m38,legal38,board38⟩

def p39 := snap #["R..QKB.R",".P......","........","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.b.r"] .black true false true false none
def m39 : Move := ⟨(7,3),(7,4),none⟩
private theorem legal39 : Legal p38 m39 := by decide
private theorem board39 : play p38 m39 = p39 := by apply eqPosition <;> decide
private theorem step39 : Next p38 p39 := ⟨m39,legal39,board39⟩

def p40 := snap #["R..QKB.R",".P......","........","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.br."] .white true false true false none
def m40 : Move := ⟨(7,7),(6,7),none⟩
private theorem legal40 : Legal p39 m40 := by decide
private theorem board40 : play p39 m40 = p40 := by apply eqPosition <;> decide
private theorem step40 : Next p39 p40 := ⟨m40,legal40,board40⟩

def p41 := snap #["R..Q.B.R",".P.K....","........","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.br."] .black false false false false none
def m41 : Move := ⟨(4,0),(3,1),none⟩
private theorem legal41 : Legal p40 m41 := by decide
private theorem board41 : play p40 m41 = p41 := by apply eqPosition <;> decide
private theorem step41 : Next p40 p41 := ⟨m41,legal41,board41⟩

def p42 := snap #["R..Q.B.R",".P.K....","........","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.b.r"] .white false false false false none
def m42 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal42 : Legal p41 m42 := by decide
private theorem board42 : play p41 m42 = p42 := by apply eqPosition <;> decide
private theorem step42 : Next p41 p42 := ⟨m42,legal42,board42⟩

def p43 := snap #["R..Q.B.R",".P......","...K....","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.b.r"] .black false false false false none
def m43 : Move := ⟨(3,1),(3,2),none⟩
private theorem legal43 : Legal p42 m43 := by decide
private theorem board43 : play p42 m43 = p43 := by apply eqPosition <;> decide
private theorem step43 : Next p42 p43 := ⟨m43,legal43,board43⟩

def p44 := snap #["R..Q.B.R",".P......","...K....","PNP.P.P.","p..PpP.P","np..n...","..ppqppp","r.bk.b.r"] .white false false false false none
def m44 : Move := ⟨(0,6),(0,7),none⟩
private theorem legal44 : Legal p43 m44 := by decide
private theorem board44 : play p43 m44 = p44 := by apply eqPosition <;> decide
private theorem step44 : Next p43 p44 := ⟨m44,legal44,board44⟩

def p45 := snap #["R..Q.B.R",".P......","..K.....","PNP.P.P.","p..PpP.P","np..n...","..ppqppp","r.bk.b.r"] .black false false false false none
def m45 : Move := ⟨(3,2),(2,2),none⟩
private theorem legal45 : Legal p44 m45 := by decide
private theorem board45 : play p44 m45 = p45 := by apply eqPosition <;> decide
private theorem step45 : Next p44 p45 := ⟨m45,legal45,board45⟩

def p46 := snap #["R..Q.B.R",".P......","..K.....","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.b.r"] .white false false false false none
def m46 : Move := ⟨(0,7),(0,6),none⟩
private theorem legal46 : Legal p45 m46 := by decide
private theorem board46 : play p45 m46 = p46 := by apply eqPosition <;> decide
private theorem step46 : Next p45 p46 := ⟨m46,legal46,board46⟩

def p47 := snap #["R..Q.B.R",".P......",".K......","PNP.P.P.","p..PpP.P","np..n...","r.ppqppp","..bk.b.r"] .black false false false false none
def m47 : Move := ⟨(2,2),(1,2),none⟩
private theorem legal47 : Legal p46 m47 := by decide
private theorem board47 : play p46 m47 = p47 := by apply eqPosition <;> decide
private theorem step47 : Next p46 p47 := ⟨m47,legal47,board47⟩

def p48 := snap #["R..Q.B.R",".P......",".K......","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.b.r"] .white false false false false none
def m48 : Move := ⟨(0,6),(1,6),none⟩
private theorem legal48 : Legal p47 m48 := by decide
private theorem board48 : play p47 m48 = p48 := by apply eqPosition <;> decide
private theorem step48 : Next p47 p48 := ⟨m48,legal48,board48⟩

def p49 := snap #["...Q.B.R",".P......","RK......","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.b.r"] .black false false false false none
def m49 : Move := ⟨(0,0),(0,2),none⟩
private theorem legal49 : Legal p48 m49 := by decide
private theorem board49 : play p48 m49 = p49 := by apply eqPosition <;> decide
private theorem step49 : Next p48 p49 := ⟨m49,legal49,board49⟩

def p50 := snap #["...Q.B.R",".P......","RK......","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.br."] .white false false false false none
def m50 : Move := ⟨(7,7),(6,7),none⟩
private theorem legal50 : Legal p49 m50 := by decide
private theorem board50 : play p49 m50 = p50 := by apply eqPosition <;> decide
private theorem step50 : Next p49 p50 := ⟨m50,legal50,board50⟩

def p51 := snap #["...Q.B.R",".P......","R.K.....","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.br."] .black false false false false none
def m51 : Move := ⟨(1,2),(2,2),none⟩
private theorem legal51 : Legal p50 m51 := by decide
private theorem board51 : play p50 m51 = p51 := by apply eqPosition <;> decide
private theorem step51 : Next p50 p51 := ⟨m51,legal51,board51⟩

def p52 := snap #["...Q.B.R",".P......","R.K.....","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.b.r"] .white false false false false none
def m52 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal52 : Legal p51 m52 := by decide
private theorem board52 : play p51 m52 = p52 := by apply eqPosition <;> decide
private theorem step52 : Next p51 p52 := ⟨m52,legal52,board52⟩

def p53 := snap #["...Q.BR.",".P......","R.K.....","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.b.r"] .black false false false false none
def m53 : Move := ⟨(7,0),(6,0),none⟩
private theorem legal53 : Legal p52 m53 := by decide
private theorem board53 : play p52 m53 = p53 := by apply eqPosition <;> decide
private theorem step53 : Next p52 p53 := ⟨m53,legal53,board53⟩

def p54 := snap #["...Q.BR.",".P......","R.K.....","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.br."] .white false false false false none
def m54 : Move := ⟨(7,7),(6,7),none⟩
private theorem legal54 : Legal p53 m54 := by decide
private theorem board54 : play p53 m54 = p54 := by apply eqPosition <;> decide
private theorem step54 : Next p53 p54 := ⟨m54,legal54,board54⟩

def p55 := snap #["...Q.B..",".P......","R.K...R.","PNP.P.P.","p..PpP.P","np..n...",".rppqppp","..bk.br."] .black false false false false none
def m55 : Move := ⟨(6,0),(6,2),none⟩
private theorem legal55 : Legal p54 m55 := by decide
private theorem board55 : play p54 m55 = p55 := by apply eqPosition <;> decide
private theorem step55 : Next p54 p55 := ⟨m55,legal55,board55⟩

def p56 := snap #["...Q.B..",".P......","R.K...R.","PNP.P.P.","p..PpP.P","npp.n...",".r.pqppp","..bk.br."] .white false false false false none
def m56 : Move := ⟨(2,6),(2,5),none⟩
private theorem legal56 : Legal p55 m56 := by decide
private theorem board56 : play p55 m56 = p56 := by apply eqPosition <;> decide
private theorem step56 : Next p55 p56 := ⟨m56,legal56,board56⟩

def p57 := snap #["...Q.B..",".P......","RK....R.","PNP.P.P.","p..PpP.P","npp.n...",".r.pqppp","..bk.br."] .black false false false false none
def m57 : Move := ⟨(2,2),(1,2),none⟩
private theorem legal57 : Legal p56 m57 := by decide
private theorem board57 : play p56 m57 = p57 := by apply eqPosition <;> decide
private theorem step57 : Next p56 p57 := ⟨m57,legal57,board57⟩

def p58 := snap #["...Q.B..",".P......","RK....R.","PNP.P.P.","p..PpP.P","npp.n...",".rkpqppp","..b..br."] .white false false false false none
def m58 : Move := ⟨(3,7),(2,6),none⟩
private theorem legal58 : Legal p57 m58 := by decide
private theorem board58 : play p57 m58 = p58 := by apply eqPosition <;> decide
private theorem step58 : Next p57 p58 := ⟨m58,legal58,board58⟩

def p59 := snap #["...Q.B..",".P......","RK...R..","PNP.P.P.","p..PpP.P","npp.n...",".rkpqppp","..b..br."] .black false false false false none
def m59 : Move := ⟨(6,2),(5,2),none⟩
private theorem legal59 : Legal p58 m59 := by decide
private theorem board59 : play p58 m59 = p59 := by apply eqPosition <;> decide
private theorem step59 : Next p58 p59 := ⟨m59,legal59,board59⟩

def p60 := snap #["...Q.B..",".P......","RK...R..","PNP.P.P.","p..PpP.P","npp.n...",".r.pqppp",".kb..br."] .white false false false false none
def m60 : Move := ⟨(2,6),(1,7),none⟩
private theorem legal60 : Legal p59 m60 := by decide
private theorem board60 : play p59 m60 = p60 := by apply eqPosition <;> decide
private theorem step60 : Next p59 p60 := ⟨m60,legal60,board60⟩

def p61 := snap #["...Q.B..",".P......","RKR.....","PNP.P.P.","p..PpP.P","npp.n...",".r.pqppp",".kb..br."] .black false false false false none
def m61 : Move := ⟨(5,2),(2,2),none⟩
private theorem legal61 : Legal p60 m61 := by decide
private theorem board61 : play p60 m61 = p61 := by apply eqPosition <;> decide
private theorem step61 : Next p60 p61 := ⟨m61,legal61,board61⟩

def p62 := snap #["...Q.B..",".P......","RKR.....","PNP.P.P.","p..PpP.P","npp.n...",".r.pqppp","k.b..br."] .white false false false false none
def m62 : Move := ⟨(1,7),(0,7),none⟩
private theorem legal62 : Legal p61 m62 := by decide
private theorem board62 : play p61 m62 = p62 := by apply eqPosition <;> decide
private theorem step62 : Next p61 p62 := ⟨m62,legal62,board62⟩

def p63 := snap #[".....B..",".P......","RKR.....","PNPQP.P.","p..PpP.P","npp.n...",".r.pqppp","k.b..br."] .black false false false false none
def m63 : Move := ⟨(3,0),(3,3),none⟩
private theorem legal63 : Legal p62 m63 := by decide
private theorem board63 : play p62 m63 = p63 := by apply eqPosition <;> decide
private theorem step63 : Next p62 p63 := ⟨m63,legal63,board63⟩

def p64 := snap #[".....B..",".P......","RKR.....","PNPQP.P.","p.nPpP.P",".pp.n...",".r.pqppp","k.b..br."] .white false false false false none
def m64 : Move := ⟨(0,5),(2,4),none⟩
private theorem legal64 : Legal p63 m64 := by decide
private theorem board64 : play p63 m64 = p64 := by apply eqPosition <;> decide
private theorem step64 : Next p63 p64 := ⟨m64,legal64,board64⟩

def p65 := snap #[".....B..",".P......","RKR.....","PNP.P.P.","p.QPpP.P",".pp.n...",".r.pqppp","k.b..br."] .black false false false false none
def m65 : Move := ⟨(3,3),(2,4),none⟩
private theorem legal65 : Legal p64 m65 := by decide
private theorem board65 : play p64 m65 = p65 := by apply eqPosition <;> decide
private theorem step65 : Next p64 p65 := ⟨m65,legal65,board65⟩

def p66 := snap #[".....B..",".P......","RKR.....","PNP.P.P.","p.QPpP.P",".pp.n...","...pqppp","krb..br."] .white false false false false none
def m66 : Move := ⟨(1,6),(1,7),none⟩
private theorem legal66 : Legal p65 m66 := by decide
private theorem board66 : play p65 m66 = p66 := by apply eqPosition <;> decide
private theorem step66 : Next p65 p66 := ⟨m66,legal66,board66⟩

def p67 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p.QPpP.P","Npp.n...","...pqppp","krb..br."] .black false false false false none
def m67 : Move := ⟨(1,3),(0,5),none⟩
private theorem legal67 : Legal p66 m67 := by decide
private theorem board67 : play p66 m67 = p67 := by apply eqPosition <;> decide
private theorem step67 : Next p66 p67 := ⟨m67,legal67,board67⟩

def p68 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p.QPpP.P","Nppqn...","...p.ppp","krb..br."] .white false false false false none
def m68 : Move := ⟨(4,6),(3,5),none⟩
private theorem legal68 : Legal p67 m68 := by decide
private theorem board68 : play p67 m68 = p68 := by apply eqPosition <;> decide
private theorem step68 : Next p67 p68 := ⟨m68,legal68,board68⟩

def p69 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","pQ.PpP.P","Nppqn...","...p.ppp","krb..br."] .black false false false false none
def m69 : Move := ⟨(2,4),(1,4),none⟩
private theorem legal69 : Legal p68 m69 := by decide
private theorem board69 : play p68 m69 = p69 := by apply eqPosition <;> decide
private theorem step69 : Next p68 p69 := ⟨m69,legal69,board69⟩

def p70 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","pQ.PpP.P","Npp.n...","..qp.ppp","krb..br."] .white false false false false none
def m70 : Move := ⟨(3,5),(2,6),none⟩
private theorem legal70 : Legal p69 m70 := by decide
private theorem board70 : play p69 m70 = p70 := by apply eqPosition <;> decide
private theorem step70 : Next p69 p70 := ⟨m70,legal70,board70⟩

def p71 := snap #[".....B..",".P......","RKR.....","PQP.P.P.","p..PpP.P","Npp.n...","..qp.ppp","krb..br."] .black false false false false none
def m71 : Move := ⟨(1,4),(1,3),none⟩
private theorem legal71 : Legal p70 m71 := by decide
private theorem board71 : play p70 m71 = p71 := by apply eqPosition <;> decide
private theorem step71 : Next p70 p71 := ⟨m71,legal71,board71⟩

def p72 := snap #[".....B..",".P......","RKR.....","PQP.P.P.","p..PpP.P","Npp.n...",".q.p.ppp","krb..br."] .white false false false false none
def m72 : Move := ⟨(2,6),(1,6),none⟩
private theorem legal72 : Legal p71 m72 := by decide
private theorem board72 : play p71 m72 = p72 := by apply eqPosition <;> decide
private theorem step72 : Next p71 p72 := ⟨m72,legal72,board72⟩

def p73 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","pQ.PpP.P","Npp.n...",".q.p.ppp","krb..br."] .black false false false false none
def m73 : Move := ⟨(1,3),(1,4),none⟩
private theorem legal73 : Legal p72 m73 := by decide
private theorem board73 : play p72 m73 = p73 := by apply eqPosition <;> decide
private theorem step73 : Next p72 p73 := ⟨m73,legal73,board73⟩

def p74 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","pQ.PpP.P","Npp.n...",".q.p.ppp","krb..b.r"] .white false false false false none
def m74 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal74 : Legal p73 m74 := by decide
private theorem board74 : play p73 m74 = p74 := by apply eqPosition <;> decide
private theorem step74 : Next p73 p74 := ⟨m74,legal74,board74⟩

def p75 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p.QPpP.P","Npp.n...",".q.p.ppp","krb..b.r"] .black false false false false none
def m75 : Move := ⟨(1,4),(2,4),none⟩
private theorem legal75 : Legal p74 m75 := by decide
private theorem board75 : play p74 m75 = p75 := by apply eqPosition <;> decide
private theorem step75 : Next p74 p75 := ⟨m75,legal75,board75⟩

def p76 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p.QPpP.P","Npp.n...",".q.p.ppp","krb..br."] .white false false false false none
def m76 : Move := ⟨(7,7),(6,7),none⟩
private theorem legal76 : Legal p75 m76 := by decide
private theorem board76 : play p75 m76 = p76 := by apply eqPosition <;> decide
private theorem step76 : Next p75 p76 := ⟨m76,legal76,board76⟩

def p77 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpP.P","NppQn...",".q.p.ppp","krb..br."] .black false false false false none
def m77 : Move := ⟨(2,4),(3,5),none⟩
private theorem legal77 : Legal p76 m77 := by decide
private theorem board77 : play p76 m77 = p77 := by apply eqPosition <;> decide
private theorem step77 : Next p76 p77 := ⟨m77,legal77,board77⟩

def p78 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","NppQn...",".q.p.p.p","krb..br."] .white false false false false (some (6,5))
def m78 : Move := ⟨(6,6),(6,4),none⟩
private theorem legal78 : Legal p77 m78 := by decide
private theorem board78 : play p77 m78 = p78 := by apply eqPosition <;> decide
private theorem step78 : Next p77 p78 := ⟨m78,legal78,board78⟩

def p79 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p.QPpPpP","Npp.n...",".q.p.p.p","krb..br."] .black false false false false none
def m79 : Move := ⟨(3,5),(2,4),none⟩
private theorem legal79 : Legal p78 m79 := by decide
private theorem board79 : play p78 m79 = p79 := by apply eqPosition <;> decide
private theorem step79 : Next p78 p79 := ⟨m79,legal79,board79⟩

def p80 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p.QPpPpP","Npp.n...",".q.p.prp","krb..b.."] .white false false false false none
def m80 : Move := ⟨(6,7),(6,6),none⟩
private theorem legal80 : Legal p79 m80 := by decide
private theorem board80 : play p79 m80 = p80 := by apply eqPosition <;> decide
private theorem step80 : Next p79 p80 := ⟨m80,legal80,board80⟩

def p81 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","NppQn...",".q.p.prp","krb..b.."] .black false false false false none
def m81 : Move := ⟨(2,4),(3,5),none⟩
private theorem legal81 : Legal p80 m81 := by decide
private theorem board81 : play p80 m81 = p81 := by apply eqPosition <;> decide
private theorem step81 : Next p80 p81 := ⟨m81,legal81,board81⟩

def p82 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","NppQn...",".q.p.p.p","krb..br."] .white false false false false none
def m82 : Move := ⟨(6,6),(6,7),none⟩
private theorem legal82 : Legal p81 m82 := by decide
private theorem board82 : play p81 m82 = p82 := by apply eqPosition <;> decide
private theorem step82 : Next p81 p82 := ⟨m82,legal82,board82⟩

def p83 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npp.n...",".qQp.p.p","krb..br."] .black false false false false none
def m83 : Move := ⟨(3,5),(2,6),none⟩
private theorem legal83 : Legal p82 m83 := by decide
private theorem board83 : play p82 m83 = p83 := by apply eqPosition <;> decide
private theorem step83 : Next p82 p83 := ⟨m83,legal83,board83⟩

def p84 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npp.n...",".qQp.p.p","krb..b.r"] .white false false false false none
def m84 : Move := ⟨(6,7),(7,7),none⟩
private theorem legal84 : Legal p83 m84 := by decide
private theorem board84 : play p83 m84 = p84 := by apply eqPosition <;> decide
private theorem step84 : Next p83 p84 := ⟨m84,legal84,board84⟩

def p85 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npp.n...",".q.p.p.p","krQ..b.r"] .black false false false false none
def m85 : Move := ⟨(2,6),(2,7),none⟩
private theorem legal85 : Legal p84 m85 := by decide
private theorem board85 : play p84 m85 = p85 := by apply eqPosition <;> decide
private theorem step85 : Next p84 p85 := ⟨m85,legal85,board85⟩

def p86 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn...",".q...p.p","krQ..b.r"] .white false false false false none
def m86 : Move := ⟨(3,6),(3,5),none⟩
private theorem legal86 : Legal p85 m86 := by decide
private theorem board86 : play p85 m86 = p86 := by apply eqPosition <;> decide
private theorem step86 : Next p85 p86 := ⟨m86,legal86,board86⟩

def p87 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn...",".q.Q.p.p","kr...b.r"] .black false false false false none
def m87 : Move := ⟨(2,7),(3,6),none⟩
private theorem legal87 : Legal p86 m87 := by decide
private theorem board87 : play p86 m87 = p87 := by apply eqPosition <;> decide
private theorem step87 : Next p86 p87 := ⟨m87,legal87,board87⟩

def p88 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn...",".q.Q.p.p","k.r..b.r"] .white false false false false none
def m88 : Move := ⟨(1,7),(2,7),none⟩
private theorem legal88 : Legal p87 m88 := by decide
private theorem board88 : play p87 m88 = p88 := by apply eqPosition <;> decide
private theorem step88 : Next p87 p88 := ⟨m88,legal88,board88⟩

def p89 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn...",".q..Qp.p","k.r..b.r"] .black false false false false none
def m89 : Move := ⟨(3,6),(4,6),none⟩
private theorem legal89 : Legal p88 m89 := by decide
private theorem board89 : play p88 m89 = p89 := by apply eqPosition <;> decide
private theorem step89 : Next p88 p89 := ⟨m89,legal89,board89⟩

def p90 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q..Qp..","k.r..b.r"] .white false false false false none
def m90 : Move := ⟨(7,6),(7,5),none⟩
private theorem legal90 : Legal p89 m90 := by decide
private theorem board90 : play p89 m90 = p90 := by apply eqPosition <;> decide
private theorem step90 : Next p89 p90 := ⟨m90,legal90,board90⟩

def p91 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q.Q.p..","k.r..b.r"] .black false false false false none
def m91 : Move := ⟨(4,6),(3,6),none⟩
private theorem legal91 : Legal p90 m91 := by decide
private theorem board91 : play p90 m91 = p91 := by apply eqPosition <;> decide
private theorem step91 : Next p90 p91 := ⟨m91,legal91,board91⟩

def p92 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q.Qbp..","k.r....r"] .white false false false false none
def m92 : Move := ⟨(5,7),(4,6),none⟩
private theorem legal92 : Legal p91 m92 := by decide
private theorem board92 : play p91 m92 = p92 := by apply eqPosition <;> decide
private theorem step92 : Next p91 p92 := ⟨m92,legal92,board92⟩

def p93 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".qQ.bp..","k.r....r"] .black false false false false none
def m93 : Move := ⟨(3,6),(2,6),none⟩
private theorem legal93 : Legal p92 m93 := by decide
private theorem board93 : play p92 m93 = p93 := by apply eqPosition <;> decide
private theorem step93 : Next p92 p93 := ⟨m93,legal93,board93⟩

def p94 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".qQ.bp..","k.r...r."] .white false false false false none
def m94 : Move := ⟨(7,7),(6,7),none⟩
private theorem legal94 : Legal p93 m94 := by decide
private theorem board94 : play p93 m94 = p94 := by apply eqPosition <;> decide
private theorem step94 : Next p93 p94 := ⟨m94,legal94,board94⟩

def p95 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q.Qbp..","k.r...r."] .black false false false false none
def m95 : Move := ⟨(2,6),(3,6),none⟩
private theorem legal95 : Legal p94 m95 := by decide
private theorem board95 : play p94 m95 = p95 := by apply eqPosition <;> decide
private theorem step95 : Next p94 p95 := ⟨m95,legal95,board95⟩

def p96 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q.Q.p..","k.rb..r."] .white false false false false none
def m96 : Move := ⟨(4,6),(3,7),none⟩
private theorem legal96 : Legal p95 m96 := by decide
private theorem board96 : play p95 m96 = p96 := by apply eqPosition <;> decide
private theorem step96 : Next p95 p96 := ⟨m96,legal96,board96⟩

def p97 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q...p..","k.rbQ.r."] .black false false false false none
def m97 : Move := ⟨(3,6),(4,7),none⟩
private theorem legal97 : Legal p96 m97 := by decide
private theorem board97 : play p96 m97 = p97 := by apply eqPosition <;> decide
private theorem step97 : Next p96 p97 := ⟨m97,legal97,board97⟩

def p98 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".qb..p..","k.r.Q.r."] .white false false false false none
def m98 : Move := ⟨(3,7),(2,6),none⟩
private theorem legal98 : Legal p97 m98 := by decide
private theorem board98 : play p97 m98 = p98 := by apply eqPosition <;> decide
private theorem step98 : Next p97 p98 := ⟨m98,legal98,board98⟩

def p99 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".qbQ.p..","k.r...r."] .black false false false false none
def m99 : Move := ⟨(4,7),(3,6),none⟩
private theorem legal99 : Legal p98 m99 := by decide
private theorem board99 : play p98 m99 = p99 := by apply eqPosition <;> decide
private theorem step99 : Next p98 p99 := ⟨m99,legal99,board99⟩

def p100 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".q.Q.p..","kbr...r."] .white false false false false none
def m100 : Move := ⟨(2,6),(1,7),none⟩
private theorem legal100 : Legal p99 m100 := by decide
private theorem board100 : play p99 m100 = p100 := by apply eqPosition <;> decide
private theorem step100 : Next p99 p100 := ⟨m100,legal100,board100⟩

def p101 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p",".qQ..p..","kbr...r."] .black false false false false none
def m101 : Move := ⟨(3,6),(2,6),none⟩
private theorem legal101 : Legal p100 m101 := by decide
private theorem board101 : play p100 m101 = p101 := by apply eqPosition <;> decide
private theorem step101 : Next p100 p101 := ⟨m101,legal101,board101⟩

def p102 := snap #[".....B..",".P......","RKR.....","P.P.P.P.","p..PpPpP","Npppn..p","bqQ..p..","k.r...r."] .white false false false false none
def m102 : Move := ⟨(1,7),(0,6),none⟩
private theorem legal102 : Legal p101 m102 := by decide
private theorem board102 : play p101 m102 = p102 := by apply eqPosition <;> decide
private theorem step102 : Next p101 p102 := ⟨m102,legal102,board102⟩

def p103 := snap #[".....B..",".PK.....","R.R.....","P.P.P.P.","p..PpPpP","Npppn..p","bqQ..p..","k.r...r."] .black false false false false none
def m103 : Move := ⟨(1,2),(2,1),none⟩
private theorem legal103 : Legal p102 m103 := by decide
private theorem board103 : play p102 m103 = p103 := by apply eqPosition <;> decide
private theorem step103 : Next p102 p103 := ⟨m103,legal103,board103⟩

def p104 := snap #[".....B..",".PK.....","R.R.....","P.P.P.P.","p..PpPpP","Npppn..p","bqQ..p..","kr....r."] .white false false false false none
def m104 : Move := ⟨(2,7),(1,7),none⟩
private theorem legal104 : Legal p103 m104 := by decide
private theorem board104 : play p103 m104 = p104 := by apply eqPosition <;> decide
private theorem step104 : Next p103 p104 := ⟨m104,legal104,board104⟩

def p105 := snap #[".....B..","RPK.....","..R.....","P.P.P.P.","p..PpPpP","Npppn..p","bqQ..p..","kr....r."] .black false false false false none
def m105 : Move := ⟨(0,2),(0,1),none⟩
private theorem legal105 : Legal p104 m105 := by decide
private theorem board105 : play p104 m105 = p105 := by apply eqPosition <;> decide
private theorem step105 : Next p104 p105 := ⟨m105,legal105,board105⟩

def p106 := snap #[".....B..","RPK.....","..R.....","P.P.P.P.","p..PpPpP","Npppn..p","bqQ..p..","krr....."] .white false false false false none
def m106 : Move := ⟨(6,7),(2,7),none⟩
private theorem legal106 : Legal p105 m106 := by decide
private theorem board106 : play p105 m106 = p106 := by apply eqPosition <;> decide
private theorem step106 : Next p105 p106 := ⟨m106,legal106,board106⟩

def p107 := snap #[".....B..",".PK.....","R.R.....","P.P.P.P.","p..PpPpP","Npppn..p","bqQ..p..","krr....."] .black false false false false none
def m107 : Move := ⟨(0,1),(0,2),none⟩
private theorem legal107 : Legal p106 m107 := by decide
private theorem board107 : play p106 m107 = p107 := by apply eqPosition <;> decide
private theorem step107 : Next p106 p107 := ⟨m107,legal107,board107⟩

def p108 := snap #[".....B..",".PK.....","R.R.....","P.P.P.P.","p.pPpPpP","Np.pn..p","bqQ..p..","krr....."] .white false false false false none
def m108 : Move := ⟨(2,5),(2,4),none⟩
private theorem legal108 : Legal p107 m108 := by decide
private theorem board108 : play p107 m108 = p108 := by apply eqPosition <;> decide
private theorem step108 : Next p107 p108 := ⟨m108,legal108,board108⟩

def p109 := snap #[".....B..",".PK.....","R.R.....","P.P.P.P.","p.pPpPpP","NpQpn..p","bq...p..","krr....."] .black false false false false none
def m109 : Move := ⟨(2,6),(2,5),none⟩
private theorem legal109 : Legal p108 m109 := by decide
private theorem board109 : play p108 m109 = p109 := by apply eqPosition <;> decide
private theorem step109 : Next p108 p109 := ⟨m109,legal109,board109⟩

def p110 := snap #[".....B..",".PK.....","R.R.....","P.P.P.P.","p.pPpPpP","NpQp...p","bqn..p..","krr....."] .white false false false false none
def m110 : Move := ⟨(4,5),(2,6),none⟩
private theorem legal110 : Legal p109 m110 := by decide
private theorem board110 : play p109 m110 = p110 := by apply eqPosition <;> decide
private theorem step110 : Next p109 p110 := ⟨m110,legal110,board110⟩

def p111 := snap #[".....B..","..K.....","R.R.....","PPP.P.P.","p.pPpPpP","NpQp...p","bqn..p..","krr....."] .black false false false false (some (1,2))
def m111 : Move := ⟨(1,1),(1,3),none⟩
private theorem legal111 : Legal p110 m111 := by decide
private theorem board111 : play p110 m111 = p111 := by apply eqPosition <;> decide
private theorem step111 : Next p110 p111 := ⟨m111,legal111,board111⟩

def p112 := snap #[".....B..","..K.....","R.R.....","PPP.P.P.","p.pPpPpP","NpQp.p.p","bqn.....","krr....."] .white false false false false none
def m112 : Move := ⟨(5,6),(5,5),none⟩
private theorem legal112 : Legal p111 m112 := by decide
private theorem board112 : play p111 m112 = p112 := by apply eqPosition <;> decide
private theorem step112 : Next p111 p112 := ⟨m112,legal112,board112⟩

def p113 := snap #[".....B..","..K.....","R.R.....","P.P.P.P.","pPpPpPpP","NpQp.p.p","bqn.....","krr....."] .black false false false false none
def m113 : Move := ⟨(1,3),(1,4),none⟩
private theorem legal113 : Legal p112 m113 := by decide
private theorem board113 : play p112 m113 = p113 := by apply eqPosition <;> decide
private theorem step113 : Next p112 p113 := ⟨m113,legal113,board113⟩

def p114 := snap #[".....B..","..K.....","R.R.....","P.P.P.P.","pPpPpPpP","NpQp.p.p","bqn.....","kr.r...."] .white false false false false none
def m114 : Move := ⟨(2,7),(3,7),none⟩
private theorem legal114 : Legal p113 m114 := by decide
private theorem board114 : play p113 m114 = p114 := by apply eqPosition <;> decide
private theorem step114 : Next p113 p114 := ⟨m114,legal114,board114⟩

def p115 := snap #[".....B..","R.K.....","..R.....","P.P.P.P.","pPpPpPpP","NpQp.p.p","bqn.....","kr.r...."] .black false false false false none
def m115 : Move := ⟨(0,2),(0,1),none⟩
private theorem legal115 : Legal p114 m115 := by decide
private theorem board115 : play p114 m115 = p115 := by apply eqPosition <;> decide
private theorem step115 : Next p114 p115 := ⟨m115,legal115,board115⟩

def p116 := snap #[".....B..","R.K.....","..R.....","P.P.P.P.","pPpPpPpP","NpQp.p.p","bqn.....","krr....."] .white false false false false none
def m116 : Move := ⟨(3,7),(2,7),none⟩
private theorem legal116 : Legal p115 m116 := by decide
private theorem board116 : play p115 m116 = p116 := by apply eqPosition <;> decide
private theorem step116 : Next p115 p116 := ⟨m116,legal116,board116⟩

def p117 := snap #[".K...B..","R.......","..R.....","P.P.P.P.","pPpPpPpP","NpQp.p.p","bqn.....","krr....."] .black false false false false none
def m117 : Move := ⟨(2,1),(1,0),none⟩
private theorem legal117 : Legal p116 m117 := by decide
private theorem board117 : play p116 m117 = p117 := by apply eqPosition <;> decide
private theorem step117 : Next p116 p117 := ⟨m117,legal117,board117⟩

def p118 := snap #[".K...B..","R.......","..R.....","P.P.P.P.","pPpPpPpP","NpQp.p.p","bqn.....","kr.....r"] .white false false false false none
def m118 : Move := ⟨(2,7),(7,7),none⟩
private theorem legal118 : Legal p117 m118 := by decide
private theorem board118 : play p117 m118 = p118 := by apply eqPosition <;> decide
private theorem step118 : Next p117 p118 := ⟨m118,legal118,board118⟩

def p119 := snap #[".K...B..","R.......","..R.....","P.P.P.P.","pPpPpPpP",".pQp.p.p","bqN.....","kr.....r"] .black false false false false none
def m119 : Move := ⟨(0,5),(2,6),none⟩
private theorem legal119 : Legal p118 m119 := by decide
private theorem board119 : play p118 m119 = p119 := by apply eqPosition <;> decide
private theorem step119 : Next p118 p119 := ⟨m119,legal119,board119⟩

theorem terminal_mate : Checkmate p119 := by
  let := ChessExecutable.mateDec p119
  decide
private theorem alive118 : ¬ Dead p118 := fun d => d ⟨p119,.single step119,terminal_mate⟩
private theorem alive117 : ¬ Dead p117 := fun d => alive118 (board118 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal118)
private theorem alive116 : ¬ Dead p116 := fun d => alive117 (board117 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal117)
private theorem alive115 : ¬ Dead p115 := fun d => alive116 (board116 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal116)
private theorem alive114 : ¬ Dead p114 := fun d => alive115 (board115 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal115)
private theorem alive113 : ¬ Dead p113 := fun d => alive114 (board114 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal114)
private theorem alive112 : ¬ Dead p112 := fun d => alive113 (board113 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal113)
private theorem alive111 : ¬ Dead p111 := fun d => alive112 (board112 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal112)
private theorem alive110 : ¬ Dead p110 := fun d => alive111 (board111 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal111)
private theorem alive109 : ¬ Dead p109 := fun d => alive110 (board110 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal110)
private theorem alive108 : ¬ Dead p108 := fun d => alive109 (board109 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal109)
private theorem alive107 : ¬ Dead p107 := fun d => alive108 (board108 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal108)
private theorem alive106 : ¬ Dead p106 := fun d => alive107 (board107 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal107)
private theorem alive105 : ¬ Dead p105 := fun d => alive106 (board106 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal106)
private theorem alive104 : ¬ Dead p104 := fun d => alive105 (board105 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal105)
private theorem alive103 : ¬ Dead p103 := fun d => alive104 (board104 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal104)
private theorem alive102 : ¬ Dead p102 := fun d => alive103 (board103 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal103)
private theorem alive101 : ¬ Dead p101 := fun d => alive102 (board102 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal102)
private theorem alive100 : ¬ Dead p100 := fun d => alive101 (board101 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal101)
private theorem alive99 : ¬ Dead p99 := fun d => alive100 (board100 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal100)
private theorem alive98 : ¬ Dead p98 := fun d => alive99 (board99 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal99)
private theorem alive97 : ¬ Dead p97 := fun d => alive98 (board98 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal98)
private theorem alive96 : ¬ Dead p96 := fun d => alive97 (board97 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal97)
private theorem alive95 : ¬ Dead p95 := fun d => alive96 (board96 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal96)
private theorem alive94 : ¬ Dead p94 := fun d => alive95 (board95 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal95)
private theorem alive93 : ¬ Dead p93 := fun d => alive94 (board94 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal94)
private theorem alive92 : ¬ Dead p92 := fun d => alive93 (board93 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal93)
private theorem alive91 : ¬ Dead p91 := fun d => alive92 (board92 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal92)
private theorem alive90 : ¬ Dead p90 := fun d => alive91 (board91 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal91)
private theorem alive89 : ¬ Dead p89 := fun d => alive90 (board90 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal90)
private theorem alive88 : ¬ Dead p88 := fun d => alive89 (board89 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal89)
private theorem alive87 : ¬ Dead p87 := fun d => alive88 (board88 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal88)
private theorem alive86 : ¬ Dead p86 := fun d => alive87 (board87 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal87)
private theorem alive85 : ¬ Dead p85 := fun d => alive86 (board86 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal86)
private theorem alive84 : ¬ Dead p84 := fun d => alive85 (board85 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal85)
private theorem alive83 : ¬ Dead p83 := fun d => alive84 (board84 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal84)
private theorem alive82 : ¬ Dead p82 := fun d => alive83 (board83 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal83)
private theorem alive81 : ¬ Dead p81 := fun d => alive82 (board82 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal82)
private theorem alive80 : ¬ Dead p80 := fun d => alive81 (board81 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal81)
private theorem alive79 : ¬ Dead p79 := fun d => alive80 (board80 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal80)
private theorem alive78 : ¬ Dead p78 := fun d => alive79 (board79 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal79)
private theorem alive77 : ¬ Dead p77 := fun d => alive78 (board78 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal78)
private theorem alive76 : ¬ Dead p76 := fun d => alive77 (board77 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal77)
private theorem alive75 : ¬ Dead p75 := fun d => alive76 (board76 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal76)
private theorem alive74 : ¬ Dead p74 := fun d => alive75 (board75 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal75)
private theorem alive73 : ¬ Dead p73 := fun d => alive74 (board74 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal74)
private theorem alive72 : ¬ Dead p72 := fun d => alive73 (board73 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal73)
private theorem alive71 : ¬ Dead p71 := fun d => alive72 (board72 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal72)
private theorem alive70 : ¬ Dead p70 := fun d => alive71 (board71 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal71)
private theorem alive69 : ¬ Dead p69 := fun d => alive70 (board70 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal70)
private theorem alive68 : ¬ Dead p68 := fun d => alive69 (board69 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal69)
private theorem alive67 : ¬ Dead p67 := fun d => alive68 (board68 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal68)
private theorem alive66 : ¬ Dead p66 := fun d => alive67 (board67 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal67)
private theorem alive65 : ¬ Dead p65 := fun d => alive66 (board66 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal66)
private theorem alive64 : ¬ Dead p64 := fun d => alive65 (board65 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal65)
private theorem alive63 : ¬ Dead p63 := fun d => alive64 (board64 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal64)
private theorem alive62 : ¬ Dead p62 := fun d => alive63 (board63 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal63)
private theorem alive61 : ¬ Dead p61 := fun d => alive62 (board62 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal62)
private theorem alive60 : ¬ Dead p60 := fun d => alive61 (board61 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal61)
private theorem alive59 : ¬ Dead p59 := fun d => alive60 (board60 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal60)
private theorem alive58 : ¬ Dead p58 := fun d => alive59 (board59 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal59)
private theorem alive57 : ¬ Dead p57 := fun d => alive58 (board58 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal58)
private theorem alive56 : ¬ Dead p56 := fun d => alive57 (board57 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal57)
private theorem alive55 : ¬ Dead p55 := fun d => alive56 (board56 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal56)
private theorem alive54 : ¬ Dead p54 := fun d => alive55 (board55 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal55)
private theorem alive53 : ¬ Dead p53 := fun d => alive54 (board54 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal54)
private theorem alive52 : ¬ Dead p52 := fun d => alive53 (board53 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal53)
private theorem alive51 : ¬ Dead p51 := fun d => alive52 (board52 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal52)
private theorem alive50 : ¬ Dead p50 := fun d => alive51 (board51 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal51)
private theorem alive49 : ¬ Dead p49 := fun d => alive50 (board50 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal50)
private theorem alive48 : ¬ Dead p48 := fun d => alive49 (board49 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal49)
private theorem alive47 : ¬ Dead p47 := fun d => alive48 (board48 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal48)
private theorem alive46 : ¬ Dead p46 := fun d => alive47 (board47 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal47)
private theorem alive45 : ¬ Dead p45 := fun d => alive46 (board46 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal46)
private theorem alive44 : ¬ Dead p44 := fun d => alive45 (board45 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal45)
private theorem alive43 : ¬ Dead p43 := fun d => alive44 (board44 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal44)
private theorem alive42 : ¬ Dead p42 := fun d => alive43 (board43 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal43)
private theorem alive41 : ¬ Dead p41 := fun d => alive42 (board42 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal42)
private theorem alive40 : ¬ Dead p40 := fun d => alive41 (board41 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal41)
private theorem alive39 : ¬ Dead p39 := fun d => alive40 (board40 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal40)
private theorem alive38 : ¬ Dead p38 := fun d => alive39 (board39 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal39)
private theorem alive37 : ¬ Dead p37 := fun d => alive38 (board38 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal38)
private theorem alive36 : ¬ Dead p36 := fun d => alive37 (board37 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal37)
private theorem alive35 : ¬ Dead p35 := fun d => alive36 (board36 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal36)
private theorem alive34 : ¬ Dead p34 := fun d => alive35 (board35 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal35)
private theorem alive33 : ¬ Dead p33 := fun d => alive34 (board34 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal34)
private theorem alive32 : ¬ Dead p32 := fun d => alive33 (board33 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal33)
private theorem alive31 : ¬ Dead p31 := fun d => alive32 (board32 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal32)
private theorem alive30 : ¬ Dead p30 := fun d => alive31 (board31 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal31)
private theorem alive29 : ¬ Dead p29 := fun d => alive30 (board30 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal30)
private theorem alive28 : ¬ Dead p28 := fun d => alive29 (board29 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal29)
private theorem alive27 : ¬ Dead p27 := fun d => alive28 (board28 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal28)
private theorem alive26 : ¬ Dead p26 := fun d => alive27 (board27 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal27)
private theorem alive25 : ¬ Dead p25 := fun d => alive26 (board26 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal26)
private theorem alive24 : ¬ Dead p24 := fun d => alive25 (board25 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal25)
private theorem alive23 : ¬ Dead p23 := fun d => alive24 (board24 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal24)
private theorem alive22 : ¬ Dead p22 := fun d => alive23 (board23 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal23)
private theorem alive21 : ¬ Dead p21 := fun d => alive22 (board22 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal22)
private theorem alive20 : ¬ Dead p20 := fun d => alive21 (board21 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal21)
private theorem alive19 : ¬ Dead p19 := fun d => alive20 (board20 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal20)
private theorem alive18 : ¬ Dead p18 := fun d => alive19 (board19 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal19)
private theorem alive17 : ¬ Dead p17 := fun d => alive18 (board18 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal18)
private theorem alive16 : ¬ Dead p16 := fun d => alive17 (board17 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal17)
private theorem alive15 : ¬ Dead p15 := fun d => alive16 (board16 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal16)
private theorem alive14 : ¬ Dead p14 := fun d => alive15 (board15 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal15)
private theorem alive13 : ¬ Dead p13 := fun d => alive14 (board14 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal14)
private theorem alive12 : ¬ Dead p12 := fun d => alive13 (board13 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal13)
private theorem alive11 : ¬ Dead p11 := fun d => alive12 (board12 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal12)
private theorem alive10 : ¬ Dead p10 := fun d => alive11 (board11 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal11)
private theorem alive9 : ¬ Dead p9 := fun d => alive10 (board10 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal10)
private theorem alive8 : ¬ Dead p8 := fun d => alive9 (board9 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal9)
private theorem alive7 : ¬ Dead p7 := fun d => alive8 (board8 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal8)
private theorem alive6 : ¬ Dead p6 := fun d => alive7 (board7 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal7)
private theorem alive5 : ¬ Dead p5 := fun d => alive6 (board6 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal6)
private theorem alive4 : ¬ Dead p4 := fun d => alive5 (board5 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal5)
private theorem alive3 : ¬ Dead p3 := fun d => alive4 (board4 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal4)
private theorem alive2 : ¬ Dead p2 := fun d => alive3 (board3 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal3)
private theorem alive1 : ¬ Dead p1 := fun d => alive2 (board2 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal2)
private theorem alive0 : ¬ Dead p0 := fun d => alive1 (board1 ▸ ((ChessBishopRetro.dead_iff _).mp d).2 _ legal1)
private def keyAgrees (p : Position) (a b : Square) (q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.board a = q.board a ∧ p.board b = q.board b)

private theorem few_visits (g : Game) (a b : Square)
    (low : ((g.pos :: g.earlier).filter (keyAgrees g.pos a b)).length < 5) : ¬ Repeated 5 g := by
  rintro ⟨l,sub,ln,same⟩
  have yes : l.filter (keyAgrees g.pos a b) = l := by
    apply List.filter_eq_self.mpr
    intro q hq
    have eq := same q hq
    simp [keyAgrees, eq.1, eq.2.1]
  have count := (sub.filter (keyAgrees g.pos a b)).length_le
  rw [yes,ln] at count
  omega

private theorem live_of {g : Game} {m : Move} (hm : Legal g.pos m) (nd : ¬ Dead g.pos)
    (rep : ¬ Repeated 5 g) (clock : g.clock < 150) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|d|r|limit⟩)
  · exact mate.2 ⟨_,hm⟩
  · exact st.2 ⟨_,hm⟩
  · exact nd d
  · exact rep r
  · omega

/-- A play with exactly n legal moves; every move is made before any forced ending. -/
inductive Played : Game → Nat → Game → Prop where
  | stop (g : Game) : Played g 0 g
  | move {g h : Game} {n : Nat} (m : Move) : (∀ o, ¬ Ended g o) → Legal g.pos m →
      Played (g.next m) n h → Played g (n+1) h

private theorem eqGame {g h : Game} (pos : g.pos = h.pos) (clock : g.clock = h.clock)
    (past : g.earlier = h.earlier) : g = h := by cases g; cases h; congr


def g0 := initial
def g1 : Game := ⟨p1,1,p0 :: g0.earlier⟩
private theorem advance1 : g0.next m1 = g1 := eqGame board1 (by decide) rfl
private theorem live0 : ∀ o, ¬ Ended g0 o := live_of legal1 alive0 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
def g2 : Game := ⟨p2,0,p1 :: g1.earlier⟩
private theorem advance2 : g1.next m2 = g2 := eqGame board2 (by decide) rfl
private theorem live1 : ∀ o, ¬ Ended g1 o := live_of legal2 alive1 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
def g3 : Game := ⟨p3,1,p2 :: g2.earlier⟩
private theorem advance3 : g2.next m3 = g3 := eqGame board3 (by decide) rfl
private theorem live2 : ∀ o, ¬ Ended g2 o := live_of legal3 alive2 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
def g4 : Game := ⟨p4,2,p3 :: g3.earlier⟩
private theorem advance4 : g3.next m4 = g4 := eqGame board4 (by decide) rfl
private theorem live3 : ∀ o, ¬ Ended g3 o := live_of legal4 alive3 (few_visits _ (0,0) (2,2) (by decide)) (by decide)
def g5 : Game := ⟨p5,3,p4 :: g4.earlier⟩
private theorem advance5 : g4.next m5 = g5 := eqGame board5 (by decide) rfl
private theorem live4 : ∀ o, ¬ Ended g4 o := live_of legal5 alive4 (few_visits _ (0,0) (3,4) (by decide)) (by decide)
def g6 : Game := ⟨p6,0,p5 :: g5.earlier⟩
private theorem advance6 : g5.next m6 = g6 := eqGame board6 (by decide) rfl
private theorem live5 : ∀ o, ¬ Ended g5 o := live_of legal6 alive5 (few_visits _ (0,0) (1,3) (by decide)) (by decide)
def g7 : Game := ⟨p7,0,p6 :: g6.earlier⟩
private theorem advance7 : g6.next m7 = g7 := eqGame board7 (by decide) rfl
private theorem live6 : ∀ o, ¬ Ended g6 o := live_of legal7 alive6 (few_visits _ (0,0) (1,3) (by decide)) (by decide)
def g8 : Game := ⟨p8,0,p7 :: g7.earlier⟩
private theorem advance8 : g7.next m8 = g8 := eqGame board8 (by decide) rfl
private theorem live7 : ∀ o, ¬ Ended g7 o := live_of legal8 alive7 (few_visits _ (0,0) (7,1) (by decide)) (by decide)
def g9 : Game := ⟨p9,0,p8 :: g8.earlier⟩
private theorem advance9 : g8.next m9 = g9 := eqGame board9 (by decide) rfl
private theorem live8 : ∀ o, ¬ Ended g8 o := live_of legal9 alive8 (few_visits _ (0,0) (7,1) (by decide)) (by decide)
def g10 : Game := ⟨p10,0,p9 :: g9.earlier⟩
private theorem advance10 : g9.next m10 = g10 := eqGame board10 (by decide) rfl
private theorem live9 : ∀ o, ¬ Ended g9 o := live_of legal10 alive9 (few_visits _ (0,0) (3,1) (by decide)) (by decide)
def g11 : Game := ⟨p11,1,p10 :: g10.earlier⟩
private theorem advance11 : g10.next m11 = g11 := eqGame board11 (by decide) rfl
private theorem live10 : ∀ o, ¬ Ended g10 o := live_of legal11 alive10 (few_visits _ (0,0) (3,1) (by decide)) (by decide)
def g12 : Game := ⟨p12,0,p11 :: g11.earlier⟩
private theorem advance12 : g11.next m12 = g12 := eqGame board12 (by decide) rfl
private theorem live11 : ∀ o, ¬ Ended g11 o := live_of legal12 alive11 (few_visits _ (0,0) (2,0) (by decide)) (by decide)
def g13 : Game := ⟨p13,0,p12 :: g12.earlier⟩
private theorem advance13 : g12.next m13 = g13 := eqGame board13 (by decide) rfl
private theorem live12 : ∀ o, ¬ Ended g12 o := live_of legal13 alive12 (few_visits _ (0,0) (2,0) (by decide)) (by decide)
def g14 : Game := ⟨p14,1,p13 :: g13.earlier⟩
private theorem advance14 : g13.next m14 = g14 := eqGame board14 (by decide) rfl
private theorem live13 : ∀ o, ¬ Ended g13 o := live_of legal14 alive13 (few_visits _ (0,0) (4,1) (by decide)) (by decide)
def g15 : Game := ⟨p15,0,p14 :: g14.earlier⟩
private theorem advance15 : g14.next m15 = g15 := eqGame board15 (by decide) rfl
private theorem live14 : ∀ o, ¬ Ended g14 o := live_of legal15 alive14 (few_visits _ (0,0) (4,1) (by decide)) (by decide)
def g16 : Game := ⟨p16,1,p15 :: g15.earlier⟩
private theorem advance16 : g15.next m16 = g16 := eqGame board16 (by decide) rfl
private theorem live15 : ∀ o, ¬ Ended g15 o := live_of legal16 alive15 (few_visits _ (0,0) (0,1) (by decide)) (by decide)
def g17 : Game := ⟨p17,0,p16 :: g16.earlier⟩
private theorem advance17 : g16.next m17 = g17 := eqGame board17 (by decide) rfl
private theorem live16 : ∀ o, ¬ Ended g16 o := live_of legal17 alive16 (few_visits _ (0,0) (0,1) (by decide)) (by decide)
def g18 : Game := ⟨p18,1,p17 :: g17.earlier⟩
private theorem advance18 : g17.next m18 = g18 := eqGame board18 (by decide) rfl
private theorem live17 : ∀ o, ¬ Ended g17 o := live_of legal18 alive17 (few_visits _ (0,0) (2,1) (by decide)) (by decide)
def g19 : Game := ⟨p19,0,p18 :: g18.earlier⟩
private theorem advance19 : g18.next m19 = g19 := eqGame board19 (by decide) rfl
private theorem live18 : ∀ o, ¬ Ended g18 o := live_of legal19 alive18 (few_visits _ (0,0) (2,1) (by decide)) (by decide)
def g20 : Game := ⟨p20,1,p19 :: g19.earlier⟩
private theorem advance20 : g19.next m20 = g20 := eqGame board20 (by decide) rfl
private theorem live19 : ∀ o, ¬ Ended g19 o := live_of legal20 alive19 (few_visits _ (0,0) (3,4) (by decide)) (by decide)
def g21 : Game := ⟨p21,2,p20 :: g20.earlier⟩
private theorem advance21 : g20.next m21 = g21 := eqGame board21 (by decide) rfl
private theorem live20 : ∀ o, ¬ Ended g20 o := live_of legal21 alive20 (few_visits _ (0,0) (5,3) (by decide)) (by decide)
def g22 : Game := ⟨p22,3,p21 :: g21.earlier⟩
private theorem advance22 : g21.next m22 = g22 := eqGame board22 (by decide) rfl
private theorem live21 : ∀ o, ¬ Ended g21 o := live_of legal22 alive21 (few_visits _ (0,0) (6,0) (by decide)) (by decide)
def g23 : Game := ⟨p23,4,p22 :: g22.earlier⟩
private theorem advance23 : g22.next m23 = g23 := eqGame board23 (by decide) rfl
private theorem live22 : ∀ o, ¬ Ended g22 o := live_of legal23 alive22 (few_visits _ (0,0) (6,0) (by decide)) (by decide)
def g24 : Game := ⟨p24,5,p23 :: g23.earlier⟩
private theorem advance24 : g23.next m24 = g24 := eqGame board24 (by decide) rfl
private theorem live23 : ∀ o, ¬ Ended g23 o := live_of legal24 alive23 (few_visits _ (0,0) (5,3) (by decide)) (by decide)
def g25 : Game := ⟨p25,6,p24 :: g24.earlier⟩
private theorem advance25 : g24.next m25 = g25 := eqGame board25 (by decide) rfl
private theorem live24 : ∀ o, ¬ Ended g24 o := live_of legal25 alive24 (few_visits _ (0,0) (5,3) (by decide)) (by decide)
def g26 : Game := ⟨p26,7,p25 :: g25.earlier⟩
private theorem advance26 : g25.next m26 = g26 := eqGame board26 (by decide) rfl
private theorem live25 : ∀ o, ¬ Ended g25 o := live_of legal26 alive25 (few_visits _ (0,0) (6,5) (by decide)) (by decide)
def g27 : Game := ⟨p27,8,p26 :: g26.earlier⟩
private theorem advance27 : g26.next m27 = g27 := eqGame board27 (by decide) rfl
private theorem live26 : ∀ o, ¬ Ended g26 o := live_of legal27 alive26 (few_visits _ (0,0) (0,5) (by decide)) (by decide)
def g28 : Game := ⟨p28,0,p27 :: g27.earlier⟩
private theorem advance28 : g27.next m28 = g28 := eqGame board28 (by decide) rfl
private theorem live27 : ∀ o, ¬ Ended g27 o := live_of legal28 alive27 (few_visits _ (0,0) (7,3) (by decide)) (by decide)
def g29 : Game := ⟨p29,0,p28 :: g28.earlier⟩
private theorem advance29 : g28.next m29 = g29 := eqGame board29 (by decide) rfl
private theorem live28 : ∀ o, ¬ Ended g28 o := live_of legal29 alive28 (few_visits _ (0,0) (7,3) (by decide)) (by decide)
def g30 : Game := ⟨p30,1,p29 :: g29.earlier⟩
private theorem advance30 : g29.next m30 = g30 := eqGame board30 (by decide) rfl
private theorem live29 : ∀ o, ¬ Ended g29 o := live_of legal30 alive29 (few_visits _ (0,0) (6,1) (by decide)) (by decide)
def g31 : Game := ⟨p31,0,p30 :: g30.earlier⟩
private theorem advance31 : g30.next m31 = g31 := eqGame board31 (by decide) rfl
private theorem live30 : ∀ o, ¬ Ended g30 o := live_of legal31 alive30 (few_visits _ (0,0) (6,1) (by decide)) (by decide)
def g32 : Game := ⟨p32,1,p31 :: g31.earlier⟩
private theorem advance32 : g31.next m32 = g32 := eqGame board32 (by decide) rfl
private theorem live31 : ∀ o, ¬ Ended g31 o := live_of legal32 alive31 (few_visits _ (0,0) (5,1) (by decide)) (by decide)
def g33 : Game := ⟨p33,0,p32 :: g32.earlier⟩
private theorem advance33 : g32.next m33 = g33 := eqGame board33 (by decide) rfl
private theorem live32 : ∀ o, ¬ Ended g32 o := live_of legal33 alive32 (few_visits _ (0,0) (5,1) (by decide)) (by decide)
def g34 : Game := ⟨p34,1,p33 :: g33.earlier⟩
private theorem advance34 : g33.next m34 = g34 := eqGame board34 (by decide) rfl
private theorem live33 : ∀ o, ¬ Ended g33 o := live_of legal34 alive33 (few_visits _ (0,0) (5,3) (by decide)) (by decide)
def g35 : Game := ⟨p35,0,p34 :: g34.earlier⟩
private theorem advance35 : g34.next m35 = g35 := eqGame board35 (by decide) rfl
private theorem live34 : ∀ o, ¬ Ended g34 o := live_of legal35 alive34 (few_visits _ (0,0) (5,3) (by decide)) (by decide)
def g36 : Game := ⟨p36,1,p35 :: g35.earlier⟩
private theorem advance36 : g35.next m36 = g36 := eqGame board36 (by decide) rfl
private theorem live35 : ∀ o, ¬ Ended g35 o := live_of legal36 alive35 (few_visits _ (0,0) (5,4) (by decide)) (by decide)
def g37 : Game := ⟨p37,0,p36 :: g36.earlier⟩
private theorem advance37 : g36.next m37 = g37 := eqGame board37 (by decide) rfl
private theorem live36 : ∀ o, ¬ Ended g36 o := live_of legal37 alive36 (few_visits _ (0,0) (5,4) (by decide)) (by decide)
def g38 : Game := ⟨p38,1,p37 :: g37.earlier⟩
private theorem advance38 : g37.next m38 = g38 := eqGame board38 (by decide) rfl
private theorem live37 : ∀ o, ¬ Ended g37 o := live_of legal38 alive37 (few_visits _ (0,0) (7,3) (by decide)) (by decide)
def g39 : Game := ⟨p39,0,p38 :: g38.earlier⟩
private theorem advance39 : g38.next m39 = g39 := eqGame board39 (by decide) rfl
private theorem live38 : ∀ o, ¬ Ended g38 o := live_of legal39 alive38 (few_visits _ (0,0) (7,3) (by decide)) (by decide)
def g40 : Game := ⟨p40,1,p39 :: g39.earlier⟩
private theorem advance40 : g39.next m40 = g40 := eqGame board40 (by decide) rfl
private theorem live39 : ∀ o, ¬ Ended g39 o := live_of legal40 alive39 (few_visits _ (0,0) (7,4) (by decide)) (by decide)
def g41 : Game := ⟨p41,2,p40 :: g40.earlier⟩
private theorem advance41 : g40.next m41 = g41 := eqGame board41 (by decide) rfl
private theorem live40 : ∀ o, ¬ Ended g40 o := live_of legal41 alive40 (few_visits _ (0,0) (7,4) (by decide)) (by decide)
def g42 : Game := ⟨p42,3,p41 :: g41.earlier⟩
private theorem advance42 : g41.next m42 = g42 := eqGame board42 (by decide) rfl
private theorem live41 : ∀ o, ¬ Ended g41 o := live_of legal42 alive41 (few_visits _ (0,0) (4,0) (by decide)) (by decide)
def g43 : Game := ⟨p43,4,p42 :: g42.earlier⟩
private theorem advance43 : g42.next m43 = g43 := eqGame board43 (by decide) rfl
private theorem live42 : ∀ o, ¬ Ended g42 o := live_of legal43 alive42 (few_visits _ (0,0) (4,0) (by decide)) (by decide)
def g44 : Game := ⟨p44,5,p43 :: g43.earlier⟩
private theorem advance44 : g43.next m44 = g44 := eqGame board44 (by decide) rfl
private theorem live43 : ∀ o, ¬ Ended g43 o := live_of legal44 alive43 (few_visits _ (0,0) (3,2) (by decide)) (by decide)
def g45 : Game := ⟨p45,6,p44 :: g44.earlier⟩
private theorem advance45 : g44.next m45 = g45 := eqGame board45 (by decide) rfl
private theorem live44 : ∀ o, ¬ Ended g44 o := live_of legal45 alive44 (few_visits _ (0,0) (3,2) (by decide)) (by decide)
def g46 : Game := ⟨p46,7,p45 :: g45.earlier⟩
private theorem advance46 : g45.next m46 = g46 := eqGame board46 (by decide) rfl
private theorem live45 : ∀ o, ¬ Ended g45 o := live_of legal46 alive45 (few_visits _ (0,0) (2,2) (by decide)) (by decide)
def g47 : Game := ⟨p47,8,p46 :: g46.earlier⟩
private theorem advance47 : g46.next m47 = g47 := eqGame board47 (by decide) rfl
private theorem live46 : ∀ o, ¬ Ended g46 o := live_of legal47 alive46 (few_visits _ (0,0) (2,2) (by decide)) (by decide)
def g48 : Game := ⟨p48,9,p47 :: g47.earlier⟩
private theorem advance48 : g47.next m48 = g48 := eqGame board48 (by decide) rfl
private theorem live47 : ∀ o, ¬ Ended g47 o := live_of legal48 alive47 (few_visits _ (0,0) (1,2) (by decide)) (by decide)
def g49 : Game := ⟨p49,10,p48 :: g48.earlier⟩
private theorem advance49 : g48.next m49 = g49 := eqGame board49 (by decide) rfl
private theorem live48 : ∀ o, ¬ Ended g48 o := live_of legal49 alive48 (few_visits _ (0,0) (1,2) (by decide)) (by decide)
def g50 : Game := ⟨p50,11,p49 :: g49.earlier⟩
private theorem advance50 : g49.next m50 = g50 := eqGame board50 (by decide) rfl
private theorem live49 : ∀ o, ¬ Ended g49 o := live_of legal50 alive49 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
def g51 : Game := ⟨p51,12,p50 :: g50.earlier⟩
private theorem advance51 : g50.next m51 = g51 := eqGame board51 (by decide) rfl
private theorem live50 : ∀ o, ¬ Ended g50 o := live_of legal51 alive50 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
def g52 : Game := ⟨p52,13,p51 :: g51.earlier⟩
private theorem advance52 : g51.next m52 = g52 := eqGame board52 (by decide) rfl
private theorem live51 : ∀ o, ¬ Ended g51 o := live_of legal52 alive51 (few_visits _ (0,0) (1,2) (by decide)) (by decide)
def g53 : Game := ⟨p53,14,p52 :: g52.earlier⟩
private theorem advance53 : g52.next m53 = g53 := eqGame board53 (by decide) rfl
private theorem live52 : ∀ o, ¬ Ended g52 o := live_of legal53 alive52 (few_visits _ (0,0) (1,2) (by decide)) (by decide)
def g54 : Game := ⟨p54,15,p53 :: g53.earlier⟩
private theorem advance54 : g53.next m54 = g54 := eqGame board54 (by decide) rfl
private theorem live53 : ∀ o, ¬ Ended g53 o := live_of legal54 alive53 (few_visits _ (0,0) (6,0) (by decide)) (by decide)
def g55 : Game := ⟨p55,16,p54 :: g54.earlier⟩
private theorem advance55 : g54.next m55 = g55 := eqGame board55 (by decide) rfl
private theorem live54 : ∀ o, ¬ Ended g54 o := live_of legal55 alive54 (few_visits _ (0,0) (6,0) (by decide)) (by decide)
def g56 : Game := ⟨p56,0,p55 :: g55.earlier⟩
private theorem advance56 : g55.next m56 = g56 := eqGame board56 (by decide) rfl
private theorem live55 : ∀ o, ¬ Ended g55 o := live_of legal56 alive55 (few_visits _ (0,0) (6,2) (by decide)) (by decide)
def g57 : Game := ⟨p57,1,p56 :: g56.earlier⟩
private theorem advance57 : g56.next m57 = g57 := eqGame board57 (by decide) rfl
private theorem live56 : ∀ o, ¬ Ended g56 o := live_of legal57 alive56 (few_visits _ (0,0) (6,2) (by decide)) (by decide)
def g58 : Game := ⟨p58,2,p57 :: g57.earlier⟩
private theorem advance58 : g57.next m58 = g58 := eqGame board58 (by decide) rfl
private theorem live57 : ∀ o, ¬ Ended g57 o := live_of legal58 alive57 (few_visits _ (0,0) (2,5) (by decide)) (by decide)
def g59 : Game := ⟨p59,3,p58 :: g58.earlier⟩
private theorem advance59 : g58.next m59 = g59 := eqGame board59 (by decide) rfl
private theorem live58 : ∀ o, ¬ Ended g58 o := live_of legal59 alive58 (few_visits _ (0,0) (2,6) (by decide)) (by decide)
def g60 : Game := ⟨p60,4,p59 :: g59.earlier⟩
private theorem advance60 : g59.next m60 = g60 := eqGame board60 (by decide) rfl
private theorem live59 : ∀ o, ¬ Ended g59 o := live_of legal60 alive59 (few_visits _ (0,0) (5,2) (by decide)) (by decide)
def g61 : Game := ⟨p61,5,p60 :: g60.earlier⟩
private theorem advance61 : g60.next m61 = g61 := eqGame board61 (by decide) rfl
private theorem live60 : ∀ o, ¬ Ended g60 o := live_of legal61 alive60 (few_visits _ (0,0) (5,2) (by decide)) (by decide)
def g62 : Game := ⟨p62,6,p61 :: g61.earlier⟩
private theorem advance62 : g61.next m62 = g62 := eqGame board62 (by decide) rfl
private theorem live61 : ∀ o, ¬ Ended g61 o := live_of legal62 alive61 (few_visits _ (0,0) (2,2) (by decide)) (by decide)
def g63 : Game := ⟨p63,7,p62 :: g62.earlier⟩
private theorem advance63 : g62.next m63 = g63 := eqGame board63 (by decide) rfl
private theorem live62 : ∀ o, ¬ Ended g62 o := live_of legal63 alive62 (few_visits _ (0,0) (2,2) (by decide)) (by decide)
def g64 : Game := ⟨p64,8,p63 :: g63.earlier⟩
private theorem advance64 : g63.next m64 = g64 := eqGame board64 (by decide) rfl
private theorem live63 : ∀ o, ¬ Ended g63 o := live_of legal64 alive63 (few_visits _ (0,0) (3,0) (by decide)) (by decide)
def g65 : Game := ⟨p65,0,p64 :: g64.earlier⟩
private theorem advance65 : g64.next m65 = g65 := eqGame board65 (by decide) rfl
private theorem live64 : ∀ o, ¬ Ended g64 o := live_of legal65 alive64 (few_visits _ (0,0) (3,0) (by decide)) (by decide)
def g66 : Game := ⟨p66,1,p65 :: g65.earlier⟩
private theorem advance66 : g65.next m66 = g66 := eqGame board66 (by decide) rfl
private theorem live65 : ∀ o, ¬ Ended g65 o := live_of legal66 alive65 (few_visits _ (0,0) (2,4) (by decide)) (by decide)
def g67 : Game := ⟨p67,2,p66 :: g66.earlier⟩
private theorem advance67 : g66.next m67 = g67 := eqGame board67 (by decide) rfl
private theorem live66 : ∀ o, ¬ Ended g66 o := live_of legal67 alive66 (few_visits _ (0,0) (2,4) (by decide)) (by decide)
def g68 : Game := ⟨p68,3,p67 :: g67.earlier⟩
private theorem advance68 : g67.next m68 = g68 := eqGame board68 (by decide) rfl
private theorem live67 : ∀ o, ¬ Ended g67 o := live_of legal68 alive67 (few_visits _ (0,0) (1,3) (by decide)) (by decide)
def g69 : Game := ⟨p69,4,p68 :: g68.earlier⟩
private theorem advance69 : g68.next m69 = g69 := eqGame board69 (by decide) rfl
private theorem live68 : ∀ o, ¬ Ended g68 o := live_of legal69 alive68 (few_visits _ (0,0) (1,3) (by decide)) (by decide)
def g70 : Game := ⟨p70,5,p69 :: g69.earlier⟩
private theorem advance70 : g69.next m70 = g70 := eqGame board70 (by decide) rfl
private theorem live69 : ∀ o, ¬ Ended g69 o := live_of legal70 alive69 (few_visits _ (0,0) (1,4) (by decide)) (by decide)
def g71 : Game := ⟨p71,6,p70 :: g70.earlier⟩
private theorem advance71 : g70.next m71 = g71 := eqGame board71 (by decide) rfl
private theorem live70 : ∀ o, ¬ Ended g70 o := live_of legal71 alive70 (few_visits _ (0,0) (1,4) (by decide)) (by decide)
def g72 : Game := ⟨p72,7,p71 :: g71.earlier⟩
private theorem advance72 : g71.next m72 = g72 := eqGame board72 (by decide) rfl
private theorem live71 : ∀ o, ¬ Ended g71 o := live_of legal72 alive71 (few_visits _ (0,0) (1,3) (by decide)) (by decide)
def g73 : Game := ⟨p73,8,p72 :: g72.earlier⟩
private theorem advance73 : g72.next m73 = g73 := eqGame board73 (by decide) rfl
private theorem live72 : ∀ o, ¬ Ended g72 o := live_of legal73 alive72 (few_visits _ (0,0) (1,3) (by decide)) (by decide)
def g74 : Game := ⟨p74,9,p73 :: g73.earlier⟩
private theorem advance74 : g73.next m74 = g74 := eqGame board74 (by decide) rfl
private theorem live73 : ∀ o, ¬ Ended g73 o := live_of legal74 alive73 (few_visits _ (0,0) (1,6) (by decide)) (by decide)
def g75 : Game := ⟨p75,10,p74 :: g74.earlier⟩
private theorem advance75 : g74.next m75 = g75 := eqGame board75 (by decide) rfl
private theorem live74 : ∀ o, ¬ Ended g74 o := live_of legal75 alive74 (few_visits _ (3,0) (6,7) (by decide)) (by decide)
def g76 : Game := ⟨p76,11,p75 :: g75.earlier⟩
private theorem advance76 : g75.next m76 = g76 := eqGame board76 (by decide) rfl
private theorem live75 : ∀ o, ¬ Ended g75 o := live_of legal76 alive75 (few_visits _ (3,0) (6,7) (by decide)) (by decide)
def g77 : Game := ⟨p77,12,p76 :: g76.earlier⟩
private theorem advance77 : g76.next m77 = g77 := eqGame board77 (by decide) rfl
private theorem live76 : ∀ o, ¬ Ended g76 o := live_of legal77 alive76 (few_visits _ (2,4) (1,6) (by decide)) (by decide)
def g78 : Game := ⟨p78,0,p77 :: g77.earlier⟩
private theorem advance78 : g77.next m78 = g78 := eqGame board78 (by decide) rfl
private theorem live77 : ∀ o, ¬ Ended g77 o := live_of legal78 alive77 (few_visits _ (0,0) (3,5) (by decide)) (by decide)
def g79 : Game := ⟨p79,1,p78 :: g78.earlier⟩
private theorem advance79 : g78.next m79 = g79 := eqGame board79 (by decide) rfl
private theorem live78 : ∀ o, ¬ Ended g78 o := live_of legal79 alive78 (few_visits _ (0,0) (6,4) (by decide)) (by decide)
def g80 : Game := ⟨p80,2,p79 :: g79.earlier⟩
private theorem advance80 : g79.next m80 = g80 := eqGame board80 (by decide) rfl
private theorem live79 : ∀ o, ¬ Ended g79 o := live_of legal80 alive79 (few_visits _ (0,0) (6,4) (by decide)) (by decide)
def g81 : Game := ⟨p81,3,p80 :: g80.earlier⟩
private theorem advance81 : g80.next m81 = g81 := eqGame board81 (by decide) rfl
private theorem live80 : ∀ o, ¬ Ended g80 o := live_of legal81 alive80 (few_visits _ (0,0) (6,6) (by decide)) (by decide)
def g82 : Game := ⟨p82,4,p81 :: g81.earlier⟩
private theorem advance82 : g81.next m82 = g82 := eqGame board82 (by decide) rfl
private theorem live81 : ∀ o, ¬ Ended g81 o := live_of legal82 alive81 (few_visits _ (0,0) (6,6) (by decide)) (by decide)
def g83 : Game := ⟨p83,5,p82 :: g82.earlier⟩
private theorem advance83 : g82.next m83 = g83 := eqGame board83 (by decide) rfl
private theorem live82 : ∀ o, ¬ Ended g82 o := live_of legal83 alive82 (few_visits _ (0,0) (3,5) (by decide)) (by decide)
def g84 : Game := ⟨p84,6,p83 :: g83.earlier⟩
private theorem advance84 : g83.next m84 = g84 := eqGame board84 (by decide) rfl
private theorem live83 : ∀ o, ¬ Ended g83 o := live_of legal84 alive83 (few_visits _ (0,0) (2,6) (by decide)) (by decide)
def g85 : Game := ⟨p85,0,p84 :: g84.earlier⟩
private theorem advance85 : g84.next m85 = g85 := eqGame board85 (by decide) rfl
private theorem live84 : ∀ o, ¬ Ended g84 o := live_of legal85 alive84 (few_visits _ (0,0) (2,6) (by decide)) (by decide)
def g86 : Game := ⟨p86,0,p85 :: g85.earlier⟩
private theorem advance86 : g85.next m86 = g86 := eqGame board86 (by decide) rfl
private theorem live85 : ∀ o, ¬ Ended g85 o := live_of legal86 alive85 (few_visits _ (0,0) (2,7) (by decide)) (by decide)
def g87 : Game := ⟨p87,1,p86 :: g86.earlier⟩
private theorem advance87 : g86.next m87 = g87 := eqGame board87 (by decide) rfl
private theorem live86 : ∀ o, ¬ Ended g86 o := live_of legal87 alive86 (few_visits _ (0,0) (3,5) (by decide)) (by decide)
def g88 : Game := ⟨p88,2,p87 :: g87.earlier⟩
private theorem advance88 : g87.next m88 = g88 := eqGame board88 (by decide) rfl
private theorem live87 : ∀ o, ¬ Ended g87 o := live_of legal88 alive87 (few_visits _ (0,0) (3,5) (by decide)) (by decide)
def g89 : Game := ⟨p89,3,p88 :: g88.earlier⟩
private theorem advance89 : g88.next m89 = g89 := eqGame board89 (by decide) rfl
private theorem live88 : ∀ o, ¬ Ended g88 o := live_of legal89 alive88 (few_visits _ (0,0) (3,6) (by decide)) (by decide)
def g90 : Game := ⟨p90,0,p89 :: g89.earlier⟩
private theorem advance90 : g89.next m90 = g90 := eqGame board90 (by decide) rfl
private theorem live89 : ∀ o, ¬ Ended g89 o := live_of legal90 alive89 (few_visits _ (0,0) (3,6) (by decide)) (by decide)
def g91 : Game := ⟨p91,1,p90 :: g90.earlier⟩
private theorem advance91 : g90.next m91 = g91 := eqGame board91 (by decide) rfl
private theorem live90 : ∀ o, ¬ Ended g90 o := live_of legal91 alive90 (few_visits _ (0,0) (7,5) (by decide)) (by decide)
def g92 : Game := ⟨p92,2,p91 :: g91.earlier⟩
private theorem advance92 : g91.next m92 = g92 := eqGame board92 (by decide) rfl
private theorem live91 : ∀ o, ¬ Ended g91 o := live_of legal92 alive91 (few_visits _ (0,0) (7,5) (by decide)) (by decide)
def g93 : Game := ⟨p93,3,p92 :: g92.earlier⟩
private theorem advance93 : g92.next m93 = g93 := eqGame board93 (by decide) rfl
private theorem live92 : ∀ o, ¬ Ended g92 o := live_of legal93 alive92 (few_visits _ (0,0) (4,6) (by decide)) (by decide)
def g94 : Game := ⟨p94,4,p93 :: g93.earlier⟩
private theorem advance94 : g93.next m94 = g94 := eqGame board94 (by decide) rfl
private theorem live93 : ∀ o, ¬ Ended g93 o := live_of legal94 alive93 (few_visits _ (0,0) (4,6) (by decide)) (by decide)
def g95 : Game := ⟨p95,5,p94 :: g94.earlier⟩
private theorem advance95 : g94.next m95 = g95 := eqGame board95 (by decide) rfl
private theorem live94 : ∀ o, ¬ Ended g94 o := live_of legal95 alive94 (few_visits _ (3,5) (2,6) (by decide)) (by decide)
def g96 : Game := ⟨p96,6,p95 :: g95.earlier⟩
private theorem advance96 : g95.next m96 = g96 := eqGame board96 (by decide) rfl
private theorem live95 : ∀ o, ¬ Ended g95 o := live_of legal96 alive95 (few_visits _ (3,5) (6,7) (by decide)) (by decide)
def g97 : Game := ⟨p97,7,p96 :: g96.earlier⟩
private theorem advance97 : g96.next m97 = g97 := eqGame board97 (by decide) rfl
private theorem live96 : ∀ o, ¬ Ended g96 o := live_of legal97 alive96 (few_visits _ (0,0) (3,7) (by decide)) (by decide)
def g98 : Game := ⟨p98,8,p97 :: g97.earlier⟩
private theorem advance98 : g97.next m98 = g98 := eqGame board98 (by decide) rfl
private theorem live97 : ∀ o, ¬ Ended g97 o := live_of legal98 alive97 (few_visits _ (0,0) (3,7) (by decide)) (by decide)
def g99 : Game := ⟨p99,9,p98 :: g98.earlier⟩
private theorem advance99 : g98.next m99 = g99 := eqGame board99 (by decide) rfl
private theorem live98 : ∀ o, ¬ Ended g98 o := live_of legal99 alive98 (few_visits _ (0,0) (2,6) (by decide)) (by decide)
def g100 : Game := ⟨p100,10,p99 :: g99.earlier⟩
private theorem advance100 : g99.next m100 = g100 := eqGame board100 (by decide) rfl
private theorem live99 : ∀ o, ¬ Ended g99 o := live_of legal100 alive99 (few_visits _ (0,0) (2,6) (by decide)) (by decide)
def g101 : Game := ⟨p101,11,p100 :: g100.earlier⟩
private theorem advance101 : g100.next m101 = g101 := eqGame board101 (by decide) rfl
private theorem live100 : ∀ o, ¬ Ended g100 o := live_of legal101 alive100 (few_visits _ (0,0) (1,7) (by decide)) (by decide)
def g102 : Game := ⟨p102,12,p101 :: g101.earlier⟩
private theorem advance102 : g101.next m102 = g102 := eqGame board102 (by decide) rfl
private theorem live101 : ∀ o, ¬ Ended g101 o := live_of legal102 alive101 (few_visits _ (0,0) (1,7) (by decide)) (by decide)
def g103 : Game := ⟨p103,13,p102 :: g102.earlier⟩
private theorem advance103 : g102.next m103 = g103 := eqGame board103 (by decide) rfl
private theorem live102 : ∀ o, ¬ Ended g102 o := live_of legal103 alive102 (few_visits _ (0,0) (0,6) (by decide)) (by decide)
def g104 : Game := ⟨p104,14,p103 :: g103.earlier⟩
private theorem advance104 : g103.next m104 = g104 := eqGame board104 (by decide) rfl
private theorem live103 : ∀ o, ¬ Ended g103 o := live_of legal104 alive103 (few_visits _ (0,0) (2,1) (by decide)) (by decide)
def g105 : Game := ⟨p105,15,p104 :: g104.earlier⟩
private theorem advance105 : g104.next m105 = g105 := eqGame board105 (by decide) rfl
private theorem live104 : ∀ o, ¬ Ended g104 o := live_of legal105 alive104 (few_visits _ (0,0) (2,1) (by decide)) (by decide)
def g106 : Game := ⟨p106,16,p105 :: g105.earlier⟩
private theorem advance106 : g105.next m106 = g106 := eqGame board106 (by decide) rfl
private theorem live105 : ∀ o, ¬ Ended g105 o := live_of legal106 alive105 (few_visits _ (0,0) (0,1) (by decide)) (by decide)
def g107 : Game := ⟨p107,17,p106 :: g106.earlier⟩
private theorem advance107 : g106.next m107 = g107 := eqGame board107 (by decide) rfl
private theorem live106 : ∀ o, ¬ Ended g106 o := live_of legal107 alive106 (few_visits _ (0,0) (0,1) (by decide)) (by decide)
def g108 : Game := ⟨p108,0,p107 :: g107.earlier⟩
private theorem advance108 : g107.next m108 = g108 := eqGame board108 (by decide) rfl
private theorem live107 : ∀ o, ¬ Ended g107 o := live_of legal108 alive107 (few_visits _ (2,1) (6,7) (by decide)) (by decide)
def g109 : Game := ⟨p109,1,p108 :: g108.earlier⟩
private theorem advance109 : g108.next m109 = g109 := eqGame board109 (by decide) rfl
private theorem live108 : ∀ o, ¬ Ended g108 o := live_of legal109 alive108 (few_visits _ (0,0) (2,4) (by decide)) (by decide)
def g110 : Game := ⟨p110,2,p109 :: g109.earlier⟩
private theorem advance110 : g109.next m110 = g110 := eqGame board110 (by decide) rfl
private theorem live109 : ∀ o, ¬ Ended g109 o := live_of legal110 alive109 (few_visits _ (0,0) (2,4) (by decide)) (by decide)
def g111 : Game := ⟨p111,0,p110 :: g110.earlier⟩
private theorem advance111 : g110.next m111 = g111 := eqGame board111 (by decide) rfl
private theorem live110 : ∀ o, ¬ Ended g110 o := live_of legal111 alive110 (few_visits _ (0,0) (2,5) (by decide)) (by decide)
def g112 : Game := ⟨p112,0,p111 :: g111.earlier⟩
private theorem advance112 : g111.next m112 = g112 := eqGame board112 (by decide) rfl
private theorem live111 : ∀ o, ¬ Ended g111 o := live_of legal112 alive111 (few_visits _ (0,0) (1,1) (by decide)) (by decide)
def g113 : Game := ⟨p113,0,p112 :: g112.earlier⟩
private theorem advance113 : g112.next m113 = g113 := eqGame board113 (by decide) rfl
private theorem live112 : ∀ o, ¬ Ended g112 o := live_of legal113 alive112 (few_visits _ (0,0) (1,1) (by decide)) (by decide)
def g114 : Game := ⟨p114,1,p113 :: g113.earlier⟩
private theorem advance114 : g113.next m114 = g114 := eqGame board114 (by decide) rfl
private theorem live113 : ∀ o, ¬ Ended g113 o := live_of legal114 alive113 (few_visits _ (0,0) (1,4) (by decide)) (by decide)
def g115 : Game := ⟨p115,2,p114 :: g114.earlier⟩
private theorem advance115 : g114.next m115 = g115 := eqGame board115 (by decide) rfl
private theorem live114 : ∀ o, ¬ Ended g114 o := live_of legal115 alive114 (few_visits _ (0,0) (1,4) (by decide)) (by decide)
def g116 : Game := ⟨p116,3,p115 :: g115.earlier⟩
private theorem advance116 : g115.next m116 = g116 := eqGame board116 (by decide) rfl
private theorem live115 : ∀ o, ¬ Ended g115 o := live_of legal116 alive115 (few_visits _ (0,0) (3,7) (by decide)) (by decide)
def g117 : Game := ⟨p117,4,p116 :: g116.earlier⟩
private theorem advance117 : g116.next m117 = g117 := eqGame board117 (by decide) rfl
private theorem live116 : ∀ o, ¬ Ended g116 o := live_of legal117 alive116 (few_visits _ (0,1) (1,1) (by decide)) (by decide)
def g118 : Game := ⟨p118,5,p117 :: g117.earlier⟩
private theorem advance118 : g117.next m118 = g118 := eqGame board118 (by decide) rfl
private theorem live117 : ∀ o, ¬ Ended g117 o := live_of legal118 alive117 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
def g119 : Game := ⟨p119,0,p118 :: g118.earlier⟩
private theorem advance119 : g118.next m119 = g119 := eqGame board119 (by decide) rfl
private theorem live118 : ∀ o, ¬ Ended g118 o := live_of legal119 alive118 (few_visits _ (0,0) (1,0) (by decide)) (by decide)
theorem actual_play : Played initial 116 g116 := by
  apply Played.move m1 live0 legal1
  rw [advance1]
  apply Played.move m2 live1 legal2
  rw [advance2]
  apply Played.move m3 live2 legal3
  rw [advance3]
  apply Played.move m4 live3 legal4
  rw [advance4]
  apply Played.move m5 live4 legal5
  rw [advance5]
  apply Played.move m6 live5 legal6
  rw [advance6]
  apply Played.move m7 live6 legal7
  rw [advance7]
  apply Played.move m8 live7 legal8
  rw [advance8]
  apply Played.move m9 live8 legal9
  rw [advance9]
  apply Played.move m10 live9 legal10
  rw [advance10]
  apply Played.move m11 live10 legal11
  rw [advance11]
  apply Played.move m12 live11 legal12
  rw [advance12]
  apply Played.move m13 live12 legal13
  rw [advance13]
  apply Played.move m14 live13 legal14
  rw [advance14]
  apply Played.move m15 live14 legal15
  rw [advance15]
  apply Played.move m16 live15 legal16
  rw [advance16]
  apply Played.move m17 live16 legal17
  rw [advance17]
  apply Played.move m18 live17 legal18
  rw [advance18]
  apply Played.move m19 live18 legal19
  rw [advance19]
  apply Played.move m20 live19 legal20
  rw [advance20]
  apply Played.move m21 live20 legal21
  rw [advance21]
  apply Played.move m22 live21 legal22
  rw [advance22]
  apply Played.move m23 live22 legal23
  rw [advance23]
  apply Played.move m24 live23 legal24
  rw [advance24]
  apply Played.move m25 live24 legal25
  rw [advance25]
  apply Played.move m26 live25 legal26
  rw [advance26]
  apply Played.move m27 live26 legal27
  rw [advance27]
  apply Played.move m28 live27 legal28
  rw [advance28]
  apply Played.move m29 live28 legal29
  rw [advance29]
  apply Played.move m30 live29 legal30
  rw [advance30]
  apply Played.move m31 live30 legal31
  rw [advance31]
  apply Played.move m32 live31 legal32
  rw [advance32]
  apply Played.move m33 live32 legal33
  rw [advance33]
  apply Played.move m34 live33 legal34
  rw [advance34]
  apply Played.move m35 live34 legal35
  rw [advance35]
  apply Played.move m36 live35 legal36
  rw [advance36]
  apply Played.move m37 live36 legal37
  rw [advance37]
  apply Played.move m38 live37 legal38
  rw [advance38]
  apply Played.move m39 live38 legal39
  rw [advance39]
  apply Played.move m40 live39 legal40
  rw [advance40]
  apply Played.move m41 live40 legal41
  rw [advance41]
  apply Played.move m42 live41 legal42
  rw [advance42]
  apply Played.move m43 live42 legal43
  rw [advance43]
  apply Played.move m44 live43 legal44
  rw [advance44]
  apply Played.move m45 live44 legal45
  rw [advance45]
  apply Played.move m46 live45 legal46
  rw [advance46]
  apply Played.move m47 live46 legal47
  rw [advance47]
  apply Played.move m48 live47 legal48
  rw [advance48]
  apply Played.move m49 live48 legal49
  rw [advance49]
  apply Played.move m50 live49 legal50
  rw [advance50]
  apply Played.move m51 live50 legal51
  rw [advance51]
  apply Played.move m52 live51 legal52
  rw [advance52]
  apply Played.move m53 live52 legal53
  rw [advance53]
  apply Played.move m54 live53 legal54
  rw [advance54]
  apply Played.move m55 live54 legal55
  rw [advance55]
  apply Played.move m56 live55 legal56
  rw [advance56]
  apply Played.move m57 live56 legal57
  rw [advance57]
  apply Played.move m58 live57 legal58
  rw [advance58]
  apply Played.move m59 live58 legal59
  rw [advance59]
  apply Played.move m60 live59 legal60
  rw [advance60]
  apply Played.move m61 live60 legal61
  rw [advance61]
  apply Played.move m62 live61 legal62
  rw [advance62]
  apply Played.move m63 live62 legal63
  rw [advance63]
  apply Played.move m64 live63 legal64
  rw [advance64]
  apply Played.move m65 live64 legal65
  rw [advance65]
  apply Played.move m66 live65 legal66
  rw [advance66]
  apply Played.move m67 live66 legal67
  rw [advance67]
  apply Played.move m68 live67 legal68
  rw [advance68]
  apply Played.move m69 live68 legal69
  rw [advance69]
  apply Played.move m70 live69 legal70
  rw [advance70]
  apply Played.move m71 live70 legal71
  rw [advance71]
  apply Played.move m72 live71 legal72
  rw [advance72]
  apply Played.move m73 live72 legal73
  rw [advance73]
  apply Played.move m74 live73 legal74
  rw [advance74]
  apply Played.move m75 live74 legal75
  rw [advance75]
  apply Played.move m76 live75 legal76
  rw [advance76]
  apply Played.move m77 live76 legal77
  rw [advance77]
  apply Played.move m78 live77 legal78
  rw [advance78]
  apply Played.move m79 live78 legal79
  rw [advance79]
  apply Played.move m80 live79 legal80
  rw [advance80]
  apply Played.move m81 live80 legal81
  rw [advance81]
  apply Played.move m82 live81 legal82
  rw [advance82]
  apply Played.move m83 live82 legal83
  rw [advance83]
  apply Played.move m84 live83 legal84
  rw [advance84]
  apply Played.move m85 live84 legal85
  rw [advance85]
  apply Played.move m86 live85 legal86
  rw [advance86]
  apply Played.move m87 live86 legal87
  rw [advance87]
  apply Played.move m88 live87 legal88
  rw [advance88]
  apply Played.move m89 live88 legal89
  rw [advance89]
  apply Played.move m90 live89 legal90
  rw [advance90]
  apply Played.move m91 live90 legal91
  rw [advance91]
  apply Played.move m92 live91 legal92
  rw [advance92]
  apply Played.move m93 live92 legal93
  rw [advance93]
  apply Played.move m94 live93 legal94
  rw [advance94]
  apply Played.move m95 live94 legal95
  rw [advance95]
  apply Played.move m96 live95 legal96
  rw [advance96]
  apply Played.move m97 live96 legal97
  rw [advance97]
  apply Played.move m98 live97 legal98
  rw [advance98]
  apply Played.move m99 live98 legal99
  rw [advance99]
  apply Played.move m100 live99 legal100
  rw [advance100]
  apply Played.move m101 live100 legal101
  rw [advance101]
  apply Played.move m102 live101 legal102
  rw [advance102]
  apply Played.move m103 live102 legal103
  rw [advance103]
  apply Played.move m104 live103 legal104
  rw [advance104]
  apply Played.move m105 live104 legal105
  rw [advance105]
  apply Played.move m106 live105 legal106
  rw [advance106]
  apply Played.move m107 live106 legal107
  rw [advance107]
  apply Played.move m108 live107 legal108
  rw [advance108]
  apply Played.move m109 live108 legal109
  rw [advance109]
  apply Played.move m110 live109 legal110
  rw [advance110]
  apply Played.move m111 live110 legal111
  rw [advance111]
  apply Played.move m112 live111 legal112
  rw [advance112]
  apply Played.move m113 live112 legal113
  rw [advance113]
  apply Played.move m114 live113 legal114
  rw [advance114]
  apply Played.move m115 live114 legal115
  rw [advance115]
  apply Played.move m116 live115 legal116
  rw [advance116]
  exact .stop _
theorem nondead : ¬ Dead p116 := alive116

#print axioms actual_play
#print axioms nondead
#print axioms terminal_mate
end ChessKnightLine
