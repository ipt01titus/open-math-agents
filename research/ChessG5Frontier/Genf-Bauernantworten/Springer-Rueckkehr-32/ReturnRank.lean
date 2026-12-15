import ClockRootTest
/-! Rank and color reversal, adapted from the earlier ChessRankSwap, ChessRankMoves and ChessRankOutcome modules. -/

namespace ChessRankSwap
open OMA.S_wp_first_move_advantage_in_chess
def rr (r : Fin 8) : Fin 8 := ⟨7-r.val,by omega⟩
def sq (s : Square) : Square := (s.1,rr s.2)
def pc (v : Piece) : Piece := ⟨v.color.other,v.kind⟩
def bd (b : Board) : Board := fun s => (b (sq s)).map pc
def pos (p : Position) : Position :=
  ⟨bd p.board,p.turn.other,fun c => p.castleShort c.other,fun c => p.castleLong c.other,p.enPassant.map sq⟩
def mv (m : Move) : Move := ⟨sq m.src,sq m.dst,m.promotion⟩
@[simp] theorem other2 (c : Color) : c.other.other = c := by cases c <;> rfl
@[simp] theorem rr2 (r : Fin 8) : rr (rr r) = r := by apply Fin.ext; simp [rr]; omega
@[simp] theorem sq2 (s : Square) : sq (sq s) = s := by cases s; simp [sq]
@[simp] theorem pc2 (v : Piece) : pc (pc v) = v := by cases v; simp [pc]
@[simp] theorem mv2 (m : Move) : mv (mv m) = m := by cases m; simp [mv]
@[simp] theorem applies (b : Board) (s : Square) : bd b (sq s) = (b s).map pc := by simp [bd]
@[simp] theorem bd2 (b : Board) : bd (bd b) = b := by
  funext s
  change ((b (sq (sq s))).map pc).map pc = b s
  rw [sq2]; cases h : b s <;> simp
@[simp] theorem pos2 (p : Position) : pos (pos p) = p := by
  obtain ⟨b,t,sh,lo,ep⟩ := p
  cases ep <;> simp [pos]
@[simp] theorem sq_inj {a b : Square} : sq a = sq b ↔ a=b :=
  ⟨fun h => by simpa using congrArg sq h,congrArg sq⟩
@[simp] theorem rank_inj {a b : Fin 8} : rr a = rr b ↔ a=b :=
  ⟨fun h => by simpa using congrArg rr h,congrArg rr⟩
@[simp] theorem color_inj {a b : Color} : a.other = b.other ↔ a=b :=
  ⟨fun h => by simpa using congrArg Color.other h,congrArg Color.other⟩
@[simp] theorem piece_inj {a b : Piece} : pc a = pc b ↔ a=b :=
  ⟨fun h => by simpa using congrArg pc h,congrArg pc⟩
@[simp] theorem fr (s : Square) : fileOf (sq s) = fileOf s := rfl
@[simp] theorem rk (s : Square) : rankOf (sq s) = 7-rankOf s := by simp [rankOf,sq,rr]; omega
@[simp] theorem fd (a b : Square) : fileDist (sq a) (sq b) = fileDist a b := rfl
@[simp] theorem rd (a b : Square) : rankDist (sq a) (sq b) = rankDist a b := by
  simp only [rankDist,rk]
  rw [show 7-rankOf a-(7-rankOf b) = -(rankOf a-rankOf b) by omega,Int.natAbs_neg]
@[simp] theorem home (c : Color) : homeRank c.other = rr (homeRank c) := by cases c <;> rfl
@[simp] theorem pawn (c : Color) : pawnRank c.other = rr (pawnRank c) := by cases c <;> rfl
@[simp] theorem passed (c : Color) : passedRank c.other = rr (passedRank c) := by cases c <;> rfl
@[simp] theorem last (c : Color) : lastRank c.other = rr (lastRank c) := by cases c <;> rfl
@[simp] theorem fwd (c : Color) : forward c.other = -forward c := by cases c <;> rfl

theorem betweenF {a b c : Square} (h : Between a b c) : Between (sq a) (sq b) (sq c) := by
  obtain ⟨dx,dy,k,n,x,y,hk,hn,bx,by',cx,cy⟩ := h
  refine ⟨dx,-dy,k,n,x,by simpa using y,hk,hn,?_,?_,?_,?_⟩
  · simpa using bx
  · simp only [rk,mul_neg]; omega
  · simpa using cx
  · simp only [rk,mul_neg]; omega
@[simp] theorem between_iff (a b c : Square) : Between (sq a) (sq b) (sq c) ↔ Between a b c :=
  ⟨fun h => by simpa using betweenF h,betweenF⟩
theorem clearF {b : Board} {a z : Square} (h : Clear b a z) : Clear (bd b) (sq a) (sq z) := by
  intro m hm
  have hh : Between a (sq m) z := by simpa using betweenF hm
  simp [bd,h _ hh]
@[simp] theorem clear_iff (b : Board) (a z : Square) : Clear (bd b) (sq a) (sq z) ↔ Clear b a z :=
  ⟨fun h => by simpa using clearF h,clearF⟩
@[simp] theorem diag (t : Color) (a b : Square) : PawnDiagonal t.other (sq a) (sq b) ↔ PawnDiagonal t a b := by
  simp only [PawnDiagonal,fd,rk,fwd]; omega
@[simp] theorem reaches (b : Board) (v : Piece) (a z : Square) :
    Reaches (bd b) (pc v) (sq a) (sq z) ↔ Reaches b v a z := by
  obtain ⟨c,k⟩ := v; cases k <;> simp [Reaches,pc,KingStep,KnightJump,BishopLine,RookLine]
theorem attacksF {b : Board} {c : Color} {s : Square} (h : Attacked b c s) : Attacked (bd b) c.other (sq s) := by
  obtain ⟨a,p,atA,side,hit⟩ := h
  exact ⟨sq a,pc p,by simp [atA],congrArg Color.other side,(reaches ..).mpr hit⟩
@[simp] theorem attacks (b : Board) (c : Color) (s : Square) : Attacked (bd b) c.other (sq s) ↔ Attacked b c s :=
  ⟨fun h => by simpa using attacksF h,attacksF⟩
theorem checkF {b : Board} {c : Color} (h : InCheck b c) : InCheck (bd b) c.other := by
  obtain ⟨s,king,hits⟩ := h
  exact ⟨sq s,by simp [king,pc],by simpa only [other2] using attacksF hits⟩
@[simp] theorem check_iff (b : Board) (c : Color) : InCheck (bd b) c.other ↔ InCheck b c :=
  ⟨fun h => by simpa using checkF h,checkF⟩
end ChessRankSwap
namespace ChessRankSwap
open OMA.S_wp_first_move_advantage_in_chess
@[simp] theorem sx (s : Square) : (sq s).1 = s.1 := rfl
@[simp] theorem sy (s : Square) : (sq s).2 = rr s.2 := rfl
@[simp] theorem coord (f r : Fin 8) : ((f,rr r) : Square) = sq (f,r) := rfl
@[simp] theorem asPiece (v : Option Piece) (q : Piece) : v.map pc = some (pc q) ↔ v = some q := by
  cases v <;> simp
@[simp] theorem specific (v : Option Piece) (t : Color) (k : Kind) :
    v.map pc = some ⟨t.other,k⟩ ↔ v = some ⟨t,k⟩ := asPiece v ⟨t,k⟩
@[simp] theorem asSquare (v : Option Square) (s : Square) : v.map sq = some (sq s) ↔ v = some s := by
  cases v <;> simp
theorem victim (v : Option Piece) (t : Color) :
    (∃ q, v.map pc = some q ∧ q.color = t.other) ↔ ∃ q, v = some q ∧ q.color = t := by
  cases v with
  | none => simp
  | some p => simp [pc]
theorem friendly (v : Option Piece) (t : Color) :
    (∀ q, v.map pc = some q → q.color ≠ t.other) ↔ ∀ q, v = some q → q.color ≠ t := by
  cases v with
  | none => simp
  | some p => simp [pc]
theorem pawnRule (p : Position) (m : Move) : PawnMove (pos p) (mv m) ↔ PawnMove p m := by
  unfold PawnMove
  simp only [pos,mv,fr,rk,fwd,applies,Option.map_eq_none_iff,sy,pawn,rank_inj,sx,
    passed,coord,diag,asSquare,last]
  rw [show (∃ q, (p.board m.dst).map pc = some q ∧ q.color = p.turn.other.other) ↔
    (∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) from victim _ p.turn.other]
  have one (a b d : Int) : (7-a = 7-b + -d) ↔ a=b+d := by omega
  have two (a b d : Int) : (7-a = 7-b + 2 * -d) ↔ a=b+2*d := by omega
  simp only [one,two]
theorem shortRule (p : Position) (m : Move) : CastleShort (pos p) (mv m) ↔ CastleShort p m := by
  simp only [CastleShort,pos,mv,other2,home,coord,sq_inj,applies,specific,Option.map_eq_none_iff]
  have att (f : Fin 8) := attacks p.board p.turn.other (f,homeRank p.turn)
  simp only [other2] at att
  simp only [att]
theorem longRule (p : Position) (m : Move) : CastleLong (pos p) (mv m) ↔ CastleLong p m := by
  simp only [CastleLong,pos,mv,other2,home,coord,sq_inj,applies,specific,Option.map_eq_none_iff]
  have att (f : Fin 8) := attacks p.board p.turn.other (f,homeRank p.turn)
  simp only [other2] at att
  simp only [att]
theorem pseudoF {p : Position} {m : Move} (ok : PseudoLegal p m) : PseudoLegal (pos p) (mv m) := by
  obtain ⟨v,src,t,dst,rule⟩ := ok
  refine ⟨pc v,by simp [pos,mv,src],congrArg Color.other t,?_,?_⟩
  · change ∀ q, bd p.board (sq m.dst) = some q → q.color ≠ p.turn.other
    rw [applies]; exact (friendly _ _).mpr dst
  · change (if v.kind = .pawn then PawnMove (pos p) (mv m) else m.promotion = none ∧
        (Reaches (bd p.board) (pc v) (sq m.src) (sq m.dst) ∨
          (v.kind = .king ∧ (CastleShort (pos p) (mv m) ∨ CastleLong (pos p) (mv m))))) 
    simpa only [pawnRule,reaches,shortRule,longRule] using rule

def promoted (k : Option Kind) (v : Piece) : Piece := match k with
  | some n => ⟨v.color,n⟩ | none => v
def moved (p : Position) (m : Move) := (p.board m.src).map (promoted m.promotion)
def firstBoard (p : Position) (m : Move) : Board :=
  Function.update (Function.update p.board m.src none) m.dst (moved p m)
def epTest (p : Position) (m : Move) :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none
def middleBoard (p : Position) (m : Move) : Board :=
  if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
    Function.update (firstBoard p m) (m.dst.1,m.src.2) none else firstBoard p m
theorem update (b : Board) (s : Square) (v : Option Piece) :
    Function.update (bd b) (sq s) (v.map pc) = bd (Function.update b s v) := by
  funext t
  by_cases eq : sq t = s
  · have eq' : t = sq s := by simpa using congrArg sq eq
    subst t; simp [bd]
  · have ne : t ≠ sq s := fun h => eq (by rw [h,sq2])
    simp [bd,Function.update_of_ne,ne,eq]
theorem updateN (b : Board) (s : Square) :
    Function.update (bd b) (sq s) none = bd (Function.update b s none) := update b s none
theorem updateP (b : Board) (s : Square) (t : Color) (k : Kind) :
    Function.update (bd b) (sq s) (some ⟨t.other,k⟩) = bd (Function.update b s (some ⟨t,k⟩)) :=
  update b s (some ⟨t,k⟩)
theorem movedF (p : Position) (m : Move) : moved (pos p) (mv m) = (moved p m).map pc := by
  unfold moved
  simp only [pos,mv,applies]
  cases h : p.board m.src with
  | none => rfl
  | some v => cases h' : m.promotion <;> rfl
theorem firstF (p : Position) (m : Move) : firstBoard (pos p) (mv m) = bd (firstBoard p m) := by
  unfold firstBoard
  rw [movedF]; change Function.update (Function.update (bd p.board) (sq m.src) none) (sq m.dst) _ = _
  rw [updateN,update]
theorem middleF (p : Position) (m : Move) : middleBoard (pos p) (mv m) = bd (middleBoard p m) := by
  unfold middleBoard
  rw [firstF]
  simp only [pos,mv,applies,specific,sx,sy,coord,Option.map_eq_none_iff]
  split <;> rename_i h
  · exact updateN _ _
  · rfl

theorem boardF (p : Position) (m : Move) : (play (pos p) (mv m)).board = bd (play p m).board := by
  let castle := fun (p : Position) (m : Move) (f : Fin 8) =>
    p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (f,homeRank p.turn)
  let result := fun (p : Position) (m : Move) =>
    if p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn) then
      Function.update (Function.update (middleBoard p m) (7,homeRank p.turn) none) (5,homeRank p.turn) (some ⟨p.turn,.rook⟩)
    else if p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn) then
      Function.update (Function.update (middleBoard p m) (0,homeRank p.turn) none) (3,homeRank p.turn) (some ⟨p.turn,.rook⟩)
    else middleBoard p m
  change result (pos p) (mv m) = bd (result p m)
  dsimp only [result]; rw [middleF]
  simp only [pos,mv,applies,specific,home,coord,sq_inj]
  by_cases s : castle p m 6
  · simp only [castle] at s
    rw [if_pos s,if_pos s,updateN,updateP]
  · simp only [castle] at s
    rw [if_neg s,if_neg s]
    split <;> rename_i h
    · rw [updateN,updateP]
    · rfl
end ChessRankSwap
namespace ChessRankSwap
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessRestart
private theorem posExt {p q : Position} (b : p.board = q.board) (t : p.turn = q.turn)
    (s : p.castleShort = q.castleShort) (l : p.castleLong = q.castleLong)
    (e : p.enPassant = q.enPassant) : p=q := by
  cases p; cases q; congr
theorem playF (p : Position) (m : Move) : play (pos p) (mv m) = pos (play p m) := by
  refine posExt (p := play (pos p) (mv m)) (q := pos (play p m)) (boardF p m) rfl ?_ ?_ ?_
  · have sh (c : Color) : (play (pos p) (mv m)).castleShort c.other = (play p m).castleShort c := by
      simp only [play,pos,mv,other2,home,coord,ne_eq,sq_inj]
    funext c; simpa [pos] using sh c.other
  · have lo (c : Color) : (play (pos p) (mv m)).castleLong c.other = (play p m).castleLong c := by
      simp only [play,pos,mv,other2,home,coord,ne_eq,sq_inj]
    funext c; simpa [pos] using lo c.other
  · simp only [play,pos,mv,applies,specific,pawn,sy,rank_inj,rd,sx,passed,coord]
    split <;> rfl
theorem legalF {p : Position} {m : Move} (hm : Legal p m) : Legal (pos p) (mv m) := by
  refine ⟨pseudoF hm.1,?_⟩
  rw [boardF]; exact fun h => hm.2 ((check_iff ..).mp h)
theorem backLegal {p : Position} {m : Move} (hm : Legal (pos p) m) : Legal p (mv m) := by
  simpa only [pos2] using legalF hm
theorem mateF {p : Position} (hm : Checkmate p) : Checkmate (pos p) :=
  ⟨checkF hm.1,fun ⟨_,leg⟩ => hm.2 ⟨_,backLegal leg⟩⟩
theorem clockF (p : Position) (m : Move) (k : Nat) :
    nextClock (pos p) (mv m) k = nextClock p m k := by
  simp only [nextClock,pos,mv,applies,specific]
  cases h : p.board m.dst <;> simp
theorem attackF {c : Color} {p : Position} {k : Nat} (a : Attack c p k) : Attack c.other (pos p) k := by
  induction a with
  | mate turn mat => exact .mate (congrArg Color.other turn) (mateF mat)
  | own m turn clk hm _ ih =>
    exact .own (mv m) (fun h => turn (color_inj.mp h)) clk (legalF hm) (by rwa [playF,clockF])
  | @reply p k turn has clk early _ ih =>
    obtain ⟨m,hm⟩ := has
    apply Attack.reply (congrArg Color.other turn) ⟨_,legalF hm⟩ clk
    · intro a ha
      simpa only [← clockF p (mv a) k,mv2] using early (mv a) (backLegal ha)
    · intro a ha
      simpa only [← playF p (mv a),← clockF p (mv a) k,mv2] using ih (mv a) (backLegal ha)
theorem freshSwap (c : Color) (p : Position) (k : Nat) :
    Safe c.other ⟨pos p,k,[]⟩ ↔ Safe c ⟨p,k,[]⟩ := by
  unfold Safe
  rw [ChessClockRoot.fresh,ChessClockRoot.fresh]
  exact not_congr ⟨fun h => by simpa only [other2,pos2] using attackF h,attackF⟩
#print axioms attackF
#print axioms freshSwap
end ChessRankSwap
