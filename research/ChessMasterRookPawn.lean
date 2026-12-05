import ChessBishopDraw
import ChessRestart
import ChessKingsPersist


namespace ChessMasterRookPawn
open OMA.S_wp_first_move_advantage_in_chess ChessBareKing ChessBishopDraw ChessBoundedSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

inductive Frame where
  | whiteA | whiteH | blackA | blackH
  deriving DecidableEq

def Frame.strong : Frame → Color
  | .whiteA | .whiteH => .white
  | .blackA | .blackH => .black
def Frame.file : Frame → Fin 8
  | .whiteA | .blackA => 0
  | .whiteH | .blackH => 7
def Frame.home (f : Frame) : Square := (f.file,lastRank f.strong)
def Frame.band (f : Frame) := 1 - shade f.home
def Frame.zone (f : Frame) (s : Square) : Prop := fileDist s f.home ≤ 1 ∧ rankDist s f.home ≤ 1
def Frame.pawn (f : Frame) (s : Square) : Prop := s.1 = f.file ∧ 0 < s.2.val ∧ s.2.val < 7

variable {f : Frame}

def Frame.normal (f : Frame) (s : Square) (pc : Piece) : Prop :=
  (pc.kind = .king ∧ ¬ f.zone s) ∨ (pc.kind = .bishop ∧ shade s = f.band) ∨
  (pc.kind = .pawn ∧ f.pawn s)
def Frame.attackerAt (f : Frame) (turn : Color) (s : Square) (pc : Piece) : Prop :=
  f.normal s pc ∨ (turn = f.strong.other ∧ s = f.home ∧ pc.kind ≠ .king)
structure Frame.Shelter (f : Frame) (p : Position) (k : Square) : Prop where
  zone : f.zone k
  king : p.board k = some ⟨f.strong.other,.king⟩
  defender_piece : ∀ s pc, p.board s = some pc → pc.color = f.strong.other → s = k ∧ pc.kind = .king
  attacker_piece : ∀ s pc, p.board s = some pc → pc.color = f.strong → f.attackerAt p.turn s pc
  short : p.castleShort f.strong = false
  long : p.castleLong f.strong = false
  ep : p.turn = f.strong → p.enPassant = none
  safe : LastSafe p
private theorem twice (c : Color) : c.other.other = c := by cases c <;> rfl
private theorem diff (c : Color) : c ≠ c.other := by cases c <;> decide
private theorem flip_diff (c : Color) : c.other ≠ c := (diff c).symm
private theorem strongOf {c t : Color} (h : t ≠ c.other) : t = c := by cases c <;> cases t <;> simp_all [Color.other]

private instance decZone (s : Square) : Decidable ((f.zone) s) := by unfold Frame.zone; infer_instance
private instance decFile (s : Square) : Decidable ((f.pawn) s) := by unfold Frame.pawn; infer_instance
private instance decStep (a b : Square) : Decidable (KingStep a b) := by unfold KingStep; infer_instance
private instance decDiag (a b : Square) : Decidable (BishopLine a b) := by unfold BishopLine; infer_instance
private instance decPawn (a b : Square) : Decidable (PawnDiagonal (f.strong) a b) := by unfold PawnDiagonal; infer_instance
private theorem adjacent_zone : ∀ a b, (f.zone) a → (f.zone) b → a ≠ b → KingStep a b := by cases f <;> decide
private theorem by_corner : ∀ s, KingStep (f.home) s → (f.zone) s := by cases f <;> decide
private theorem king_out : ∀ s, ¬ (f.zone) s → ¬ KingStep s (f.home) := by cases f <;> decide
private theorem bishop_out : ∀ s, shade s = f.band → ¬ BishopLine s (f.home) := by cases f <;> decide
private theorem pawn_out : ∀ s, (f.pawn) s → ¬ PawnDiagonal (f.strong) s (f.home) := by cases f <;> decide
private theorem bishop_stays : ∀ s t, shade s = f.band → BishopLine s t → shade t = f.band := by cases f <;> decide
private theorem zone_corner : (f.zone) (f.home) := by cases f <;> decide
private theorem nohome : ∀ s, (f.zone) s → s ≠ (4,homeRank (f.strong.other)) := by cases f <;> decide
private theorem file_step : ∀ s t : Square, (f.pawn) s → fileOf t = fileOf s →
    (rankOf t = rankOf s + forward (f.strong) ∨ (s.2 = pawnRank (f.strong) ∧ rankOf t = rankOf s + 2 * forward (f.strong))) → ((f.pawn) t ∨ t = (f.home)) := by cases f <;> decide
private theorem not_last : ∀ s, (f.pawn) s → s.2 ≠ lastRank (f.strong) := by cases f <;> decide


private theorem update_cases {b : Board} {m : Move} {pc v : Piece} {s : Square}
    (h : upd b m pc s = some v) :
    (s = m.dst ∧ pc = v) ∨ (s ≠ m.dst ∧ s ≠ m.src ∧ b s = some v) := by
  by_cases d : s = m.dst
  · exact .inl ⟨d,by simpa [upd,d] using h⟩
  · by_cases a : s = m.src
    · rw [upd,Function.update_of_ne d,a,Function.update_self] at h
      contradiction
    · exact .inr ⟨d,a,by simpa [upd,Function.update_of_ne d,Function.update_of_ne a] using h⟩

private theorem no_attack {b : Board}
    (white : ∀ s pc, b s = some pc → pc.color = (f.strong) → (f.normal) s pc) :
    ¬ Attacked b (f.strong) (f.home) := by
  rintro ⟨s,pc,on,col,reach⟩
  rcases white s pc on col with ⟨king,out⟩ | ⟨bishop,dark⟩ | ⟨pawn,file⟩
  · exact king_out _ out (by simpa [Reaches,king] using reach)
  · have both : BishopLine s (f.home) ∧ Clear b s (f.home) := by simpa [Reaches,bishop] using reach
    exact bishop_out _ dark both.1
  · exact pawn_out _ file (by simpa [Reaches,pawn,col] using reach)

private theorem plain_of {p : Position} {m : Move} {pc : Piece}
    (src : p.board m.src = some pc) (prom : m.promotion = none)
    (pawn : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none))
    (sh : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)))
    (lo : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn))) :
    (play p m).board = upd p.board m pc := by
  simp only [play,if_neg sh,if_neg lo,if_neg pawn]
  simp [src,prom,upd]

private theorem maintain_rights {p : Position} {k} (h : (f.Shelter) p k) (m : Move) :
    (play p m).castleShort (f.strong) = false ∧ (play p m).castleLong (f.strong) = false := by
  simp [play,h.short,h.long]

private theorem defender_move {p : Position} {k t : Square} (h : (f.Shelter) p k)
    (turn : p.turn = (f.strong.other)) (zt : (f.zone) t) (step : KingStep k t)
    (clean : k = (f.home) ∨ t = (f.home)) (legal : Legal p ⟨k,t,none⟩) :
    (f.Shelter) (play p ⟨k,t,none⟩) t := by
  let m : Move := ⟨k,t,none⟩
  have brd : (play p m).board = upd p.board m ⟨(f.strong.other),.king⟩ := by
    simpa [turn] using (king_board (p := p) (t := t) (turn ▸ h.king) step)
  obtain ⟨sh,lo⟩ := maintain_rights h m
  refine ⟨zt,by rw [brd]; simp [upd,m],?_,?_,sh,lo,?_,last_safe_next legal⟩
  · intro s pc on col
    rw [brd] at on
    rcases update_cases on with ⟨rfl,rfl⟩ | ⟨_,src,old⟩
    · exact ⟨rfl,rfl⟩
    · exact (src (h.defender_piece _ _ old col).1).elim
  · intro s pc on col
    rw [brd] at on
    rcases update_cases on with ⟨_,rfl⟩ | ⟨dst,src,old⟩
    · exact (flip_diff (f.strong) col).elim
    rcases h.attacker_piece _ _ old col with yes | ⟨_,whereAt,_⟩
    · exact .inl yes
    · exact (clean.elim (fun e => src (whereAt.trans e.symm)) (fun e => dst (whereAt.trans e.symm))).elim
  · intro impossible
    simp [play,h.king,turn]

private theorem from_side {p : Position} {k} (h : (f.Shelter) p k) (turn : p.turn = (f.strong.other)) (off : k ≠ (f.home)) :
    ∃ m, Legal p m ∧ (f.Shelter) (play p m) (f.home) := by
  have step := adjacent_zone k (f.home) h.zone zone_corner off
  let m : Move := ⟨k,(f.home),none⟩
  have bk : p.board k = some ⟨p.turn,.king⟩ := turn ▸ h.king
  have brd : (play p m).board = upd p.board m ⟨(f.strong.other),.king⟩ := by simpa [turn] using king_board bk step
  have legal : Legal p m := by
    refine ⟨⟨⟨(f.strong.other),.king⟩,h.king,turn.symm,?_,rfl,.inl step⟩,?_⟩
    · intro v hv c
      exact off (h.defender_piece _ _ hv (c.trans turn)).1.symm
    · rw [turn,brd]
      rintro ⟨sq,king,attack⟩
      rw [twice] at attack
      rcases update_cases king with ⟨rfl,_⟩ | ⟨_,ne,old⟩
      · apply no_attack (b := upd p.board m ⟨(f.strong.other),.king⟩) _ attack
        intro s pc on col
        rcases update_cases on with ⟨_,rfl⟩ | ⟨d,_,old⟩
        · exact (flip_diff (f.strong) col).elim
        rcases h.attacker_piece _ _ old col with yes | ⟨_,e,_⟩
        · exact yes
        · exact (d e).elim
      · exact (ne (h.defender_piece _ _ old rfl).1).elim
  exact ⟨m,legal,defender_move h turn zone_corner step (.inr rfl) legal⟩

private theorem corner_unchecked {p : Position} (h : (f.Shelter) p (f.home)) :
    ¬ InCheck p.board (f.strong.other) := by
  rintro ⟨sq,king,attack⟩
  rw [(h.defender_piece _ _ king rfl).1,twice] at attack
  apply no_attack _ attack
  intro s pc on col
  rcases h.attacker_piece _ _ on col with yes | ⟨_,rfl,_⟩
  · exact yes
  · have eq := h.king.symm.trans on
    cases eq
    exact (flip_diff (f.strong) col).elim

private theorem attacker_move {p : Position} {k} (h : (f.Shelter) p k) (turn : p.turn = (f.strong))
    {m : Move} (hm : Legal p m) : (f.Shelter) (play p m) k := by
  obtain ⟨pc,src,col,dst,how⟩ := hm.1
  have wh : pc.color = (f.strong) := col.trans turn
  have fit : (f.normal) m.src pc := (h.attacker_piece _ _ src wh).resolve_right (by simp [turn,diff])
  have noShort : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) := by
    rintro ⟨s,a,b⟩
    have r := (ChessKingsPersist.castle_short hm s a b).2.2.1
    simp [turn,h.short] at r
  have noLong : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) := by
    rintro ⟨s,a,b⟩
    have r := (ChessKingsPersist.castle_long hm s a b).2.2.1
    simp [turn,h.long] at r
  have cannot_src : k ≠ m.src := by
    intro e
    have eq := h.king.symm.trans (e ▸ src)
    cases eq
    exact (flip_diff (f.strong) wh).elim
  have nodiag (pawn : pc.kind = .pawn) :
      ¬ (PawnDiagonal p.turn m.src m.dst ∧ ((∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) ∨ p.enPassant = some m.dst)) := by
    rintro ⟨diag,hit | ep⟩
    · obtain ⟨q,on,foreign⟩ := hit
      have key := (h.defender_piece _ _ on (by simpa [turn,twice] using foreign)).1
      apply h.safe
      refine ⟨k,by simpa [turn,twice] using h.king,m.src,pc,src,by simpa [turn,twice] using wh,?_⟩
      simpa [Reaches,pawn,col,key] using diag
    · simp [h.ep turn] at ep
  have forwardOnly (pawn : pc.kind = .pawn) :
      fileOf m.dst = fileOf m.src ∧ (rankOf m.dst = rankOf m.src + forward (f.strong) ∨ (m.src.2 = pawnRank (f.strong) ∧ rankOf m.dst = rankOf m.src + 2 * forward (f.strong))) ∧ p.board m.dst = none := by
    have pm : PawnMove p m := by simpa [pawn] using how
    rcases pm.1 with single | double | diag
    · exact ⟨single.1,.inl (turn ▸ single.2.1),single.2.2⟩
    · exact ⟨double.1,.inr ⟨turn ▸ double.2.1,turn ▸ double.2.2.1⟩,double.2.2.2.1⟩
    · exact (nodiag pawn diag).elim
  have nonpawn (np : pc.kind ≠ .pawn) : m.promotion = none ∧ Reaches p.board pc m.src m.dst := by
    rw [if_neg np] at how
    refine ⟨how.1,how.2.resolve_right ?_⟩
    rintro ⟨_,sh | lo⟩
    · have r := sh.2.2.1
      simp [turn,h.short] at r
    · have r := lo.2.2.1
      simp [turn,h.long] at r
  have cannot_dst : k ≠ m.dst := by
    intro e
    by_cases pawn : pc.kind = .pawn
    · have empty := (forwardOnly pawn).2.2
      simp [← e,h.king] at empty
    · apply h.safe
      refine ⟨k,by simpa [turn,twice] using h.king,m.src,pc,src,by simpa [turn,twice] using wh,?_⟩
      exact e ▸ (nonpawn pawn).2
  have noep : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) := by
    rintro ⟨s,files,_⟩
    have pawn : pc.kind = .pawn := congrArg Piece.kind (Option.some.inj (src.symm.trans s))
    apply files
    apply Fin.ext
    have eq := (forwardOnly pawn).1
    unfold fileOf at eq
    exact_mod_cast eq.symm
  let moved : Piece := ⟨pc.color,m.promotion.getD pc.kind⟩
  have brd : (play p m).board = upd p.board m moved := by
    cases pr : m.promotion with
    | none => simpa [moved,pr] using plain_of src pr noep noShort noLong
    | some kind =>
      simp only [play,if_neg noShort,if_neg noLong,if_neg noep]
      simp [src,pr,upd,moved]
  have king : (play p m).board k = some ⟨(f.strong.other),.king⟩ := by
    rw [brd]
    simp [upd,Function.update_of_ne cannot_dst,Function.update_of_ne cannot_src,h.king]
  have movedAt : (play p m).board m.dst = some moved := by rw [brd]; simp [upd]
  have pieceOK : (f.attackerAt) (play p m).turn m.dst moved := by
    rcases fit with ⟨wk,_⟩ | ⟨wb,dark⟩ | ⟨wp,file⟩
    · have promo := (nonpawn (by simp [wk])).1
      refine .inl (.inl ⟨by simp [moved,promo,wk],?_⟩)
      intro zone
      apply hm.2
      have mvKing : moved = ⟨(f.strong),.king⟩ := by simp [moved,promo,wh,wk]
      refine ⟨m.dst,by simpa [turn,mvKing] using movedAt,k,⟨(f.strong.other),.king⟩,king,by simp [turn],?_⟩
      exact adjacent_zone _ _ h.zone zone cannot_dst
    · obtain ⟨promo,reach⟩ := nonpawn (by simp [wb])
      have diag : BishopLine m.src m.dst ∧ Clear p.board m.src m.dst := by simpa [Reaches,wb] using reach
      exact .inl (.inr (.inl ⟨by simp [moved,promo,wb],bishop_stays _ _ dark diag.1⟩))
    · have advance := forwardOnly wp
      have pm : PawnMove p m := by simpa [wp] using how
      rcases file_step _ _ file advance.1 advance.2.1 with stays | ends
      · have notLast : m.dst.2 ≠ lastRank p.turn := by simpa [turn] using not_last _ stays
        have promo : m.promotion = none := by simpa [notLast] using pm.2
        exact .inl (.inr (.inr ⟨by simp [moved,promo,wp],stays⟩))
      · have promo := pm.2
        have eq : m.dst.2 = lastRank p.turn := by simp [ends,turn,Frame.home]
        rw [if_pos eq] at promo
        refine .inr ⟨by simp [play,turn],ends,?_⟩
        rcases promo with e | e | e | e <;> simp [moved,e]
  obtain ⟨sh,lo⟩ := maintain_rights h m
  refine ⟨h.zone,king,?_,?_,sh,lo,?_,last_safe_next hm⟩
  · intro s pc' on black
    rw [brd] at on
    rcases update_cases on with ⟨_,rfl⟩ | ⟨_,_,old⟩
    · exact (diff (f.strong) (wh.symm.trans black)).elim
    · exact h.defender_piece _ _ old black
  · intro s pc' on white
    rw [brd] at on
    rcases update_cases on with ⟨rfl,rfl⟩ | ⟨_,_,old⟩
    · exact pieceOK
    · exact .inl ((h.attacker_piece _ _ old white).resolve_right (by simp [turn,diff]))
  · intro equal
    have off : (play p m).turn ≠ (f.strong) := by simpa [play,turn] using flip_diff (f.strong)
    exact (off equal).elim

private theorem corner_move {p : Position} (h : (f.Shelter) p (f.home)) (turn : p.turn = (f.strong.other))
    {m : Move} (hm : Legal p m) : ∃ t, (f.Shelter) (play p m) t := by
  obtain ⟨pc,src,col,_,how⟩ := hm.1
  obtain ⟨whereFrom,kind⟩ := h.defender_piece _ _ src (col.trans turn)
  rw [if_neg (by simp [kind] : pc.kind ≠ .pawn)] at how
  have moveStep : KingStep m.src m.dst := by
    rcases how.2 with normal | ⟨_,sh | lo⟩
    · simpa [Reaches,kind] using normal
    · exact (nohome (f.home) zone_corner (whereFrom ▸ turn ▸ sh.1)).elim
    · exact (nohome (f.home) zone_corner (whereFrom ▸ turn ▸ lo.1)).elim
  have d : KingStep (f.home) m.dst := whereFrom ▸ moveStep
  have eq : m = ⟨(f.home),m.dst,none⟩ := by cases m; simp_all
  exact ⟨m.dst,eq ▸ defender_move h turn (by_corner _ d) d (.inl rfl) (eq ▸ hm)⟩

private theorem defender_held (n : Nat) {g : Game} {k} (h : (f.Shelter) g.pos k) : Held (f.strong.other) n g := by
  induction n generalizing g k with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_⟩
    · intro mat turn
      by_cases home : k = (f.home)
      · subst k
        exact corner_unchecked h (turn ▸ mat.1)
      · obtain ⟨m,legal,_⟩ := from_side h turn home
        exact mat.2 ⟨m,legal⟩
    · intro active
      split
      · rename_i turn
        right
        by_cases home : k = (f.home)
        · subst k
          have move : ∃ m, Legal g.pos m := by
            by_contra no
            exact active.2.1 ⟨turn ▸ corner_unchecked h,no⟩
          obtain ⟨m,legal⟩ := move
          obtain ⟨t,state⟩ := corner_move h turn legal
          exact ⟨m,legal,ih (g := g.next m) state⟩
        · obtain ⟨m,legal,state⟩ := from_side h turn home
          exact ⟨m,legal,ih (g := g.next m) state⟩
      · rename_i other
        have white : g.pos.turn = (f.strong) := strongOf other
        exact fun m hm => ih (g := g.next m) (attacker_move h white hm)

/-- In this (f.home) fortress both colours have a full-rule nonloss strategy for every history. -/
theorem fortress {g : Game} {k} (h : (f.Shelter) g.pos k) :
    ChessRestart.Safe (f.strong) g ∧ ChessRestart.Safe (f.strong.other) g := by
  refine ⟨full_nonloss (f.strong) g ?_ h.safe,(exact_at (f.strong.other) g).mpr (defender_held _ h)⟩
  exact fun s pc on black => (h.defender_piece s pc on black).2

#print axioms fortress

end ChessMasterRookPawn
