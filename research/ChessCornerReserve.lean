import ChessMasterRookPawn
import ChessMasterMaterial

namespace ChessCornerReserve
open OMA.S_wp_first_move_advantage_in_chess ChessBareKing ChessBishopDraw ChessBoundedSearch
open ChessMasterRookPawn
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private abbrev f := Frame.whiteA

/-- A pawn can advance or capture toward the first rank without leaving the distant files. -/
def far (s : Square) : Prop := 3 ≤ s.1.val
def cone (s : Square) : Prop := 0 < s.2.val ∧ s.2.val + 3 ≤ s.1.val
def Spare (s : Square) (pc : Piece) : Prop :=
  (pc.kind = .pawn ∧ cone s) ∨ ((pc.kind = .rook ∨ pc.kind = .knight) ∧ far s)

structure Shelter (p : Position) (k : Square) : Prop where
  zone : f.zone k
  king : p.board k = some ⟨f.strong.other,.king⟩
  defender_piece : ∀ s pc, p.board s = some pc → pc.color = f.strong.other →
    (s = k ∧ pc.kind = .king) ∨ Spare s pc
  attacker_piece : ∀ s pc, p.board s = some pc → pc.color = f.strong → f.attackerAt p.turn s pc
  short : p.castleShort f.strong = false
  long : p.castleLong f.strong = false
  ep : p.turn = f.strong → p.enPassant = none
  safe : LastSafe p
  support : ∃ e z u, ∀ s pc, p.board s = some pc → pc.color = f.strong.other → pc.kind ≠ .king → s = e ∨ s = z ∨ s = u
  token : ∀ t, p.enPassant = some t → t.1 = 0

private theorem spareFar {s pc} (h : Spare s pc) : far s := by
  rcases h with ⟨_,_,a⟩ | ⟨_,a⟩
  · unfold far; omega
  · exact a
private theorem noKing {s pc} (h : Spare s pc) : pc.kind ≠ .king := by
  rcases h with ⟨a,_⟩ | ⟨a|a,_⟩ <;> simp [a]
private theorem kingOnly {p k} (h : Shelter p k) {s} (on : p.board s = some ⟨.black,.king⟩) : s = k := by
  rcases h.defender_piece _ _ on rfl with a | b
  · exact a.1
  · exact (noKing b rfl).elim
private instance (s : Square) : Decidable (far s) := by unfold far; infer_instance
private instance (s : Square) : Decidable (cone s) := by unfold cone; infer_instance
private theorem twice (c : Color) : c.other.other = c := by cases c <;> rfl
private theorem diff (c : Color) : c ≠ c.other := by cases c <;> decide
private theorem flip_diff (c : Color) : c.other ≠ c := (diff c).symm
private theorem strongOf {c t : Color} (h : t ≠ c.other) : t = c := by cases c <;> cases t <;> simp_all [Color.other]

private instance decZone (s : Square) : Decidable ((f.zone) s) := by unfold Frame.zone; infer_instance
private instance decFile (s : Square) : Decidable ((f.pawn) s) := by unfold Frame.pawn; infer_instance
private instance decStep (a b : Square) : Decidable (KingStep a b) := by unfold KingStep; infer_instance
private instance decDiag (a b : Square) : Decidable (BishopLine a b) := by unfold BishopLine; infer_instance
private instance decPawn (a b : Square) : Decidable (PawnDiagonal (f.strong) a b) := by unfold PawnDiagonal; infer_instance
private theorem adjacent_zone : ∀ a b, (f.zone) a → (f.zone) b → a ≠ b → KingStep a b := by decide
private theorem by_corner : ∀ s, KingStep (f.home) s → (f.zone) s := by decide
private theorem king_out : ∀ s, ¬ (f.zone) s → ¬ KingStep s (f.home) := by decide
private theorem bishop_out : ∀ s, shade s = f.band → ¬ BishopLine s (f.home) := by decide
private theorem pawn_out : ∀ s, (f.pawn) s → ¬ PawnDiagonal (f.strong) s (f.home) := by decide
private theorem bishop_stays : ∀ s t, shade s = f.band → BishopLine s t → shade t = f.band := by decide
private theorem zone_corner : (f.zone) (f.home) := by decide
private theorem nohome : ∀ s, (f.zone) s → s ≠ (4,homeRank (f.strong.other)) := by decide
private theorem file_step : ∀ s t : Square, (f.pawn) s → fileOf t = fileOf s →
    (rankOf t = rankOf s + forward (f.strong) ∨ (s.2 = pawnRank (f.strong) ∧ rankOf t = rankOf s + 2 * forward (f.strong))) → ((f.pawn) t ∨ t = (f.home)) := by decide
private theorem not_last : ∀ s, (f.pawn) s → s.2 ≠ lastRank (f.strong) := by decide



private theorem farOutside : ∀ s, far s → ¬ f.zone s := by decide
private theorem away : ∀ s t, f.pawn s → far t → ¬ PawnDiagonal .white s t := by decide
private theorem coneStart : ∀ s, cone s → s.2 ≠ pawnRank .black := by decide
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

private theorem maintain_rights {p : Position} {k} (h : Shelter p k) (m : Move) :
    (play p m).castleShort (f.strong) = false ∧ (play p m).castleLong (f.strong) = false := by
  simp [play,h.short,h.long]

private theorem defender_move {p : Position} {k t : Square} (h : Shelter p k)
    (turn : p.turn = (f.strong.other)) (zt : (f.zone) t) (step : KingStep k t)
    (clean : k = (f.home) ∨ t = (f.home)) (legal : Legal p ⟨k,t,none⟩) :
    Shelter (play p ⟨k,t,none⟩) t := by
  let m : Move := ⟨k,t,none⟩
  have brd : (play p m).board = upd p.board m ⟨(f.strong.other),.king⟩ := by
    simpa [turn] using (king_board (p := p) (t := t) (turn ▸ h.king) step)
  obtain ⟨sh,lo⟩ := maintain_rights h m
  refine ⟨zt,by rw [brd]; simp [upd,m],?_,?_,sh,lo,?_,last_safe_next legal,?_,?_⟩
  · intro s pc on col
    rw [brd] at on
    rcases update_cases on with ⟨rfl,rfl⟩ | ⟨_,src,old⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact (h.defender_piece _ _ old col).elim (fun a => (src a.1).elim) Or.inr
  · intro s pc on col
    rw [brd] at on
    rcases update_cases on with ⟨_,rfl⟩ | ⟨dst,src,old⟩
    · exact (flip_diff (f.strong) col).elim
    rcases h.attacker_piece _ _ old col with yes | ⟨_,whereAt,_⟩
    · exact .inl yes
    · exact (clean.elim (fun e => src (whereAt.trans e.symm)) (fun e => dst (whereAt.trans e.symm))).elim
  · intro impossible
    simp [play,h.king,turn]
  · obtain ⟨e,z,u,he⟩ := h.support
    refine ⟨e,z,u,fun s pc on col notKing => ?_⟩
    rw [brd] at on
    rcases update_cases on with ⟨_,rfl⟩ | ⟨_,_,old⟩
    · exact (notKing rfl).elim
    · exact he _ _ old col notKing
  · intro t ep
    simp [play,h.king,turn] at ep

private theorem from_side {p : Position} {k} (h : Shelter p k) (turn : p.turn = (f.strong.other)) (off : k ≠ (f.home)) :
    ∃ m, Legal p m ∧ Shelter (play p m) (f.home) := by
  have step := adjacent_zone k (f.home) h.zone zone_corner off
  let m : Move := ⟨k,(f.home),none⟩
  have bk : p.board k = some ⟨p.turn,.king⟩ := turn ▸ h.king
  have brd : (play p m).board = upd p.board m ⟨(f.strong.other),.king⟩ := by simpa [turn] using king_board bk step
  have legal : Legal p m := by
    refine ⟨⟨⟨(f.strong.other),.king⟩,h.king,turn.symm,?_,rfl,.inl step⟩,?_⟩
    · intro v hv c
      rcases h.defender_piece _ _ hv (c.trans turn) with a | b
      · exact off a.1.symm
      · exact farOutside _ (spareFar b) zone_corner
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
      · exact (ne (kingOnly h old)).elim
  exact ⟨m,legal,defender_move h turn zone_corner step (.inr rfl) legal⟩

private theorem corner_unchecked {p : Position} (h : Shelter p (f.home)) :
    ¬ InCheck p.board (f.strong.other) := by
  rintro ⟨sq,king,attack⟩
  rw [(kingOnly h king),twice] at attack
  apply no_attack _ attack
  intro s pc on col
  rcases h.attacker_piece _ _ on col with yes | ⟨_,rfl,_⟩
  · exact yes
  · have eq := h.king.symm.trans on
    cases eq
    exact (flip_diff (f.strong) col).elim

private theorem attacker_move {p : Position} {k} (h : Shelter p k) (turn : p.turn = (f.strong))
    {m : Move} (hm : Legal p m) : Shelter (play p m) k := by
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
      have back := h.defender_piece _ _ on (by simpa [turn,twice] using foreign)
      have key : m.dst = k := by
        rcases back with a | b
        · exact a.1
        · rcases fit with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,file⟩
          · simp [pawn] at a
          · simp [pawn] at a
          · exact (away _ _ file (spareFar b) (show PawnDiagonal f.strong m.src m.dst from turn ▸ diag)).elim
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
  refine ⟨h.zone,king,?_,?_,sh,lo,?_,last_safe_next hm,?_,?_⟩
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

  · obtain ⟨e,z,u,he⟩ := h.support
    refine ⟨e,z,u,fun s v on c nk => ?_⟩
    rw [brd] at on
    rcases update_cases on with ⟨_,rfl⟩ | ⟨_,_,old⟩
    · exact (diff f.strong (wh.symm.trans c)).elim
    · exact he _ _ old c nk
  · intro t ht
    simp only [play] at ht
    split at ht
    · rename_i cond
      obtain ⟨sp,_,_⟩ := cond
      have pk : pc.kind = .pawn := congrArg Piece.kind (Option.some.inj (src.symm.trans sp))
      have file : f.pawn m.src := by
        rcases fit with ⟨a,_⟩ | ⟨a,_⟩ | ⟨_,b⟩
        · simp [pk] at a
        · simp [pk] at a
        · exact b
      cases ht
      exact file.1
    · contradiction


/-- If the king is already in its corner, moving a distant defender cannot uncover an attack. -/
private theorem moveSpare {p : Position} (h : Shelter p f.home) (turn : p.turn = .black)
    {m : Move} {old pc : Piece} (src : p.board m.src = some old) (black : old.color = .black)
    (oldSpare : Spare m.src old) (newBlack : pc.color = .black) (newSpare : Spare m.dst pc)
    (brd : (play p m).board = upd p.board m pc) (how : PseudoLegal p m)
    (ep : (play p m).enPassant = none) : Legal p m ∧ Shelter (play p m) f.home := by
  have ds : f.home ≠ m.dst := fun e => farOutside _ (spareFar newSpare) (e ▸ zone_corner)
  have ss : f.home ≠ m.src := fun e => farOutside _ (spareFar oldSpare) (e ▸ zone_corner)
  have bk : (play p m).board f.home = some ⟨.black,.king⟩ := by
    rw [brd]; simp [upd,Function.update_of_ne ds,Function.update_of_ne ss,h.king]; rfl
  have loc {s : Square} (king : (play p m).board s = some ⟨.black,.king⟩) : s = f.home := by
    rw [brd] at king
    rcases update_cases king with ⟨_,rfl⟩ | ⟨_,_,a⟩
    · exact (noKing newSpare rfl).elim
    · exact kingOnly h a
  have normal {s : Square} {v : Piece} (on : (play p m).board s = some v)
      (c : v.color = .white) : f.normal s v := by
    rw [brd] at on
    rcases update_cases on with ⟨_,rfl⟩ | ⟨_,_,original⟩
    · simp [newBlack] at c
    · rcases h.attacker_piece _ _ original c with yes | ⟨_,rfl,_⟩
      · exact yes
      · have eq := h.king.symm.trans original
        cases eq
        contradiction
  have legal : Legal p m := by
    refine ⟨how,?_⟩
    rw [turn]
    rintro ⟨s,king,attack⟩
    rw [loc king] at attack
    exact no_attack (fun _ _ => normal) attack
  obtain ⟨sh,lo⟩ := maintain_rights h m
  refine ⟨legal,zone_corner,bk,?_,fun _ _ a c => Or.inl (normal a c),sh,lo,fun _ => ep,last_safe_next legal,?_,?_⟩
  · intro s v on c
    rw [brd] at on
    rcases update_cases on with ⟨rfl,rfl⟩ | ⟨_,_,a⟩
    · exact .inr newSpare
    · exact h.defender_piece _ _ a c
  · obtain ⟨x,y,z,support⟩ := h.support
    have oldIn := support _ _ src black (noKing oldSpare)
    rcases oldIn with ex | ey | ez
    · refine ⟨m.dst,y,z,fun s v on c nk => ?_⟩
      rw [brd] at on
      rcases update_cases on with ⟨a,_⟩ | ⟨_,ns,b⟩
      · grind
      · have oldLocation := support _ _ b c nk
        grind
    · refine ⟨x,m.dst,z,fun s v on c nk => ?_⟩
      rw [brd] at on
      rcases update_cases on with ⟨a,_⟩ | ⟨_,ns,b⟩
      · grind
      · have oldLocation := support _ _ b c nk
        grind
    · refine ⟨x,y,m.dst,fun s v on c nk => ?_⟩
      rw [brd] at on
      rcases update_cases on with ⟨a,_⟩ | ⟨_,ns,b⟩
      · grind
      · have oldLocation := support _ _ b c nk
        grind
  · intro t eq
    simp [ep] at eq

private def adjacent (kd : Kind) (s t : Square) : Prop :=
  far t ∧ ((kd = .rook ∧ RookLine s t ∧ KingStep s t) ∨ (kd = .knight ∧ KnightJump s t))
private instance (s t : Square) : Decidable (RookLine s t) := by unfold RookLine; infer_instance
private instance (s t : Square) : Decidable (KnightJump s t) := by unfold KnightJump; infer_instance
private instance (kd : Kind) (s t : Square) : Decidable (adjacent kd s t) := by unfold adjacent; infer_instance
private def opts (kd : Kind) (s : Square) := ChessExecutable.squares.filter (fun t => decide (adjacent kd s t))
private def rich (kd : Kind) (s : Square) := 3 ≤ (opts kd s).length
private instance (kd : Kind) (s : Square) : Decidable (rich kd s) := by unfold rich; infer_instance
private theorem geometries : ∀ s : Square, far s → ∀ kd ∈ [Kind.rook,Kind.knight],
    rich kd s ∨ (∃ t ∈ opts kd s, ¬ cone t ∧ rich .rook t ∧ rich .knight t) ∨
    (kd = .knight ∧ s = (7,0)) := by
  intro s fs kd cases
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl | rfl <;> revert fs s <;> decide +kernel
private theorem h1rule : ∀ t : Square, KnightJump (7,0) t → far t := by decide
private theorem cleanNeighbour : ∀ s t : Square, KingStep s t → ∀ x, ¬ Between s x t := by decide +kernel
private theorem distinctMove : ∀ kd ∈ [Kind.rook,Kind.knight], ∀ s t, adjacent kd s t → s ≠ t := by
  intro kd _ s t a
  rcases a.2 with ⟨_,r,_⟩ | ⟨_,j⟩
  · exact r.1
  · exact (show ∀ s t : Square, KnightJump s t → s ≠ t by decide) s t j

private def Occupied (p : Position) (t : Square) := ∃ v, p.board t = some v ∧ v.color = .black

private theorem gridStep {p : Position} (h : Shelter p f.home) (turn : p.turn = .black)
    {s t : Square} {kd : Kind} (src : p.board s = some ⟨.black,kd⟩) (ff : far s)
    (adj : adjacent kd s t) (free : ¬ Occupied p t) :
    ∃ m, Legal p m ∧ Shelter (play p m) f.home := by
  let m : Move := ⟨s,t,none⟩
  have sm : p.board m.src = some ⟨.black,kd⟩ := src
  have k : kd = .rook ∨ kd = .knight := adj.2.imp And.left And.left
  have board : (play p m).board = upd p.board m ⟨.black,kd⟩ := by
    rcases k with rfl | rfl <;> apply plain_of sm rfl <;> simp [sm,turn]
  have reach : Reaches p.board ⟨.black,kd⟩ s t := by
    rcases adj.2 with ⟨rfl,line,step⟩ | ⟨rfl,jump⟩
    · exact ⟨line,fun x b => (cleanNeighbour _ _ step x b).elim⟩
    · exact jump
  have pseudo : PseudoLegal p m := by
    refine ⟨⟨.black,kd⟩,sm,turn.symm,fun q oq col => free ⟨q,oq,col.trans turn⟩,?_⟩
    rcases k with rfl | rfl <;> exact ⟨rfl,.inl reach⟩
  have ep : (play p m).enPassant = none := by rcases k with rfl | rfl <;> simp [play,sm,turn]
  exact ⟨m,moveSpare h turn sm rfl (.inr ⟨k,ff⟩) rfl (.inr ⟨k,adj.1⟩) board pseudo ep⟩

private theorem insideOption {s t kd} (mem : t ∈ opts kd s) : adjacent kd s t :=
  of_decide_eq_true (List.mem_filter.mp mem).2

private theorem threeRoom {p : Position} (h : Shelter p f.home) (turn : p.turn = .black)
    {s : Square} {kd : Kind} (src : p.board s = some ⟨.black,kd⟩) (ff : far s)
    (k : kd ∈ [Kind.rook,Kind.knight]) (many : rich kd s) :
    ∃ m, Legal p m ∧ Shelter (play p m) f.home := by
  have free : ∃ t ∈ opts kd s, ¬ Occupied p t := by
    by_contra no
    have occ (t) (ht : t ∈ opts kd s) : Occupied p t := by
      by_contra ne
      exact no ⟨t,ht,ne⟩
    obtain ⟨a,b,c,cover⟩ := h.support
    have first3 : ∀ t ∈ opts kd s, t = a ∨ t = b ∨ t = c := by
      intro t ht
      obtain ⟨v,on,col⟩ := occ t ht
      apply cover t v on col
      intro king
      have loc := (h.defender_piece _ _ on col).resolve_right (fun v => noKing v king)
      exact farOutside _ (insideOption ht).1 (loc.1 ▸ zone_corner)
    have noSrc : ∀ t ∈ opts kd s, s ≠ t := fun t ht => distinctMove kd k _ t (insideOption ht)
    have srcIn := cover _ _ src rfl (show kd ≠ .king by simp only [List.mem_cons,List.not_mem_nil,or_false] at k; rcases k with rfl|rfl <;> decide)
    have unique : (opts kd s).Nodup := (show ChessExecutable.squares.Nodup by decide).filter _
    unfold rich at many
    generalize he : opts kd s = ls at first3 noSrc unique many
    cases ls with
    | nil => simp at many
    | cons u us =>
      cases us with
      | nil => simp at many
      | cons v vs =>
        cases vs with
        | nil => simp at many
        | cons z zs =>
          have su := noSrc u (by simp)
          have sv := noSrc v (by simp)
          have sz := noSrc z (by simp)
          have ua := first3 u (by simp)
          have va := first3 v (by simp)
          have za := first3 z (by simp)
          simp only [List.nodup_cons,List.mem_cons,not_or] at unique
          grind
  obtain ⟨t,mem,empty⟩ := free
  exact gridStep h turn src ff (insideOption mem) empty

private theorem distantMove {p : Position} (h : Shelter p f.home) (turn : p.turn = .black)
    {m : Move} {kd : Kind} (src : p.board m.src = some ⟨.black,kd⟩) (ff : far m.src)
    (kind : kd ∈ [Kind.rook,Kind.knight]) (legal : Legal p m) :
    ∃ r, Legal p r ∧ Shelter (play p r) f.home := by
  rcases geometries m.src ff kd kind with many | ⟨t,mem,np,rr,rn⟩ | ⟨rfl,atH⟩
  · exact threeRoom h turn src ff kind many
  · by_cases filled : Occupied p t
    · obtain ⟨pc,on,black⟩ := filled
      have ft := (insideOption mem).1
      rcases h.defender_piece _ _ on black with ⟨e,_⟩ | ⟨_,con⟩ | ⟨ks,_⟩
      · exact (farOutside _ ft (e ▸ zone_corner)).elim
      · exact (np con).elim
      · have on' : p.board t = some ⟨.black,pc.kind⟩ := by rw [on]; cases pc; simp_all
        rcases ks with rook | knight
        · rw [rook] at on'
          exact threeRoom h turn on' ft (by simp) rr
        · rw [knight] at on'
          exact threeRoom h turn on' ft (by simp) rn
    · exact gridStep h turn src ff (insideOption mem) filled
  · obtain ⟨pc,on,_,dest,how⟩ := legal.1
    have eq := Option.some.inj (on.symm.trans src)
    subst pc
    have jump : KnightJump m.src m.dst := by simpa [Reaches] using how.2
    have ft := h1rule m.dst (atH ▸ jump)
    exact gridStep h turn src ff ⟨ft,.inr ⟨rfl,jump⟩⟩ (fun ⟨q,oq,col⟩ => dest q oq (col.trans turn.symm))

private instance (s t : Square) : Decidable (PawnDiagonal .black s t) := by unfold PawnDiagonal; infer_instance
private theorem pawnGeometry : ∀ s t : Square, cone s →
    ((fileOf t = fileOf s ∧ rankOf t = rankOf s + forward .black) ∨ PawnDiagonal .black s t) →
    far t ∧ (t.2 ≠ lastRank .black → cone t) := by
  decide +kernel

private theorem pawnMove {p : Position} (h : Shelter p f.home) (turn : p.turn = .black)
    {m : Move} (on : p.board m.src = some ⟨.black,.pawn⟩) (cs : cone m.src) (pm : PawnMove p m) :
    ∃ r, Legal p r ∧ Shelter (play p r) f.home := by
  have way : (fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + forward .black) ∨
      PawnDiagonal .black m.src m.dst := by
    rcases pm.1 with single | doub | diag
    · exact .inl ⟨single.1,turn ▸ single.2.1⟩
    · exact (coneStart _ cs (turn ▸ doub.2.1)).elim
    · exact .inr (turn ▸ diag.1)
  obtain ⟨fd,cs'⟩ := pawnGeometry _ _ cs way
  let pr : Option Kind := if m.dst.2 = lastRank .black then some .rook else none
  let r : Move := ⟨m.src,m.dst,pr⟩
  let pc : Piece := ⟨.black,pr.getD .pawn⟩
  have sr : p.board r.src = some ⟨.black,.pawn⟩ := on
  have noep : ¬ (p.board r.src = some ⟨p.turn,.pawn⟩ ∧ r.src.1 ≠ r.dst.1 ∧ p.board r.dst = none) := by
    rintro ⟨_,diff,empty⟩
    rcases pm.1 with single | doub | ⟨_,⟨q,non,_⟩ | ep⟩
    · apply diff; apply Fin.ext; have eq := single.1; unfold fileOf at eq; exact_mod_cast eq.symm
    · apply diff; apply Fin.ext; have eq := doub.1; unfold fileOf at eq; exact_mod_cast eq.symm
    · rw [empty] at non; contradiction
    · have a := h.token _ ep
      unfold far at fd
      rw [a] at fd
      contradiction
  have board : (play p r).board = upd p.board r pc := by
    simp only [play,if_neg noep]
    by_cases last : m.dst.2 = lastRank .black <;> simp [turn,upd,r,pc,on,pr,last]
  have pseudo : PseudoLegal p r := by
    refine ⟨⟨.black,.pawn⟩,sr,turn.symm,?_,pm.1,?_⟩
    · intro q oq c
      rcases pm.1 with a | a | ⟨_,⟨v,av,cv⟩ | ep⟩
      · rw [a.2.2] at oq; contradiction
      · rw [a.2.2.2.1] at oq; contradiction
      · have eq := Option.some.inj (oq.symm.trans av)
        subst v
        exact diff p.turn (c.symm.trans cv)
      · have a := h.token _ ep
        unfold far at fd
        rw [a] at fd
        contradiction
    · simp [r,pr,turn]
  have newSpare : Spare r.dst pc := by
    by_cases last : m.dst.2 = lastRank .black
    · exact .inr ⟨.inl (by simp [pc,pr,last]),fd⟩
    · exact .inl ⟨by simp [pc,pr,last],cs' last⟩
  have ep : (play p r).enPassant = none := by simp [play,sr,turn,show r.src.2 ≠ pawnRank .black from coneStart _ cs]
  exact ⟨r,moveSpare h turn sr rfl (.inl ⟨rfl,cs⟩) rfl newSpare board pseudo ep⟩

private theorem corner_move {p : Position} (h : Shelter p (f.home)) (turn : p.turn = (f.strong.other))
    {m : Move} (hm : Legal p m) : ∃ r t, Legal p r ∧ Shelter (play p r) t := by
  obtain ⟨pc,src,col,_,how⟩ := hm.1
  rcases h.defender_piece _ _ src (col.trans turn) with ⟨whereFrom,kind⟩ | spare
  case inr =>
    rcases spare with ⟨pawn,cs⟩ | ⟨rook,ff⟩
    · have on : p.board m.src = some ⟨.black,.pawn⟩ := by rw [src]; congr 1; cases pc; simp_all; rfl
      have pm : PawnMove p m := by simpa [pawn] using how
      obtain ⟨r,l,v⟩ := pawnMove h turn on cs pm
      exact ⟨r,_,l,v⟩
    · have on : p.board m.src = some ⟨.black,pc.kind⟩ := by rw [src]; congr 1; cases pc; simp_all; rfl
      have types : pc.kind ∈ [Kind.rook,Kind.knight] := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using rook
      obtain ⟨r,l,v⟩ := distantMove h turn on ff types hm
      exact ⟨r,_,l,v⟩
  rw [if_neg (by simp [kind] : pc.kind ≠ .pawn)] at how
  have moveStep : KingStep m.src m.dst := by
    rcases how.2 with normal | ⟨_,sh | lo⟩
    · simpa [Reaches,kind] using normal
    · exact (nohome (f.home) zone_corner (whereFrom ▸ turn ▸ sh.1)).elim
    · exact (nohome (f.home) zone_corner (whereFrom ▸ turn ▸ lo.1)).elim
  have d : KingStep (f.home) m.dst := whereFrom ▸ moveStep
  have eq : m = ⟨(f.home),m.dst,none⟩ := by cases m; simp_all
  exact ⟨m,m.dst,hm,eq ▸ defender_move h turn (by_corner _ d) d (.inl rfl) (eq ▸ hm)⟩

private theorem defender_held (n : Nat) {g : Game} {k} (h : Shelter g.pos k) : Held (f.strong.other) n g := by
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
          obtain ⟨r,t,lr,state⟩ := corner_move h turn legal
          exact ⟨r,lr,ih (g := g.next r) state⟩
        · obtain ⟨m,legal,state⟩ := from_side h turn home
          exact ⟨m,legal,ih (g := g.next m) state⟩
      · rename_i other
        have white : g.pos.turn = (f.strong) := strongOf other
        exact fun m hm => ih (g := g.next m) (attacker_move h white hm)


/-- Three distant pawns, rooks or knights may remain on Black's side of this drawing strategy. -/
theorem nonloss {g : Game} {k} (h : Shelter g.pos k) : ChessRestart.Safe .black g :=
  (exact_at .black g).mpr (defender_held _ h)
#print axioms nonloss
end ChessCornerReserve
