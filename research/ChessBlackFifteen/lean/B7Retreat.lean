import Decisions

/-!
The actual local chess geometry of the b7-retreat solution.
This module checks the unbounded wait invariant with the Lean rules
from ChessBlackFourteen. The recursive certificates for the charged
landings are separate, external C++ computations.
-/
namespace ChessB7Retreat
open ChessB7Rules ChessB7Decisions
abbrev e8 : Square := (4,7)
abbrev b7 : Square := (1,6)
abbrev b8 : Square := (1,7)
abbrev b6 : Square := (1,5)
abbrev b3 : Square := (1,2)
abbrev b4 : Square := (1,3)
abbrev b2 : Square := (1,1)
abbrev wQ : Piece := ⟨.white,.queen⟩
abbrev wP : Piece := ⟨.white,.pawn⟩
abbrev bR : Piece := ⟨.black,.rook⟩
def upper (s : Square) : Prop := 4 ≤ s.2.val
instance (s : Square) : Decidable (upper s) := by unfold upper; infer_instance

abbrev Phase := Fin 3
def row (p : Phase) : Fin 8 := if p = 0 then 7 else if p = 1 then 5 else 6
def advance (p : Phase) : Phase := if p = 1 then 2 else 1
def rSquare (p : Phase) : Square := (1,row p)

/-- The actual setup after the b7 pawn is lost. Phase 0 has Rb8,
    phase 1 Rb6, and phase 2 Rb7. Outside squares are empty here. -/
def shell (p : Phase) (s : Square) : Option Piece :=
  if s = rSquare p then some bR else
  match s.1.val, s.2.val with
  | 4,7 => some ⟨.black,.king⟩
  | 5,7 => some ⟨.black,.bishop⟩
  | 7,7 => some bR
  | 0,6 | 2,6 | 4,6 | 5,6 | 6,6 | 7,6 => some ⟨.black,.pawn⟩
  | 3,6 => some ⟨.black,.queen⟩
  | 2,5 | 5,5 => some ⟨.black,.knight⟩
  | 3,5 => some ⟨.black,.pawn⟩
  | 4,5 => some ⟨.black,.bishop⟩
  | _,_ => none

def shellMatches (b : Board) (p : Phase) : Prop := ∀ s, upper s → b s = shell p s
def exteriorWhite (b : Board) : Prop :=
  ∀ s pc, ¬ upper s → b s = some pc → pc.color = .white

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem shell_empty : ∀ (p : Phase) (s : Square), ¬ upper s → shell p s = none := by decide
theorem shell_black (p : Phase) (s : Square) (pc : Piece)
    (h : shell p s = some pc) : pc.color = .black := by
  unfold shell at h
  split at h
  · exact congrArg Piece.color (Option.some.inj h).symm
  · split at h <;> first | exact congrArg Piece.color (Option.some.inj h).symm | contradiction

theorem king_at_e8 :
    ∀ (p : Phase) (s : Square), shell p s = some ⟨.black,.king⟩ → s = e8 := by decide

theorem clear_of_shellMatches {b : Board} {p : Phase} (h : shellMatches b p)
    {a c : Square} (hc : Clear b a c) : Clear (shell p) a c := by
  intro s hs
  by_cases hu : upper s
  · rw [← h s hu]; exact hc s hs
  · exact shell_empty p s hu

theorem reaches_of_shellMatches {b : Board} {p : Phase} (h : shellMatches b p)
    {pc : Piece} {a c : Square} (hr : Reaches b pc a c) :
    Reaches (shell p) pc a c := by
  cases pc with
  | mk col kind =>
    cases kind <;> simp only [Reaches] at hr ⊢
    all_goals first | exact hr | exact ⟨hr.1,clear_of_shellMatches h hr.2⟩

-- A finite, kernel-checked ray computation over EVERY lower square.
theorem exterior_never_checks (k : Kind) :
    ∀ (p : Phase) (s : Square), ¬ upper s →
      ¬ Reaches (shell p) ⟨.white,k⟩ s e8 := by
  cases k <;> decide

theorem king_protected {b : Board} {p : Phase} (h : shellMatches b p)
    (hw : exteriorWhite b) : ¬ InCheck b .black := by
  rintro ⟨king,hk,a,pc,ha,hcol,hr⟩
  have uk : upper king := by
    by_cases hn : upper king
    · exact hn
    · have hbad := hw king ⟨.black,.king⟩ hn hk
      contradiction
  have k8 : king = e8 := king_at_e8 p king ((h king uk).symm.trans hk)
  have au : ¬ upper a := by
    intro hua
    have hc := shell_black p a pc ((h a hua).symm.trans ha)
    have hwhite : pc.color = .white := hcol
    rw [hwhite] at hc
    contradiction
  cases pc with
  | mk col kind =>
    have hc : col = .white := hcol
    subst col
    subst king
    exact exterior_never_checks kind p a au (reaches_of_shellMatches h hr)

/-- Rb8-b6, Rb6-b7, Rb7-b6. -/
def rookMove (p : Phase) : Move := ⟨rSquare p,rSquare (advance p),none⟩

theorem rook_src : ∀ p : Phase, shell p (rSquare p) = some bR := by decide
theorem rook_dst : ∀ p : Phase, shell p (rSquare (advance p)) = none := by decide
instance (a c : Square) : Decidable (RookLine a c) := by unfold RookLine; infer_instance

theorem rook_line : ∀ p : Phase, RookLine (rSquare p) (rSquare (advance p)) := by decide
theorem rook_upper : ∀ p : Phase, upper (rSquare p) := by decide
theorem rook_path : ∀ (p : Phase) (s : Square),
    Between (rSquare p) s (rSquare (advance p)) →
      upper s ∧ shell p s = none := by decide

theorem layout_change : ∀ (p : Phase) (s : Square),
    boardUpdate (boardUpdate (shell p) (rSquare p) none)
      (rSquare (advance p)) (some bR) s = shell (advance p) s := by decide

theorem rook_play_board (g : Position) (p : Phase) (ht : g.turn = .black)
    (hm : shellMatches g.board p) :
    (play g (rookMove p)).board =
      boardUpdate (boardUpdate g.board (rSquare p) none)
        (rSquare (advance p)) (some bR) := by
  have hsrc := (hm (rSquare p) (rook_upper p)).trans (rook_src p)
  simp [play,rookMove,hsrc,ht,bR]

/-- Every indicated reply is LEGAL for every compatible exterior
    arrangement, and preserves the exact next shell. -/
theorem rook_reply (g : Position) (p : Phase) (ht : g.turn = .black)
    (hm : shellMatches g.board p) (hw : exteriorWhite g.board) :
    Legal g (rookMove p) ∧ shellMatches (play g (rookMove p)).board (advance p) ∧
      exteriorWhite (play g (rookMove p)).board := by
  have hsrc := (hm (rSquare p) (rook_upper p)).trans (rook_src p)
  have hdst := (hm (rSquare (advance p)) (rook_upper (advance p))).trans (rook_dst p)
  have hclear : Clear g.board (rSquare p) (rSquare (advance p)) := by
    intro s h
    obtain ⟨hu,he⟩ := rook_path p s h
    exact (hm s hu).trans he
  have hboard := rook_play_board g p ht hm
  have hnext : shellMatches (play g (rookMove p)).board (advance p) := by
    intro s hs
    rw [hboard,←layout_change p s]
    simp [boardUpdate,hm s hs]
  have hwhite : exteriorWhite (play g (rookMove p)).board := by
    intro s pc hs hp
    have hn : s ≠ rSquare p := fun e => hs (e ▸ rook_upper p)
    have hd : s ≠ rSquare (advance p) := fun e => hs (e ▸ rook_upper (advance p))
    rw [hboard] at hp
    simp [boardUpdate,hn,hd] at hp
    exact hw s pc hs hp
  refine ⟨⟨?_,?_⟩,hnext,hwhite⟩
  · refine ⟨bR,hsrc,?_,?_,?_⟩
    · exact ht.symm
    · intro pc h
      change g.board (rSquare (advance p)) = some pc at h
      rw [hdst] at h; contradiction
    · simp [rookMove,Reaches,rook_line p,hclear]
  · rw [ht]
    exact king_protected hnext hwhite

def goodBoard (b : Board) (p : Phase) : Prop :=
  shellMatches b p ∧ exteriorWhite b

theorem update_lower {b : Board} {p : Phase} {x : Square} {v : Option Piece}
    (h : goodBoard b p) (hx : ¬ upper x)
    (hv : ∀ pc, v = some pc → pc.color = .white) :
    goodBoard (boardUpdate b x v) p := by
  constructor
  · intro s hs
    have ne : s ≠ x := fun e => hx (e ▸ hs)
    simp [boardUpdate,ne,h.1 s hs]
  · intro s pc hs hpc
    by_cases e : s = x
    · subst s
      exact hv pc (by simpa [boardUpdate] using hpc)
    · exact h.2 s pc hs (by simpa [boardUpdate,e] using hpc)

/-- A legal White move to its own half cannot change any upper square,
    even if it is a castling move or an en-passant capture. -/
theorem white_lower_preserves (g : Position) (p : Phase) (m : Move)
    (ht : g.turn = .white) (h : goodBoard g.board p)
    (hl : PseudoLegal g m) (hd : ¬ upper m.dst) :
    goodBoard (play g m).board p := by
  obtain ⟨pc,hsrc,hcolor,_,_⟩ := hl
  have hw : pc.color = .white := hcolor.trans ht
  have hs : ¬ upper m.src := by
    intro hu
    have hb := shell_black p m.src pc ((h.1 m.src hu).symm.trans hsrc)
    rw [hw] at hb
    contradiction
  let moved : Option Piece := (g.board m.src).map fun pc =>
    match m.promotion with
    | some k => ⟨pc.color,k⟩
    | none => pc
  let b1 := boardUpdate (boardUpdate g.board m.src none) m.dst moved
  have h1 : goodBoard b1 p := by
    apply update_lower (update_lower h hs (by simp)) hd
    intro q hq
    unfold moved at hq
    rw [hsrc] at hq
    cases hp : m.promotion <;> simp [hp] at hq <;> subst q <;> exact hw
  let b2 := if g.board m.src = some ⟨g.turn,.pawn⟩ ∧
      m.src.1 ≠ m.dst.1 ∧ g.board m.dst = none then
      boardUpdate b1 (m.dst.1,m.src.2) none else b1
  have h2 : goodBoard b2 p := by
    unfold b2
    split
    · exact update_lower h1 hs (by simp)
    · exact h1
  have home : ∀ f : Fin 8, ¬ upper (f,homeRank g.turn) := by
    intro f
    rw [ht]
    simp [upper,homeRank]
  change goodBoard
    (if g.board m.src = some ⟨g.turn,.king⟩ ∧
        m.src = (4,homeRank g.turn) ∧ m.dst = (6,homeRank g.turn) then
      boardUpdate (boardUpdate b2 (7,homeRank g.turn) none)
        (5,homeRank g.turn) (some ⟨g.turn,.rook⟩)
     else if g.board m.src = some ⟨g.turn,.king⟩ ∧
        m.src = (4,homeRank g.turn) ∧ m.dst = (2,homeRank g.turn) then
      boardUpdate (boardUpdate b2 (0,homeRank g.turn) none)
        (3,homeRank g.turn) (some ⟨g.turn,.rook⟩)
     else b2) p
  split
  · apply update_lower (update_lower h2 (home 7) (by simp)) (home 5)
    intro q hq; cases Option.some.inj hq; exact ht
  · split
    · apply update_lower (update_lower h2 (home 0) (by simp)) (home 3)
      intro q hq; cases Option.some.inj hq; exact ht
    · exact h2

/-- This theorem can be iterated arbitrarily often. Every White move
    with a lower destination is met by the actual legal rook move;
    the upper position satisfies the same invariant for the next turn. -/
theorem wait_round (g : Position) (p : Phase) (m : Move)
    (ht : g.turn = .white) (h : goodBoard g.board p)
    (hl : Legal g m) (hd : ¬ upper m.dst) :
    ¬ Checkmate (play g m) ∧
    Legal (play g m) (rookMove p) ∧
    goodBoard (play (play g m) (rookMove p)).board (advance p) ∧
    (play (play g m) (rookMove p)).turn = .white := by
  have ht' : (play g m).turn = .black := by simp [play,ht,Color.other]
  have h' := white_lower_preserves g p m ht h hl.1 hd
  obtain ⟨legal,hn,hw⟩ := rook_reply (play g m) p ht' h'.1 h'.2
  refine ⟨?_,legal,⟨hn,hw⟩,?_⟩
  · intro hm
    exact hm.2 ⟨rookMove p,legal⟩
  · simp [play,ht,Color.other]

-- The actual post-Rb8 core with the first attacker still on b7.
def beforeDeparture (kind : Kind) (s : Square) : Option Piece :=
  if s = b7 then some ⟨.white,kind⟩ else shell 0 s

theorem clear_b7 : shell 0 b7 = none := by decide

/-- A legal retreat of either the queen or the rook from b7 to the
    lower ranks produces precisely the common phase-0 invariant. -/
theorem retreat_board (g : Position) (m : Move) (kind : Kind)
    (hk : kind = .queen ∨ kind = .rook)
    (ht : g.turn = .white)
    (hs : m.src = b7) (hd : ¬ upper m.dst)
    (hm : ∀ s, upper s → g.board s = beforeDeparture kind s)
    (hw : exteriorWhite g.board) (hl : Legal g m) :
    goodBoard (play g m).board 0 := by
  have source : g.board m.src = some ⟨.white,kind⟩ := by
    rw [hs,hm b7 (by decide)]
    simp [beforeDeparture]
  obtain ⟨pc,hpc,_,_,hp⟩ := hl.1
  have eq : pc = ⟨.white,kind⟩ := Option.some.inj (hpc.symm.trans source)
  subst pc
  have notPawn : kind ≠ .pawn := by rcases hk with h | h <;> simp [h]
  have noPromo : m.promotion = none := by
    have h := hp
    simp only [if_neg notPawn] at h
    exact h.1
  have sb : g.board b7 = some ⟨.white,kind⟩ := by simpa [hs] using source
  have hboard : (play g m).board =
      boardUpdate (boardUpdate g.board b7 none) m.dst (some ⟨.white,kind⟩) := by
    rcases hk with rfl | rfl <;>
      simp [play,sb,ht,hs,noPromo]
  have wiped : goodBoard (boardUpdate g.board b7 none) 0 := by
    constructor
    · intro s hu
      by_cases e : s = b7
      · subst s; simp [boardUpdate,clear_b7]
      · simp [boardUpdate,e,hm s hu,beforeDeparture]
    · intro s q hu hq
      have ne : s ≠ b7 := fun e => hu (e ▸ (by decide : upper b7))
      exact hw s q hu (by simpa [boardUpdate,ne] using hq)
  rw [hboard]
  apply update_lower wiped hd
  intro q hq; cases Option.some.inj hq; rfl

theorem retreat_reply (g : Position) (m : Move) (kind : Kind)
    (hk : kind = .queen ∨ kind = .rook)
    (ht : g.turn = .white) (hs : m.src = b7) (hd : ¬ upper m.dst)
    (hm : ∀ s, upper s → g.board s = beforeDeparture kind s)
    (hw : exteriorWhite g.board) (hl : Legal g m) :
    ¬ Checkmate (play g m) ∧ Legal (play g m) (rookMove 0) ∧
    goodBoard (play (play g m) (rookMove 0)).board 1 := by
  have hg := retreat_board g m kind hk ht hs hd hm hw hl
  have ht' : (play g m).turn = .black := by simp [play,ht,Color.other]
  obtain ⟨leg,hn,hout⟩ := rook_reply (play g m) 0 ht' hg.1 hg.2
  exact ⟨fun h => h.2 ⟨rookMove 0,leg⟩,leg,⟨hn,hout⟩⟩

-- In phase 1 and phase 2 the reply alternates. It never uses an
-- uncharged move to decrement the remaining landing/capture budget.
theorem cycle : advance 0 = 1 ∧ advance 1 = 2 ∧ advance 2 = 1 := by decide

-- The queen's descending diagonal is blocked by Nc6.
def beforeQueen (s : Square) : Option Piece :=
  if s = b7 then some wQ else shell 0 s

theorem queen_only_b_file : ∀ s : Square, ¬ upper s →
    Reaches beforeQueen wQ b7 s → s.1 = (1 : Fin 8) := by decide

theorem pawn_blocks_low : ∀ s p : Square, ¬ upper s → s.1 = (1 : Fin 8) →
    (p = b2 ∨ p = b3 ∨ p = b4) → s.2.val ≤ p.2.val →
    s = p ∨ Between b7 p s := by decide

-- A b-pawn still on its original file (ranks 2--4) excludes b1/b2.
theorem retreat_above_pawn (b : Board) (s p : Square)
    (hs : ¬ upper s) (hf : s.1 = (1 : Fin 8))
    (hp : p = b2 ∨ p = b3 ∨ p = b4) (occ : b p = some wP)
    (empty : b s ≠ some wP) (clear : Clear b b7 s) :
    p.2.val < s.2.val := by
  by_cases h : p.2.val < s.2.val
  · exact h
  · have le : s.2.val ≤ p.2.val := by omega
    rcases pawn_blocks_low s p hs hf hp le with he | hb
    · exact False.elim (empty (he ▸ occ))
    · have hbad := clear p hb
      rw [occ] at hbad
      contradiction

theorem retreat_destinations (s p : Square) (hs : ¬ upper s)
    (hf : s.1 = (1 : Fin 8)) (hp : p = b2 ∨ p = b3 ∨ p = b4)
    (h : p.2.val < s.2.val) :
    (p = b2 ∧ (s = b3 ∨ s = b4)) ∨ (p = b3 ∧ s = b4) := by
  exact (by decide : ∀ (s p : Square), ¬ upper s → s.1 = (1 : Fin 8) →
    (p = b2 ∨ p = b3 ∨ p = b4) → p.2.val < s.2.val →
    (p = b2 ∧ (s = b3 ∨ s = b4)) ∨ (p = b3 ∧ s = b4)) s p hs hf hp h

-- If the remaining outside rook has an immediate unobstructed
-- route up the b-file, the original rook and the b-pawn must have
-- been stacked on b4, b3, b2 in precisely that order.
theorem lower_b_between : ∀ s t : Square,
    ¬ upper s → ¬ upper t → s.1 = (1 : Fin 8) → t.1 = (1 : Fin 8) →
    s.2.val < t.2.val → Between s t b7 := by decide

theorem only_stacked_rooks (before later : Board) (p f r : Square)
    (hp : p = b2 ∨ p = b3 ∨ p = b4)
    (fl : ¬ upper f) (rl : ¬ upper r)
    (ff : f.1 = (1 : Fin 8)) (rf : r.1 = (1 : Fin 8))
    (distinct : f ≠ r) (rp : r ≠ p)
    (other : before r ≠ none) (pawn : later p ≠ none)
    (firstClear : Clear before f b7) (otherClear : Clear later r b7) :
    p = b2 ∧ f = b4 ∧ r = b3 := by
  have pf : p.1 = (1 : Fin 8) := by rcases hp with h|h|h <;> simp [h]
  have pl : ¬ upper p := by rcases hp with rfl|rfl|rfl <;> decide
  have pmin : 1 ≤ p.2.val := by rcases hp with rfl|rfl|rfl <;> decide
  have rBelow : r.2.val < f.2.val := by
    by_cases h : r.2.val < f.2.val
    · exact h
    · have hne : r.2.val ≠ f.2.val := by
        intro he
        apply distinct
        apply Prod.ext
        · exact ff.trans rf.symm
        · exact Fin.ext he.symm
      have gt : f.2.val < r.2.val := by omega
      exact False.elim (other (firstClear r (lower_b_between f r fl rl ff rf gt)))
  have pBelow : p.2.val < r.2.val := by
    by_cases h : p.2.val < r.2.val
    · exact h
    · have hne : p.2.val ≠ r.2.val := by
        intro he
        apply rp
        apply Prod.ext
        · exact rf.trans pf.symm
        · exact Fin.ext he.symm
      have gt : r.2.val < p.2.val := by omega
      exact False.elim (pawn (otherClear p (lower_b_between r p rl pl rf pf gt)))
  have fmax : f.2.val < 4 := by unfold upper at fl; omega
  have he1 : p.2.val = 1 := by omega
  have he2 : r.2.val = 2 := by omega
  have he3 : f.2.val = 3 := by omega
  exact ⟨Prod.ext pf (Fin.ext he1),Prod.ext ff (Fin.ext he3),Prod.ext rf (Fin.ext he2)⟩

#print axioms exterior_never_checks
#print axioms king_protected
#print axioms rook_reply
#print axioms white_lower_preserves
#print axioms wait_round
#print axioms retreat_board
#print axioms retreat_reply
#print axioms only_stacked_rooks
#print axioms cycle
#print axioms queen_only_b_file
#print axioms retreat_above_pawn
#print axioms retreat_destinations
end ChessB7Retreat
