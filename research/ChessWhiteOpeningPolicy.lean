import ChessHistorySearch

/-! From the official initial game, 1.a3 and 2.h3 work against every Black
reply. White is still out of check after Black's second move. -/
namespace ChessWhiteOpeningPolicy
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessExecutable
open ChessMoveDecisions ChessCompactSearch
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def first : Move := ⟨(0,1),(0,2),none⟩
def second : Move := ⟨(7,1),(7,2),none⟩
def firstGame := initial.next first
def secondGame (reply : Move) := (firstGame.next reply).next second

private instance : DecidableEq Move := fun ⟨a,b,c⟩ ⟨d,e,f⟩ =>
  decidable_of_iff (a=d ∧ b=e ∧ c=f) (by simp)

private def replies : List Move := [
  ⟨(0,6),(0,4),none⟩,
  ⟨(0,6),(0,5),none⟩,
  ⟨(1,6),(1,4),none⟩,
  ⟨(1,6),(1,5),none⟩,
  ⟨(1,7),(0,5),none⟩,
  ⟨(1,7),(2,5),none⟩,
  ⟨(2,6),(2,4),none⟩,
  ⟨(2,6),(2,5),none⟩,
  ⟨(3,6),(3,4),none⟩,
  ⟨(3,6),(3,5),none⟩,
  ⟨(4,6),(4,4),none⟩,
  ⟨(4,6),(4,5),none⟩,
  ⟨(5,6),(5,4),none⟩,
  ⟨(5,6),(5,5),none⟩,
  ⟨(6,6),(6,4),none⟩,
  ⟨(6,6),(6,5),none⟩,
  ⟨(6,7),(5,5),none⟩,
  ⟨(6,7),(7,5),none⟩,
  ⟨(7,6),(7,4),none⟩,
  ⟨(7,6),(7,5),none⟩]

private theorem replies_complete (m : Move) (hm : Legal firstGame.pos m) : m ∈ replies := by
  have all : ∀ a ∈ candidates firstGame.pos, PseudoLegal firstGame.pos a → a ∈ replies := by decide
  exact all m (covers hm) hm.1

private def Continuation (m : Move) : Prop :=
  Legal (firstGame.next m).pos second ∧
  ∀ n ∈ candidates (secondGame m).pos, PseudoLegal (secondGame m).pos n →
    ¬ InCheck (play (secondGame m).pos n).board .white
private instance (m : Move) : Decidable (Continuation m) := by unfold Continuation; infer_instance

private theorem branch0 : Continuation ⟨(0,6),(0,4),none⟩ := by decide
private theorem branch1 : Continuation ⟨(0,6),(0,5),none⟩ := by decide
private theorem branch2 : Continuation ⟨(1,6),(1,4),none⟩ := by decide
private theorem branch3 : Continuation ⟨(1,6),(1,5),none⟩ := by decide
private theorem branch4 : Continuation ⟨(1,7),(0,5),none⟩ := by decide
private theorem branch5 : Continuation ⟨(1,7),(2,5),none⟩ := by decide
private theorem branch6 : Continuation ⟨(2,6),(2,4),none⟩ := by decide
private theorem branch7 : Continuation ⟨(2,6),(2,5),none⟩ := by decide
private theorem branch8 : Continuation ⟨(3,6),(3,4),none⟩ := by decide
private theorem branch9 : Continuation ⟨(3,6),(3,5),none⟩ := by decide
private theorem branch10 : Continuation ⟨(4,6),(4,4),none⟩ := by decide
private theorem branch11 : Continuation ⟨(4,6),(4,5),none⟩ := by decide
private theorem branch12 : Continuation ⟨(5,6),(5,4),none⟩ := by decide
private theorem branch13 : Continuation ⟨(5,6),(5,5),none⟩ := by decide
private theorem branch14 : Continuation ⟨(6,6),(6,4),none⟩ := by decide
private theorem branch15 : Continuation ⟨(6,6),(6,5),none⟩ := by decide
private theorem branch16 : Continuation ⟨(6,7),(5,5),none⟩ := by decide
private theorem branch17 : Continuation ⟨(6,7),(7,5),none⟩ := by decide
private theorem branch18 : Continuation ⟨(7,6),(7,4),none⟩ := by decide
private theorem branch19 : Continuation ⟨(7,6),(7,5),none⟩ := by decide

private theorem all_branches {m : Move} (hm : Legal firstGame.pos m) : Continuation m := by
  have mem := replies_complete m hm
  simp only [replies,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact branch0
  · exact branch1
  · exact branch2
  · exact branch3
  · exact branch4
  · exact branch5
  · exact branch6
  · exact branch7
  · exact branch8
  · exact branch9
  · exact branch10
  · exact branch11
  · exact branch12
  · exact branch13
  · exact branch14
  · exact branch15
  · exact branch16
  · exact branch17
  · exact branch18
  · exact branch19

theorem second_legal (m : Move) (hm : Legal firstGame.pos m) : Legal (firstGame.next m).pos second :=
  (all_branches hm).1

theorem safe_after_replies (m n : Move) (hm : Legal firstGame.pos m)
    (hn : Legal (secondGame m).pos n) : ¬ InCheck ((secondGame m).next n).pos.board .white :=
  (all_branches hm).2 n (covers hn) hn.1

private theorem own {g : Game} {n : Nat} {m : Move} (turn : g.pos.turn = .white)
    (legal : Legal g.pos m) (cont : Held .white n (g.next m)) : Held .white (n+1) g := by
  refine ⟨fun mate => (mate.2 ⟨m,legal⟩).elim, fun _ => ?_⟩
  rw [if_pos turn]
  exact Or.inr ⟨m,legal,cont⟩

private theorem opposing {g : Game} {n : Nat} (turn : g.pos.turn ≠ .white)
    (cont : ∀ m, Legal g.pos m → Held .white n (g.next m)) : Held .white (n+1) g := by
  exact ⟨fun _ => turn, fun _ => by rw [if_neg turn]; exact cont⟩

private theorem leaf_safe {g : Game} (turn : g.pos.turn = .white)
    (safe : ¬ InCheck g.pos.board .white) : Held .white 1 g := by
  have nc : ¬ InCheck g.pos.board g.pos.turn := turn ▸ safe
  refine ⟨fun mate => (nc mate.1).elim, fun active => ?_⟩
  rw [if_pos turn]
  right
  by_contra absent
  apply active.2.1
  refine ⟨nc,?_⟩
  rintro ⟨m,hm⟩
  exact absent ⟨m,hm,True.intro⟩

theorem white_four_plies : Held .white 5 initial := by
  apply own (m := first) rfl (by decide)
  apply opposing (by intro h; cases h)
  intro m hm
  apply own (m := second) rfl (second_legal m hm)
  apply opposing (by intro h; cases h)
  intro n hn
  exact leaf_safe rfl (safe_after_replies m n hm hn)

theorem white_five_plies : Held .white 6 initial :=
  (ChessHorizonParity.skip_last .white 5 initial (by decide)).mpr white_four_plies

#print axioms safe_after_replies
#print axioms white_five_plies
private def home : Square := (4,0)
private def ring : List Square := [(3,0),(5,0),(3,1),(4,1),(5,1)]
private def jumps : List Square := [(2,1),(3,2),(5,2),(6,1)]
private def zone := ring ++ jumps

private def Allowed (s : Square) (v : Option Piece) :=
  (v = some ⟨.white,.king⟩ → s = home) ∧
  (s ∈ ring → v.map Piece.color = some .white) ∧
  (s ∈ jumps → v ≠ some ⟨.black,.knight⟩)
private def Shield (b : Board) := ∀ s, Allowed s (b s)
private instance (s : Square) (v : Option Piece) : Decidable (Allowed s v) := by unfold Allowed; infer_instance
private instance (b : Board) : Decidable (Shield b) := by unfold Shield; infer_instance

private theorem clear_block {b : Board} (s : Square) (h : Shield b) (away : s ∉ ring)
    (ray : RookLine s home ∨ BishopLine s home) : ¬ Clear b s home := by
  have geometry : ∀ a : Square, a ∉ ring → (RookLine a home ∨ BishopLine a home) →
      ∃ t ∈ ring, Between a t home := by
    unfold RookLine BishopLine
    decide
  obtain ⟨t,mem,mid⟩ := geometry s away ray
  intro clear
  have occupied := (h t).2.1 mem
  simp [clear t mid] at occupied

private theorem shield_safe {b : Board} (h : Shield b) : ¬ InCheck b .white := by
  rintro ⟨k,hk,s,pc,hs,hc,att⟩
  obtain rfl := (h k).1 hk
  change pc.color = .black at hc
  have outside : s ∉ ring := by
    intro member
    have black := (h s).2.1 member
    simp [hs,hc] at black
  rcases pc with ⟨col,kind⟩
  change col = .black at hc
  subst col
  cases kind with
  | king =>
    have geom : ∀ a : Square, KingStep a home → a ∈ ring := by unfold KingStep; decide
    exact outside (geom s att)
  | queen => exact clear_block s h outside att.1 att.2
  | rook => exact clear_block s h outside (.inl att.1) att.2
  | bishop => exact clear_block s h outside (.inr att.1) att.2
  | knight =>
    have geom : ∀ a : Square, KnightJump a home → a ∈ jumps := by unfold KnightJump; decide
    exact (h s).2.2 (geom s att) hs
  | pawn =>
    have geom : ∀ a : Square, PawnDiagonal .black a home → a ∈ ring := by unfold PawnDiagonal; decide
    exact outside (geom s att)

private theorem update {b : Board} {s : Square} {v : Option Piece} (h : Shield b) (localValue : Allowed s v) :
    Shield (Function.update b s v) := by
  intro t
  by_cases e : t = s
  · simpa [e] using localValue
  · simpa only [Function.update_of_ne e] using h t

private theorem empty {s : Square} (away : s ∉ ring) : Allowed s none := by simp [Allowed,away]
private theorem upper (s : Square) (high : 3 ≤ s.2.val) : s ∉ ring := by
  have geo : ∀ a : Square, 3 ≤ a.2.val → a ∉ ring := by decide
  exact geo s high

private def PawnsHigh (p : Position) := ∀ s : Square, p.board s = some ⟨.black,.pawn⟩ → 3 ≤ s.2.val
private instance (p : Position) : Decidable (PawnsHigh p) := by unfold PawnsHigh; infer_instance

private theorem shield_next {p : Position} {m : Move} (turn : p.turn = .black) (h : Shield p.board)
    (high : PawnsHigh p) (hm : Legal p m) (outside : m.dst ∉ zone) : Shield (play p m).board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc, hs, col, _, _⟩ := hm.1
  have black : pc.color = .black := col.trans turn
  have src : m.src ∉ ring := by
    intro mem
    have occupied := (h m.src).2.1 mem
    simp [hs,black] at occupied
  have dst := not_or.mp (show ¬ (m.dst ∈ ring ∨ m.dst ∈ jumps) by simpa [zone] using outside)
  have arrived : Allowed m.dst moved := by
    rcases pc with ⟨c,k⟩
    change c = .black at black
    subst c
    cases pr : m.promotion <;> simp [Allowed,moved,hs,pr,dst.1,dst.2]
  have h₁ : Shield b₁ := update (update h (empty src)) arrived
  have h₂ : Shield b₂ := by
    dsimp only [b₂]
    split
    · rename_i cap
      exact update h₁ (empty (upper _ (high m.src (by simpa [turn] using cap.1))))
    · exact h₁
  change Shield (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂))
  split
  · apply update (update h₂ (empty (by rw [turn]; decide)))
    rw [turn]; decide
  · split
    · apply update (update h₂ (empty (by rw [turn]; decide)))
      rw [turn]; decide
    · exact h₂

private theorem ordinary {p : Position} {m : Move} (turn : p.turn = .black) (high : PawnsHigh p)
    (hm : PseudoLegal p m) : m.promotion = none := by
  obtain ⟨pc,hs,hc,_,how⟩ := hm
  split at how
  · rename_i pawn
    have eq : pc = ⟨.black,.pawn⟩ := by cases pc; simp_all
    have low := high m.src (eq ▸ hs)
    have far : m.dst.2 ≠ lastRank p.turn := by
      intro last
      have zero : m.dst.2.val = 0 := by rw [last,turn]; rfl
      rcases how.1 with h|h|h
      · have step := h.2.1; simp only [turn,rankOf,forward] at step; omega
      · have step := h.2.2.1; simp only [turn,rankOf,forward] at step; omega
      · have step := h.1.2; simp only [turn,rankOf,forward] at step; omega
    simpa [far] using how.2
  · exact how.1

private def evasions : List Move := [⟨(4,0),(5,1),none⟩,⟨(2,1),(3,2),none⟩,⟨(3,0),(2,1),none⟩,
  ⟨(2,0),(3,1),none⟩,⟨(4,1),(5,2),none⟩]
private def repliesSafe (p : Position) : Prop :=
  Shield p.board ∧ PawnsHigh p ∧ ∀ t ∈ zone, ∀ s : Square,
    let m : Move := ⟨s,t,none⟩
    PseudoLegal p m → ¬ InCheck (play p m).board .white ∨ ∃ e ∈ evasions, Legal (play p m) e
private instance (p : Position) : Decidable (repliesSafe p) := by unfold repliesSafe; infer_instance

private theorem certified {p : Position} (turn : p.turn = .black) (h : repliesSafe p) (m : Move) (hm : Legal p m) :
    ¬ Checkmate (play p m) := by
  have nextTurn : (play p m).turn = .white := by change p.turn.other = .white; rw [turn]; rfl
  by_cases relevant : m.dst ∈ zone
  · obtain ⟨s,t,pr⟩ := m
    have hp := ordinary turn h.2.1 hm.1
    change pr = none at hp
    subst pr
    rcases h.2.2 t relevant s hm.1 with nc|⟨e,_,he⟩
    · exact fun mate => nc (nextTurn ▸ mate.1)
    · exact fun mate => mate.2 ⟨e,he⟩
  · exact fun mate => shield_safe (shield_next turn h.1 h.2.1 hm relevant) (nextTurn ▸ mate.1)

def third : Move := ⟨(1,0),(2,2),none⟩
private def ThirdBranch (m : Move) : Prop := ∀ n ∈ candidates (secondGame m).pos,
    PseudoLegal (secondGame m).pos n →
      let g := (secondGame m).next n
      Legal g.pos third ∧ repliesSafe (g.next third).pos
private instance (m : Move) : Decidable (ThirdBranch m) := by unfold ThirdBranch; infer_instance

private theorem thirdBranch0 : ThirdBranch ⟨(0,6),(0,4),none⟩ := by decide
private theorem thirdBranch1 : ThirdBranch ⟨(0,6),(0,5),none⟩ := by decide
private theorem thirdBranch2 : ThirdBranch ⟨(1,6),(1,4),none⟩ := by decide
private theorem thirdBranch3 : ThirdBranch ⟨(1,6),(1,5),none⟩ := by decide
private theorem thirdBranch4 : ThirdBranch ⟨(1,7),(0,5),none⟩ := by decide
private theorem thirdBranch5 : ThirdBranch ⟨(1,7),(2,5),none⟩ := by decide
private theorem thirdBranch6 : ThirdBranch ⟨(2,6),(2,4),none⟩ := by decide
private theorem thirdBranch7 : ThirdBranch ⟨(2,6),(2,5),none⟩ := by decide
private theorem thirdBranch8 : ThirdBranch ⟨(3,6),(3,4),none⟩ := by decide
private theorem thirdBranch9 : ThirdBranch ⟨(3,6),(3,5),none⟩ := by decide
private theorem thirdBranch10 : ThirdBranch ⟨(4,6),(4,4),none⟩ := by decide
private theorem thirdBranch11 : ThirdBranch ⟨(4,6),(4,5),none⟩ := by decide
private theorem thirdBranch12 : ThirdBranch ⟨(5,6),(5,4),none⟩ := by decide
private theorem thirdBranch13 : ThirdBranch ⟨(5,6),(5,5),none⟩ := by decide
private theorem thirdBranch14 : ThirdBranch ⟨(6,6),(6,4),none⟩ := by decide
private theorem thirdBranch15 : ThirdBranch ⟨(6,6),(6,5),none⟩ := by decide
private theorem thirdBranch16 : ThirdBranch ⟨(6,7),(5,5),none⟩ := by decide
private theorem thirdBranch17 : ThirdBranch ⟨(6,7),(7,5),none⟩ := by decide
private theorem thirdBranch18 : ThirdBranch ⟨(7,6),(7,4),none⟩ := by decide
private theorem thirdBranch19 : ThirdBranch ⟨(7,6),(7,5),none⟩ := by decide

private theorem third_branches {m : Move} (hm : Legal firstGame.pos m) : ThirdBranch m := by
  have mem := replies_complete m hm
  simp only [replies,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact thirdBranch0
  · exact thirdBranch1
  · exact thirdBranch2
  · exact thirdBranch3
  · exact thirdBranch4
  · exact thirdBranch5
  · exact thirdBranch6
  · exact thirdBranch7
  · exact thirdBranch8
  · exact thirdBranch9
  · exact thirdBranch10
  · exact thirdBranch11
  · exact thirdBranch12
  · exact thirdBranch13
  · exact thirdBranch14
  · exact thirdBranch15
  · exact thirdBranch16
  · exact thirdBranch17
  · exact thirdBranch18
  · exact thirdBranch19

theorem third_legal (m n : Move) (hm : Legal firstGame.pos m) (hn : Legal (secondGame m).pos n) :
    Legal ((secondGame m).next n).pos third := (third_branches hm n (covers hn) hn.1).1

theorem no_mate_after_third (m n u : Move) (hm : Legal firstGame.pos m) (hn : Legal (secondGame m).pos n)
    (hu : Legal (((secondGame m).next n).next third).pos u) :
    ¬ Checkmate ((((secondGame m).next n).next third).next u).pos :=
  certified rfl (third_branches hm n (covers hn) hn.1).2 u hu

private theorem leaf_nonmate {g : Game} (turn : g.pos.turn = .white) (nm : ¬ Checkmate g.pos) :
    Held .white 1 g := by
  refine ⟨fun h => (nm h).elim, fun active => ?_⟩
  rw [if_pos turn]
  right
  by_contra absent
  have noMove : ¬ ∃ m, Legal g.pos m := fun ⟨m,hm⟩ => absent ⟨m,hm,True.intro⟩
  exact active.2.1 ⟨fun ck => nm ⟨ck,noMove⟩,noMove⟩

theorem white_six_plies : Held .white 7 initial := by
  apply own (m := first) rfl (by decide)
  apply opposing (by intro h; cases h)
  intro m hm
  apply own (m := second) rfl (second_legal m hm)
  apply opposing (by intro h; cases h)
  intro n hn
  apply own (m := third) rfl (third_legal m n hm hn)
  apply opposing (by intro h; cases h)
  intro u hu
  exact leaf_nonmate rfl (no_mate_after_third m n u hm hn hu)

theorem white_seven_plies : Held .white 8 initial :=
  (ChessHorizonParity.skip_last .white 7 initial (by decide)).mpr white_six_plies

#print axioms no_mate_after_third
#print axioms white_seven_plies
end ChessWhiteOpeningPolicy
