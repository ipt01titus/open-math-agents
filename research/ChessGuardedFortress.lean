import ChessHistorySearch

/-! A finite certificate for a perpetual defensive policy. An index records all
pieces and rule metadata, but need not record the draw clock or history. -/
namespace ChessGuardedFortress
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessCompactSearch ChessPrunedSearch

structure Policy (I : Type) where
  defender : Color
  state : I → Position
  allowed : I → Bool
  choice : I → Move
  successor : I → Move → I

/-- Compare every component that can affect a future move, including rights and en passant. -/
def equalPosition (p q : Position) : Bool :=
  decide (p.turn = q.turn ∧ p.enPassant = q.enPassant ∧
    p.castleShort .white = q.castleShort .white ∧ p.castleShort .black = q.castleShort .black ∧
    p.castleLong .white = q.castleLong .white ∧ p.castleLong .black = q.castleLong .black ∧
    ∀ s, p.board s = q.board s)

theorem equalPosition_sound {p q : Position} (h : equalPosition p q = true) : p = q := by
  unfold equalPosition at h
  obtain ⟨turn,ep,sw,sb,lw,lb,board⟩ := of_decide_eq_true h
  have short : p.castleShort = q.castleShort := funext (fun c => by cases c <;> assumption)
  have long : p.castleLong = q.castleLong := funext (fun c => by cases c <;> assumption)
  have eq := funext board
  cases p
  cases q
  simp_all

variable {I : Type}

def edge (F : Policy I) (i : I) (m : Move) : Bool :=
  let j := F.successor i m
  F.allowed j && equalPosition (play (F.state i) m) (F.state j)

def check (F : Policy I) (i : I) : Bool :=
  if F.allowed i then
    let p := F.state i
    if p.turn = F.defender then
      decide (Legal p (F.choice i)) && edge F i (F.choice i)
    else allMoves p (edge F i)
  else true

def Region (F : Policy I) (p : Position) : Prop := ∃ i, F.allowed i = true ∧ p = F.state i

private theorem next_region (F : Policy I) {i : I} {m : Move} (ok : edge F i m = true) :
    Region F (play (F.state i) m) := by
  obtain ⟨yes,eq⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨F.successor i m,yes,equalPosition_sound eq⟩

theorem held (F : Policy I) (cert : ∀ i, check F i = true) (n : Nat) (g : Game)
    (inside : Region F g.pos) : Held F.defender n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨i,yes,pos⟩ := inside
    have ok := cert i
    simp only [check,yes,if_true] at ok
    by_cases turn : (F.state i).turn = F.defender
    · rw [if_pos turn] at ok
      obtain ⟨legal,edgeOK⟩ := Bool.and_eq_true_iff.mp ok
      have hm : Legal g.pos (F.choice i) := pos ▸ of_decide_eq_true legal
      have child : Region F (g.next (F.choice i)).pos := by
        change Region F (play g.pos (F.choice i))
        rw [pos]
        exact next_region F edgeOK
      refine ⟨fun mate _ => mate.2 ⟨_,hm⟩,fun _ => ?_⟩
      rw [if_pos (pos ▸ turn)]
      exact Or.inr ⟨_,hm,ih _ child⟩
    · rw [if_neg turn, all_spec] at ok
      refine ⟨fun _ => pos ▸ turn,fun _ => ?_⟩
      rw [if_neg (pos ▸ turn)]
      intro m hm
      apply ih
      change Region F (play g.pos m)
      rw [pos] at hm ⊢
      exact next_region F (List.all_eq_true.mp ok m ((mem_moves _ _).mpr hm))

theorem nonloss (F : Policy I) (cert : ∀ i, check F i = true) (g : Game)
    (inside : Region F g.pos) : Guarantees F.defender (ChessBoundedSearch.nonloss F.defender) g :=
  (exact_at _ g).mpr (held F cert _ g inside)

#print axioms held
#print axioms nonloss
end ChessGuardedFortress
