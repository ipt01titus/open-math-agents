import ChessBishopDraw

namespace ChessBishopRetro
open OMA.S_wp_first_move_advantage_in_chess ChessBishopDraw ChessBareKing

private instance (band : Nat) (loc : Color → Square) (s : Square) (pc : Piece) :
    Decidable (Fits band loc s pc) := by unfold Fits; infer_instance

def checkWith (band : Nat) (loc : Color → Square) (b : Board) : Bool :=
  ChessExecutable.squares.all fun s => match b s with
    | none => true
    | some pc => decide (Fits band loc s pc)

theorem checkWith_spec (band : Nat) (loc : Color → Square) (b : Board) :
    checkWith band loc b = true ↔ ∀ s pc, b s = some pc → Fits band loc s pc := by
  have covers : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
  simp only [checkWith, List.all_eq_true]
  constructor
  · intro test s pc hs
    simpa [hs] using test s (covers s)
  · intro good s _
    cases hs : b s with
    | none => rfl
    | some pc => simpa using good s pc hs

def kingGuess (b : Board) (c : Color) : Square :=
  (ChessExecutable.squares.find? (fun s => decide (b s = some ⟨c,.king⟩))).getD (0,0)

def certified (p : Position) : Bool :=
  (checkWith 0 (kingGuess p.board) p.board || checkWith 1 (kingGuess p.board) p.board) &&
    !decide (InCheck p.board p.turn.other)

theorem certified_dead {p : Position} (h : certified p = true) : Dead p := by
  simp only [certified, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h,safe⟩ := h
  rcases h with light | dark
  · exact dead ⟨_,(checkWith_spec _ _ _).mp light⟩ safe
  · exact dead ⟨_,(checkWith_spec _ _ _).mp dark⟩ safe

theorem dead_iff (p : Position) : Dead p ↔
    ¬ Checkmate p ∧ ∀ m, Legal p m → Dead (play p m) := by
  constructor
  · intro h
    exact ⟨fun mate => h ⟨_,.refl,mate⟩,fun m hm ⟨q,path,mate⟩ => h ⟨q,path.head ⟨m,hm,rfl⟩,mate⟩⟩
  · rintro ⟨safe,all⟩ ⟨q,path,mate⟩
    rcases path.cases_head with rfl | ⟨s,⟨m,hm,rfl⟩,tail⟩
    · exact safe mate
    · exact all m hm ⟨q,tail,mate⟩

abbrev ForcesDraw (c : Color) (g : Game) := Guarantees c (fun o => o = .draw) g

theorem dead_draw {g : Game} (c : Color) (d : Dead g.pos) : ForcesDraw c g :=
  .ended (Or.inr ⟨(dead_iff _).mp d |>.1,rfl,Or.inr (Or.inl d)⟩) rfl

private theorem already {o : Outcome} {g : Game} (end' : Ended g o) (nonmate : ¬ Checkmate g.pos) :
    o = .draw := by
  rcases end' with ⟨mate,_⟩ | ⟨_,draw,_⟩
  · exact False.elim (nonmate mate)
  · exact draw

theorem own_predecessor {g : Game} {c : Color} {m : Move} (turn : g.pos.turn = c) (hm : Legal g.pos m)
    (child : ForcesDraw c (g.next m)) : ForcesDraw c g := by
  by_cases finished : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := finished
    exact .ended h (already h (fun ck => ck.2 ⟨m,hm⟩))
  · exact .move m (fun o h => finished ⟨o,h⟩) turn hm child

theorem opponent_predecessor {g : Game} {c : Color} (turn : g.pos.turn ≠ c) (safe : ¬ Checkmate g.pos)
    (all : ∀ m, Legal g.pos m → ForcesDraw c (g.next m)) : ForcesDraw c g := by
  by_cases finished : ∃ o, Ended g o
  · obtain ⟨o,h⟩ := finished
    exact .ended h (already h safe)
  · exact .reply (fun o h => finished ⟨o,h⟩) turn (fun _ => rfl) all

/-- Bounded proof search for an unbounded strategy ending in an exact draw.
A positive leaf is an already dead position or stalemate. At a player's turn one
successful legal move suffices, and at the opponent's turn all moves must succeed. -/
def seek (c : Color) : Nat → Position → Bool
  | 0, p => certified p
  | n+1, p =>
    certified p ||
    let moves := ChessCompactSearch.moves p
    if moves.isEmpty then !decide (InCheck p.board p.turn)
    else if p.turn = c then moves.any (fun m => seek c n (play p m))
    else moves.all (fun m => seek c n (play p m))

theorem seek_sound (c : Color) (n : Nat) (g : Game) (yes : seek c n g.pos = true) : ForcesDraw c g := by
  induction n generalizing g with
  | zero => exact dead_draw c (certified_dead yes)
  | succ n ih =>
    simp only [seek,Bool.or_eq_true] at yes
    rcases yes with now | later
    · exact dead_draw c (certified_dead now)
    · split at later
      · rename_i empty
        have noMove : ¬ ∃ m, Legal g.pos m := by
          rintro ⟨m,hm⟩
          have mem := (ChessCompactSearch.mem_moves _ _).mpr hm
          simp_all
        have noCheck : ¬ InCheck g.pos.board g.pos.turn := by simpa using later
        exact .ended (Or.inr ⟨fun hm => noCheck hm.1,rfl,Or.inl ⟨noCheck,noMove⟩⟩) rfl
      · rename_i someMove
        have has : ∃ m, Legal g.pos m := by
          cases eq : ChessCompactSearch.moves g.pos with
          | nil => simp [eq] at someMove
          | cons m _ => exact ⟨m,(ChessCompactSearch.mem_moves _ _).mp (by simp [eq])⟩
        split at later
        · rename_i turn
          obtain ⟨m,mem,child⟩ := List.any_eq_true.mp later
          exact own_predecessor turn ((ChessCompactSearch.mem_moves _ _).mp mem) (ih (g.next m) child)
        · rename_i turn
          apply opponent_predecessor turn (fun ck => ck.2 has)
          exact fun m hm => ih (g.next m) (List.all_eq_true.mp later m ((ChessCompactSearch.mem_moves _ _).mpr hm))

#print axioms certified_dead
#print axioms dead_iff
#print axioms own_predecessor
#print axioms opponent_predecessor
#print axioms seek_sound
end ChessBishopRetro
