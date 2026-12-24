import Start
import Layout

/-! The initial formation also retains a pawn in front of every
enemy rook or queen on the d-file. This excludes an immediate attack
on d1 even when d2 is vacated to capture an invader on e3.
Credit: @ipt01titus. -/

namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions
open FirstCapture ChessBoundedSearch

def Strong (d : Color) (p : Position) : Prop :=
  ∀ j : Fin 8, (p.board (3,j) = some ⟨d.other,.queen⟩ ∨
                p.board (3,j) = some ⟨d.other,.rook⟩) →
    ∃ i : Fin 8, p.board (3,i) = some ⟨d.other,.pawn⟩ ∧ Between (3,j) (3,i) (home d 3)

instance (d : Color) (p : Position) : Decidable (Strong d p) := by
  unfold Strong
  infer_instance

variable {d : Color} {g : Game} {p : Position} {m : Move}

namespace Extra

def After (d : Color) (p : Position) : Prop :=
  ∀ m, Legal p m → ¬ capture p m → Strong d (play (play p m) (toC d))

instance (d : Color) (p : Position) : Decidable (After d p) := by
  unfold After
  infer_instance

set_option maxHeartbeats 32000000
set_option maxRecDepth 65536

theorem white_early : After .white (play initial.pos (first .white)) := by
  decide +kernel

/-- Partition the twenty first moves by origin file to limit peak memory
during kernel reduction. -/
private def group (i : Fin 8) : Prop :=
  ∀ m, Legal initial.pos m → m.src.1 = i →
    After .black (play (play initial.pos m) (first .black))

private instance (i : Fin 8) : Decidable (group i) := by
  unfold group
  infer_instance

private theorem file0 : group 0 := by decide +kernel
private theorem file1 : group 1 := by decide +kernel
private theorem file2 : group 2 := by decide +kernel
private theorem file3 : group 3 := by decide +kernel
private theorem file4 : group 4 := by decide +kernel
private theorem file5 : group 5 := by decide +kernel
private theorem file6 : group 6 := by decide +kernel
private theorem file7 : group 7 := by decide +kernel

theorem black_early : ∀ m, Legal initial.pos m →
    After .black (play (play initial.pos m) (first .black)) := by
  intro m lm
  have split : ∀ i : Fin 8, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by decide
  rcases split m.src.1 with h|h|h|h|h|h|h|h
  · exact file0 m lm h
  · exact file1 m lm h
  · exact file2 m lm h
  · exact file3 m lm h
  · exact file4 m lm h
  · exact file5 m lm h
  · exact file6 m lm h
  · exact file7 m lm h

theorem ready_strong
    (close : ∀ h : Game, StartPos d h.pos → Strong d h.pos → stages d 2 h)
    (r : Ready d g.pos) (t : AfterFirst d (play g.pos (first d))) (u : After d (play g.pos (first d))) : stages d 2 g := by
  apply stage_move r.1 r.2.1 (fun c => (r.2.2.1 c).elim)
  intro _
  have who : (g.next (first d)).pos.turn = d.other := congrArg Color.other r.1
  have back (m : Move) : ((g.next (first d)).next m).pos.turn = d :=
    (congrArg Color.other who).trans (opp2 d)
  apply stage_reply (show (g.next (first d)).pos.turn ≠ d from fun eq => opp d (who.symm.trans eq))
  · intro m l c
    have a := t m l
    change capture (play g.pos (first d)) m at c
    rw [answer,if_pos c] at a
    exact last_take (back m) a.1 a.2
  · intro m l c
    have a := t m l
    change ¬ capture (play g.pos (first d)) m at c
    rw [answer,if_neg c] at a
    exact stage_move (back m) a.1 (fun x => (a.2.1 x).elim) (fun _ => close _ a.2.2 (u m l c))

end Extra

theorem strong_start (d : Color) (close : ∀ g : Game, StartPos d g.pos → Strong d g.pos → FirstCapture.stages d 2 g) :
    FirstCapture.stages d 2 initial := by
  cases d with
  | white => exact Extra.ready_strong close white_ready white_setup Extra.white_early
  | black =>
    apply stage_reply (by decide)
    · exact fun m l c => ((black_ready m l).1 c).elim
    · exact fun m l _ => Extra.ready_strong close (black_ready m l).2 (black_setup m l) (Extra.black_early m l)

#print axioms strong_start
namespace Extra
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem shapes (d : Color) : ∀ a : Square, ¬ inside d a →
    ¬ KnightJump a (home d 3) ∧ ¬ KingStep a (home d 3) ∧
    (RookLine a (home d 3) → a.1 = 3) ∧
    (BishopLine a (home d 3) →
      Between a (row d 2) (home d 3) ∨ Between a (row d 4) (home d 3)) := by
  unfold KnightJump KingStep RookLine BishopLine
  cases d <;> decide +kernel

private theorem ordinary (t : p.turn = d.other) (ep : p.enPassant = none) (l : Legal p m)
    (r : m.dst.2 = passedRank d) : (play p m).board = changed p m := by
  have noEP : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) :=
    fun ⟨src,diag,dst⟩ => (hits t ep l).mp (.inr ⟨src,diag⟩) dst
  have off (f : Fin 8) : m.dst ≠ (f,homeRank p.turn) := by
    intro eq
    rw [eq,t] at r
    exact (show homeRank d.other ≠ passedRank d by cases d <;> decide) r
  simp only [play, if_neg noEP, off, and_false, if_false, changed]
  rfl

private theorem recapture_effect {q : Position} {a : Piece}
    (src : q.board (row d 3) = some ⟨d,.pawn⟩) (dst : q.board (third d 4) = some a) :
    (play q ⟨row d 3,third d 4,none⟩).board = put q.board (row d 3) (third d 4) ⟨d,.pawn⟩ := by
  simp [play,src,dst,put]

private theorem openPawn (s : StartPos d p) (f : Fin 8) :
    p.board (row d f) = some ⟨d,.pawn⟩ := by
  rw [← (init s).fit.eq _ (.inr (.inl rfl))]
  change opening d (row d f) = _
  have ne : pawnRank d ≠ homeRank d := by cases d <;> decide
  simp [opening,ne]

private theorem resulting (s : StartPos d p) (l : Legal p m) (land : m.dst = third d 4) :
    (play (play p m) ⟨row d 3,third d 4,none⟩).board =
      put (Function.update p.board m.src none) (row d 3) (third d 4) ⟨d,.pawn⟩ := by
  obtain ⟨pc,dst,_⟩ := arrived s.1 s.2.1 l (by rw [land]; exact .inr (.inr rfl))
  rw [land] at dst
  have src := persist s.1 s.2.1 l (near_of (.inr (.inl rfl))) (openPawn s 3)
    (by rw [land]; cases d <;> decide)
  rw [recapture_effect src dst,ordinary s.1 s.2.1 l (by rw [land])]
  funext x
  by_cases a : x = third d 4
  · rw [a,put,put,Function.update_self,Function.update_self]
  by_cases b : x = row d 3
  · simp only [put,Function.update_of_ne a]
    rw [b,Function.update_self,Function.update_self]
  simp only [put,changed,land,Function.update_of_ne a,Function.update_of_ne b]

private theorem shield (s : StartPos d p) (l : Legal p m) (land : m.dst = third d 4)
    {i : Fin 8} (pawn : p.board (3,i) = some ⟨d.other,.pawn⟩) : (3,i) ≠ m.src := by
  intro eq
  have emp : p.board m.dst = none := by
    rw [land,← (init s).fit.eq _ (by cases d <;> decide)]
    cases d <;> decide
  apply (hits s.1 s.2.1 l).mp _ emp
  right
  rw [← eq,land,s.1]
  exact ⟨pawn,by change (3 : Fin 8) ≠ 4; decide⟩

private theorem rook_stop (s : StartPos d p) (e : Strong d p) (l : Legal p m)
    (land : m.dst = third d 4) {a : Square} {pc : Piece}
    (piece : p.board a = some pc) (col : pc.color = d.other)
    (kind : pc.kind = .queen ∨ pc.kind = .rook) (file : a.1 = 3) :
    ¬ Clear (put (Function.update p.board m.src none) (row d 3) (third d 4) ⟨d,.pawn⟩) a (home d 3) := by
  intro free
  have eq : (3,a.2) = a := by rw [← file]
  have major : p.board (3,a.2) = some ⟨d.other,.queen⟩ ∨
      p.board (3,a.2) = some ⟨d.other,.rook⟩ := by
    rw [eq,piece,← col]
    rcases kind with h|h
    · left; rw [← h]
    · right; rw [← h]
  obtain ⟨i,pawn,pos⟩ := e a.2 major
  rw [eq] at pos
  have d2 : ((3,i) : Square) ≠ row d 3 := by
    intro he
    rw [he,openPawn s] at pawn
    exact opp d (congrArg Piece.color (Option.some.inj pawn).symm)
  have e3 : ((3,i) : Square) ≠ third d 4 := by cases d <;> simp [third]
  have val := free _ pos
  rw [put,Function.update_of_ne e3, Function.update_of_ne d2,
      Function.update_of_ne (shield s l land pawn),pawn] at val
  contradiction

private theorem keepPawn (s : StartPos d p) (l : Legal p m) {f : Fin 8} (h : f ≠ 3) :
    put (Function.update p.board m.src none) (row d 3) (third d 4) ⟨d,.pawn⟩ (row d f) ≠ none := by
  obtain ⟨pc,src,col,_⟩ := l.1
  have ne : row d f ≠ m.src := by
    intro eq
    exact zone (shell_ok d 0 false) (init s).fit.eq _ _ src (col.trans s.1)
      (by rw [← eq]; exact .inr (.inl rfl))
  have a : row d f ≠ third d 4 := by
    intro eq
    have r : pawnRank d = passedRank d := congrArg Prod.snd eq
    cases d <;> contradiction
  have b : row d f ≠ row d 3 := fun e => h (congrArg Prod.fst e)
  rw [put,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne ne,openPawn s]
  simp

private theorem fromOld {a : Square} {pc : Piece}
    (src : put (Function.update p.board m.src none) (row d 3) (third d 4)
      ⟨d,.pawn⟩ a = some pc) (col : pc.color = d.other) : p.board a = some pc := by
  by_cases e : a = third d 4
  · rw [e,put,Function.update_self] at src
    exact (opp d (col.symm.trans (congrArg Piece.color (Option.some.inj src).symm))).elim
  rw [put,Function.update_of_ne e] at src
  by_cases b : a = row d 3
  · rw [b,Function.update_self] at src
    contradiction
  rw [Function.update_of_ne b] at src
  by_cases c : a = m.src
  · rw [c,Function.update_self] at src
    contradiction
  rwa [Function.update_of_ne c] at src

end Extra

open Extra in
theorem noD {d : Color} {p : Position} {m r : Move}
    (s : StartPos d p) (e : Strong d p) (l : Legal p m) (land : m.dst = third d 4)
    (l2 : Legal (play (play p m) ⟨row d 3,third d 4,none⟩) r) :
    r.dst ≠ home d 3 := by
  intro target
  obtain ⟨pc,src,col,_,how⟩ := l2.1
  have turn : (play (play p m) ⟨row d 3,third d 4,none⟩).turn = d.other :=
    (opp2 p.turn).trans s.1
  rw [resulting s l land] at src
  have color := col.trans turn
  have old := fromOld src color
  have out := zone (shell_ok d 0 false) (init s).fit.eq _ _ old color
  by_cases pawn : pc.kind = .pawn
  · rw [if_pos pawn] at how
    apply out
    right; left
    have step := how.1
    rw [turn,target] at step
    rcases step with ⟨_,h,_⟩ | ⟨_,start,h,_⟩ | ⟨⟨_,h⟩,_⟩ <;>
      cases d <;> simp [rankOf,Color.other,homeRank,pawnRank,forward] at * <;> omega
  rw [if_neg pawn] at how
  obtain ⟨nj,nk,file,diag⟩ := shapes d r.src out
  rcases how.2 with reach | ⟨_,castle⟩
  · rw [resulting s l land,target] at reach
    have noB (b : BishopLine r.src (home d 3)) :
        ¬ Clear (put (Function.update p.board m.src none) (row d 3) (third d 4)
                   ⟨d,.pawn⟩) r.src (home d 3) := by
      intro free
      rcases diag b with h | h
      · exact keepPawn s l (f:=2) (by decide) (free _ h)
      · exact keepPawn s l (f:=4) (by decide) (free _ h)
    cases kind : pc.kind <;> rw [Reaches,kind] at reach
    · exact nk reach
    · rcases reach.1 with h|h
      · exact rook_stop s e l land old color (.inl kind) (file h) reach.2
      · exact noB h reach.2
    · exact rook_stop s e l land old color (.inr kind) (file reach.1) reach.2
    · exact noB reach.1 reach.2
    · exact nj reach
    · exact pawn kind
  · have fileEq := congrArg Prod.fst target
    rcases castle with h|h <;> rw [h.2.1] at fileEq <;> simp at fileEq

#print axioms noD
end TwoCapture
