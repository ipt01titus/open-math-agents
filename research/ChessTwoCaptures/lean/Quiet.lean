import Layout
import NoHit

/-! Quiet replies. Advance the e-pawn or, after dxe3, play Qd2.
Then shuttle the rook between the a- and b-files. Credit: @ipt01titus. -/
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions

private def Plan (d : Color) (v : Mode) (i : Bool) (m : Move) (k : Kind)
    (w : Mode) (j : Bool) : Prop :=
  firstPhase w = firstPhase v ∧ w ≠ 0 ∧ w ≠ 13 ∧ exposed w = false ∧
  inside d m.src ∧ inside d m.dst ∧
  shell d v i m.src = some ⟨d,k⟩ ∧ shell d v i m.dst = none ∧
  m.promotion = none ∧ rankDist m.src m.dst ≠ 2 ∧
  ((k = .pawn ∧ m.src.1 = m.dst.1 ∧ rankOf m.dst = rankOf m.src + forward d ∧
      m.dst.2 ≠ lastRank d) ∨
   ((k = .rook ∨ k = .queen) ∧ RookLine m.src m.dst ∧ ∀ x, ¬ Between m.src x m.dst)) ∧
  localEq d (shell d w j) (put (shell d v i) m.src m.dst ⟨d,k⟩)

private instance (d : Color) (v : Mode) (i : Bool) (m : Move) (k : Kind)
    (w : Mode) (j : Bool) : Decidable (Plan d v i m k w j) := by
  unfold Plan RookLine
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem choose (d : Color) : ∀ (v : Mode) (i : Bool),
    let a := if i then home d 1 else home d 0
    let b := if i then home d 0 else home d 1
    let m : Move := if early v then ⟨row d 4,third d 4,none⟩ else
      if v == 13 then ⟨home d 3,row d 3,none⟩ else ⟨a,b,none⟩
    Plan d v i m (if early v then .pawn else if v == 13 then .queen else .rook)
      (if early v then v + 6 else if v == 13 then 14 else v)
      (if early v || v == 13 then i else !i) := by
  cases d <;> decide +kernel

variable {d : Color} {v w : Mode} {i j : Bool} {p : Position} {m : Move} {k : Kind}

private theorem execute (t : p.turn = d) (fit : Fits d (shell d v i) p.board)
    (plan : Plan d v i m k w j) :
    Legal p m ∧ ¬ FirstCapture.capture p m ∧ firstPhase w = firstPhase v ∧
      State d w j (play p m) ∧ w ≠ 13 ∧ w ≠ 0 := by
  obtain ⟨phase,nz,late,closed,si,di,src,dst,prom,short,move,result⟩ := plan
  rw [fit.eq _ si] at src
  rw [fit.eq _ di] at dst
  have straight : k = .pawn → m.src.1 = m.dst.1 := by
    rcases move with h | h
    · exact fun _ => h.2.1
    · rcases h.1 with rfl | rfl <;> intro e <;> contradiction
  have notKing : k ≠ .king := by
    rcases move with ⟨rfl,_⟩ | ⟨rfl|rfl,_⟩ <;> decide
  have noCapture : ¬ FirstCapture.capture p m := by
    rintro (hit | ⟨pawn,diag⟩)
    · exact hit dst
    · rw [src] at pawn
      exact diag (straight (congrArg Piece.kind (Option.some.inj pawn)))
  have board : (play p m).board = put p.board m.src m.dst ⟨d,k⟩ := by
    have noEP : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧
        p.board m.dst = none) := fun h => noCapture (.inr ⟨h.1,h.2.1⟩)
    simp only [play,if_neg noEP]
    simp [put,src,prom,notKing]
  have post : Fits d (shell d w j) (play p m).board := by
    rw [board]
    constructor
    · intro x localX
      rw [result _ localX]
      unfold put
      by_cases ds : x = m.dst
      · rw [ds,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ds,Function.update_of_ne ds]
      by_cases ss : x = m.src
      · rw [ss,Function.update_self,Function.update_self]
      rw [Function.update_of_ne ss,Function.update_of_ne ss,fit.eq _ localX]
    · intro x far
      have ds : x ≠ m.dst := fun e => far (e.symm ▸ di)
      have ss : x ≠ m.src := fun e => far (e.symm ▸ si)
      rw [put,Function.update_of_ne ds,Function.update_of_ne ss]
      exact fit.remote x far
  refine ⟨⟨?_,?_⟩,noCapture,phase,⟨congrArg Color.other t,?_,post,
    fun eq => (nz eq).elim,fun eq => ?_⟩,late,nz⟩
  · refine ⟨⟨d,k⟩,src,t.symm,?_,?_⟩
    · intro q e; rw [dst] at e; cases e
    · rcases move with ⟨rfl,file,step,off⟩ | ⟨rfl|rfl,line,near⟩
      · change PawnMove p m
        rw [PawnMove,t,if_neg off]
        exact ⟨.inl ⟨by unfold fileOf; rw [file],step,dst⟩,prom⟩
      · exact ⟨prom,.inl ⟨line,fun x between => (near x between).elim⟩⟩
      · exact ⟨prom,.inl ⟨.inl line,fun x between => (near x between).elim⟩⟩
  · rw [t]
    have ok := shell_ok d w j
    exact safe (one ok post) (zone ok post.eq) (blocked_congr post.eq ok.2.2)
  · simp [play,short]
  · rw [closed] at eq
    contradiction

theorem quiet {d : Color} {v : Mode} {i : Bool} {p : Position}
    (t : p.turn = d) (fit : Fits d (shell d v i) p.board) :
    ∃ m w j, Legal p m ∧ ¬ FirstCapture.capture p m ∧
      firstPhase w = firstPhase v ∧ State d w j (play p m) ∧ w ≠ 13 ∧ w ≠ 0 :=
  ⟨_,_,_,execute t fit (choose d v i)⟩

#print axioms quiet
end TwoCapture
