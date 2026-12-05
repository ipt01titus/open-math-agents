import ChessSingleVisits

namespace ChessFourPlyMemory
open OMA.S_wp_first_move_advantage_in_chess ChessSingleVisits ChessReachableHistory

private theorem update_no {b : Board} {s a : Square} {v : Option Piece} {pc : Piece}
    (old : b s ≠ some pc) (other : v ≠ some pc) : Function.update b a v s ≠ some pc := by
  by_cases eq : s = a
  · simpa only [eq,Function.update_self] using other
  · simpa only [Function.update_of_ne eq] using old

private theorem ifGood {b d : Board} {c : Prop} [Decidable c] {s : Square} {pc : Piece}
    (l : b s ≠ some pc) (r : d s ≠ some pc) : (if c then b else d) s ≠ some pc := by
  split <;> assumption

/-- A legal move cannot restore an opponent's piece to a square where it was absent. -/
private theorem not_restored {p : Position} {m : Move} (hm : Legal p m) {s pc}
    (enemy : pc.color ≠ p.turn) (old : p.board s ≠ some pc) : (play p m).board s ≠ some pc := by
  obtain ⟨q,src,mover,_⟩ := hm.1
  have rookie : some (⟨p.turn,.rook⟩ : Piece) ≠ some pc := by rintro h; exact enemy ((congrArg Piece.color (Option.some.inj h)).symm)
  have update : (p.board m.src).map (fun v => match m.promotion with
      | some k => ⟨v.color,k⟩ | none => v) ≠ some pc := by
    rw [src,Option.map_some]
    cases m.promotion with
    | none => rintro eq; exact enemy ((congrArg Piece.color (Option.some.inj eq)).symm.trans mover)
    | some k => rintro eq; exact enemy ((congrArg Piece.color (Option.some.inj eq)).symm.trans mover)
  have first := update_no (a := m.dst) (update_no (a := m.src) old (by simp : (none : Option Piece) ≠ some pc)) update
  have empty : (none : Option Piece) ≠ some pc := by simp
  let b1 : Board := Function.update (Function.update p.board m.src none) m.dst ((p.board m.src).map fun v =>
    match m.promotion with | some k => ⟨v.color,k⟩ | none => v)
  let b2 : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
    Function.update b1 (m.dst.1,m.src.2) none else b1
  have b2good : b2 s ≠ some pc := ifGood (update_no first empty) first
  simp only [play]
  apply ifGood
  · exact update_no (update_no b2good empty) rookie
  · apply ifGood
    · exact update_no (update_no b2good empty) rookie
    · exact b2good

private theorem vacated {p : Position} {m : Move} (hm : Legal p m) : (play p m).board m.src = none := by
  obtain ⟨pc,src,col,dest,_⟩ := hm.1
  have ne : m.src ≠ m.dst := fun e => dest pc (e ▸ src) col
  have clear (b : Board) (s : Square) (old : b m.src = none) : Function.update b s none m.src = none := by
    by_cases eq : m.src = s
    · simp [eq]
    · simpa only [Function.update_of_ne eq] using old
  simp only [play]
  split
  · rename_i sh
    obtain ⟨_,atE,_⟩ := sh
    have d : m.src ≠ (5,homeRank p.turn) := by rw [atE]; exact fun eq => (by decide : (4 : Fin 8) ≠ 5) (congrArg Prod.fst eq)
    rw [Function.update_of_ne d]
    apply clear
    split <;> (try apply clear) <;> simp [Function.update_of_ne ne]
  · split
    · rename_i lo
      obtain ⟨_,atE,_⟩ := lo
      have d : m.src ≠ (3,homeRank p.turn) := by rw [atE]; exact fun eq => (by decide : (4 : Fin 8) ≠ 3) (congrArg Prod.fst eq)
      rw [Function.update_of_ne d]
      apply clear
      split <;> (try apply clear) <;> simp [Function.update_of_ne ne]
    · split <;> (try apply clear) <;> simp [Function.update_of_ne ne]

theorem two_ply_changes_board {p : Position} {m n} (hm : Legal p m) (hn : Legal (play p m) n) :
    p.board ≠ (play (play p m) n).board := by
  obtain ⟨pc,src,col,_⟩ := hm.1
  have diff : pc.color ≠ (play p m).turn := by
    change pc.color ≠ p.turn.other
    rw [col]
    cases p.turn <;> decide
  have no := not_restored hn (s := m.src) diff (by rw [vacated hm]; simp)
  exact fun eq => no (eq ▸ src)

private theorem pairwiseSparse {xs : List Position} (h : xs.Pairwise (fun a b => a.board ≠ b.board ∨ a.turn ≠ b.turn))
    (p : Position) : visits p xs ≤ 1 := by
  classical
  induction xs with
  | nil => simp [visits]
  | cons a xs ih =>
    obtain ⟨na,tail⟩ := List.pairwise_cons.mp h
    rw [visits_cons]
    split
    · rename_i same
      have empty : visits p xs = 0 := by
        unfold visits
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro q mem
        have different : ¬ Same p q := by
          intro eq
          rcases na q mem with b | t
          · exact b (same.1.symm.trans eq.1)
          · exact t (same.2.1.symm.trans eq.2.1)
        simp [different]
      omega
    · simpa using ih tail

private theorem fourKeys {p : Position} {m n r : Move}
    (m1 : Legal p m) (m2 : Legal (play p m) n) (m3 : Legal (play (play p m) n) r) :
    [play (play (play p m) n) r,play (play p m) n,play p m,p].Pairwise
      (fun a b => a.board ≠ b.board ∨ a.turn ≠ b.turn) := by
  have one := two_ply_changes_board m1 m2
  have two := two_ply_changes_board m2 m3
  have neq (s : Color) : s.other ≠ s := by cases s <;> decide
  have thr (s : Color) : s.other.other.other ≠ s := by cases s <;> decide
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (by simp) .nil)))
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact .inr (neq _)
    · exact .inl two.symm
    · exact .inr (thr _)
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact .inr (neq _)
    · exact .inl one.symm
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact .inr (neq _)

/-- After four plies from any position started with empty history, the original clock suffices. -/
theorem four {p : Position} {clock : Nat} {m n r t : Move}
    (m1 : Legal p m) (m2 : Legal (play p m) n) (m3 : Legal (play (play p m) n) r)
    (c : Color) :
    let g := ((((Game.mk p clock []).next m).next n).next r).next t
    ChessRestart.Safe c g ↔ ChessRestart.Safe c ⟨g.pos,g.clock,[]⟩ := by
  dsimp only
  apply forget
  intro q _ _
  apply pairwiseSparse
  change [play (play (play p m) n) r,play (play p m) n,play p m,p].Pairwise _
  exact fourKeys m1 m2 m3

/-- A fifth move requires an extra check only if the fourth ply restored the starting board. -/
theorem five {p : Position} {clock : Nat} {m n r t u : Move}
    (m1 : Legal p m) (m2 : Legal (play p m) n) (m3 : Legal (play (play p m) n) r)
    (m4 : Legal (play (play (play p m) n) r) t) (m5 : Legal (play (play (play (play p m) n) r) t) u)
    (c : Color)
    (ok : (play (play (play (play p m) n) r) t).board ≠ p.board ∨
      ((((((Game.mk p clock []).next m).next n).next r).next t).next u).clock = 0) :
    let g := ((((((Game.mk p clock []).next m).next n).next r).next t).next u)
    ChessRestart.Safe c g ↔ ChessRestart.Safe c ⟨g.pos,g.clock,[]⟩ := by
  dsimp only
  rcases ok with distinct | reset
  · apply forget
    intro q _ _
    apply pairwiseSparse
    apply List.Pairwise.cons _ (fourKeys m1 m2 m3)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with e | e | e | e <;> subst a
    · apply Or.inr
      change ((play (play (play p m) n) r).turn).other ≠ (play (play (play p m) n) r).turn
      cases (play (play (play p m) n) r).turn <;> decide
    · exact .inl (two_ply_changes_board m3 m4).symm
    · apply Or.inr
      change (play p m).turn.other.other.other ≠ (play p m).turn
      cases (play p m).turn <;> decide
    · exact .inl distinct
  · have start : ChessIrreversible.Past (⟨p,clock,[]⟩ : Game) := by intro q h; cases h
    have hist := ChessIrreversible.past_next (ChessIrreversible.past_next (ChessIrreversible.past_next (ChessIrreversible.past_next start m1) m2) m3) m4
    have eq := ChessCompactSearch.next_agrees hist m5
    rw [ChessCompactSearch.next,if_pos reset] at eq
    exact eq.guarantees c _

#print axioms five
#print axioms two_ply_changes_board
#print axioms four
end ChessFourPlyMemory
