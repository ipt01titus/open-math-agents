import Duel

/-! H2 as a finite cover by individual, fully specified move lists.
A line records no decision for Black outside that line. One line works for
every White book agreeing on its White moves. -/
namespace BlackH2
open OMA.S_wp_first_move_advantage_in_chess OMA.R_wp_first_move_advantage_in_chess_R2

def Agrees (W : Book) : Game → List Move → Prop
  | _, [] => True
  | g, m :: ms => (g.pos.turn ≠ .black → W.pick g.pos = m) ∧ Agrees W (g.next m) ms

/-- The index counts remaining moves. Test the final position as well. -/
inductive Line : Nat → Game → List Move → Prop where
  | last {g : Game} : (g.pos.turn = .black → ¬ Checkmate g.pos) → Line 0 g []
  | stop {n : Nat} {g : Game} : (g.pos.turn = .black → ¬ Checkmate g.pos) →
      (Escape g ∨ ¬ ∃ m, Legal g.pos m) → Line (n+1) g []
  | more {n : Nat} {g : Game} {m : Move} {ms : List Move} : ¬ Escape g → Legal g.pos m →
      Line n (g.next m) ms → Line (n+1) g (m::ms)

theorem Line.length_le {n g ms} (h : Line n g ms) : ms.length ≤ n := by
  induction h with
  | last _ | stop _ _ => simp
  | more _ _ _ ih => simpa using ih

theorem extract_line {W B : Book} {n : Nat} {g : Game} (ok : Duel W B (n+1) g) :
    ∃ ms, Line n g ms ∧ Agrees W g ms := by
  classical
  induction n generalizing g with
  | zero =>
    rw [Duel] at ok
    exact ⟨[],.last ok.1,trivial⟩
  | succ n ih =>
    rw [Duel] at ok
    by_cases stop : Escape g ∨ ¬ ∃ m, Legal g.pos m
    · exact ⟨[],.stop ok.1 stop,trivial⟩
    have keep := fun e => stop (.inl e)
    have has : ∃ m, Legal g.pos m := Classical.byContradiction (fun h => stop (.inr h))
    have valid : Legal g.pos (chosen W B g.pos) := by
      unfold chosen
      split
      · exact B.legal _ has
      · exact W.legal _ has
    obtain ⟨ms,line,matchW⟩ := ih (ok.2 keep has)
    exact ⟨_::ms,.more keep valid line,fun t => (if_neg t).symm,matchW⟩

private theorem fresh_turn {g : Game} (keep : ¬ Escape g) : g.pos ∉ g.earlier := by
  intro seen
  have eq : Same g.pos g.pos := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
  apply keep
  left
  exact ⟨[g.pos,g.pos],List.Sublist.cons_cons _ (List.singleton_sublist.mpr seen),rfl,by simpa using eq⟩

private theorem extend {W : Book} {n : Nat} {g : Game} {ms : List Move}
    (line : Line n g ms) (matchW : Agrees W g ms) (old : Book) :
    ∃ B, Duel W B (n+1) g ∧ ∀ p ∈ g.earlier, B.pick p = old.pick p := by
  classical
  induction line generalizing old with
  | last safe =>
    refine ⟨old,?_,fun _ _ => rfl⟩
    rw [Duel]
    exact ⟨safe,fun _ _ => trivial⟩
  | stop safe why =>
    refine ⟨old,?_,fun _ _ => rfl⟩
    rw [Duel]
    exact ⟨safe,fun keep has => (why.elim keep (fun no => no has)).elim⟩
  | @more n g m ms keep valid _ ih =>
    let change : Book := ⟨Function.update old.pick g.pos m,by
      intro q has
      by_cases h : q = g.pos
      · subst q; rw [Function.update_self]; exact valid
      · rw [Function.update_of_ne h]; exact old.legal _ has⟩
    rw [Agrees] at matchW
    obtain ⟨B,h,prior⟩ := ih matchW.2 change
    have pick : chosen W B g.pos = m := by
      unfold chosen
      split
      · exact (prior _ List.mem_cons_self).trans (Function.update_self g.pos m old.pick)
      · exact matchW.1 (by assumption)
    refine ⟨B,?_,?_⟩
    · rw [Duel,pick]
      exact ⟨fun _ mat => mat.2 ⟨m,valid⟩,fun _ _ => h⟩
    · intro p mem
      have ne : p ≠ g.pos := by rintro rfl; exact fresh_turn keep mem
      exact (prior p (List.mem_cons_of_mem _ mem)).trans (Function.update_of_ne ne _ _)

theorem single_lines : H2 ↔ ∀ W, ∃ ms, Line 11799 initial ms ∧ Agrees W initial ms := by
  rw [test_each]
  constructor
  · intro Wsuccess W
    obtain ⟨B,h⟩ := Wsuccess W
    exact extract_line (n := 11799) (B := B) h
  · intro lines W
    obtain ⟨ms,line,matchW⟩ := lines W
    obtain ⟨B,h,_⟩ := extend line matchW W
    exact ⟨B,h⟩

-- The positional finiteness argument is copied from R3, credit @ipt01titus.
private theorem finite_books : Finite Book := by
  let : Finite Color := Finite.of_injective
    (fun c : Color => match c with | .white => false | .black => true)
    (by intro a b h; cases a <;> cases b <;> simp_all)
  let : Finite Kind := Finite.of_injective
    (fun k : Kind => (match k with
      | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5 : Fin 6))
    (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)
  let : Finite Piece := Finite.of_injective (fun p : Piece => (p.color, p.kind))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)
  let : Finite Position := Finite.of_injective
    (fun p : Position => (p.board, p.turn, p.castleShort, p.castleLong, p.enPassant))
    (by rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h; simpa using h)
  let : Finite Move := Finite.of_injective (fun m : Move => (m.src,m.dst,m.promotion))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simpa using h)
  exact Finite.of_injective Book.pick (by rintro ⟨_,_⟩ ⟨_,_⟩ h; congr)

/-- A finite family of successful lines suffices exactly when it covers all
choices by White. It is not necessary to provide Black's off-line choices. -/
def Cover (ls : List (List Move)) : Prop :=
  (∀ ms ∈ ls, Line 11799 initial ms) ∧ ∀ W, ∃ ms ∈ ls, Agrees W initial ms

theorem finite_cover : H2 ↔ ∃ ls, Cover ls := by
  classical
  rw [single_lines]
  constructor
  · intro test
    choose answer ok hit using test
    let : Finite Book := finite_books
    let := Fintype.ofFinite Book
    refine ⟨Finset.univ.toList.map answer,?_,?_⟩
    · intro ms h
      obtain ⟨W,_,rfl⟩ := List.mem_map.mp h
      exact ok W
    · intro W
      exact ⟨answer W,List.mem_map.mpr ⟨W,by simp,rfl⟩,hit W⟩
  · rintro ⟨ls,good,hit⟩ W
    obtain ⟨ms,mem,h⟩ := hit W
    exact ⟨ms,good ms mem,h⟩

#print axioms single_lines
#print axioms finite_cover
end BlackH2
