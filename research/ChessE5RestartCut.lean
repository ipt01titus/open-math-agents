import ChessRestart
import ChessE5Rook
import ChessE5Alternatives

namespace ChessE5RestartCut
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessHistoryDominance
open ChessE5Line ChessFifthMoveBranches ChessCheckingMate ChessMoveDecisions ChessExecutable
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

abbrev ke8 := ChessE5Rook.reply_e7e8
def qc8 : Move := ⟨(1,6),(2,7),none⟩
def ke7 : Move := ⟨(3,7),(4,6),none⟩
def qb7 : Move := ⟨(1,4),(1,6),none⟩

abbrev e14 := g13.next ke8
abbrev e15 := e14.next qc8
abbrev e16 := e15.next m12
abbrev e17 := e16.next m13
abbrev b16 := g15.next ke7
abbrev b17 := b16.next qb7

theorem unique_evasion {a : Move} (hm : Legal e15.pos a) : a = m12 := by
  have yes : ChessSparseCandidates.allLegal e15.pos (fun m => decide (m ∈ [m12])) = true := by decide
  simpa using covers yes hm

theorem first_return : Dominates e17 g13 := by
  apply richer
  · apply ChessGuardedLine.eqPosition <;> decide
  · decide
  · exact (List.Sublist.refl _).cons _ |>.cons _ |>.cons _ |>.cons _

theorem second_return : Dominates b17 g13 := by
  apply richer
  · apply ChessGuardedLine.eqPosition <;> decide
  · decide
  · exact (List.Sublist.refl _).cons _ |>.cons _ |>.cons _ |>.cons _

theorem self_route {S : Game → Prop} (mem : S g13) : To .white (Stop .white S) 3 e14 := by
  right
  apply Step.pick (g := e14) (c := .white) (m := qc8) rfl (by decide)
  right
  apply Step.cover (g := e15) (c := .white) (m := m12) (by decide) (by decide)
  intro a hm
  obtain rfl := unique_evasion hm
  right
  apply Step.pick (g := e16) (c := .white) (m := m13) rfl (by decide)
  exact Or.inr ⟨g13,mem,first_return⟩

theorem back_route {S : Game → Prop} (mem : S g13) : To .white (Stop .white S) 1 b16 := by
  right
  apply Step.pick (g := b16) (c := .white) (m := qb7) rfl (by decide)
  exact Or.inr ⟨g13,mem,second_return⟩

def first19 := ChessE5Rook.replies.filter (fun m => decide (m ≠ ke8))
def first18 := first19.filter (fun m => decide (m ≠ m14))
def other22 := ChessE5Alternatives.remaining.filter (fun m => decide (m ≠ ke7))

theorem counts : first19.length = 19 ∧ first18.length = 18 ∧ other22.length = 22 ∧
    first19.Nodup ∧ first18.Nodup ∧ other22.Nodup := by decide

private theorem from_live_black {g : Game} (live : ∀ o, ¬ Ended g o) (black : g.pos.turn ≠ .white)
    (safe : Safe .white g) {m} (legal : Legal g.pos m) : Safe .white (g.next m) := by
  cases safe with
  | ended h _ => exact (live _ h).elim
  | claim _ t _ _ => exact (black t).elim
  | move _ _ t _ _ => exact (black t).elim
  | reply _ _ _ all => exact all _ legal

private theorem mem19 {m : Move} : m ∈ first19 ↔ Legal p13 m ∧ m ≠ ke8 := by
  simp [first19,ChessE5Rook.reply_iff]
private theorem mem18 {m : Move} : m ∈ first18 ↔ (Legal p13 m ∧ m ≠ ke8) ∧ m ≠ m14 := by
  simp [first18,mem19]
private theorem mem22 {m : Move} : m ∈ other22 ↔ m ∈ ChessE5Alternatives.remaining ∧ m ≠ ke7 := by
  simp [other22]

/-- At the actual position after 7.Qxb7, 7...Ke8 is redundant for White nonloss. -/
theorem nineteen : Safe .white g13 ↔ ∀ m ∈ first19, Safe .white (g13.next m) := by
  refine ⟨fun h m hm => from_live_black live13 (by decide) h (mem19.mp hm).1,fun exits => ?_⟩
  apply close (S := fun g => g = g13) _ rfl
  rintro b rfl
  refine ⟨3,Step.cover (m := m14) (by decide) legal14 ?_⟩
  intro m hm
  by_cases eq : m = ke8
  · subst m
    exact self_route rfl
  · exact now _ (.inl (exits m (mem19.mpr ⟨hm,eq⟩)))

private theorem previous_draw : Safe .white g16 := by
  apply ChessDrawSearch.goal_mono actual_forced_draw
  rintro o rfl
  exact draw_ok .white

/-- Two interlinked opponent nodes retain only their genuine exits. These
are actual games with their different histories and halfmove clocks. -/
theorem joint : (Safe .white g13 ∧ Safe .white g15) ↔
    (∀ m ∈ first18, Safe .white (g13.next m)) ∧ (∀ m ∈ other22, Safe .white (g15.next m)) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun m hm => from_live_black live13 (by decide) a (mem18.mp hm).1.1,fun m hm => ?_⟩
    exact from_live_black live15 (by decide) b
      ((ChessE5Alternatives.partition _).mpr (.inr (mem22.mp hm).1))
  · rintro ⟨a,b⟩
    let S := fun g : Game => g = g13 ∨ g = g15
    have policy : ∀ z, S z → ∃ n, Step .white (To .white (Stop .white S) n) z := by
      rintro z (rfl | rfl)
      · refine ⟨3,Step.cover (m := m14) (by decide) legal14 ?_⟩
        intro m hm
        by_cases e : m = ke8
        · subst m
          exact self_route (Or.inl rfl)
        by_cases d : m = m14
        · subst m
          rw [next14]
          right
          apply Step.pick (g := g14) (c := .white) (m := m15) rfl legal15
          rw [next15]
          apply now
          exact .inr ⟨g15,.inr rfl,richer rfl (by omega) (.refl _)⟩
        · exact now _ (.inl (a m (mem18.mpr ⟨⟨hm,e⟩,d⟩)))
      · refine ⟨1,Step.cover (m := m16) (by decide) legal16 ?_⟩
        intro m hm
        rcases (ChessE5Alternatives.partition m).mp hm with rfl | rest
        · rw [next16]
          exact now _ (.inl previous_draw)
        · by_cases eq : m = ke7
          · subst m
            exact back_route (Or.inl rfl)
          · exact now _ (.inl (b m (mem22.mpr ⟨rest,eq⟩)))
    exact ⟨close policy (Or.inl rfl),close policy (Or.inr rfl)⟩

/-- Nineteen post-capture nonloss proofs suffice for the previously open
fifth-move reply 5...e5. The twentieth rook conversion can be omitted. -/
theorem rook_nineteen (exits : ∀ m ∈ first19, Safe .white ((g13.next m).next ChessE5Rook.takeRook)) :
    Safe .white g10 := by
  have at13 : Safe .white g13 := nineteen.mpr (by
    intro m hm
    obtain ⟨live,_,_,legal,_,_⟩ := ChessE5Rook.free_rook m (mem19.mp hm).1
    exact .move _ live rfl legal (exits m hm))
  apply Guarantees.move m11 live10 rfl legal11
  rw [next11]
  apply Guarantees.reply live11 (by decide) (fun _ => draw_ok .white)
  intro a ha
  obtain rfl := only12 a ha
  rw [next12]
  apply Guarantees.move m13 live12 rfl legal13
  rw [next13]
  exact at13

#print axioms first_return
#print axioms second_return
#print axioms nineteen
#print axioms joint
#print axioms rook_nineteen
end ChessE5RestartCut
