import ChessWhiteOpeningPolicy

/-! A concrete limit of the prescribed opening: 1.a3 e6 2.h3 Bc5 3.Nc3 Qh4
4.Nf3 Bxf2#. The first three White moves agree with the verified policy. -/
namespace ChessWhiteOpeningLimit
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessBoundedSearch
open ChessWhiteOpeningPolicy
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

inductive MatingLine : Game → List Move → Prop where
  | mate {g} : Checkmate g.pos → MatingLine g []
  | step {g m ms} : (∀ o, ¬ Ended g o) → Legal g.pos m → MatingLine (g.next m) ms → MatingLine g (m::ms)

private theorem path_to_mate {g : Game} {ms : List Move} (trace : MatingLine g ms) :
    ∃ q, Relation.ReflTransGen Next g.pos q ∧ Checkmate q := by
  induction trace with
  | mate hm => exact ⟨_,.refl,hm⟩
  | step _ hl _ ih =>
    obtain ⟨q,hq,mat⟩ := ih
    exact ⟨q,hq.head ⟨_,hl,rfl⟩,mat⟩

private theorem extend {g : Game} {m : Move} {ms : List Move} (hl : Legal g.pos m)
    (rr : ¬ Repeated 5 g) (clock : g.clock < 150) (tail : MatingLine (g.next m) ms) : MatingLine g (m::ms) := by
  refine .step (fun _ ended => ?_) hl tail
  obtain ⟨q,hq,mat⟩ := path_to_mate tail
  have live : ¬ Dead g.pos := fun d => d ⟨q,hq.head ⟨m,hl,rfl⟩,mat⟩
  rcases ended with ⟨mated,_⟩|⟨_,_,st|dead|rep|clk⟩
  · exact mated.2 ⟨m,hl⟩
  · exact st.2 ⟨m,hl⟩
  · exact live dead
  · exact rr rep
  · omega

def e6 : Move := ⟨(4,6),(4,5),none⟩
def bc5 : Move := ⟨(5,7),(2,4),none⟩
def nc3 : Move := ⟨(1,0),(2,2),none⟩
def qh4 : Move := ⟨(3,7),(7,3),none⟩
def nf3 : Move := ⟨(6,0),(5,2),none⟩
def bxf2 : Move := ⟨(2,4),(5,1),none⟩
abbrev g0 := initial
abbrev g1 := g0.next first
abbrev g2 := g1.next e6
abbrev g3 := g2.next second
abbrev g4 := g3.next bc5
abbrev g5 := g4.next nc3
abbrev g6 := g5.next qh4
abbrev g7 := g6.next nf3
abbrev g8 := g7.next bxf2

theorem final_mate : Checkmate g8.pos := by decide

theorem actual_line : MatingLine initial [first,e6,second,bc5,nc3,qh4,nf3,bxf2] := by
  apply extend (g := g0) (m := first) (by decide) (by decide) (by decide)
  apply extend (g := g1) (m := e6) (by decide) (by decide) (by decide)
  apply extend (g := g2) (m := second) (by decide) (by decide) (by decide)
  apply extend (g := g3) (m := bc5) (by decide) (by decide) (by decide)
  apply extend (g := g4) (m := nc3) (by decide) (by decide) (by decide)
  apply extend (g := g5) (m := qh4) (by decide) (by decide) (by decide)
  apply extend (g := g6) (m := nf3) (by decide) (by decide) (by decide)
  apply extend (g := g7) (m := bxf2) (by decide) (by decide) (by decide)
  exact .mate final_mate

/-- After 4.Nf3, Black can win against every White defense by mating immediately. -/
theorem forced_black_win : Guarantees .black (fun o => o = .blackWins) g7 := by
  have cap : Legal g7.pos bxf2 := by decide
  have tail : MatingLine g7 [bxf2] := extend cap (by decide) (by decide) (.mate final_mate)
  cases tail with
  | step live _ _ =>
    exact .move bxf2 live rfl cap (.ended (.inl ⟨final_mate,rfl⟩) rfl)

#print axioms actual_line
#print axioms forced_black_win
end ChessWhiteOpeningLimit
