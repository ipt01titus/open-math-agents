import ChessSafetyGraph
import ChessPawnRoomLine

/-! Exact wins on an actual legal game tree. Pairwise distinct earlier board and
turn pairs exclude both immediate and announced repetition claims. -/
namespace ChessCheckingMate
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessExecutable
open ChessSafetyGraph ChessMoveDecisions

private def tag (p : Position) := (squares.map p.board, p.turn)

private theorem tag_eq {p q : Position} (h : Same p q) : tag p = tag q := by
  simp [tag,h.1,h.2.1]

def unique (g : Game) := ((g.pos :: g.earlier).map tag).Nodup
instance (g : Game) : Decidable (unique g) := by unfold unique; infer_instance

private theorem visits_le_one {xs : List Position} (distinct : (xs.map tag).Nodup) (p : Position) :
    visits p xs ≤ 1 := by
  classical
  unfold visits
  let ys := xs.filter (fun q => @decide (Same p q) (Classical.propDecidable _))
  have sub : ys.Sublist xs := List.filter_sublist
  have nodup : (ys.map tag).Nodup := distinct.sublist (sub.map tag)
  have same : ∀ q ∈ ys, tag q = tag p := fun q h => (tag_eq (@of_decide_eq_true (Same p q) (Classical.propDecidable _) (List.mem_filter.mp h).2)).symm
  change ys.length ≤ 1
  cases e : ys with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b rest =>
      have ab : tag a = tag b := (same a (by simp [e])).trans (same b (by simp [e])).symm
      rw [e] at nodup
      simp [ab] at nodup

theorem no_claim {g : Game} (distinct : unique g) (early : g.clock < 99) : ¬ CanClaimDraw g := by
  have now := visits_le_one distinct g.pos
  rintro (r|h|⟨m,_,r|h⟩)
  · rw [repeated_count] at r
    omega
  · omega
  · rw [repeated_count] at r
    have old := visits_le_one distinct (g.next m).pos
    change 3 ≤ visits (g.next m).pos ((g.next m).pos :: g.pos :: g.earlier) at r
    rw [visits_cons] at r
    split at r <;> omega
  · simp only [Game.next] at h
    split at h <;> omega

theorem live {g : Game} {m : Move} (hm : Legal g.pos m)
    (reachableMate : ∃ q, Relation.ReflTransGen Next g.pos q ∧ Checkmate q)
    (distinct : unique g) (early : g.clock < 99) : ∀ o, ¬ Ended g o := by
  rintro o (⟨mate,_⟩ | ⟨_,_,st|dead|five|long⟩)
  · exact mate.2 ⟨m,hm⟩
  · exact st.2 ⟨m,hm⟩
  · exact dead reachableMate
  · have one := visits_le_one distinct g.pos
    rw [repeated_count] at five
    omega
  · omega

def Wins (g : Game) := Guarantees .white (fun o => o = .whiteWins) g
def CanMate (p : Position) := ∃ q, Relation.ReflTransGen Next p q ∧ Checkmate q

theorem step_mate {p q : Position} {m : Move} (legal : Legal p m) (eq : play p m = q)
    (future : CanMate q) : CanMate p := by
  obtain ⟨z,path,mate⟩ := future
  exact ⟨z,path.head ⟨m,legal,eq⟩,mate⟩

theorem win_own {g : Game} {m : Move} (turn : g.pos.turn = .white) (hm : Legal g.pos m)
    (can : CanMate g.pos) (u : unique g) (e : g.clock < 99) (next : Wins (g.next m)) :
    Wins g := .move m (live hm can u e) turn hm next

theorem win_reply {g : Game} {m : Move} (turn : g.pos.turn = .black) (hm : Legal g.pos m)
    (can : CanMate g.pos) (u : unique g) (e : g.clock < 99)
    (next : ∀ a, Legal g.pos a → Wins (g.next a)) : Wins g :=
  .reply (live hm can u e) (by simp [turn]) (fun cl => (no_claim u e cl).elim) next

theorem mate_end {g : Game} (turn : g.pos.turn = .black) (mate : Checkmate g.pos) :
    Wins g := .ended (.inl ⟨mate,by simp [turn,Color.other,winOf]⟩) rfl

theorem isMate {p : Position} (check : InCheck p.board p.turn)
    (all : ChessSparseCandidates.allLegal p (fun _ => false) = true) : Checkmate p :=
  ⟨check,fun ⟨m,hm⟩ => Bool.noConfusion ((ChessSparseCandidates.allLegal_spec ..).mp all m hm)⟩

#print axioms no_claim
#print axioms win_reply
end ChessCheckingMate
