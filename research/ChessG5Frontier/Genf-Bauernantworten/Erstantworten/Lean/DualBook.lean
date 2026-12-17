import DualValue

/-! Which two-ply portfolios could support a forced Black win? -/
namespace ChessDualValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessReturnTempo

set_option maxHeartbeats 80000000
set_option maxRecDepth 26000

def Beaten (u : Move) := Attack .white (first u) (tick u)

theorem beatenIff (u : Move) :
    Beaten u ↔ ∃ v, Legal (first u) v ∧ BlackWins (line u v) := by
  constructor
  · intro a
    cases a with
    | mate t _ => cases t
    | reply t _ _ _ _ => cases t
    | own v _ _ l b => exact ⟨v,l,(winAt u v .white).mpr b⟩
  · rintro ⟨v,l,b⟩
    apply Attack.own v (by intro eq; cases eq) _ l ((winAt u v .white).mp b)
    unfold tick nextClock
    split <;> decide

theorem allBeaten : BlackWins initial ↔ ∀ u, Legal initial.pos u → Beaten u := by
  rw [show BlackWins initial ↔ Root .white 0 from (wins (d := .white) (k := 0)).symm]
  constructor
  · intro a
    cases a with
    | mate _ m => exact (m.2 ⟨_,sl 0⟩).elim
    | own _ ne _ _ _ => exact (ne rfl).elim
    | reply _ _ _ _ h => exact h
  · intro h
    apply Attack.reply rfl ⟨_,sl 0⟩ (by decide) _ h
    intro u _
    unfold nextClock
    split <;> decide

theorem bookIff : BlackWins initial ↔ ∃ book, WinningBook book := by
  rw [allBeaten]
  constructor
  · intro h
    classical
    have pick (u : Move) : ∃ v, Legal initial.pos u →
        Legal (first u) v ∧ BlackWins (line u v) := by
      by_cases a : Legal initial.pos u
      · obtain ⟨v,l,b⟩ := (beatenIff u).mp (h _ a)
        exact ⟨v,fun _ => ⟨l,b⟩⟩
      · exact ⟨u,fun x => (a x).elim⟩
    exact ⟨fun u => Classical.choose (pick u),fun u => Classical.choose_spec (pick u)⟩
  · rintro ⟨book,h⟩ u l
    exact (beatenIff u).mpr ⟨_,h _ l⟩

def push (f : Fin 8) := mv (doubleReply f)

def normalized (book : Move → Move) (u : Move) := mv (book u)

theorem avoids {book : Move → Move} (h : WinningBook book) (f : Fin 8) :
    normalized book (normalized book (single f)) ≠ push f := by
  let u := normalized book (single f)
  have l : Legal initial.pos u := mirroredLegal (h _ (sl f)).1
  have s : book (single f) = mv u := (mv2 _).symm
  intro eq
  exact forbidden f l h s (by
    change mv (book u) = mv (doubleReply f) at eq
    simpa only [mv2] using congrArg mv eq)

theorem allReplies : ∀ u ∈ openings, exactList (first u) (openings.map mv) = true := by
  have checkList : openings.all (fun u => exactList (first u) (openings.map mv)) = true :=
    by decide +kernel
  exact List.all_eq_true.mp checkList

theorem numbers : openings.length = 20 ∧ openings.Nodup ∧
    (openings.map mv).length = 20 ∧ (openings.map mv).Nodup ∧
    ∀ u ∈ openings, ∀ v, Legal (first u) v ↔ v ∈ openings.map mv := by
  refine ⟨count.1,count.2.1,by rw [List.length_map,count.1],?_,?_⟩
  · apply List.Nodup.map_on _ count.2.1
    intro x _ y _ eq
    simpa only [mv2] using congrArg mv eq
  · exact fun u hu => exactList_spec (allReplies u hu)

#print axioms bookIff
#print axioms avoids
#print axioms numbers
end ChessDualValue
