import ChessClockFilteredSearch
import ChessHistorySignature

namespace ChessAnnouncedIndex
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessReachableHistory
open ChessRepetitionClock
open ChessCompactSearch (moves mem_moves)

def member (p : Position) (xs : List Position) := xs.any (fun q => decide (Same p q))
def Valid (g : Game) (xs : List Position) := ∀ p, member p xs = true ↔ 2 ≤ visits p g.earlier

theorem member_iff (p : Position) (xs : List Position) :
    member p xs = true ↔ ∃ q ∈ xs, Same p q := by simp [member]

private theorem positive (p : Position) (xs : List Position) :
    member p xs = true ↔ 0 < visits p xs := by
  classical
  induction xs with
  | nil => simp [member,visits]
  | cons a xs ih =>
    rw [visits_cons]
    by_cases h : Same p a
    · simp [member,h]
    · simpa only [member,List.any_cons,h,decide_false,Bool.false_or,if_false,zero_add] using ih

private theorem reflSame (p : Position) : Same p p := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩

private theorem skipCurrent (g : Game) (m : Move) : ¬ Same (g.next m).pos g.pos := by
  intro same
  have turn := same.2.1
  change g.pos.turn.other = g.pos.turn at turn
  cases h : g.pos.turn <;> simp [h,Color.other] at turn

theorem current {g xs} (ok : Valid g xs) : member g.pos xs = true ↔ Repeated 3 g := by
  rw [ok,repeated_count,visits_cons,if_pos (reflSame _)]
  omega

theorem announced {g xs} (ok : Valid g xs) (m : Move) :
    member (g.next m).pos xs = true ↔ Repeated 3 (g.next m) := by
  rw [ok,repeated_count,visits_cons,if_pos (reflSame _)]
  change _ ↔ 3 ≤ 1 + visits (g.next m).pos (g.pos::g.earlier)
  rw [visits_cons,if_neg (skipCurrent g m)]
  omega

def update (g : Game) (xs : List Position) (m : Move) :=
  if (g.next m).clock = 0 then []
  else if !member g.pos xs && member g.pos g.earlier then g.pos :: xs else xs

theorem next_valid {g xs} (ok : Valid g xs) (m : Move) :
    Valid (ChessCompactSearch.next g m) (update g xs m) := by
  intro p
  by_cases reset : (g.next m).clock = 0
  · simp [ChessCompactSearch.next,update,reset,member,visits]
  · simp only [ChessCompactSearch.next,update,if_neg reset]
    change _ ↔ 2 ≤ visits p (g.pos::g.earlier)
    rw [visits_cons]
    by_cases same : Same p g.pos
    · have eq := ChessHistorySignature.visits_same same g.earlier
      rw [if_pos same,eq]
      by_cases was : member g.pos xs = true
      · have heavy := (ok _).mp was
        simp [was, (ok p).2 (eq ▸ heavy)]; omega
      · have few := Nat.lt_of_not_ge (fun ge => was ((ok _) |>.mpr ge))
        have no : member p xs = false := Bool.eq_false_iff.mpr (fun hit => by
          have he := (ok p).mp hit; omega)
        by_cases present : member g.pos g.earlier = true
        · have := (positive ..).mp present
          have ins : (!member g.pos xs && member g.pos g.earlier) = true := by simp [Bool.eq_false_iff.mpr was,present]
          rw [if_pos ins]
          change (decide (Same p g.pos) || member p xs) = true ↔ _
          simp only [same,decide_true,Bool.true_or,true_iff]; omega
        · have z := Nat.eq_zero_of_not_pos (fun gt => present ((positive ..).mpr gt))
          simp [Bool.eq_false_iff.mpr was,Bool.eq_false_iff.mpr present,no,z]
    · rw [if_neg same,zero_add]
      split
      · change (decide (Same p g.pos) || member p xs) = true ↔ _
        simpa [same] using ok p
      · exact ok p

def otherClass (g : Game) (xs : List Position) := xs.any (fun q => decide (q.turn = g.pos.turn.other))
private theorem presentOther {g xs m} (yes : member (g.next m).pos xs = true) : otherClass g xs = true := by
  obtain ⟨q,mem,same⟩ := (member_iff ..).mp yes
  exact List.any_eq_true.mpr ⟨q,mem,decide_eq_true same.2.1.symm⟩

def canClaim (g : Game) (xs : List Position) :=
  if g.clock < 7 then false
  else decide (100 ≤ g.clock) || member g.pos xs ||
    ((decide (99 ≤ g.clock) || otherClass g xs) &&
      (moves g.pos).any (fun m => decide (100 ≤ (g.next m).clock) || member (g.next m).pos xs))

theorem claim_iff {g xs} (ready : Ready g) (ok : Valid g xs) :
    canClaim g xs = true ↔ CanClaimDraw g := by
  unfold canClaim
  split
  · rename_i small
    exact ⟨fun h => Bool.noConfusion h,fun h => by have := ChessRepetitionClock.claim ready h; omega⟩
  · simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,mem_moves]
    constructor
    · rintro ((clock|now)|⟨_,m,hm,late|hit⟩)
      · exact .inr (.inl clock)
      · exact .inl ((current ok).mp now)
      · exact .inr (.inr ⟨m,hm,.inr late⟩)
      · exact .inr (.inr ⟨m,hm,.inl ((announced ok m).mp hit)⟩)
    · rintro (now|clock|⟨m,hm,hit|late⟩)
      · exact .inl (.inr ((current ok).mpr now))
      · exact .inl (.inl clock)
      · have yes := (announced ok m).mpr hit
        exact .inr ⟨.inr (presentOther yes),m,hm,.inr yes⟩
      · have near : 99 ≤ g.clock := by simp only [Game.next] at late; split at late <;> omega
        exact .inr ⟨.inl near,m,hm,.inl late⟩

#print axioms next_valid
#print axioms claim_iff
end ChessAnnouncedIndex
