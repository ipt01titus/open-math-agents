import ChessRepetitionClock

namespace ChessClockFilteredSearch
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessRepetitionClock
open ChessCompactSearch (moves mem_moves leaf)

def five (g : Game) := decide (16 ≤ g.clock) && decide (Repeated 5 g)
def mayClaim (g : Game) (ms : List Move) := decide (7 ≤ g.clock) && ChessCompactSearch.claim g ms

theorem five_eq {g} (ok : Ready g) : five g = decide (Repeated 5 g) := by
  by_cases rep : Repeated 5 g
  · have := repetition ok rep
    simp [five,rep,show 16 ≤ g.clock by omega]
  · simp [five,rep]

theorem mayClaim_eq {g} (ok : Ready g) :
    mayClaim g (moves g.pos) = ChessCompactSearch.claim g (moves g.pos) := by
  by_cases yes : ChessCompactSearch.claim g (moves g.pos) = true
  · simp [mayClaim,yes,ChessRepetitionClock.claim ok ((ChessCompactSearch.claim_spec g).mp yes)]
  · simp [mayClaim,Bool.eq_false_iff.mpr yes]

def search (c : Color) : Nat → Game → Bool
  | 0,_ => true
  | 1,g => leaf c g
  | n+2,g =>
    let ms := moves g.pos
    if ms.isEmpty then !decide (InCheck g.pos.board g.pos.turn) || decide (g.pos.turn ≠ c)
    else if 150 ≤ g.clock then true
    else if five g then true
    else if g.pos.turn = c then mayClaim g ms || ms.any (fun m => search c (n+1) (ChessCompactSearch.next g m))
    else ms.all (fun m => search c (n+1) (ChessCompactSearch.next g m))

theorem equivalent (c : Color) (n : Nat) (g : Game) (ok : Ready g) :
    search c n g = ChessCompactSearch.search c n g := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    let f := fun m => search c (n+1) (ChessCompactSearch.next g m)
    let h := fun m => ChessCompactSearch.search c (n+1) (ChessCompactSearch.next g m)
    have agree : ∀ m ∈ moves g.pos, f m = h m := fun m hm =>
      equivalent c (n+1) _ (compactReady ok ((mem_moves ..).mp hm))
    have ea : (moves g.pos).any f = (moves g.pos).any h := by
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      exact exists_congr (fun m => and_congr_right (fun hm => by rw [agree m hm]))
    have eb : (moves g.pos).all f = (moves g.pos).all h := by
      apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
      exact forall_congr' (fun m => forall_congr' (fun hm => by rw [agree m hm]))
    rw [search, ChessCompactSearch.search]
    simp only [five_eq ok,mayClaim_eq ok, f, h] at *
    rw [ea,eb]

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (search .white 21751 initial && search .black 21751 initial) = true := by
  rw [equivalent .white 21751 initial (fresh _),equivalent .black 21751 initial (fresh _)]
  exact ChessCompactSearch.exact_root

#print axioms equivalent
#print axioms exact_root
end ChessClockFilteredSearch
