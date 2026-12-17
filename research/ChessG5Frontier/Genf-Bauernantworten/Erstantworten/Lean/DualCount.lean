import DualValue

/-! Ninety-six distinct boards where White can avoid defeat after one move each.
    Selection uses excluded middle. It is not a strategy choosing moves for White. -/
namespace ChessDualValue
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
open ChessRankSwap ChessClockRows ChessReturnTempo

set_option maxHeartbeats 125000000
set_option maxRecDepth 26000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

abbrev Label := Fin 8 × Move

def labels : List Label :=
  (List.finRange 8).flatMap fun f =>
    ((List.finRange 8).map single ++ wn).map (fun u => (f,u))

def landing (b : Board) (r : Fin 8) : Option (Fin 8) :=
  (List.finRange 8).find? fun i => (b (i,r)).isSome

def identify (b : Board) (r : Fin 8) (c : Color) : Move :=
  let i := (landing b r).getD 0
  if b (i,r) = some ⟨c,.pawn⟩ then single i
  else ⟨(if i.val < 4 then 1 else 6,0),(i,2),none⟩

/-- Both positions of a pair identify the same label. The double push
    leaves a black pawn on rank 5. The other position has rank 5 empty. -/
def decode (b : Board) : Label :=
  match landing b 4 with
  | some f => (f,identify b 2 .white)
  | none => ((landing b 2).getD 0,identify b 5 .black)

def valid (z : Label) : Bool :=
  decide (Legal initial.pos z.2 ∧ decode (fast z.1 z.2).pos.board = z ∧
    decode (slow z.1 z.2).pos.board = z)

theorem check : labels.length = 96 ∧ labels.Nodup ∧ labels.all valid = true := by decide +kernel

def FromStart (g : Game) : Prop :=
  ∃ u v, Legal initial.pos u ∧ Legal (first u) v ∧ g = line u v

theorem chooseOne (z : Label) (hz : z ∈ labels) :
    ∃ g : Game, decode g.pos.board = z ∧ FromStart g ∧ Safe .white g := by
  have test := List.all_eq_true.mp check.2.2 z hz
  obtain ⟨l,df,ds⟩ : Legal initial.pos z.2 ∧ decode (fast z.1 z.2).pos.board = z ∧
      decode (slow z.1 z.2).pos.board = z := of_decide_eq_true test
  obtain ⟨a,b,c,_⟩ := pair z.1 l
  by_cases h : BlackWins (fast z.1 z.2)
  · exact ⟨slow z.1 z.2,ds,⟨_,_,a,c,rfl⟩,(safeIff _).mpr (conflict (counter z.1 l h))⟩
  · exact ⟨fast z.1 z.2,df,⟨_,_,l,b,rfl⟩,(safeIff _).mpr h⟩

theorem ninetySix :
    ∃ games : List Game, games.length = 96 ∧ (games.map (fun g => g.pos.board)).Nodup ∧
      ∀ g ∈ games, FromStart g ∧ Guarantees .white (fun o => o ≠ .blackWins) g := by
  classical
  let pick := fun z => if hz : z ∈ labels then Classical.choose (chooseOne z hz) else initial
  have good (z : Label) (hz : z ∈ labels) :
      decode (pick z).pos.board = z ∧ FromStart (pick z) ∧ Safe .white (pick z) := by
    dsimp only [pick]
    rw [dif_pos hz]
    exact Classical.choose_spec (chooseOne z hz)
  refine ⟨labels.map pick,by rw [List.length_map,check.1],?_,?_⟩
  · apply List.Nodup.of_map decode
    rw [List.map_map,List.map_map]
    have e : labels.map ((decode ∘ (fun g : Game => g.pos.board)) ∘ pick) = labels.map id :=
      List.map_congr_left (fun z hz => (good z hz).1)
    rw [e,List.map_id]
    exact check.2.1
  · intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact (good z hz).2

#print axioms check
#print axioms chooseOne
#print axioms ninetySix
end ChessDualValue
