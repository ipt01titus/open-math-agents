import ClockRows

/-! Exact root tests using the halfmove count. The positions at 97 and 98
    are probes, not assumed to be reachable by play from the ordinary start. -/
namespace ChessClockRows
open OMA.S_wp_first_move_advantage_in_chess ChessClockAttack ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions

set_option maxHeartbeats 13000000
set_option maxRecDepth 24000

def Root (d : Color) (k : Nat) := Attack d initial.pos k

def PawnWin := ∃ u ∈ wp, Attack .black (first u) 0
def PawnLoss := ∀ u ∈ wp, Attack .white (first u) 0
def ReplyP (u : Move) := ∃ v ∈ bp, Attack .white (cell u v) 0
def ReplyN (u : Move) := ∃ v ∈ bn, Attack .white (cell u v) 2
def AllP (u : Move) := ∀ v ∈ bp, Attack .black (cell u v) 0
def AllN (u : Move) := ∀ v ∈ bn, Attack .black (cell u v) 2

def Shift (k : Nat) : Game := ⟨initial.pos,k,[]⟩

theorem wins {d : Color} {k : Nat} :
    Root d k ↔ Guarantees d.other (fun o => o = winOf d.other) (Shift k) := by
  rw [ChessOutcomeDuality.win_iff]
  exact ((not_congr (ChessClockRoot.fresh d initial.pos k)).trans not_not).symm

theorem canWait {p : Position} {c : Color} {m : Move} {k : Nat}
    (t : p.turn = c) (l : Legal p m) (q : nextClock p m k = k + 1)
    (late : 99 ≤ k) : ¬ Attack c p k := by
  intro a
  cases a with
  | mate _ mate => exact mate.2 ⟨m,l⟩
  | own _ nt _ _ _ => exact nt t
  | reply _ _ _ now _ => have h := now m l; omega

private theorem atkTurn {p : Position} {c : Color} {k : Nat} (t : p.turn ≠ c) :
    Attack c p k ↔ k < 150 ∧ ∃ m, Legal p m ∧ Attack c (play p m) (nextClock p m k) := by
  constructor
  · intro a
    cases a with
    | mate eq _ => exact (t eq).elim
    | own m _ early l b => exact ⟨early,m,l,b⟩
    | reply eq _ _ _ _ => exact (t eq).elim
  · rintro ⟨early,m,l,b⟩
    exact .own m t early l b

private theorem defTurn {p : Position} {c : Color} {k : Nat} (t : p.turn = c)
    (has : ∃ m, Legal p m) (small : k < 99) :
    Attack c p k ↔ ∀ m, Legal p m → Attack c (play p m) (nextClock p m k) := by
  constructor
  · intro a
    cases a with
    | mate _ mate => exact (mate.2 has).elim
    | own _ nt _ _ _ => exact (nt t).elim
    | reply _ _ _ _ all => exact all
  · exact fun all => .reply t has (by omega)
      (by intros; unfold nextClock; split <;> omega) all

theorem whiteSplit {k} (under : k < 150) :
    Root .black k ↔ PawnWin ∨ ∃ u ∈ wn, Attack .black (first u) (k+1) := by
  unfold Root
  rw [atkTurn (by decide : initial.pos.turn ≠ Color.black),and_iff_right under]
  constructor
  · rintro ⟨m,l,h⟩
    rcases (white m).mp l with a|a
    · rw [wpClock a] at h; exact .inl ⟨m,a,h⟩
    · rw [wnClock a] at h; exact .inr ⟨m,a,h⟩
  · rintro (⟨m,a,h⟩|⟨m,a,h⟩)
    · exact ⟨m,(white m).mpr (.inl a),by rw [wpClock a]; exact h⟩
    · exact ⟨m,(white m).mpr (.inr a),by rw [wnClock a]; exact h⟩

theorem whiteLate {k} (late : 98 ≤ k) (under : k < 150) :
    Root .black k ↔ PawnWin := by
  rw [whiteSplit under]
  refine or_iff_left ?_
  rintro ⟨m,a,h⟩
  exact canWait rfl ((black a _).mpr (.inr waiting.2)) (bnClock a waiting.2 _).1
    (by omega : 99 ≤ k+1) h

theorem blackClaim {k} (late : 99 ≤ k) : ¬ Root .white k :=
  canWait rfl ((white wWait).mpr (.inr waiting.1)) (wnClock waiting.1 k) late

theorem blackSplit {k} (small : k < 99) :
    Root .white k ↔ PawnLoss ∧
      ∀ u ∈ wn, ReplyP u ∨ ∃ v ∈ bn, Attack .white (cell u v) (k+2) := by
  unfold Root
  rw [defTurn (c := .white) rfl ⟨wWait,(white wWait).mpr (.inr waiting.1)⟩ small]
  constructor
  · intro all
    constructor
    · intro u a
      have h := all u ((white u).mpr (.inl a))
      rw [wpClock a] at h
      exact h
    · intro u a
      have h := all u ((white u).mpr (.inr a))
      rw [wnClock a] at h
      obtain ⟨_,v,l,z⟩ := (atkTurn (p := first u) (c := .white) (by intro eq; cases eq)).mp h
      rcases (black a v).mp l with b|b
      · rw [bpClock a b] at z; exact .inl ⟨v,b,z⟩
      · rw [(bnClock a b _).1] at z; exact .inr ⟨v,b,z⟩
  · rintro ⟨p,ns⟩ u l
    rcases (white u).mp l with a|a
    · rw [wpClock a]; exact p u a
    · rw [wnClock a]
      apply (atkTurn (p := first u) (c := .white) (by intro eq; cases eq)).mpr
      refine ⟨by omega,?_⟩
      rcases ns u a with ⟨v,b,z⟩|⟨v,b,z⟩
      · exact ⟨v,(black a v).mpr (.inl b),by rw [bpClock a b]; exact z⟩
      · exact ⟨v,(black a v).mpr (.inr b),by rw [(bnClock a b _).1]; exact z⟩

theorem blackLate {k} (late : 97 ≤ k) (under : k < 99) :
    Root .white k ↔ PawnLoss ∧ ∀ u ∈ wn, ReplyP u := by
  rw [blackSplit under]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply forall_congr'
  intro a
  refine or_iff_left ?_
  rintro ⟨v,b,h⟩
  obtain ⟨_,l,q⟩ := bnClock a b (k+2)
  exact canWait rfl l q (by omega) h

theorem knightRow {u} (a : u ∈ wn) :
    Attack .black (first u) 1 ↔ AllP u ∧ AllN u := by
  rw [defTurn (c := .black) (k := 1) rfl ⟨bWait,(black a _).mpr (.inr waiting.2)⟩ (by decide)]
  constructor
  · intro all
    constructor
    · intro v b
      have h := all v ((black a v).mpr (.inl b))
      rw [bpClock a b] at h; exact h
    · intro v b
      have h := all v ((black a v).mpr (.inr b))
      rw [(bnClock a b 1).1] at h; exact h
  · rintro ⟨p,n⟩ v l
    rcases (black a v).mp l with b|b
    · rw [bpClock a b]; exact p v b
    · rw [(bnClock a b 1).1]; exact n v b

#print axioms wins
#print axioms whiteLate
#print axioms blackLate
#print axioms blackClaim
#print axioms knightRow
end ChessClockRows
