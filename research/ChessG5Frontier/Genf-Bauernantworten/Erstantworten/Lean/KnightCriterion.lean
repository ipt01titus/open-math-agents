import KnightExit

/-! Exact opening tests. The clock maximisation is applied only at the true root.
    Values of individual moves may still depend on returning. -/
namespace ChessKnightExit
open OMA.S_wp_first_move_advantage_in_chess ChessClockRows ChessClockAttack ChessCastleTrade
open ChessReturnClaims ChessReturnValue ChessRestart ChessSingleVisits ChessBoundedSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

def KnightAttack := ∃ u ∈ wn, AllP u ∧ ∀ v ∈ bn, Strike u v
def KnightAnswer (u : Move) := ∃ v ∈ bn, Counter v ∧ Stand u v

theorem whiteExact : WhiteWins initial ↔ PawnWin ∨ KnightAttack := by
  constructor
  · intro h
    have w : Root .black 0 := (wins (d := .black) (k := 0)).mpr h
    have top := at_credit w
    have cap : credit .black initial.pos < 150 := by
      cases top with
      | mate t _ => cases t
      | reply t _ _ _ _ => cases t
      | own _ _ lim _ _ => exact lim
    rcases (whiteSplit cap).mp top with p|⟨u,a,row⟩
    · exact .inl p
    · refine .inr ⟨u,a,((knightRow a).mp (row.mono 1 (by omega))).1,fun v b => ?_⟩
      have h' := forced rfl row ((black a v).mpr (.inr b))
      rw [(bnClock a b _).1] at h'
      exact mustStrike a b h' (lateImpossible _ (by omega))
  · rintro (p|⟨u,a,pa,h⟩)
    · exact whiteRoot.mpr (.inl (ChessKnightExcursion.winExactly.mpr p))
    · exact whiteRoot.mpr (.inr ⟨u,a,pa,fun v b => strikeWins (h v b)⟩)

theorem blackExact : BlackWins initial ↔
    PawnLoss ∧ ∀ u ∈ wn, ReplyP u ∨ KnightAnswer u := by
  constructor
  · intro h
    have w : Root .white 0 := (wins (d := .white) (k := 0)).mpr h
    have top := at_credit w
    have cap : credit .white initial.pos < 99 := by
      by_contra no
      exact blackClaim (by omega : 99 ≤ credit .white initial.pos) top
    obtain ⟨p,each⟩ := (blackSplit cap).mp top
    refine ⟨p,fun u a => ?_⟩
    rcases each u a with r|⟨v,b,hv⟩
    · exact .inl r
    · exact .inr ⟨v,b,mustCounter a b hv (lateImpossible _ (by omega))⟩
  · rintro ⟨p,h⟩
    apply (wins (d := .white) (k := 0)).mp
    refine (blackSplit (by decide : 0 < 99)).mpr ⟨p,fun u a => ?_⟩
    rcases h u a with r|⟨v,b,z⟩
    · exact .inl r
    · exact .inr ⟨v,b,counterWins a b z⟩

/-- To rule out White wins we may ignore White's immediate knight return
    in all sixteen pairs, testing unrestricted play after each alternative. -/
def StopWhite := ∀ u ∈ wn, ¬ AllP u ∨ ∃ v ∈ bn, ¬ Strike u v

/-- Each failed Counter rules out a whole column for a Black root win.
    Other columns require an alternative to returning the white knight. -/
def StopBlack := ¬ PawnLoss ∨ ∃ u ∈ wn, ¬ ReplyP u ∧
  ∀ v ∈ bn, ¬ Counter v ∨ ¬ Stand u v

theorem stopW : StopWhite ↔ ¬ KnightAttack := by
  constructor
  · rintro h ⟨u,a,p,n⟩
    obtain ⟨v,b,no⟩ := (h u a).resolve_left (not_not.mpr p)
    exact no (n v b)
  · intro h u a
    by_cases p : AllP u
    · have no : ¬ ∀ v ∈ bn, Strike u v := fun n => h ⟨u,a,p,n⟩
      push Not at no
      exact .inr no
    · exact .inl p

theorem stopB : StopBlack ↔ ¬ BlackWins initial := by
  rw [blackExact]
  constructor
  · rintro (np|⟨u,a,no,r⟩) ⟨p,h⟩
    · exact np p
    · obtain ⟨v,b,c,s⟩ := (h u a).resolve_left no
      exact (r v b).elim (fun n => n c) (fun n => n s)
  · intro h
    by_cases p : PawnLoss
    · have n : ¬ ∀ u ∈ wn, ReplyP u ∨ KnightAnswer u := fun e => h ⟨p,e⟩
      push Not at n
      obtain ⟨u,a,hp,hn⟩ := n
      refine .inr ⟨u,a,hp,fun v b => ?_⟩
      by_cases c : Counter v
      · exact .inr fun s => hn ⟨v,b,c,s⟩
      · exact .inl c
    · exact .inl p

theorem exactDraw {g : Game} (s : Screen g) :
    (Guarantees .white (fun o => o ≠ .blackWins) initial ∧
     Guarantees .black (fun o => o ≠ .whiteWins) initial) ↔
    Draw g ∧ StopWhite ∧ StopBlack := by
  change Draw initial ↔ _
  rw [stopW,stopB]
  constructor
  · intro h
    obtain ⟨a,b⟩ := (draw_iff _).mp h
    exact ⟨((reduction s).mp h).1,fun n => a (whiteExact.mpr (.inr n)),b⟩
  · rintro ⟨h,n,b⟩
    refine (draw_iff _).mpr ⟨fun w => ?_,b⟩
    exact (whiteExact.mp w).elim (fun p => (draw_iff _ |>.mp h).1 ((whiteIff s).mpr p)) n

theorem blackTransfer {g : Game} (s : Screen g) (none : ∀ v ∈ bn, ¬ Counter v) :
    BlackWins initial ↔ BlackWins g := by
  refine ⟨fun w => ?_,(transfer s).2⟩
  obtain ⟨p,h⟩ := blackExact.mp w
  refine (blackIff s).mpr ⟨p,fun u a => (h u a).resolve_right ?_⟩
  exact fun ⟨v,b,c,_⟩ => none v b c

theorem four {g : Game} (s : Screen g) (none : ∀ v ∈ bn, ¬ Counter v) :
    Draw initial ↔ Draw g ∧ StopWhite := by
  change (Guarantees .white (fun o => o ≠ .blackWins) initial ∧
    Guarantees .black (fun o => o ≠ .whiteWins) initial) ↔ _
  rw [exactDraw s,stopB,blackTransfer s none]
  exact ⟨fun ⟨d,w,_⟩ => ⟨d,w⟩,fun ⟨d,w⟩ => ⟨d,w,((draw_iff _).mp d).2⟩⟩

#print axioms whiteExact
#print axioms blackExact
#print axioms exactDraw
#print axioms blackTransfer
#print axioms four
end ChessKnightExit
