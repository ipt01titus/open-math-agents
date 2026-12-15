import JoinResult

/-! A family of exact continuations. A single representative covers the
    remaining entries of each family by the clock and castling order. -/
namespace ChessJoin
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions

structure Path3 where
  w : Move
  x : Move
  z : Move

def Path3.endGame (p : Path3) := leaf p.w p.x p.z

structure Family where
  rep : Path3
  rest : List Path3

def Family.paths (f : Family) := f.rep :: f.rest
def Family.valid (f : Family) : Bool :=
  (f.paths.all fun p => decide (Legal (sixth p.w p.x).pos p.z)) &&
  (decide (distinctEarlier f.rep.endGame) &&
  f.rest.all (fun p => leTest .black f.rep.endGame p.endGame))

theorem Family.transfer {f : Family} (ok : f.valid = true) (h : Safe .black f.rep.endGame)
    {p : Path3} (hp : p ∈ f.paths) :
    Legal (sixth p.w p.x).pos p.z ∧ Safe .black p.endGame := by
  obtain ⟨l,ok'⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true (List.all_eq_true.mp l p hp),?_⟩
  rcases List.mem_cons.mp hp with rfl|hr
  · exact h
  · obtain ⟨d,k⟩ := Bool.and_eq_true_iff.mp ok'
    obtain ⟨a,b⟩ := leTest_sound (List.all_eq_true.mp k p hr)
    exact simple (of_decide_eq_true d) a b h

def Paths (fs : List Family) := fs.flatMap Family.paths

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

def listed (fs : List Family) (w : Move) :=
  ((Paths fs).filter (fun p => decide (p.w = w))).map Path3.x

def covered (fs : List Family) (w : Move) :=
  exactList (fifthGame w).pos (listed fs w)

def forced (fs : List Family) (w x : Move) :=
  (Paths fs).any fun p => decide (p.w = (join w x).refFirst ∧
     p.x = (join w x).refSecond ∧ p.z = (join w x).refReply)

def Test (fs : List Family) := ∀ f ∈ fs, Safe .black f.rep.endGame

theorem path_safe {fs : List Family} (ok : fs.all Family.valid = true) (h : Test fs)
    {p : Path3} (hp : p ∈ Paths fs) :
    Legal (sixth p.w p.x).pos p.z ∧ Safe .black p.endGame := by
  obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hp
  exact Family.transfer (List.all_eq_true.mp ok f hf) (h f hf) hm

theorem test_iff {fs : List Family} (ok : fs.all Family.valid = true) :
    Test fs ↔ ∀ p ∈ Paths fs, Safe .black p.endGame := by
  refine ⟨fun h _ hp => (path_safe ok h hp).2,?_⟩
  exact fun h f hf => h f.rep (List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩)

theorem table_core {fs : List Family} (ok : fs.all Family.valid = true)
    (cov : kept.all (covered fs) = true)
    (req : skipped.all (fun w => (responses w).all (forced fs w)) = true)
    (h : Test fs) : Core := by
  intro r hr y ly
  constructor
  · intro _
    have mem := (exactList_spec (List.all_eq_true.mp cov r hr) y).mp ly
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hp',same⟩ := List.mem_filter.mp hp
    obtain rfl := of_decide_eq_true same
    obtain ⟨l,s⟩ := path_safe ok h hp'
    exact pick rfl l s
  · intro z hz
    obtain ⟨w,hw,x,hx,rfl,rfl,rfl⟩ := hz
    obtain ⟨p,hp,t⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp req w hw) x hx)
    obtain ⟨a,b,c⟩ := of_decide_eq_true t
    rw [← a,← b,← c]
    exact (path_safe ok h hp).2
#print axioms table_core
#print axioms test_iff
end ChessJoin
