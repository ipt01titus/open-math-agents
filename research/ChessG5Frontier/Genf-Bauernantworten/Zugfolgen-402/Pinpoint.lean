import Proof402

/-! A necessary condition on one and the same winning White move pair.
    This also allows different proofs of nonloss for different branches. -/
namespace ChessJoin
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

def Uses (w x : Move) (f : Family) : Prop :=
  ∃ p ∈ f.paths, (p.w = w ∧ p.x = x) ∨
    (w ∈ skipped ∧ p.w = (join w x).refFirst ∧ p.x = (join w x).refSecond ∧
     p.z = (join w x).refReply)

theorem locate {w x : Move} (hw : w ∈ choices) (lx : Legal (fifthGame w).pos x) :
    ∃ f ∈ families, Uses w x f ∧ (Safe .black f.rep.endGame → Safe .black (sixth w x)) := by
  rcases of_decide_eq_true (List.all_eq_true.mp size_check.2.2.2.1 w hw) with a|b
  · have mem := (exactList_spec (List.all_eq_true.mp allRows w a) x).mp lx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hp',same⟩ := List.mem_filter.mp hp
    obtain rfl := of_decide_eq_true same
    obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hp'
    refine ⟨f,hf,⟨p,hm,.inl ⟨rfl,rfl⟩⟩,?_⟩
    intro s
    obtain ⟨l,s'⟩ := Family.transfer (List.all_eq_true.mp tested f hf) s hm
    exact pick rfl l s'
  · have hx := (white_six b x).mp lx
    obtain ⟨p,hp,t⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp allForces w b) x hx)
    obtain ⟨u,v,z⟩ := of_decide_eq_true t
    obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hp
    refine ⟨f,hf,⟨p,hm,.inr ⟨b,u,v,z⟩⟩,?_⟩
    intro s
    obtain ⟨ok,test⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (List.all_eq_true.mp links w b) x hx)
    obtain ⟨_,_,_,l,d⟩ := of_decide_eq_true ok
    obtain ⟨ord,k⟩ := leTest_sound test
    apply pick rfl l
    apply simple d ord k
    rw [← u,← v,← z]
    exact (Family.transfer (List.all_eq_true.mp tested f hf) s hm).2

theorem pinpoint (win : WhiteWins trade) :
    ∃ w ∈ choices, (∀ r ∈ captures, WhiteWins (finish r w)) ∧
      (∀ m, Legal (request bishop w).pos m → WhiteWins ((request bishop w).next m)) ∧
      ∃ x, Legal (fifthGame w).pos x ∧ WhiteWins (sixth w x) ∧
        (∀ z, Legal (sixth w x).pos z → WhiteWins (leaf w x z)) ∧
        ∃ f ∈ families, Uses w x f ∧ WhiteWins f.rep.endGame := by
  obtain ⟨w,hw,old,all⟩ := common_obstruction win
  have loss : ¬ Safe .black (fifthGame w) := white_win.mp (all _ (move_five hw))
  have witness : ∃ x, Legal (fifthGame w).pos x ∧ ¬ Safe .black (sixth w x) := by
    by_contra! h
    exact loss (face (by intro eq; cases eq) h)
  obtain ⟨x,lx,bad⟩ := witness
  obtain ⟨f,hf,used,transfer⟩ := locate hw lx
  exact ⟨w,hw,old,all,x,lx,white_win.mpr bad,
    fun _ l => white_win.mpr fun s => bad (pick rfl l s),
    f,hf,used,white_win.mpr fun s => bad (transfer s)⟩

/-- After choosing the bishop, change the defence locally wherever necessary.
    A safe return after a different capture transfers to the bishop return. -/
theorem adaptive (h : ∀ w ∈ choices,
    (∃ r ∈ captures, Safe .black (finish r w)) ∨
    (∃ m, Legal (request bishop w).pos m ∧ Safe .black ((request bishop w).next m)) ∨
    ∀ x, Legal (fifthGame w).pos x →
      Safe .black (sixth w x) ∨ ∀ f ∈ families, Uses w x f → Safe .black f.rep.endGame) :
    Safe .black trade := by
  by_contra bad
  obtain ⟨w,hw,old,all,x,lx,loss,_,f,hf,used,rep⟩ := pinpoint (white_win.mpr bad)
  rcases h w hw with ⟨r,hr,s⟩|⟨m,l,s⟩|six
  · exact white_win.mp (old r hr) s
  · exact white_win.mp (all m l) s
  · rcases six x lx with s|s
    · exact white_win.mp loss s
    · exact white_win.mp rep (s f hf used)
#print axioms locate
#print axioms pinpoint
#print axioms adaptive
end ChessJoin
