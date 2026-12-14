import ChessGenevaFourthC

/-! A third-move repertoire is a set of actual from/to/promotion triples.
After move three the nonloss predicates allow every legal continuation. -/
namespace ChessGenevaCover
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates
open ChessRestart ChessCheckingMate ChessPawnChain ChessGenevaKnights ChessGenevaPawns
set_option maxHeartbeats 120000000
set_option maxRecDepth 24000

def k : Move := ⟨(4,7),(5,6),none⟩
def q : Move := ⟨(3,7),(4,6),none⟩
def d7 : List Move := [⟨(1,7),(3,6),none⟩,⟨(2,7),(3,6),none⟩,⟨(3,7),(3,6),none⟩,⟨(4,7),(3,6),none⟩]
def line (f : Fin 8) (u w : Move) := (fastEnd opening f u).next w
def Answer (S : Finset Move) (g : Game) :=
  ∃ b ∈ S, Legal g.pos b ∧ Safe .black (g.next b)
def Cover (f : Fin 8) (S : Finset Move) :=
  ∀ u, Legal opening.pos u → ∀ w, Legal (fastEnd opening f u).pos w → Answer S (line f u w)

def checkF (f : Fin 8) := line f ⟨(3,0),(7,4),none⟩ ⟨(7,4),(5,6),none⟩
def checkD (f : Fin 8) := line f ⟨(3,0),(6,3),none⟩ ⟨(6,3),(3,6),none⟩
def threat (f : Fin 8) := line f ⟨(5,0),(2,3),none⟩ ⟨(3,0),(7,4),none⟩
def checkE (f : Fin 8) := if f = 2 then ChessGenevaPawnFrontier.nodeC
  else line f ⟨(3,0),(6,3),none⟩ ⟨(6,3),(4,5),none⟩
def blockList (f : Fin 8) : List Move :=
  [q,⟨(5,7),(4,6),none⟩,⟨(6,7),(4,6),none⟩] ++
  if f = 2 then [] else [⟨(3,6),(4,5),none⟩,⟨(5,6),(4,5),none⟩]

def Relevant (f : Fin 8) := f = 2 ∨ f = 6

theorem tests {S : Finset Move} {f : Fin 8} (hf : Relevant f) (c : Cover f S) :
    Answer S (checkF f) ∧ Answer S (checkD f) ∧ Answer S (checkE f) ∧ Answer S (threat f) := by
  rcases hf with rfl | rfl
  · exact ⟨c _ (by decide +kernel) _ (by decide +kernel),c _ (by decide +kernel) _ (by decide +kernel),
        c ⟨(3,0),(7,4),none⟩ (by decide +kernel) ⟨(7,4),(4,4),none⟩ (by decide +kernel),
        c _ (by decide +kernel) _ (by decide +kernel)⟩
  · exact ⟨c _ (by decide +kernel) _ (by decide +kernel),c _ (by decide +kernel) _ (by decide +kernel),
        c ⟨(3,0),(6,3),none⟩ (by decide +kernel) ⟨(6,3),(4,5),none⟩ (by decide +kernel),
        c _ (by decide +kernel) _ (by decide +kernel)⟩

def legalTests (f : Fin 8) : Bool :=
  allLegal (checkF f).pos (fun z => decide (z = k)) &&
  allLegal (checkD f).pos (fun z => decide (z ∈ d7)) &&
  allLegal (checkE f).pos (fun z => decide (z ∈ blockList f)) &&
  decide (¬ Legal (threat f).pos k) &&
  d7.all (fun z => decide (¬ Legal (threat f).pos z))

theorem legal_tests {f : Fin 8} (hf : Relevant f) : legalTests f = true := by
  rcases hf with rfl | rfl <;> decide +kernel

def mateMove : Move := ⟨(7,4),(5,6),none⟩
def fails (g : Game) : Bool :=
  decide (g.pos.turn = .white) && decide (Legal g.pos mateMove) &&
  decide (unique g) && decide (g.clock < 99) &&
  decide ((g.next mateMove).pos.turn = .black) &&
  decide (InCheck (g.next mateMove).pos.board (g.next mateMove).pos.turn) &&
  allLegal (g.next mateMove).pos (fun _ => false)

theorem fails_sound {g : Game} (h : fails g = true) : ¬ Safe .black g := by
  simp only [fails,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨turn,legal⟩,u⟩,e⟩,t⟩,check⟩,noneLeft⟩ := h
  have mate := isMate (p := (g.next mateMove).pos) check noneLeft
  exact (ChessOutcomeDuality.win_iff (c := .black)).mp
    (win_own turn legal (step_mate legal rfl ⟨_,.refl,mate⟩) u e (mate_end t mate))

def blocks (f : Fin 8) : Bool :=
  (blockList f).all fun z => decide (z = q) || !decide (Legal (threat f).pos z) ||
    fails ((threat f).next z)

theorem block_tests {f : Fin 8} (hf : Relevant f) : blocks f = true := by
  rcases hf with rfl | rfl <;> decide +kernel

theorem sizeTest {f : Fin 8} (hf : Relevant f) (d a : Move) (hd : d ∈ d7) (ha : a ∈ blockList f) :
    ({k,d,a} : Finset Move).card = 3 := by
  have H : d7.all (fun x => (blockList f).all fun y => decide (({k,x,y} : Finset Move).card = 3)) = true := by
    rcases hf with rfl | rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp H d hd) a ha)

theorem rigid {S : Finset Move} {f : Fin 8} (hf : Relevant f) (c : Cover f S) (small : S.card ≤ 3) :
    S.card = 3 ∧ (∃ d ∈ d7, S = {k,d,q}) ∧
    Safe .black ((checkE f).next q) ∧ Safe .black ((threat f).next q) := by
  obtain ⟨⟨b,hb,lb,_⟩,⟨d,hd,ld,_⟩,⟨a,ha,la,sa⟩,⟨r,hr,lr,sr⟩⟩ := tests hf c
  have H := legal_tests hf
  simp only [legalTests,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨F,D⟩,E⟩,nk⟩,nd⟩ := H
  have bk : b = k := of_decide_eq_true ((allLegal_spec ..).mp F b lb)
  have dd : d ∈ d7 := of_decide_eq_true ((allLegal_spec ..).mp D d ld)
  have ae : a ∈ blockList f := of_decide_eq_true ((allLegal_spec ..).mp E a la)
  subst b
  have sz := sizeTest hf d a dd ae
  have sub : ({k,d,a} : Finset Move) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hb
    · exact hd
    · exact ha
  have eq := Finset.eq_of_subset_of_card_le sub (small.trans_eq sz.symm)
  rw [← eq] at hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  have ra : r = a := by
    rcases hr with rfl | rfl | e
    · exact (nk lr).elim
    · exact ((of_decide_eq_true (List.all_eq_true.mp nd _ dd)) lr).elim
    · exact e
  subst r
  have force := List.all_eq_true.mp (show (blockList f).all _ = true from block_tests hf) a ae
  have aq : a = q := by
    by_contra hn
    have fail : fails ((threat f).next a) = true := by simpa [hn,lr] using force
    exact fails_sound fail sr
  subst a
  exact ⟨eq ▸ sz,⟨d,dd,eq.symm⟩,sa,sr⟩

#print axioms rigid
end ChessGenevaCover
