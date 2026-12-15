import Rochaderecht

/-! Explicit certificate for a 24-row test after the bishop recapture.
    Coordinates use a1=(0,0). All moves retain the true earlier-position list. -/
namespace ChessJoin
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 140000000
set_option maxRecDepth 24000

local instance : DecidableEq Move := fun m n => by
  cases m; cases n
  exact decidable_of_iff _ (iff_of_eq (Move.mk.injEq ..)).symm

def b3 : Move := ⟨(1,1),(1,2),none⟩
def b4 : Move := ⟨(1,1),(1,3),none⟩
def f3 : Move := ⟨(5,1),(5,2),none⟩
def f4 : Move := ⟨(5,1),(5,3),none⟩
def g3 : Move := ⟨(6,1),(6,2),none⟩
def ba3 : Move := ⟨(2,0),(0,2),none⟩
def bb2 : Move := ⟨(2,0),(1,1),none⟩
def kd : Move := ⟨(4,0),(3,0),none⟩
def ke : Move := ⟨(4,0),(4,1),none⟩
def nc6 : Move := ⟨(1,7),(2,5),none⟩
def checkH : Move := ⟨(4,6),(7,3),none⟩
def takeB : Move := ⟨(2,4),(1,3),none⟩
def pushC : Move := ⟨(2,4),(2,3),none⟩
def backF : Move := ⟨(4,6),(5,7),none⟩
def pushB : Move := ⟨(1,3),(1,2),none⟩
def take3 : Move := ⟨(2,3),(1,2),none⟩
def fromH : Move := ⟨(7,3),(4,6),none⟩
def fromF : Move := ⟨(5,7),(4,6),none⟩

def skipped := [b4,f3,f4]
def kept := choices.filter (fun w => decide (w ∉ skipped))
def special := [ba3,bb2,f3,f4]
def defend (w : Move) : Move :=
  if w = b4 then takeB else if w = f3 ∨ w = f4 then checkH else
  if w = b3 then pushC else if w = g3 then backF else nc6

def fifthGame (w : Move) := (request bishop w).next (defend w)
def sixth (w x : Move) := (fifthGame w).next x
def leaf (w x z : Move) := (sixth w x).next z

structure Link where
  refFirst : Move
  refSecond : Move
  refReply : Move
  reply : Move

def join (w x : Move) : Link :=
  if w = b4 then
    if x ∈ special then ⟨b3,x,take3,pushB⟩ else ⟨x,b4,takeB,defend x⟩
  else if x = g3 then ⟨g3,w,fromF,fromH⟩ else ⟨x,w,checkH,nc6⟩

def admissible (w : Move) := decide (Legal (request bishop w).pos (defend w))

def checkLink (w x : Move) : Bool :=
  let v := join w x
  let a := leaf v.refFirst v.refSecond v.refReply
  let b := leaf w x v.reply
  decide (v.refFirst ∈ kept ∧ Legal (fifthGame v.refFirst).pos v.refSecond ∧
    Legal (sixth v.refFirst v.refSecond).pos v.refReply ∧ Legal (sixth w x).pos v.reply ∧
    distinctEarlier a) && leTest .black a b

def bReplies : List Move := [
  ⟨(0,1),(0,2),none⟩,
  ⟨(0,1),(0,3),none⟩,
  ⟨(1,0),(0,2),none⟩,
  ⟨(1,0),(2,2),none⟩,
  ⟨(2,0),(0,2),none⟩,
  ⟨(2,0),(1,1),none⟩,
  ⟨(2,1),(2,2),none⟩,
  ⟨(2,1),(2,3),none⟩,
  ⟨(3,1),(3,2),none⟩,
  ⟨(3,1),(3,3),none⟩,
  ⟨(4,0),(3,0),none⟩,
  ⟨(4,0),(4,1),none⟩,
  ⟨(4,3),(4,4),none⟩,
  ⟨(5,0),(0,5),none⟩,
  ⟨(5,0),(1,4),none⟩,
  ⟨(5,0),(2,3),none⟩,
  ⟨(5,0),(3,2),none⟩,
  ⟨(5,0),(4,1),none⟩,
  ⟨(5,1),(5,2),none⟩,
  ⟨(5,1),(5,3),none⟩,
  ⟨(6,0),(4,1),none⟩,
  ⟨(6,0),(5,2),none⟩,
  ⟨(6,0),(7,2),none⟩,
  ⟨(6,1),(6,2),none⟩,
  ⟨(6,1),(6,3),none⟩,
  ⟨(7,1),(7,2),none⟩,
  ⟨(7,1),(7,3),none⟩]
def responses (w : Move) := if w = b4 then bReplies else [kd,ke,g3]

theorem size_check : kept.length = 24 ∧ kept.Nodup ∧ skipped.length = 3 ∧
    (choices.all (fun w => decide (w ∈ kept ∨ w ∈ skipped))) = true ∧
    kept.all (fun w => decide (w ∈ choices)) = true ∧
    skipped.all (fun w => decide (w ∈ choices)) = true ∧
    bReplies.length = 27 ∧ bReplies.Nodup ∧ [kd,ke,g3].Nodup := by decide +kernel

theorem legal_fifth : choices.all admissible = true := by decide +kernel

theorem exact_replies : skipped.all (fun w =>
    exactList (fifthGame w).pos (responses w)) = true := by decide +kernel

theorem links : skipped.all (fun w =>
    (responses w).all (checkLink w)) = true := by decide +kernel

theorem move_five {w : Move} (hw : w ∈ choices) :
    Legal (request bishop w).pos (defend w) :=
  of_decide_eq_true (List.all_eq_true.mp legal_fifth w hw)

theorem white_six {w : Move} (hw : w ∈ skipped) :
    ∀ x, Legal (fifthGame w).pos x ↔ x ∈ responses w :=
  exactList_spec (List.all_eq_true.mp exact_replies w hw)

#print axioms size_check
#print axioms move_five
#print axioms white_six
#print axioms links
end ChessJoin
