import Engine

/-! Row supersets and incidence bounds used to enumerate good profiles. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

structure Pool where
  size : Nat
  rows : Nat
  moves : Nat
  cols : Nat
  meet : Nat

def row (r : Pool) (i : Nat) := (r.rows >>> (17*i)) % 2^17
def move (r : Pool) (i v : Nat) := (r.moves >>> (7*(17*i+v))) % 128
def col (r : Pool) (v : Nat) := (r.cols >>> (r.size*v)) % 2^r.size
def hits (r : Pool) (k : Nat) := (r.meet >>> (r.size*k)) % 2^r.size

def checkMove (g : Code) (r : Pool) (i : Fin r.size) (v : X) : Bool :=
  let j := move r i.val v.val
  let m := row r i.val
  let target := row r j
  decide (j < r.size) && target.testBit v.val &&
    small (m ^^^ (m &&& g[v.val]?.getD 0)) target

def checkCol (r : Pool) (i : Fin r.size) (v : X) : Bool :=
  !((row r i.val).testBit v.val) || (col r v.val).testBit i.val

def checkHits (d : Book) (r : Pool) (k : Fin d.len) (v : X) : Bool :=
  !((points d k.val).testBit v.val) || small (col r v.val) (hits r k.val)

structure Valid (g : Code) (d : Book) (r : Pool) : Prop where
  pos : 0 < r.size
  step : ∀ i v, checkMove g r i v = true
  columns : ∀ i v, checkCol r i v = true
  masks : ∀ k v, checkHits d r k v = true

variable {g : Code} {d : Book} {r : Pool}

theorem assign (ok : Valid g d r) (S : Finset X) (st : Stable g S) :
    ∃ i : Fin r.size, ∀ v ∈ S, (row r i.val).testBit v.val = true := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨0,ok.pos⟩,by simp⟩
  | @insert v S fresh ih =>
    obtain ⟨i,sub⟩ := ih (fun a ha b hb => st a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have step := ok.step i v
    simp only [checkMove,Bool.and_eq_true,decide_eq_true_eq] at step
    refine ⟨⟨_,step.1.1⟩,?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact step.1.2
    · apply incl step.2
      have ne : v ≠ w := fun eq => fresh (eq.symm ▸ hw)
      have e := st v (mem_insert_self ..) w (mem_insert_of_mem hw) ne
      unfold edge at e
      simp only [Nat.testBit_xor,Nat.testBit_and,e,sub w hw]
      decide

theorem hits_mem (ok : Valid g d r) (i : Fin r.size) (k : Fin d.len) (v : X)
    (h : (row r i.val).testBit v.val = true)
    (s : (points d k.val).testBit v.val = true) :
    (hits r k.val).testBit i.val = true := by
  have a := ok.columns i v
  have b := ok.masks k v
  simp [checkCol,h] at a
  simp [checkHits,s] at b
  exact incl b a

end TwoContacts.Kernel
