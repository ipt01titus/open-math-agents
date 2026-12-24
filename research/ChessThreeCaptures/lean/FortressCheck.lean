import FortressEscape
import FortressTable

/-! Each record covers a quiet move and every square in the 22-square region.
The test treats all enemy types as possible, even when only some can enter.
A contact consuming the final capture may still require an evasion.
-/
namespace Fortress
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def remaining (d : Color) (v : Mode) (s : Square) :=
  if layout d v s ≠ none then extra v else extra v + 1

def exchange (d : Color) (v : Mode) (s a : Square) (k : Kind) (w : Mode) :=
  canTake d (layout d v) s a k ∧
  (2 ≤ remaining d v s →
    remaining d v s = extra w + 2 ∧
    localEq d (layout d w) (put (layout d v) a s ⟨d,k⟩))

instance (d : Color) (v : Mode) (s a : Square) (k : Kind) (w : Mode) :
    Decidable (exchange d v s a k w) := by unfold exchange; infer_instance

def valid (d : Color) (v : Mode) (s : Square) (r : Nat) : Prop :=
  if r = 0 then shut d (layout d v) s
  else if r = 1 then remaining d v s = 0 ∧ harmless d (layout d v) s false
  else if r = 2 then remaining d v s = 0 ∧ canEscape d (layout d v) s
  else exchange d v s (fromCode d r) (kindAt d v (fromCode d r)) (nextCode r)

instance (d : Color) (v : Mode) (s : Square) (r : Nat) :
    Decidable (valid d v s r) := by unfold valid; infer_instance

def waiting (d : Color) (v : Mode) : Prop :=
  extra v = extra (nextWait v) ∧
  waitPlan d (layout d v) (layout d (nextWait v)) (waitFrom d v) (waitTo d v)
    (kindAt d v (waitFrom d v))

instance (d : Color) (v : Mode) : Decidable (waiting d v) := by unfold waiting; infer_instance

set_option maxHeartbeats 128000000
set_option maxRecDepth 65536
set_option synthInstance.maxSize 512

def verify (d : Color) (v : Mode) :=
  ok d (layout d v) ∧ waiting d v ∧
  ∀ s : Square, inside d s → valid d v s (response d v s)
instance (d : Color) (v : Mode) : Decidable (verify d v) := by
  unfold verify; infer_instance


private def batch (d : Color) (i : Nat) : Prop :=
  ∀ j : Fin 8, verify d (Fin.ofNat _ (8 * i + j.val))

private instance (d : Color) (i : Nat) : Decidable (batch d i) := by
  unfold batch
  infer_instance

private theorem block0 (d : Color) : batch d 0 := by cases d <;> decide +kernel
private theorem block1 (d : Color) : batch d 1 := by cases d <;> decide +kernel
private theorem block2 (d : Color) : batch d 2 := by cases d <;> decide +kernel
private theorem block3 (d : Color) : batch d 3 := by cases d <;> decide +kernel
private theorem block4 (d : Color) : batch d 4 := by cases d <;> decide +kernel
private theorem block5 (d : Color) : batch d 5 := by cases d <;> decide +kernel
private theorem block6 (d : Color) : batch d 6 := by cases d <;> decide +kernel
private theorem block7 (d : Color) : batch d 7 := by cases d <;> decide +kernel
private theorem block8 (d : Color) : batch d 8 := by cases d <;> decide +kernel
private theorem block9 (d : Color) : batch d 9 := by cases d <;> decide +kernel
private theorem block10 (d : Color) : batch d 10 := by cases d <;> decide +kernel
private theorem block11 (d : Color) : batch d 11 := by cases d <;> decide +kernel
private theorem block12 (d : Color) : batch d 12 := by cases d <;> decide +kernel
private theorem block13 (d : Color) : batch d 13 := by cases d <;> decide +kernel
private theorem block14 (d : Color) : batch d 14 := by cases d <;> decide +kernel
private theorem block15 (d : Color) : batch d 15 := by cases d <;> decide +kernel
private theorem block16 (d : Color) : batch d 16 := by cases d <;> decide +kernel
private theorem block17 (d : Color) : batch d 17 := by cases d <;> decide +kernel
private theorem block18 (d : Color) : batch d 18 := by cases d <;> decide +kernel
private theorem block19 (d : Color) : batch d 19 := by cases d <;> decide +kernel
private theorem block20 (d : Color) : batch d 20 := by cases d <;> decide +kernel
private theorem block21 (d : Color) : batch d 21 := by cases d <;> decide +kernel
private theorem block22 (d : Color) : batch d 22 := by cases d <;> decide +kernel
private theorem block23 (d : Color) : batch d 23 := by cases d <;> decide +kernel
private theorem block24 (d : Color) : batch d 24 := by cases d <;> decide +kernel
private theorem block25 (d : Color) : batch d 25 := by cases d <;> decide +kernel
private theorem block26 (d : Color) : batch d 26 := by cases d <;> decide +kernel
private theorem block27 (d : Color) : batch d 27 := by cases d <;> decide +kernel
private theorem block28 (d : Color) : batch d 28 := by cases d <;> decide +kernel
private theorem block29 (d : Color) : batch d 29 := by cases d <;> decide +kernel
private theorem block30 (d : Color) : batch d 30 := by cases d <;> decide +kernel
private theorem block31 (d : Color) : batch d 31 := by cases d <;> decide +kernel
private theorem block32 (d : Color) : batch d 32 := by cases d <;> decide +kernel
private theorem block33 (d : Color) : batch d 33 := by cases d <;> decide +kernel
private theorem block34 (d : Color) : batch d 34 := by cases d <;> decide +kernel

private theorem byIndex (p : Nat → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (h6 : p 6)
    (h7 : p 7)
    (h8 : p 8)
    (h9 : p 9)
    (h10 : p 10)
    (h11 : p 11)
    (h12 : p 12)
    (h13 : p 13)
    (h14 : p 14)
    (h15 : p 15)
    (h16 : p 16)
    (h17 : p 17)
    (h18 : p 18)
    (h19 : p 19)
    (h20 : p 20)
    (h21 : p 21)
    (h22 : p 22)
    (h23 : p 23)
    (h24 : p 24)
    (h25 : p 25)
    (h26 : p 26)
    (h27 : p 27)
    (h28 : p 28)
    (h29 : p 29)
    (h30 : p 30)
    (h31 : p 31)
    (h32 : p 32)
    (h33 : p 33)
    (h34 : p 34) (i : Fin 35) : p i.val := by
  obtain ⟨j,h⟩ := i
  change p j
  rcases j with _|j
  · exact h0
  rcases j with _|j
  · exact h1
  rcases j with _|j
  · exact h2
  rcases j with _|j
  · exact h3
  rcases j with _|j
  · exact h4
  rcases j with _|j
  · exact h5
  rcases j with _|j
  · exact h6
  rcases j with _|j
  · exact h7
  rcases j with _|j
  · exact h8
  rcases j with _|j
  · exact h9
  rcases j with _|j
  · exact h10
  rcases j with _|j
  · exact h11
  rcases j with _|j
  · exact h12
  rcases j with _|j
  · exact h13
  rcases j with _|j
  · exact h14
  rcases j with _|j
  · exact h15
  rcases j with _|j
  · exact h16
  rcases j with _|j
  · exact h17
  rcases j with _|j
  · exact h18
  rcases j with _|j
  · exact h19
  rcases j with _|j
  · exact h20
  rcases j with _|j
  · exact h21
  rcases j with _|j
  · exact h22
  rcases j with _|j
  · exact h23
  rcases j with _|j
  · exact h24
  rcases j with _|j
  · exact h25
  rcases j with _|j
  · exact h26
  rcases j with _|j
  · exact h27
  rcases j with _|j
  · exact h28
  rcases j with _|j
  · exact h29
  rcases j with _|j
  · exact h30
  rcases j with _|j
  · exact h31
  rcases j with _|j
  · exact h32
  rcases j with _|j
  · exact h33
  rcases j with _|j
  · exact h34
  omega

private theorem allBlocks (d : Color) (i : Fin 35) : batch d i.val :=
  byIndex (batch d)
    (block0 d) (block1 d) (block2 d) (block3 d) (block4 d)
    (block5 d) (block6 d) (block7 d) (block8 d) (block9 d)
    (block10 d) (block11 d) (block12 d) (block13 d) (block14 d)
    (block15 d) (block16 d) (block17 d) (block18 d) (block19 d)
    (block20 d) (block21 d) (block22 d) (block23 d) (block24 d)
    (block25 d) (block26 d) (block27 d) (block28 d) (block29 d)
    (block30 d) (block31 d) (block32 d) (block33 d) (block34 d)
    i

theorem verified (d : Color) (v : Mode) : verify d v := by
  let i : Fin 35 := ⟨v.val / 8, by omega⟩
  let j : Fin 8 := ⟨v.val % 8, by omega⟩
  have e : Fin.ofNat 278 (8 * i.val + j.val) = v := by
    apply Fin.ext
    have eq : 8 * i.val + j.val = v.val := by dsimp [i,j]; omega
    change (8 * i.val + j.val) % 278 = v.val
    rw [eq,Nat.mod_eq_of_lt v.isLt]
  have ok := allBlocks d i j
  rwa [e] at ok

theorem layouts (d : Color) (v : Mode) : ok d (layout d v) := (verified d v).1
theorem quietTable (d : Color) (v : Mode) : waiting d v := (verified d v).2.1
theorem responseTable (d : Color) (v : Mode) (s : Square) (n : inside d s) :
    valid d v s (response d v s) := (verified d v).2.2 s n

#print axioms verified
end Fortress
