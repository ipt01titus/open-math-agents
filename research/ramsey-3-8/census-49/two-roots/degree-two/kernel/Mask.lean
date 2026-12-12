import Groups

/-! Bit masks for the seven by seventeen incidence rectangle. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def loc (i : L) (v : X) := 17*i.val+v.val
def tile (m : Nat) := m * 5070641086834295431116749930497

theorem tile_bit (m : Nat) (h : m < 2^17) (i : L) (v : X) :
    (tile m).testBit (loc i v) = m.testBit v.val := by
  have slice : ((tile m >>> (17*i.val)) % 2^17) = m := by
    unfold tile
    rw [Nat.shiftRight_eq_div_pow]
    have d : m * 5070641086834295431116749930497 / 2^(17*i.val) =
        m * (5070641086834295431116749930497 / 2^(17*i.val)) := by
      fin_cases i <;> norm_num <;> omega
    rw [d,Nat.mul_mod]
    have r : 5070641086834295431116749930497 / 2^(17*i.val) % 2^17 = 1 := by
      fin_cases i <;> decide
    rw [r,Nat.mod_eq_of_lt h,Nat.mul_one,Nat.mod_eq_of_lt h]
  have b := congrArg (fun z : Nat => z.testBit v.val) slice
  simpa only [loc,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show decide (v.val < 17) = true
    from decide_eq_true v.isLt,Bool.true_and] using b

def byRow (k : Nat) := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff80003ffffffffffffffffffffe0000fffffffffffffffffffffffffc00000000fffffffffffffffff00007ffffffffffffffffffffffffe0000ffff80003ffffffffffffffffc00000000fffffffffffffffffffff8000000000000ffffffffffffe0000fffffffffffffffffffffffffc0001ffffffff80003ffffffffffff80003fffe0000fffffffffffffffff00007fffc00000000ffffffffffffe000000007ffffffffffffffffffffc00000000ffff80003ffffffffffff8000000000000fffffffffffffffff00000000000000000ffffffffc0001fffffffffffffffffffffffff80003ffffffffffff80003ffffffff00007fffffffe0000ffffffffffffe0000ffffffffc00000000ffffffffc0001ffff00007ffffffffffffffff80003fffe0000ffff80003ffffffff00007fffc00000000ffffffffffffe0000ffff8000000000000ffffffffc00000000fffffffffffffffffffff800000001ffffffff80003ffffffff000000003fffe0000ffffffffffffe000000007fffc00000000ffffffffc0000000000007ffffffffffffffff8000000000000ffff80003ffffffff00000000000000000ffffffffffffe000000000000000000000ffff80003fffffffffffffffffffffffff00007ffffffffffffffff80003fffe0000ffffffffffffe0000ffffffffc0001ffffffffffffc00000000ffff80003ffffffff00007ffffffffffff00007fffffffe0000ffff80003fffe0000ffffffffc00000000ffffffffc0001ffffffff8000000000000ffff80003fffe0000fffffffffffffffff00007fffc0001ffffffff80003fffe0000ffff80003fffe0000ffffffffc0001ffff00007fffc00000000ffff80003fffe000000007ffffffffffff00007fffc00000000ffff80003fffe0000ffff8000000000000ffffffffc0001ffff00000000000000000ffff800000001fffffffffffffffffffff000000003ffffffffffff80003fffe000000007fffffffe0000ffffffffc00000000ffffffffc00000000ffff800000001ffff00007ffffffffffff000000003fffe0000ffff80003fffe000000007fffc00000000ffffffffc00000000ffff8000000000000ffff8000000000000fffffffffffffffff0000000000001ffffffff80003fffe0000000000003fffe0000ffffffffc0000000000007fffc00000000ffff800000000000000007ffffffffffff00000000000000000ffff80003fffe000000000000000000000ffffffffc000000000000000000000000000007ffffffffffffffffffffffffe0000fffffffffffffffffffff800000001ffffffffffffffffe0000ffff80003ffffffffffffffffc0000000000007ffffffffffff00007fffffffe0000ffffffffffffe0000ffff800000001ffffffffffffc00000000ffff80003ffffffffffff800000000000000007fffffffe0000ffffffffffffe0000ffffffffc0001ffffffff800000001ffffffff80003fffe0000ffff80003ffffffff00007fffc0000000000007fffffffe000000007fffffffe0000ffffffffc00000000ffff800000001ffffffff8000000000000ffff80003ffffffff0000000000000000000007fffc0001ffffffffffffffffe0000ffff80003ffffffffffff800000001ffff00007fffffffe0000ffff80003fffe0000ffffffffc0000000000007fffc0001ffff00007fffffffe0000ffff80003fffe0000ffff800000001ffff00007fffc00000000ffff80003fffe0000ffff800000000000000007fffc00000000ffffffffffffe0000ffff800000001ffffffff800000001ffff000000003fffe0000ffff80003fffe000000007fffc0000000000007fffc0000000000007fffffffe0000ffff8000000000000ffff800000001ffff00000000000000000ffff80003fffe000000000000000000000000000003ffffffffffffffffffffe000000007ffffffffffffffff8000000000000ffffffffffffe0000ffff800000001ffffffffffffc00000000000000003ffffffff00007fffffffe000000007fffffffe0000ffff8000000000000ffffffffc00000000ffff800000001ffffffff8000000000000000000003fffe0000ffffffffffffe000000007fffc0001ffffffff8000000000000ffff80003fffe0000ffff800000001ffff00007fffc00000000000000003fffe000000007fffffffe000000007fffc00000000ffff8000000000000ffff8000000000000ffff800000001ffff000000000000000000000000000001ffffffffffffffffe0000000000003ffffffffffff800000000000000007fffffffe0000ffff8000000000000ffffffffc000000000000000000001ffff00007fffffffe0000000000003fffe0000ffff800000000000000007fffc00000000ffff8000000000000ffff800000000000000000000000000000ffffffffffffe00000000000000001ffffffff8000000000000000000003fffe0000ffff800000000000000007fffc000000000000000000000000000007fffffffe000000000000000000000ffff800000000000000000000000000000ffff800000000000000000000000000000 >>> (119*k)) % 2^119
def rowSize (k : Nat) := (0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3*k)) % 8

def pick {n : Nat} (m : Nat) : Finset (Fin n) :=
  univ.filter (fun x => m.testBit x.val)

theorem mem_pick {n m : Nat} {i : Fin n} : i ∈ pick m ↔ m.testBit i.val = true := by
  simp [pick]

set_option maxHeartbeats 0 in
theorem sizes : ∀ k : Fin 128, (pick (n:=7) k.val).card = rowSize k.val := by decide +kernel

set_option maxHeartbeats 0 in
theorem row_bits : ∀ (k : Fin 128) (i : L) (v : X),
    (byRow k.val).testBit (loc i v) = k.val.testBit i.val := by decide +kernel

def small (m n : Nat) : Bool := (m &&& n) == m

lemma incl {m n j : Nat} (h : small m n = true) (b : m.testBit j = true) :
    n.testBit j = true := by
  have he := congrArg (fun x : Nat => x.testBit j) (show m &&& n = m from beq_iff_eq.mp h)
  simpa [Nat.testBit_and,b] using he

def RepresentsRows (t : Nat) (T : Rows) : Prop :=
  ∀ i v, v ∈ T i → t.testBit (loc i v) = true

structure Book where
  len : Nat
  data : Nat

def entry (d : Book) (k : Nat) := d.data >>> (20*k)
def points (d : Book) (k : Nat) := entry d k % 2^17
def weight (d : Book) (k : Nat) := (entry d k >>> 17) % 8
def Sound (g : Code) (d : Book) : Prop :=
  ∀ k : Fin d.len,
    let S := pick (n:=17) (points d k.val)
    S.card = weight d k.val ∧ Stable g S

def test (g : Code) (d : Book) (k : Nat) : Bool :=
  let S := pick (n:=17) (points d k)
  let xs := (List.finRange 17).filter (fun i => decide (i ∈ S))
  S.card == weight d k && xs.all (fun i => xs.all (fun j => !(edge g i j)))

theorem sound_of_test {g : Code} {d : Book} (h : ∀ k : Fin d.len, test g d k.val = true) :
    Sound g d := by
  intro k
  have a := h k
  simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and,Bool.not_eq_true'] at a
  exact ⟨a.1,fun i hi j hj _ => a.2 i hi j hj⟩

end TwoContacts.Kernel
