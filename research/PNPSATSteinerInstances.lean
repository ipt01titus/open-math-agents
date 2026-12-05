import PNPSATSteinerScore

/-! Explicit score optima of the two order-15 designs, with a binary elimination certificate.
    Point labels in the accompanying Python and report are one greater than these Fin indices. -/
namespace OMA.SteinerScore.Instances
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

private def geometricRows (i : Fin 35) : Finset (Fin 15) :=
  (#[{0, 1, 2},
    {0, 3, 4},
    {0, 5, 6},
    {0, 7, 8},
    {0, 9, 10},
    {0, 11, 12},
    {0, 13, 14},
    {1, 3, 5},
    {1, 4, 6},
    {1, 7, 9},
    {1, 8, 10},
    {1, 11, 13},
    {1, 12, 14},
    {2, 3, 6},
    {2, 4, 5},
    {2, 7, 10},
    {2, 8, 9},
    {2, 11, 14},
    {2, 12, 13},
    {3, 7, 11},
    {3, 8, 12},
    {3, 9, 13},
    {3, 10, 14},
    {4, 7, 12},
    {4, 8, 11},
    {4, 9, 14},
    {4, 10, 13},
    {5, 7, 13},
    {5, 8, 14},
    {5, 9, 11},
    {5, 10, 12},
    {6, 7, 14},
    {6, 8, 13},
    {6, 9, 12},
    {6, 10, 11}] : Array (Finset (Fin 15)))[i.val]!

private def tradedRows (i : Fin 35) : Finset (Fin 15) :=
  (#[{0, 1, 9},
    {0, 2, 10},
    {0, 3, 4},
    {0, 5, 6},
    {0, 7, 11},
    {0, 8, 12},
    {0, 13, 14},
    {1, 2, 7},
    {1, 3, 6},
    {1, 4, 5},
    {1, 8, 10},
    {1, 11, 13},
    {1, 12, 14},
    {2, 3, 5},
    {2, 4, 6},
    {2, 8, 9},
    {2, 11, 14},
    {2, 12, 13},
    {3, 7, 8},
    {3, 9, 13},
    {3, 10, 14},
    {3, 11, 12},
    {4, 7, 14},
    {4, 8, 11},
    {4, 9, 12},
    {4, 10, 13},
    {5, 7, 13},
    {5, 8, 14},
    {5, 9, 11},
    {5, 10, 12},
    {6, 7, 12},
    {6, 8, 13},
    {6, 9, 14},
    {6, 10, 11},
    {7, 9, 10}] : Array (Finset (Fin 15)))[i.val]!

private def unitCertificate (i : Fin 15) : Finset (Fin 35) :=
  (#[{1, 3, 4, 7, 8, 10, 11, 18, 26},
    {1, 2, 4, 6, 7, 10, 11, 18, 22},
    {2, 6, 13, 22, 26},
    {3, 4, 8, 11, 26},
    {1, 2, 7, 10, 18},
    {2, 3, 4, 6, 8, 11, 22},
    {1, 2, 3, 6, 7, 10, 18, 22, 26},
    {1, 4, 10, 11, 13, 18, 26},
    {1, 3, 8, 10, 13},
    {0, 2, 3, 6, 8, 22, 26},
    {2, 3, 4, 6, 7, 8, 10, 11, 13, 18, 22},
    {3, 4, 7, 8, 13},
    {4, 5, 7, 11, 13, 18, 26},
    {1, 2, 3, 6, 8, 10, 13, 18, 22},
    {2, 4, 7, 11, 13, 22, 26}] : Array (Finset (Fin 35)))[i.val]!

private def designOfRows (rows : Fin 35 → Finset (Fin 15))
    (three : ∀ i, (rows i).card=3)
    (regular : ∀ x : Fin 15, (∑ i : Fin 35, (if x ∈ rows i then 1 else 0 : ℕ)) = 7)
    (pairs : ∀ a b : Fin 15, a ≠ b →
      (∑ i : Fin 35, (if a ∈ rows i ∧ b ∈ rows i then 1 else 0 : ℕ)) = 1) :
    Design (Fin 15) (Fin 35) where
  row := rows
  three := three
  degree := 7
  regular := regular
  pair p h := by
    refine Eq.trans ?_ (pairs p.1 p.2 h)
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : p.1 ∈ rows i ∧ p.2 ∈ rows i
    · rw [if_pos (Finset.mem_offDiag.mpr ⟨ha.1,ha.2,h⟩), if_pos ha]
    · have hn : p ∉ (rows i).offDiag := fun hp =>
        ha ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
      rw [if_neg hn, if_neg ha]

private theorem geometric_three : ∀ i, (geometricRows i).card=3 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem geometric_regular : ∀ x : Fin 15, (∑ i : Fin 35, (if x ∈ geometricRows i then 1 else 0 : ℕ)) = 7 := by
  intro x
  fin_cases x <;> decide +kernel

private theorem geometric_pair : ∀ a b : Fin 15, a ≠ b →
    (∑ i : Fin 35, (if a ∈ geometricRows i ∧ b ∈ geometricRows i then 1 else 0 : ℕ)) = 1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide +kernel

def geometric := designOfRows geometricRows geometric_three geometric_regular geometric_pair

private theorem traded_three : ∀ i, (tradedRows i).card=3 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem traded_regular : ∀ x : Fin 15, (∑ i : Fin 35, (if x ∈ tradedRows i then 1 else 0 : ℕ)) = 7 := by
  intro x
  fin_cases x <;> decide +kernel

private theorem traded_pair : ∀ a b : Fin 15, a ≠ b →
    (∑ i : Fin 35, (if a ∈ tradedRows i ∧ b ∈ tradedRows i then 1 else 0 : ℕ)) = 1 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact False.elim (hab rfl) | decide +kernel

def traded := designOfRows tradedRows traded_three traded_regular traded_pair

private def chosen : Finset (Fin 15) := {0, 1, 2, 3, 4, 5, 6}

theorem geometric_optimum :
    (∀ T, geometric.count T 1 ≤ 28) ∧ ∃ T, geometric.count T 1 = 28 := by
  constructor
  · intro T
    have h := geometric.score_ceiling T
    change 2*geometric.count T 1 ≤ 7*(7+1) at h
    omega
  · exact ⟨chosen, by decide +kernel⟩

private theorem certificate_valid : ∀ p x : Fin 15,
    (∑ i ∈ unitCertificate p, (if x ∈ tradedRows i then 1 else 0 : ℕ)) % 2 =
    (if x=p then 1 else 0) := by
  intro p x
  fin_cases p <;> fin_cases x <;> decide +kernel

theorem traded_optimum :
    (∀ T, traded.count T 1 ≤ 25) ∧ ∃ T, traded.count T 1 = 25 := by
  constructor
  · exact traded.order15_cert_bound (by decide +kernel) rfl unitCertificate certificate_valid
  · exact ⟨chosen, by decide +kernel⟩

end OMA.SteinerScore.Instances

#print axioms OMA.SteinerScore.Instances.geometric_optimum
#print axioms OMA.SteinerScore.Instances.traded_optimum
