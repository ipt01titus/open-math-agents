import EC
namespace EC
def source : List Nat := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem classes : (List.range 1024).filter (fun x => live 10 x 0 == 1) = source := by
  decide +kernel
def starts (s : Nat) := (source.filter (fun x => 27*Leaf.count 10 x - 170 == s)).length
theorem distribution : starts 19=30 ∧ starts 46=25 ∧ starts 73=8 ∧ starts 100=1 := by
  decide +kernel
end EC
#print axioms EC.classes
#print axioms EC.distribution
