import Table28

/-! The two remaining coverage statements. The table entries have already
been ruled out by the kernel, including every relabelling. -/
open SimpleGraph RamseyNumbers
namespace CleanRoot

theorem by_cover (three : Cover table 3 35) (four : Cover table 4 30) :
    classicalRamsey 3 8 = 28 :=
  by_windows (window_of_cover audit three) (window_of_cover audit four)

theorem step_by_cover (three : Cover table 3 35) (four : Cover table 4 30) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1 :=
  step (below_of_window (window_of_cover audit three))
    (four_of_window (window_of_cover audit four))

#print axioms by_cover
#print axioms step_by_cover
end CleanRoot
