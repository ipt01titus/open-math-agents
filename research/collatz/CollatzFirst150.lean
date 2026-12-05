import CollatzCountCertificate

namespace CollatzGuardedSwitch.CountCrossing
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem hCCReplay2 : chunk (replayInitial) 8 2=true := by decide +kernel
theorem hCCReplay258 : chunk (replayInitial) 8 258=true := by decide +kernel
theorem hCCReplay514 : chunk (replayInitial) 8 514=true := by decide +kernel
theorem hCCReplay770 : chunk (replayInitial) 8 770=true := by decide +kernel
theorem hCCReplay1026 : chunk (replayInitial) 8 1026=true := by decide +kernel
theorem hCCReplay1282 : chunk (replayInitial) 8 1282=true := by decide +kernel
theorem hCCReplay1538 : chunk (replayInitial) 8 1538=true := by decide +kernel
theorem hCCReplay1794 : chunk (replayInitial) 8 1794=true := by decide +kernel
theorem hCCReplay2050 : chunk (replayInitial) 8 2050=true := by decide +kernel
theorem hCCReplay2306 : chunk (replayInitial) 8 2306=true := by decide +kernel
theorem hCCReplay2562 : chunk (replayInitial) 8 2562=true := by decide +kernel
theorem hCCReplay2818 : chunk (replayInitial) 8 2818=true := by decide +kernel
theorem hCCReplay3074 : chunk (replayInitial) 8 3074=true := by decide +kernel
theorem hCCReplay3330 : chunk (replayInitial) 8 3330=true := by decide +kernel
theorem hCCReplay3586 : chunk (replayInitial) 8 3586=true := by decide +kernel
theorem hCCReplay3842 : chunk (replayInitial) 8 3842=true := by decide +kernel
theorem hCCReplay4098 : chunk (replayInitial) 8 4098=true := by decide +kernel
theorem hCCReplay4354 : chunk (replayInitial) 8 4354=true := by decide +kernel
theorem hCCReplay4610 : chunk (replayInitial) 8 4610=true := by decide +kernel
theorem hCCReplay4866 : chunk (replayInitial) 8 4866=true := by decide +kernel
theorem hCCReplay5122 : chunk (replayInitial) 8 5122=true := by decide +kernel
theorem hCCReplay5378 : chunk (replayInitial) 8 5378=true := by decide +kernel
theorem hCCReplay5634 : chunk (replayInitial) 8 5634=true := by decide +kernel
theorem hCCReplay5890 : chunk (replayInitial) 8 5890=true := by decide +kernel
theorem hCCReplay6146 : chunk (replayInitial) 8 6146=true := by decide +kernel
theorem hCCReplay6402 : chunk (replayInitial) 8 6402=true := by decide +kernel
theorem hCCReplay6658 : chunk (replayInitial) 7 6658=true := by decide +kernel
theorem hCCReplay6786 : chunk (replayInitial) 5 6786=true := by decide +kernel
theorem hCCReplay6818 : chunk (replayInitial) 4 6818=true := by decide +kernel
theorem hCCReplay6834 : chunk (replayInitial) 2 6834=true := by decide +kernel
theorem hCCReplay6838 : chunk (replayInitial) 1 6838=true := by decide +kernel
theorem hCCReplay6840 : chunk (replayInitial) 0 6840=true := by decide +kernel
theorem hCCRad0 : chunk (fun p => decide (threshold p≤6841)) 4 0=true := by decide +kernel
theorem hCCRad16 : chunk (fun p => decide (threshold p≤6841)) 4 16=true := by decide +kernel
theorem hCCRad32 : chunk (fun p => decide (threshold p≤6841)) 4 32=true := by decide +kernel
theorem hCCRad48 : chunk (fun p => decide (threshold p≤6841)) 4 48=true := by decide +kernel
theorem hCCRad64 : chunk (fun p => decide (threshold p≤6841)) 4 64=true := by decide +kernel
theorem hCCRad80 : chunk (fun p => decide (threshold p≤6841)) 4 80=true := by decide +kernel
theorem hCCRad96 : chunk (fun p => decide (threshold p≤6841)) 4 96=true := by decide +kernel
theorem hCCRad112 : chunk (fun p => decide (threshold p≤6841)) 4 112=true := by decide +kernel
theorem hCCRad128 : chunk (fun p => decide (threshold p≤6841)) 4 128=true := by decide +kernel
theorem hCCRad144 : chunk (fun p => decide (threshold p≤6841)) 2 144=true := by decide +kernel
theorem hCCRad148 : chunk (fun p => decide (threshold p≤6841)) 1 148=true := by decide +kernel
theorem hCCRad150 : chunk (fun p => decide (threshold p≤6841)) 0 150=true := by decide +kernel

private theorem certReplay (n : Nat) (lo : 2≤n) (hi : n<6841) : replayInitial n=true := by
  by_cases b2 : n < 258
  · exact chunk_sound (replayInitial) 8 2 hCCReplay2 n (by omega) (by omega)
  by_cases b258 : n < 514
  · exact chunk_sound (replayInitial) 8 258 hCCReplay258 n (by omega) (by omega)
  by_cases b514 : n < 770
  · exact chunk_sound (replayInitial) 8 514 hCCReplay514 n (by omega) (by omega)
  by_cases b770 : n < 1026
  · exact chunk_sound (replayInitial) 8 770 hCCReplay770 n (by omega) (by omega)
  by_cases b1026 : n < 1282
  · exact chunk_sound (replayInitial) 8 1026 hCCReplay1026 n (by omega) (by omega)
  by_cases b1282 : n < 1538
  · exact chunk_sound (replayInitial) 8 1282 hCCReplay1282 n (by omega) (by omega)
  by_cases b1538 : n < 1794
  · exact chunk_sound (replayInitial) 8 1538 hCCReplay1538 n (by omega) (by omega)
  by_cases b1794 : n < 2050
  · exact chunk_sound (replayInitial) 8 1794 hCCReplay1794 n (by omega) (by omega)
  by_cases b2050 : n < 2306
  · exact chunk_sound (replayInitial) 8 2050 hCCReplay2050 n (by omega) (by omega)
  by_cases b2306 : n < 2562
  · exact chunk_sound (replayInitial) 8 2306 hCCReplay2306 n (by omega) (by omega)
  by_cases b2562 : n < 2818
  · exact chunk_sound (replayInitial) 8 2562 hCCReplay2562 n (by omega) (by omega)
  by_cases b2818 : n < 3074
  · exact chunk_sound (replayInitial) 8 2818 hCCReplay2818 n (by omega) (by omega)
  by_cases b3074 : n < 3330
  · exact chunk_sound (replayInitial) 8 3074 hCCReplay3074 n (by omega) (by omega)
  by_cases b3330 : n < 3586
  · exact chunk_sound (replayInitial) 8 3330 hCCReplay3330 n (by omega) (by omega)
  by_cases b3586 : n < 3842
  · exact chunk_sound (replayInitial) 8 3586 hCCReplay3586 n (by omega) (by omega)
  by_cases b3842 : n < 4098
  · exact chunk_sound (replayInitial) 8 3842 hCCReplay3842 n (by omega) (by omega)
  by_cases b4098 : n < 4354
  · exact chunk_sound (replayInitial) 8 4098 hCCReplay4098 n (by omega) (by omega)
  by_cases b4354 : n < 4610
  · exact chunk_sound (replayInitial) 8 4354 hCCReplay4354 n (by omega) (by omega)
  by_cases b4610 : n < 4866
  · exact chunk_sound (replayInitial) 8 4610 hCCReplay4610 n (by omega) (by omega)
  by_cases b4866 : n < 5122
  · exact chunk_sound (replayInitial) 8 4866 hCCReplay4866 n (by omega) (by omega)
  by_cases b5122 : n < 5378
  · exact chunk_sound (replayInitial) 8 5122 hCCReplay5122 n (by omega) (by omega)
  by_cases b5378 : n < 5634
  · exact chunk_sound (replayInitial) 8 5378 hCCReplay5378 n (by omega) (by omega)
  by_cases b5634 : n < 5890
  · exact chunk_sound (replayInitial) 8 5634 hCCReplay5634 n (by omega) (by omega)
  by_cases b5890 : n < 6146
  · exact chunk_sound (replayInitial) 8 5890 hCCReplay5890 n (by omega) (by omega)
  by_cases b6146 : n < 6402
  · exact chunk_sound (replayInitial) 8 6146 hCCReplay6146 n (by omega) (by omega)
  by_cases b6402 : n < 6658
  · exact chunk_sound (replayInitial) 8 6402 hCCReplay6402 n (by omega) (by omega)
  by_cases b6658 : n < 6786
  · exact chunk_sound (replayInitial) 7 6658 hCCReplay6658 n (by omega) (by omega)
  by_cases b6786 : n < 6818
  · exact chunk_sound (replayInitial) 5 6786 hCCReplay6786 n (by omega) (by omega)
  by_cases b6818 : n < 6834
  · exact chunk_sound (replayInitial) 4 6818 hCCReplay6818 n (by omega) (by omega)
  by_cases b6834 : n < 6838
  · exact chunk_sound (replayInitial) 2 6834 hCCReplay6834 n (by omega) (by omega)
  by_cases b6838 : n < 6840
  · exact chunk_sound (replayInitial) 1 6838 hCCReplay6838 n (by omega) (by omega)
  by_cases b6840 : n < 6841
  · exact chunk_sound (replayInitial) 0 6840 hCCReplay6840 n (by omega) (by omega)
  omega

private theorem certRad (n : Nat) (lo : 0≤n) (hi : n<151) : decide (threshold n≤6841)=true := by
  by_cases b0 : n < 16
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 0 hCCRad0 n (by omega) (by omega)
  by_cases b16 : n < 32
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 16 hCCRad16 n (by omega) (by omega)
  by_cases b32 : n < 48
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 32 hCCRad32 n (by omega) (by omega)
  by_cases b48 : n < 64
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 48 hCCRad48 n (by omega) (by omega)
  by_cases b64 : n < 80
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 64 hCCRad64 n (by omega) (by omega)
  by_cases b80 : n < 96
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 80 hCCRad80 n (by omega) (by omega)
  by_cases b96 : n < 112
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 96 hCCRad96 n (by omega) (by omega)
  by_cases b112 : n < 128
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 112 hCCRad112 n (by omega) (by omega)
  by_cases b128 : n < 144
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 4 128 hCCRad128 n (by omega) (by omega)
  by_cases b144 : n < 148
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 2 144 hCCRad144 n (by omega) (by omega)
  by_cases b148 : n < 150
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 1 148 hCCRad148 n (by omega) (by omega)
  by_cases b150 : n < 151
  · exact chunk_sound (fun p => decide (threshold p≤6841)) 0 150 hCCRad150 n (by omega) (by omega)
  omega

theorem first_150 (n t : Nat) (hn : 1<n) (count : P t n≤150) (yes : crossing n t)
    (first : ∀ i<t, ¬crossing n i) : smaller n (F t n) := by
  by_cases small : n<6841
  · exact small_first n (by omega) (certReplay n (by omega) small) t yes first
  · have c := certRad (P t n) (by omega) (by omega)
    simp only [decide_eq_true_eq] at c
    exact conditional_first n (by omega) t (by omega) yes first
#print axioms first_150
end CollatzGuardedSwitch.CountCrossing
