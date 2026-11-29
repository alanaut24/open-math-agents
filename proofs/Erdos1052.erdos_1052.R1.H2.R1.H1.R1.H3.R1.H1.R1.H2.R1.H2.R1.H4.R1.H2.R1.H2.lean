import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/- The finite residue is 3^128 mod257 =256. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  change 257 ∣ 1 + 3 ^ 128
  decide +kernel
