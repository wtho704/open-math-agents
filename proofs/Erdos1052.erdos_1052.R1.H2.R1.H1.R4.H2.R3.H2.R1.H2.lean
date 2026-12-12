import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1.H2 := by
  intro n hn
  exact OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
