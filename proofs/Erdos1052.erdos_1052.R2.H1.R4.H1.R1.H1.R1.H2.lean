import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1.H2 := by
  intro M E e hprime hle
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hne).pow _ _)
  · intro q hq
    exact Nat.dvd_factorial (pow_pos (hprime q hq).pos _) (hle q hq)
