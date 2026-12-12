import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro q p a hq hq2 h
  dsimp only
  rw [ZMod.natCast_mod]
  have hm : (1 : ZMod q) + (p : ZMod q)^a = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_factorization_pos h.ne')
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, eq_neg_of_add_eq_zero_right hm]
    norm_num
  · intro hd
    rw [orderOf_dvd_iff_pow_eq_one.mp hd] at hm
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa [one_add_one_eq_two] using hm)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
