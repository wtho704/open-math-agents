import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H2_R1.H1 := by
  intro q a hq hq2 h
  by_cases ha : q ∣ a
  · exact Or.inl ha
  right
  have hc : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq.odd_of_ne_two hq2)
  let x : ZMod (q ^ 2) := 2
  have hx : x ^ a = -1 := by
    rw [← add_eq_zero_iff_eq_neg, add_comm]
    simpa [x] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hda : orderOf x ∣ a * 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hx]
    norm_num
  have hco : Nat.Coprime q (orderOf x) := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    rcases hq.dvd_mul.mp (hd.trans hda) with hd' | hd'
    · exact ha hd'
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd')
  have he := Nat.ModEq.pow_totient (hc.pow_right 2)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one,
    Nat.totient_prime_pow_succ hq 1, pow_one] at he
  have hd : orderOf x ∣ q * (q - 1) := orderOf_dvd_of_pow_eq_one (by simpa [x] using he)
  have hq1 : x ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hco.symm.dvd_of_dvd_mul_left hd)
  have hle : 1 ≤ (2 : ℕ) ^ (q - 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [← Nat.modEq_iff_dvd' hle, ← ZMod.natCast_eq_natCast_iff]
  simpa [x] using hq1.symm
