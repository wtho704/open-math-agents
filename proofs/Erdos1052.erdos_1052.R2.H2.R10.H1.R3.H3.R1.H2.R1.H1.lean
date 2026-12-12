import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H1 := by
  intro r ho hr h37
  have h17 : Nat.Prime 17 := by decide
  letI : Fact (Nat.Prime 17) := ⟨h17⟩
  have hnd : ¬ 17 ∣ r := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq h17 hr).mp h
    omega
  have hv : padicValNat 17 (2^(4*r)+1) = 1 := by
    have hv := padicValNat.pow_add_pow (show Odd 17 by decide)
      (by decide : 17 ∣ 16 + 1) (by decide : ¬ 17 ∣ 16) ho
    rw [one_pow, padicValNat.eq_zero_of_not_dvd hnd, Nat.add_zero,
      show 16 + 1 = 17 by rfl, padicValNat.self (by decide)] at hv
    rw [pow_mul]
    exact hv
  have hn : 2 ^ (4 * r) + 1 ≠ 0 := by positivity
  have hd : 17^1 ∣ 2^(4*r)+1 := (padicValNat_dvd_iff_le hn).mpr hv.ge
  rw [pow_one] at hd
  obtain ⟨b,hb⟩ := hd
  refine ⟨b, hb, fun h => ?_⟩
  have hd2 : 17^2 ∣ 2^(4*r)+1 := by
    rw [hb, sq]
    exact Nat.mul_dvd_mul_left _ h
  have h2 := (padicValNat_dvd_iff_le hn).mp hd2
  omega
