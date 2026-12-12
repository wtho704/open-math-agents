import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1.H1 := by
  intro r n hr h2 h
  by_contra! hn
  have : Fact r.Prime := ⟨hr⟩
  have hz : (2 : ZMod r) ≠ 0 := by
    have hnd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h2
    simpa using mt (ZMod.natCast_eq_zero_iff 2 r).mp hnd
  have hd : r ∣ 2 ^ (r - 1) * (r - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hr.one_lt.le,
      Nat.cast_one, ZMod.natCast_self, ZMod.pow_card_sub_one_eq_one hz]
    ring
  have hq := h (r - 1) (by omega)
  have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
  have hp : 1 < (2 : ℕ) ^ (r - 1) := one_lt_pow₀ (by decide) (by omega)
  have hm := Nat.mul_lt_mul_of_pos_right hp (show 0 < r - 1 by omega)
  omega
