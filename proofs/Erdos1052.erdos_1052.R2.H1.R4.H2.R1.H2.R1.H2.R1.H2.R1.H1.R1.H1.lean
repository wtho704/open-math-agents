import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The given power is minus one modulo q, which is distinct from one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro q p a hq h2 h
  have hd := Nat.dvd_of_factorization_pos h.ne'
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have he : (p : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_right hz
  dsimp only
  rw [ZMod.natCast_mod]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,he]
    norm_num
  · intro ha
    rw [orderOf_dvd_iff_pow_eq_one.mp ha] at hz
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using hz)
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one)
