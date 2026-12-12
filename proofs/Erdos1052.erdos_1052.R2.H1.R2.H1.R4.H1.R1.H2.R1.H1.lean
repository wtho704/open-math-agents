import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

-- The order divides both twice a and the totient of q squared.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H2_R1.H1 := by
  intro q a hq h2 ha
  by_cases hqa : q ∣ a
  · exact Or.inl hqa
  right
  have hc : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq.odd_of_ne_two h2)
  have hn : (2 : ZMod (q^2))^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    push_cast at h
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have ho : orderOf (2 : ZMod (q^2)) ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hn, neg_sq, one_pow]
  have htot : orderOf (2 : ZMod (q^2)) ∣ q*(q-1) := by
    have ht := Nat.ModEq.pow_totient (hc.pow_right 2)
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2-1 = 1 by decide, pow_one] at ht
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hcop : (2*a).Coprime q :=
    hc.mul_left (hq.coprime_iff_not_dvd.mpr hqa).symm
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((hcop.of_dvd_left ho).dvd_of_dvd_mul_left htot)
  apply (Nat.modEq_iff_dvd' (show 1 ≤ 2^(q-1) from Nat.succ_le_of_lt (pow_pos (by decide) _))).mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using hpow.symm
