import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Eliminate the factor q in the totient using the other order bound. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H2_R1.H1 := by
  intro q p e hq h2 ha
  by_cases hqa : q ∣ e
  · exact Or.inl hqa
  right
  have he : e ≠ 0 := fun he => hqa (he ▸ dvd_zero _)
  have hc : Nat.Coprime p q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have h' : q ∣ 1 + p^e := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) ha
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_pow hd he)).mpr h'
    exact hq.not_dvd_one h1
  have hn : (p : ZMod (q^2))^e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr ha
    push_cast at h
    exact eq_neg_of_add_eq_zero_right h
  have ho : orderOf (p : ZMod (q^2)) ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hn, neg_sq, one_pow]
  have htot : orderOf (p : ZMod (q^2)) ∣ q*(q-1) := by
    have ht := Nat.ModEq.pow_totient (hc.pow_right 2)
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2-1 = 1 by decide, pow_one] at ht
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have hcop : (2*e).Coprime q :=
    (Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))).mul_left (hq.coprime_iff_not_dvd.mpr hqa).symm
  have hpow := orderOf_dvd_iff_pow_eq_one.mp ((hcop.of_dvd_left ho).dvd_of_dvd_mul_left htot)
  have hmod : p^(q-1) ≡ 1 [MOD q^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using hpow
  exact Eq.trans (show p^(q-1) % (q^2) = 1 % (q^2) from hmod) (Nat.mod_eq_of_lt (by have := hq.two_le; nlinarith : 1 < q^2))

