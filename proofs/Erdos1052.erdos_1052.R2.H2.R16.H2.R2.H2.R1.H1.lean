import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

-- At index r-1 Fermat's little theorem gives a proper factor r.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1.H1 := by
  intro r n hr h2 hprime
  by_contra! hn
  have hpow : 2^(r-1) ≡ 1 [MOD r] := by
    have hcop : Nat.Coprime 2 r :=
      Nat.coprime_two_left.mpr (hr.odd_of_ne_two (by omega))
    simpa only [Nat.totient_prime hr] using Nat.ModEq.pow_totient hcop
  have hdiv : r ∣ 2^(r-1)*(r-1)+1 := by
    have h := (hpow.mul_right (r-1)).add_right 1
    rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans h (Nat.mod_self r))
  have heq := (Nat.prime_dvd_prime_iff_eq hr (hprime (r-1) (by omega))).mp hdiv
  have ht : 1 < (2 : ℕ)^(r-1) := one_lt_pow₀ (by decide) (by omega)
  have hm := Nat.mul_lt_mul_of_pos_right ht (show 0 < r-1 by omega)
  omega
