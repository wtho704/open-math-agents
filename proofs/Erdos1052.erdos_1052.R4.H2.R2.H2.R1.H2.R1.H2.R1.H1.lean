import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Use the 5-adic valuation of the larger difference q^(4e) - 1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro q e hq he h
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : ¬ 5 ∣ q := by
    intro hd
    have h' := dvd_pow hd he.ne'
    have : 5 ∣ 1 := (Nat.dvd_add_iff_left h').mpr h
    omega
  have hq4 : 1 < q^4 := one_lt_pow₀ hq.one_lt (by decide)
  have hfour : 5 ∣ q^4-1 := by
    have hc : Nat.Coprime q 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm
    have hh := Nat.ModEq.pow_totient hc
    rw [show Nat.totient 5 = 4 by decide] at hh
    exact (Nat.modEq_iff_dvd' hq4.le).mp hh.symm
  have hqe : 1 < (q^4)^e := one_lt_pow₀ hq4 he.ne'
  have hdiv : 1+q^e ∣ (q^4)^e-1 := by
    let M := 1 + q^e
    have hz : (q : ZMod M)^e = -1 := by
      have h0 := (ZMod.natCast_eq_zero_iff (1+q^e) M).mpr (dvd_refl M)
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    apply (ZMod.natCast_eq_zero_iff _ M).mp
    rw [Nat.cast_sub hqe.le,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,
      ← pow_mul,mul_comm (4:ℕ),pow_mul,hz]
    norm_num
  have hlt := (Nat.factorization_prime_le_iff_dvd (by positivity : 1+q^e ≠ 0)
    (by omega : (q^4)^e-1 ≠ 0)).mpr hdiv 5 (by decide)
  have hlte := padicValNat.pow_sub_pow (by decide : Odd (5:ℕ)) hq4 hfour
    (fun h' => h5 ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h')) he.ne'
  rw [one_pow] at hlte
  simp only [Nat.factorization_def _ (by decide : Nat.Prime 5)] at hlt ⊢
  rwa [hlte] at hlt
