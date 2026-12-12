import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The plus factor divides q^(a*(p-1)) - 1. Lift at the odd prime p. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1.H3 := by
  intro p q a hp h2 hq h
  let _ : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two h2
  have he : Even (p-1) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨k,by omega⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnp : ¬ p ∣ q := by
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow hd ha)).mpr h)
  have hq4 : 1 < q^(p-1) := one_lt_pow₀ hq.one_lt (by have := hp.two_le; omega)
  have hfour : p ∣ q^(p-1)-1 := by
    have hc : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    have hh := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at hh
    exact (Nat.modEq_iff_dvd' hq4.le).mp hh.symm
  have hqe : 1 < (q^(p-1))^a := one_lt_pow₀ hq4 ha
  have hdiv : 1+q^a ∣ (q^(p-1))^a-1 := by
    let M := 1 + q^a
    have hz : (q : ZMod M)^a = -1 := by
      have h0 := (ZMod.natCast_eq_zero_iff (1+q^a) M).mpr (dvd_refl M)
      push_cast at h0
      exact eq_neg_of_add_eq_zero_right h0
    apply (ZMod.natCast_eq_zero_iff _ M).mp
    rw [Nat.cast_sub hqe.le,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,
      ← pow_mul,mul_comm (p-1),pow_mul,hz,he.neg_one_pow,sub_self]
  have hlt := (Nat.factorization_prime_le_iff_dvd (by positivity : 1+q^a ≠ 0)
    (by omega : (q^(p-1))^a-1 ≠ 0)).mpr hdiv p hp
  have hlte := padicValNat.pow_sub_pow ho hq4 hfour (fun h' => hnp (hp.dvd_of_dvd_pow h')) ha
  rw [one_pow] at hlte
  simp only [Nat.factorization_def _ hp] at hlt ⊢
  rwa [hlte] at hlt
