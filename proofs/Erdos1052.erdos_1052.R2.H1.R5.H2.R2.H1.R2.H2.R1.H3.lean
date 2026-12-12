import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1.H3 := by
  intro p q a hp hp2 hq h
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_add_one_eq_two] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnd : ¬ p ∣ q := fun hd => hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow hd ha)).mp h)
  have hcop := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hk : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hqk : 1 < q^(p-1) := one_lt_pow₀ hq.one_lt hk
  have hd1 : p ∣ q^(p-1) - 1 := by
    rw [← Nat.modEq_iff_dvd' hqk.le]
    simpa only [Nat.totient_prime hp] using (Nat.ModEq.pow_totient hcop).symm
  have hd2 : ¬ p ∣ q^(p-1) := fun hd => hnd (hp.dvd_of_dvd_pow hd)
  have hv := padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hqk hd1 hd2 ha
  rw [one_pow] at hv
  have hgt : 1 < (q^(p-1))^a := one_lt_pow₀ hqk ha
  have hd : 1 + q^a ∣ (q^(p-1))^a - 1 := by
    rw [← Nat.modEq_iff_dvd' hgt.le, ← ZMod.natCast_eq_natCast_iff,
      ← pow_mul, Nat.mul_comm (p-1) a, pow_mul, Nat.cast_pow, Nat.cast_one]
    have hx : ((q^a : ℕ) : ZMod (1+q^a)) = -1 := by
      rw [← add_eq_zero_iff_eq_neg]
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
        (ZMod.natCast_eq_zero_iff (1 + q^a) (1 + q^a)).mpr dvd_rfl
    have hev : Even (p-1) := by
      obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2
      exact ⟨t,by omega⟩
    rw [hx, hev.neg_one_pow]
  have hle := ((Nat.factorization_le_iff_dvd (by positivity) (Nat.sub_ne_zero_of_lt hgt)).mpr hd) p
  simp only [Nat.factorization_def _ hp] at hle ⊢
  exact hle.trans_eq hv
