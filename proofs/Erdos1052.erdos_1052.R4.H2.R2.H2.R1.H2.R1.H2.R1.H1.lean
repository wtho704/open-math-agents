import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro q e hq he h
  have h5 : Nat.Prime 5 := by decide
  letI : Fact (Nat.Prime 5) := ⟨h5⟩
  have hnd : ¬ 5 ∣ q :=
    fun hd => h5.not_dvd_one ((Nat.dvd_add_left (dvd_pow hd he.ne')).mp h)
  have hcop := (h5.coprime_iff_not_dvd.mpr hnd).symm
  have hq4 : 1 < q^4 := one_lt_pow₀ hq.one_lt (by decide)
  have h4 : 5 ∣ q^4 - 1 := by
    rw [← Nat.modEq_iff_dvd' hq4.le]
    simpa [Nat.totient_prime h5] using (Nat.ModEq.pow_totient hcop).symm
  have h4nd : ¬ 5 ∣ q^4 := fun hd => hnd (h5.dvd_of_dvd_pow hd)
  have hv := padicValNat.pow_sub_pow (show Odd 5 by decide) hq4 h4 h4nd he.ne'
  rw [one_pow] at hv
  have hgt : 1 < (q^4)^e := one_lt_pow₀ hq4 he.ne'
  have hd : 1 + q^e ∣ (q^4)^e - 1 := by
    rw [← Nat.modEq_iff_dvd' hgt.le, ← ZMod.natCast_eq_natCast_iff,
      ← pow_mul, Nat.mul_comm 4 e, pow_mul, Nat.cast_pow, Nat.cast_one]
    have hx : ((q^e : ℕ) : ZMod (1+q^e)) = -1 := by
      rw [← add_eq_zero_iff_eq_neg]
      simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
        (ZMod.natCast_eq_zero_iff (1 + q^e) (1 + q^e)).mpr dvd_rfl
    rw [hx]
    norm_num
  have hle := ((Nat.factorization_le_iff_dvd (by positivity) (Nat.sub_ne_zero_of_lt hgt)).mpr hd) 5
  simp only [Nat.factorization_def _ h5] at hle ⊢
  exact hle.trans_eq hv
