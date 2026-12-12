import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The order of -q divides both e and r-1. If it is one, reduce the
geometric sum modulo r to show that r itself divides e. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro q e r _ he ho hr hd
  let _ : Fact r.Prime := ⟨hr⟩
  let t := (1+q^e)/(1+q)
  have hm : t*(1+q) = 1+q^e := by
    have h := ho.nat_add_dvd_pow_add_pow 1 q
    rw [one_pow] at h
    exact Nat.div_mul_cancel h
  have hdiv : r ∣ 1+q^e := hm ▸ dvd_mul_of_dvd_left hd (1+q)
  let z := -(q : ZMod r)
  have hz : z^e = 1 := by
    have hx := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hx
    unfold z
    rw [ho.neg_pow]
    linear_combination -hx
  have hne : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at hz
    exact zero_ne_one hz
  have hor := orderOf_dvd_iff_pow_eq_one.mpr hz
  by_cases h : orderOf z = 1
  · have hz1 : z = 1 := orderOf_eq_one_iff.mp h
    have hsum : (∑ j ∈ Finset.range e, (-(q:ℤ))^j) = (t:ℤ) := by
      have hh := geom_sum_mul (-(q:ℤ)) e
      rw [ho.neg_pow] at hh
      have hh' := congrArg (Nat.cast : ℕ → ℤ) hm
      push_cast at hh'
      apply mul_right_cancel₀ (show -(q:ℤ)-1 ≠ 0 by omega)
      linear_combination hh + hh'
    have hs := congrArg (Int.cast : ℤ → ZMod r) hsum
    push_cast at hs
    change (∑ j ∈ Finset.range e,z^j) = (t:ZMod r) at hs
    have ht : (t:ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hre : r ∣ e := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [hz1,ht] using hs)
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hre,by omega⟩,Or.inl rfl⟩
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd h
  exact ⟨l,Nat.mem_primeFactors.mpr ⟨hl,dvd_trans hld hor,by omega⟩,
    Or.inr (dvd_trans hld (ZMod.orderOf_dvd_card_sub_one hne))⟩
