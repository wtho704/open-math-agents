import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R3_H1_R2_H1_R1.H2 := by
  intro n p a s u hn hp hp2 haeq ha hu hd hmin
  let d := 2^s*u
  change p ∣ 1 + 2^d at hd
  change ∀ j < d, ¬ p ∣ 1 + 2^j at hmin
  have : Fact p.Prime := ⟨hp⟩
  have hiff (k : ℕ) : p ∣ 1 + 2^k ↔ (2 : ZMod p)^k = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [add_comm, add_eq_zero_iff_eq_neg]
  have hd0 : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega, pow_zero] at hd
    have h2 := Nat.le_of_dvd (by decide : 0 < 1+1) hd
    have := hp.two_le
    omega
  have hneg := (hiff d).mp hd
  -- A shorter period for the square would give a smaller exponent for -1.
  have period (k : ℕ) (hk : ((2 : ZMod p)^2)^k = 1) : d ∣ k := by
    have hper : ((2 : ZMod p)^2)^d = 1 := by
      rw [pow_right_comm, hneg, neg_sq, one_pow]
    have hrem : ((2 : ZMod p)^(k%d))^2 = 1 := by
      rw [pow_right_comm]
      have hm : ((2 : ZMod p)^2)^(d * (k/d)) = 1 := by rw [pow_mul, hper, one_pow]
      conv_lhs => rw [← mul_one (((2 : ZMod p)^2)^(k%d)), ← hm, ← pow_add, Nat.mod_add_div]
      exact hk
    rw [Nat.dvd_iff_mod_eq_zero]
    have hl := Nat.mod_lt k hd0
    rcases sq_eq_one_iff.mp hrem with he | he
    · by_contra hne
      apply hmin (d-k%d) (by omega)
      rw [hiff]
      calc
        (2 : ZMod p) ^ (d-k%d) = 2^(d-k%d) * 2^(k%d) := by rw [he, mul_one]
        _ = -1 := by rw [← pow_add, Nat.sub_add_cancel hl.le, hneg]
    · exact (hmin _ hl ((hiff _).mpr he)).elim
  obtain ⟨v, hv⟩ := period a (by rw [pow_right_comm, (hiff a).mp ha, neg_sq, one_pow])
  have hodd : Odd v := by
    rcases Nat.even_or_odd v with he | ho
    · have h := (hiff a).mp ha
      rw [hv,pow_mul,hneg,he.neg_one_pow] at h
      have hz : (2 : ZMod p) = 0 := by linear_combination h
      have h2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
    · exact ho
  have hfactor : 2^(2^s) + 1 ∣ 1 + 2^a := by
    have he : a = 2^s * (u*v) := by rw [hv]; exact mul_assoc _ _ _
    rw [he, pow_mul, add_comm 1]
    simpa only [one_pow] using (hu.mul hodd).nat_add_dvd_pow_add_pow (2^(2^s)) 1
  have htwo : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    by_contra hnd
    have h0 := Nat.factorization_eq_zero_of_not_dvd hnd
    rw [haeq,h0,pow_zero] at ha
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ha)
  have hprod : 1 + 2 ^ a ∣ 2*n := by
    obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hpos.ne'] at hprod
    rw [← hprod,haeq]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) htwo
  have hcop : Nat.Coprime (2^(2^s)+1) 2 := by
    apply Nat.coprime_two_right.mpr
    have hdiv : 2 ∣ (2 : ℕ)^(2^s) := dvd_pow_self _ (by positivity)
    obtain ⟨k,hk⟩ := hdiv
    exact ⟨k,by omega⟩
  exact hcop.dvd_of_dvd_mul_left (dvd_trans hfactor hprod)
