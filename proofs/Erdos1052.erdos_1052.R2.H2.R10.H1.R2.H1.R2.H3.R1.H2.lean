import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

open Nat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2_H3_R1.H2 := by
  intro n q hn hq hq3 hc hd
  let p := Nat.log 2 (q+1)
  have hqf := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  rw [hc, mul_one] at hqf
  have he : (q+1).factorization 2 = p := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using congrArg (Nat.log 2) hqf
  rw [he] at hqf
  refine ⟨?_, hqf.symm⟩
  have hp : p.Prime := Nat.Prime.of_mersenne (by
    change Nat.Prime (2^p - 1)
    simpa [hqf] using hq)
  have : Fact q.Prime := ⟨hq⟩
  have ho : orderOf (2 : ZMod q) = p := by
    have hpow : (2 : ZMod q) ^ p = 1 := by
      simpa using congrArg (fun a : ℕ => (a : ZMod q)) hqf
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
    · have hone := orderOf_eq_one_iff.mp h
      have hz : (1 : ZMod q) = 0 := by linear_combination hone
      exact (one_ne_zero hz).elim
    · exact h
  have hqr : q ∣ ordCompl[2] n :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hd (by
      intro h
      rcases (Nat.dvd_prime hq).mp h with h1 | h2 <;> omega)
  have : NeZero (ordCompl[2] n) := ⟨(Nat.ordCompl_pos 2 hn.ne').ne'⟩
  have hu : IsUnit (2 : ZMod (ordCompl[2] n)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (ordCompl[2] n)).mpr
      (Nat.coprime_ordCompl Nat.prime_two hn.ne')
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, (orderOf_pos_iff.mpr hu.isOfFinOrder).ne'⟩
  change p ∣ orderOf (2 : ZMod (ordCompl[2] n))
  rw [← ho]
  apply orderOf_dvd_of_pow_eq_one
  simpa only [map_pow, map_ofNat, map_one] using congrArg (ZMod.castHom hqr (ZMod q)) (pow_orderOf_eq_one (2 : ZMod (ordCompl[2] n)))
