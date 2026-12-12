import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H2_R1.H1 := by
  intro n hn q hq hdiv
  let F (p : ℕ) := 1 + p ^ n.factorization p
  have hprod : ∏ p ∈ n.primeFactors, F p = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h3 : q ^ 3 ∣ ∏ p ∈ n.primeFactors, F p := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hdiv 2
  have h1 := dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) h3
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd h1
  by_cases h : ∃ r ∈ n.primeFactors.erase p, q ∣ F r
  · obtain ⟨r, hr, hqr⟩ := h
    obtain ⟨hne, hrn⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨p, hp, r, hrn, hne.symm, Nat.dvd_gcd hqp hqr⟩
  · have hc : q.Coprime (∏ r ∈ n.primeFactors.erase p, F r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr =>
        hq.coprime_iff_not_dvd.mpr fun hd => h ⟨r, hr, hd⟩
    rw [← Finset.mul_prod_erase _ F hp] at h3
    exact Or.inl ⟨p, hp, (hc.pow_left 3).dvd_of_dvd_mul_right h3⟩
