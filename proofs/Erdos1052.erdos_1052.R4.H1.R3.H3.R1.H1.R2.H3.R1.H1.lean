import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1.H1 := by
  intro n hn q hq hq2 hr
  have hp := Nat.prime_of_mem_primeFactors hq
  have hpos := hp.pos
  have hdiv := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hq2
  have hmem : 2 * q - 1 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hr]
    decide
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have he : f (2 * q - 1) = 2 * q := by
    unfold f
    rw [hr, pow_one]
    omega
  have hb : ∏ p ∈ n.primeFactors, f p = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  rw [← Finset.mul_prod_erase _ f hmem, he] at hb
  have hd : q ∣ ∏ p ∈ n.primeFactors.erase (2 * q - 1), f p := by
    apply Nat.dvd_of_mul_dvd_mul_left (k := 2 * q) (by omega)
    rw [hb, mul_assoc, ← sq]
    exact Nat.mul_dvd_mul_left _ hdiv
  obtain ⟨r, hrm, hrd⟩ := hp.prime.exists_mem_finset_dvd hd
  obtain ⟨hne, hrn⟩ := Finset.mem_erase.mp hrm
  exact ⟨r, hrn, hne, by rw [add_comm]; exact hrd⟩
