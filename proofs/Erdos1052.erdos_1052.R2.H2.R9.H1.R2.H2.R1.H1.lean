import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1
import Mathlib

open Finset
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1.H1 := by
  intro P D
  let Q := P.erase 0
  let N := ∏ p ∈ Q, p^D
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (mem_erase.mp hp).1
  apply (N.divisors.finite_toSet).subset
  rintro b ⟨hb,hp,hc⟩
  have hs : b.primeFactors ⊆ Q :=
    fun p h => mem_erase.mpr ⟨(Nat.prime_of_mem_primeFactors h).ne_zero, hp h⟩
  rw [Nat.card_divisors hb.ne'] at hc
  have he (p : ℕ) (h : p ∈ b.primeFactors) : b.factorization p ≤ D := by
    have hh : b.factorization p + 1 ≤ ∏ q ∈ b.primeFactors, (b.factorization q + 1) :=
      Nat.le_of_dvd (prod_pos (by intros; positivity))
        (dvd_prod_of_mem (fun q => b.factorization q + 1) h)
    exact (Nat.le_succ _).trans (hh.trans hc)
  apply Nat.mem_divisors.mpr
  refine ⟨?_, hn⟩
  calc
    b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      Nat.prod_primeFactors_pow_factorization hb.ne'
    _ ∣ ∏ p ∈ b.primeFactors, p ^ D := prod_dvd_prod_of_dvd _ _ fun p h => pow_dvd_pow p (he p h)
    _ ∣ N := Finset.prod_dvd_prod_of_subset _ _ _ hs
