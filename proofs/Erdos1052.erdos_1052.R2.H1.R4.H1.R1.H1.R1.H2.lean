import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1.H2 := by
  intro M E e hp hM
  induction E using Finset.induction_on with
  | empty => simp
  | @insert q E hq ih =>
    rw [Finset.prod_insert hq]
    have hqp := hp q (Finset.mem_insert_self _ _)
    have hcop : Nat.Coprime (q ^ e q) (∏ p ∈ E, p ^ e p) := by
      apply Nat.Coprime.prod_right
      intro p h
      exact Nat.coprime_pow_primes _ _ hqp (hp p (Finset.mem_insert_of_mem h))
        (fun he => hq (he.symm ▸ h))
    apply hcop.mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_factorial (pow_pos hqp.pos _) (hM q (Finset.mem_insert_self _ _))
    · exact ih (fun p h => hp p (Finset.mem_insert_of_mem h))
        (fun p h => hM p (Finset.mem_insert_of_mem h))
