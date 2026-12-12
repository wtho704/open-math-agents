import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a91059bbb2e8a33ddc12c2a9303bc316c93e451/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H2.R1.H1.lean (via LTS Wiki)
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1.H3 := by
  intro x d p hp hd hdp hdiv hcarry
  obtain ⟨k, hk, hc⟩ := hcarry
  have hlow : p ≤ 2 * (x % p) := by
    have hh := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < p)] at hh
    by_contra! h
    rw [Nat.mod_eq_of_lt (by omega : x % p + d < p)] at hh
    omega
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x)).mpr
  have hlog : Nat.log p (x + x) < x + x + 1 := Nat.lt_succ_of_le (Nat.log_le_self _ _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have card : ({1, k} : Finset ℕ).card = 2 := by simp [show 1 ≠ k by omega]
  refine card.symm.le.trans (Finset.card_le_card ?_)
  intro j hj
  have carry : p^j ≤ 2 * (x % p^j) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hlow
    · exact hc
  have hj1 : 1 ≤ j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega
  have hs : j < p^j := Nat.lt_pow_self hp.one_lt
  have hm := Nat.mod_le x (p^j)
  rw [Finset.mem_filter, Finset.mem_Ico]
  rw [two_mul] at carry
  exact ⟨⟨hj1, by omega⟩, carry⟩
