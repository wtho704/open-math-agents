import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a91059bbb2e8a33ddc12c2a9303bc316c93e451/proofs/Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- The single-carry argument of @weed1231 is applied to an injective translate of S.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1.H2 := by
  intro p e m hp S hS
  let n := p ^ e * m
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  have hlog : Nat.log p (n + n) < n + n + 1 :=
    Nat.lt_succ_of_le (Nat.log_le_self _ _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  let shift : ℕ → ℕ := fun j => e + j
  have inj : Function.Injective shift := fun _ _ h => Nat.add_left_cancel h
  rw [← Finset.card_image_of_injective S inj]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  have hj0 : j ≠ 0 := by
    intro h
    have hc := hS j hj
    simp [h, Nat.mod_one] at hc
  have carry : p ^ (shift j) ≤ n % p ^ (shift j) + n % p ^ (shift j) := by
    have hc := Nat.mul_le_mul_left (p ^ e) (hS j hj)
    rw [two_mul, Nat.mul_add] at hc
    simpa only [n, shift, pow_add, Nat.mul_mod_mul_left] using hc
  have small : shift j < p ^ (shift j) := Nat.lt_pow_self hp.one_lt
  have bound := Nat.mod_le n (p ^ (shift j))
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨show 1 ≤ shift j by unfold shift; omega, by omega⟩, carry⟩
