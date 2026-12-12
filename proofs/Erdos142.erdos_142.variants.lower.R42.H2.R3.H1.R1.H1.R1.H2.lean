import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1
import Mathlib

open Real Filter
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R3_H1_R1_H1_R1.H2 := by
  let f (n : ℕ) := 1 / ((n : ℝ) * (Real.log n)^2)
  have hn : 0 ≤ᶠ[atTop] f := by
    filter_upwards with n
    change 0 ≤ 1 / ((n : ℝ) * (Real.log n)^2)
    positivity
  have hm : ∀ᶠ n : ℕ in atTop, f (n+1) ≤ f n := by
    filter_upwards [eventually_ge_atTop 2] with n h
    have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.log_pos h1
    apply one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) * (Real.log n)^2)
    have hp : (0 : ℝ) < n := by positivity
    gcongr <;> omega
  have hs : Summable f := by
    apply (summable_condensed_iff_of_eventually_nonneg hn hm).mp
    apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_right
      (1 / (Real.log 2)^2)).congr
    intro n
    unfold f
    push_cast
    rw [Real.log_pow, mul_pow, ← mul_one_div, ← mul_one_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    have hp : (2:ℝ)^n ≠ 0 := by positivity
    field_simp
  change Summable (fun n : ℕ => 1 / ((n + 2 : ℝ) * (Real.log (n + 2)) ^ 2))
  simpa [f] using (summable_nat_add_iff 2).mpr hs
