import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/proofs/Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R1.H2.lean (via LTS Wiki)
open Filter Topology
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2.H3 := by
  intro a ha
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / a) (1/2) (by norm_num)
  have h2 : Tendsto (fun j : ℕ => ((j : ℝ) ^ a)) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun j : ℕ => ((j : ℝ) ^ (a/2))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < a/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(h1.comp h2).eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)),
    h3.eventually (eventually_ge_atTop 2)] with j hj hk
  have h : ((j:ℝ)^a)^(1/a) * Real.exp (-(1/2) * (j:ℝ)^a) ≤ 1/8 := hj
  rw [← Real.rpow_mul (by positivity), show a * (1/a) = 1 by field_simp, Real.rpow_one,
    neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  have hf : 8 * (j:ℝ) ≤ Real.exp (1/2 * (j:ℝ)^a) := by linarith
  have hk' : (2:ℝ) ≤ (j:ℝ)^(a/2) := hk
  have hs : ((j:ℝ)^(a/2))^2 = (j:ℝ)^a := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num)]
  calc
    _ ≤ Real.exp (1/2 * (j:ℝ)^a) * Real.exp ((j:ℝ)^(a/2)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
