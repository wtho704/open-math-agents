import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9cd5b9de3d4feb9654898ab7391c7ca3b24ff433/proofs/Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2.H2.lean (via LTS Wiki)
open Filter
private theorem decay_aux (C c e : ℝ) (hC : 0 < C) (hc : 0 < c) (he : 0 < e) (m : ℕ) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ m * (C * Real.exp (-c * x ^ e)) < 1 := by
  have h1 : Filter.Tendsto (fun y : ℝ => y ^ ((m : ℝ) / e) * Real.exp (-c * y))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ e) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop he
  have h3 : Filter.Tendsto
      (fun x : ℝ => (x ^ e) ^ ((m : ℝ) / e) * Real.exp (-c * x ^ e))
      Filter.atTop (nhds 0) := h1.comp h2
  have h4 : Filter.Tendsto
      (fun x : ℝ => C * ((x ^ e) ^ ((m : ℝ) / e) * Real.exp (-c * x ^ e)))
      Filter.atTop (nhds (C * 0)) := h3.const_mul C
  rw [mul_zero] at h4
  have h5 := h4.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [h5, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hme : e * ((m : ℝ) / e) = (m : ℝ) := by
    field_simp
  have hpow : (x ^ e) ^ ((m : ℝ) / e) = x ^ m := by
    rw [← Real.rpow_mul hx0.le, hme, Real.rpow_natCast]
  rw [hpow] at hx
  have hre : x ^ m * (C * Real.exp (-c * x ^ e)) = C * (x ^ m * Real.exp (-c * x ^ e)) := by
    ring
  rw [hre]
  exact hx

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R1.H2 := by
  intro c ε hc hε
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hd : 0 < c * (Real.log 4) ^ ε := mul_pos hc (Real.rpow_pos_of_pos h4 _)
  have hlim := decay_aux 1 _ _ zero_lt_one hd hε 3
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim] with j hj
  rw [Real.log_pow, Real.mul_rpow (by positivity : 0 ≤ (j : ℝ)) h4.le]
  rw [show -c * ((j : ℝ) ^ ε * Real.log 4 ^ ε) =
    -(c * Real.log 4 ^ ε) * (j : ℝ) ^ ε by ring]
  simpa only [one_mul, mul_comm] using hj.le
