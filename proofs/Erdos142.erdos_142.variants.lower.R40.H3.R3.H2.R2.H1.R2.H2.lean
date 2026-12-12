import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/proofs/Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R1.H2.lean (via LTS Wiki)
open Filter Topology
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2_H1_R2.H2 := by
  intro b c ε hb hc hε m
  have hb' := Real.log_pos hb
  let d := c * (Real.log b)^ε
  have hd : 0 < d := by unfold d; positivity
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m:ℝ) / ε) d hd
  have hj : Tendsto (fun j : ℕ => (j:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [(ht.comp hj).eventually (eventually_le_nhds (zero_lt_one' ℝ))] with j h
  have hh : ((j:ℝ)^ε)^((m:ℝ)/ε) * Real.exp (-d * (j:ℝ)^ε) ≤ 1 := h
  rw [← Real.rpow_mul (by positivity), show ε * ((m:ℝ)/ε) = m by field_simp,
    Real.rpow_natCast] at hh
  rw [Real.log_pow, Real.mul_rpow (by positivity) hb'.le,
    show -c * ((j:ℝ)^ε * Real.log b ^ ε) = -d * (j:ℝ)^ε by unfold d; ring,
    mul_comm (Real.exp _)]
  exact hh
