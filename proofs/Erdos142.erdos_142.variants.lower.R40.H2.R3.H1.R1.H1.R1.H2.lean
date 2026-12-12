import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94f5255bed75bb7ea5c78a0dc74e611052f0aa94/proofs/Erdos142.erdos_142.variants.lower.R3.H2.R4.H2.R1.H2.lean (via LTS Wiki)
namespace E142SumExp

open Filter Topology

theorem summable_exp_neg_rpow : ∀ d ε : ℝ, 0 < d → 0 < ε →
    Summable (fun j : ℕ ↦ Real.exp (-d * (j : ℝ) ^ ε)) := by
  intro d ε hd hε
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / ε) d hd
  have h2 : Tendsto (fun j : ℕ => ((j : ℝ) ^ ε)) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have h4 := (h1.comp h2).eventually (eventually_le_nhds (zero_lt_one' ℝ))
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => 1 / (j : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  filter_upwards [h4, eventually_gt_atTop 0] with j hj hj0
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
  have hj' : ((j : ℝ) ^ ε) ^ (2 / ε) * Real.exp (-d * (j : ℝ) ^ ε) ≤ 1 := hj
  have e2 : ε * (2 / ε) = 2 := by field_simp
  have e : ((j : ℝ) ^ ε) ^ (2 / ε) = (j : ℝ) ^ 2 := by
    rw [← Real.rpow_mul hjpos.le, e2, Real.rpow_two]
  rw [e] at hj'
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ (by positivity), mul_comm]
  exact hj'

end E142SumExp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R3_H1_R1_H1_R1.H2 := by
  exact E142SumExp.summable_exp_neg_rpow
