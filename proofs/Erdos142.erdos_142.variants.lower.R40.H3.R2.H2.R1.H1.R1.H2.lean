import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1_H1_R1
import Mathlib

open Filter Topology
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1_H1_R1.H2 := by
  intro C
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt C (show (1:ℝ) < 2 by norm_num)).const_mul ((6:ℝ)^C)
  have hs : ∀ᶠ n : ℕ in atTop, (6*n)^C ≤ 2^n := by
    filter_upwards [hlim.eventually (eventually_le_nhds (by simp : (6:ℝ)^C * 0 < 1))] with n hn
    have hh : (6:ℝ)^C * ((n:ℝ)^C / 2^n) ≤ 1 := hn
    rw [← mul_div_assoc, ← mul_pow, div_le_iff₀ (by positivity), one_mul] at hh
    exact_mod_cast hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop (2 ^ (N+1))] with j hj
  have hj0 : j ≠ 0 := (lt_of_lt_of_le (by positivity) hj).ne'
  have hl := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hj0).mpr hj
  refine ⟨(Nat.log 2 j + 1)*3, by omega, ?_, ?_⟩
  · exact (Nat.pow_le_pow_left (by omega : (Nat.log 2 j + 1)*3 ≤ 6 * Nat.log 2 j) C).trans
      ((hN _ (by omega : N ≤ Nat.log 2 j)).trans (Nat.pow_log_le_self _ hj0))
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) j).le _
