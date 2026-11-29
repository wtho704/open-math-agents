import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev bounds the prime count by a constant times x/log x. Take x = C*N and absorb the fixed allowance of 764 as N grows. -/

open Filter

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro C D
  by_cases hc : C = 0
  · subst C
    have empty : ((Finset.range 1).filter Nat.Prime).card = 0 := by decide
    refine ⟨D*764+1,fun N hN => ?_⟩
    simp only [Nat.zero_mul,Nat.zero_add,empty,Nat.add_zero]
    omega
  by_cases hd : D = 0
  · subst D
    refine ⟨1,fun N hN => ?_⟩
    simp only [Nat.zero_mul]
    omega
  let a : ℝ := Real.log 4 + 1
  have ha : 0 < a := by have := Real.log_pos (by norm_num : (1:ℝ)<4); dsimp [a]; linarith
  have cpos : (0:ℝ)<C := by exact_mod_cast Nat.pos_of_ne_zero hc
  have dpos : (0:ℝ)<D := by exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨X,hX⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually_ge_atTop (a*C*(2*D)))
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max X Y)
  refine ⟨max n₀ (1528*D+1),?_⟩
  intro N hN
  have hn : (n₀:ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_left _ _) hN)
  have hCN : (N:ℝ) ≤ (C*N:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hc)
  have hπ := hX (C*N:ℕ) ((le_max_left X Y).trans (hn₀.le.trans (hn.trans hCN)))
  have hlog := hY (C*N:ℕ) ((le_max_right X Y).trans (hn₀.le.trans (hn.trans hCN)))
  rw [Nat.floor_natCast] at hπ
  have hlogpos : 0 < Real.log ((C*N:ℕ):ℝ) := (show 0 < a*C*(2*D) by positivity).trans_le hlog
  have top := (le_div_iff₀ hlogpos).mp hπ
  have bot := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (C*N).primeCounting)
  change ((C*N).primeCounting:ℝ) * Real.log ((C*N:ℕ):ℝ) ≤ a*((C*N:ℕ):ℝ) at top
  push_cast at top bot
  have scale : 2*(D:ℝ)*(C*N).primeCounting ≤ N := by
    apply le_of_mul_le_mul_left (a := a*(C:ℝ)) _ (by positivity)
    nlinarith only [top,bot]
  have scaleN : 2*D*(C*N).primeCounting ≤ N := by exact_mod_cast scale
  have fixed : 1528*D+1 ≤ N := (le_max_right _ _).trans hN
  rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
  nlinarith
