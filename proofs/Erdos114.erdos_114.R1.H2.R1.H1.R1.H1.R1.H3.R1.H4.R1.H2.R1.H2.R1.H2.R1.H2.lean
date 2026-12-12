import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A uniform bound for the length of monic polynomial lemniscates.
On either open semicircle the known arc estimate gives the same bound.
The two remaining fibers are finite and have zero length.
-/

namespace MonicLemniscateBound

open Polynomial MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L19-L56 (via LTS Wiki)
private lemma monic_eval_div_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z / z ^ n - 1‖ ≤ (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
  have heval : p.eval z = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) + z ^ n := by
    rw [Polynomial.eval_eq_sum_range, hdp, Finset.sum_range_succ]
    have hlc : p.coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
    rw [hlc, one_mul]
  have hsub : p.eval z / z ^ n - 1 = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) / z ^ n := by
    rw [heval, add_div, div_self hzn_ne, add_sub_cancel_right]
  rw [hsub, norm_div, norm_pow]
  have hsum : ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ ≤
      (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk_le : k ≤ n - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk_le) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
          rw [Finset.sum_mul]
  have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ / ‖z‖ ^ n
      ≤ ((∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1)) / (‖z‖ ^ (n - 1) * ‖z‖) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hsum (pow_nonneg hz_pos.le n)
    _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
        have hne : ‖z‖ ^ (n - 1) ≠ 0 := pow_ne_zero _ hz_pos.ne'
        field_simp [hne, hz_pos.ne']

/- ## Section 2: Curve arclength, weighted pullback, and normalized exterior map -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L58-L61 (via LTS Wiki)
private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L63-L71 (via LTS Wiki)
private lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L73-L166 (via LTS Wiki)
private lemma hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hc : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  let arc (x y : ℝ) := γ '' Icc x y
  let L (t : ℝ) := (μH[1] : Measure ℂ).real (arc a t)
  have cont : ContinuousOn γ (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have upper {x y : ℝ} (sub : Icc x y ⊆ Icc a b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) :
      (μH[1] : Measure ℂ) (arc x y) ≤ ENNReal.ofReal C * ENNReal.ofReal (y - x) := by
    rw [← Real.volume_Icc]
    apply hausdorffMeasure_one_image_le_of_norm_le hC
    intro u hu v hv
    exact (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t (sub ht)).hasDerivWithinAt) h hv hu
  obtain ⟨u, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  have finite {x y : ℝ} (sub : Icc x y ⊆ Icc a b) : (μH[1] : Measure ℂ) (arc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (upper sub (norm_nonneg _) (fun t ht => hmax (sub ht)))
  have inc {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      L y - L x = (μH[1] : Measure ℂ).real (arc x y) := by
    have S := Icc_subset_Icc hx hy
    have A : Icc a x ⊆ Icc a b := Icc_subset_Icc_right (hxy.trans hy)
    have null : (μH[1] : Measure ℂ) (arc a x ∩ arc x y) = 0 := by
      apply measure_mono_null _ (hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ x)))
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, eqn⟩
      obtain rfl := hinj (S hw) (A hv) eqn
      rw [le_antisymm hv.2 hw.1]; rfl
    have add := measure_union_add_inter (μ := (μH[1] : Measure ℂ)) (arc a x)
      (isCompact_Icc.image_of_continuousOn (cont.mono S)).measurableSet
    rw [null, add_zero, show arc a x ∪ arc x y = arc a y by
      simp only [arc, ← image_union, Icc_union_Icc_eq_Icc hx hxy]] at add
    change (μH[1] : Measure ℂ) (arc a y) = (μH[1] : Measure ℂ) (arc a x) + (μH[1] : Measure ℂ) (arc x y) at add
    exact sub_eq_iff_eq_add'.mpr (by simp only [L, Measure.real, add, ENNReal.toReal_add (finite A) (finite S)])
  have ub {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) {C : ℝ} (hC : 0 ≤ C)
      (h : ∀ t ∈ Icc x y, ‖γ' t‖ ≤ C) : L y - L x ≤ C * (y - x) := by
    rw [inc hx hxy hy]
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using
      ENNReal.toReal_mono (by finiteness) (upper (Icc_subset_Icc hx hy) hC h)
  have LC : ContinuousOn L (Icc a b) := by
    apply LipschitzOnWith.continuousOn (K := ‖γ' u‖₊)
    apply LipschitzOnWith.of_le_add_mul
    intro x hx y hy
    change L x ≤ L y + ‖γ' u‖ * dist x y
    rcases le_total x y with h | h
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
      have := inc hx.1 h hy.2
      rw [neg_sub]; linarith [show 0 ≤ (μH[1] : Measure ℂ).real (arc x y) from MeasureTheory.measureReal_nonneg,
        mul_nonneg (norm_nonneg (γ' u)) (sub_nonneg.mpr h)]
    · have H := ub hy.1 h hx.2 (norm_nonneg _) (fun t ht => hmax (Icc_subset_Icc hy.1 hx.2 ht))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have right (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt L ‖γ' x‖ (Ioi x) x := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)]
    have S := Ioo_subset_Icc_self hx
    have chord := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp
      ((hd x S).hasDerivWithinAt (s := Ioi x))).norm
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have localBound := ((hc.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε)))
    obtain ⟨δ, hδ, B⟩ := Metric.mem_nhds_iff.mp localBound
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ), Metric.tendsto_nhds.mp chord ε hε]
      with y (hxy : x < y) (hy : y < b) hball hch
    have pos := sub_pos.mpr hxy
    have UP := ub hx.1.le hxy.le hy.le (by positivity : 0 ≤ ‖γ' x‖ + ε / 2) (fun t ht => B (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg pos.le] at hball; linarith [ht.2]) |>.le)
    have im := intermediate_value_Icc hxy.le
      ((LipschitzWith.dist_left (γ x)).continuous.comp_continuousOn (cont.mono (Icc_subset_Icc hx.1.le hy.le)))
    change Icc (dist (γ x) (γ x)) (dist (γ y) (γ x)) ⊆ ((fun z => dist z (γ x)) ∘ γ) '' Icc x y at im
    rw [dist_self, Set.image_comp] at im
    have lower : ENNReal.ofReal (dist (γ y) (γ x)) ≤ (μH[1] : Measure ℂ) (arc x y) := by
      have H := measure_mono (μ := volume) im
      rw [Real.volume_Icc, sub_zero, ← hausdorffMeasure_real] at H
      apply H.trans
      simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
        (LipschitzWith.dist_left (γ x)).hausdorffMeasure_image_le (d := 1) zero_le_one (arc x y)
    have lo := ENNReal.toReal_mono (finite (Icc_subset_Icc hx.1.le hy.le)) lower
    rw [ENNReal.toReal_ofReal dist_nonneg] at lo
    change _ ≤ (μH[1] : Measure ℂ).real (arc x y) at lo
    rw [← inc hx.1.le hxy.le hy.le, dist_eq_norm] at lo
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos pos, Real.dist_eq, abs_lt] at hch
    rw [slope_def_field, Real.dist_eq, abs_lt]
    constructor
    · have h := mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr pos.le)
      rw [div_eq_mul_inv]; linarith [hch.1]
    · linarith [(div_le_iff₀ pos).mpr UP]
  have eqn := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab LC right
    (hc.norm.intervalIntegrable_of_Icc hab)
  have zero : L a = 0 := by
    simp [L, arc, Measure.real, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton (γ a))]
  rw [eqn, zero, sub_zero]
  exact (ENNReal.ofReal_toReal (finite Subset.rfl)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1012-L1013 (via LTS Wiki)
private noncomputable def gridPt (a b : ℝ) (M k : ℕ) : ℝ :=
  a + ((k : ℝ) / (M : ℝ)) * (b - a)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1015-L1016 (via LTS Wiki)
private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1018-L1019 (via LTS Wiki)
private lemma gridPt_self (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  simp [gridPt, div_self (Nat.cast_ne_zero.mpr hM.ne' : (M : ℝ) ≠ 0)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1021-L1029 (via LTS Wiki)
private lemma gridPt_lt_succ {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 0 < M) :
    gridPt a b M k < gridPt a b M (k + 1) := by
  dsimp [gridPt]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hba : 0 < b - a := sub_pos.mpr hab
  have hk : ((k : ℝ) / (M : ℝ)) < (((k + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    apply div_lt_div_of_pos_right _ hM_pos
    exact_mod_cast Nat.lt_succ_self k
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1031-L1039 (via LTS Wiki)
private lemma gridPt_le_of_le {a b : ℝ} (hab : a ≤ b) (M : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    gridPt a b M k ≤ gridPt a b M l := by
  rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
  · simp [gridPt, ← hM0]
  · dsimp [gridPt]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hk : ((k : ℝ) / (M : ℝ)) ≤ ((l : ℝ) / (M : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) hM_pos.le
    nlinarith [sub_nonneg.mpr hab]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1041-L1046 (via LTS Wiki)
private lemma gridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {M k : ℕ} (hM : 0 < M) (hk : k ≤ M) :
    gridPt a b M k ∈ Icc a b :=
  ⟨calc a = gridPt a b M 0 := (gridPt_zero a b M).symm
     _ ≤ gridPt a b M k := gridPt_le_of_le hab M (Nat.zero_le k),
   calc gridPt a b M k ≤ gridPt a b M M := gridPt_le_of_le hab M hk
     _ = b := gridPt_self a b hM⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1048-L1054 (via LTS Wiki)
private lemma gridPt_step_eq (a b : ℝ) {M k : ℕ} (hM : 0 < M) :
    gridPt a b M (k + 1) - gridPt a b M k = (b - a) / (M : ℝ) := by
  dsimp [gridPt]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  push_cast
  field_simp [hM_ne]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1056-L1097 (via LTS Wiki)
private lemma Ioc_eq_biUnion_gridPt {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Ioc a b = ⋃ k ∈ Finset.range M, Ioc (gridPt a b M k) (gridPt a b M (k + 1)) := by
  ext t
  simp only [mem_Ioc, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨hat, htb⟩
    have ht_nonneg : 0 ≤ (t - a) / ((b - a) / (M : ℝ)) := by
      have hba : 0 < b - a := sub_pos.mpr (hat.trans_le htb)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      positivity
    let N : ℕ := Nat.ceil ((t - a) / ((b - a) / (M : ℝ)))
    have hba : 0 < b - a := sub_pos.mpr (hat.trans_le htb)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos hba hM_pos
    have hratio_pos : 0 < (t - a) / ((b - a) / (M : ℝ)) := div_pos (sub_pos.mpr hat) hstep_pos
    have hN_pos : 0 < N := Nat.ceil_pos.mpr hratio_pos
    have hN_le_M : N ≤ M := by
      refine Nat.ceil_le.mpr ?_
      rw [div_div_eq_mul_div, div_le_iff₀ hba]
      have h1 : t - a ≤ b - a := sub_le_sub_right htb a
      nlinarith
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · have hk_lt : ((N - 1 : ℕ) : ℝ) < (t - a) / ((b - a) / (M : ℝ)) := by
        have := Nat.lt_ceil.mp (by omega : N - 1 < N)
        exact this
      dsimp [gridPt]
      rw [lt_div_iff₀ hstep_pos] at hk_lt
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hmul : ((N - 1 : ℕ) : ℝ) * ((b - a) / (M : ℝ)) = ((N - 1 : ℕ) : ℝ) / (M : ℝ) * (b - a) := by
        ring
      linarith
    · have h_le : (t - a) / ((b - a) / (M : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
      rw [show N - 1 + 1 = N by omega]
      dsimp [gridPt]
      rw [div_le_iff₀ hstep_pos] at h_le
      have hmul : (N : ℝ) * ((b - a) / (M : ℝ)) = (N : ℝ) / (M : ℝ) * (b - a) := by ring
      linarith
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨lt_of_le_of_lt (calc a = gridPt a b M 0 := (gridPt_zero a b M).symm
      _ ≤ gridPt a b M k := gridPt_le_of_le hab M (Nat.zero_le k)) h1, ?_⟩
    exact h2.trans (calc gridPt a b M (k + 1) ≤ gridPt a b M M := gridPt_le_of_le hab M (Nat.succ_le_of_lt hk)
      _ = b := gridPt_self a b hM)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1099-L1132 (via LTS Wiki)
private lemma pairwiseDisjoint_Ioc_gridPt (a b : ℝ) (M : ℕ) :
    Pairwise fun i j : ℕ => Disjoint (Ioc (gridPt a b M i) (gridPt a b M (i + 1)))
      (Ioc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · apply disjoint_left.mpr
    intro t hi hj
    have hle : gridPt a b M (i + 1) ≤ gridPt a b M j := by
      rcases le_total a b with hab | hba
      · exact gridPt_le_of_le hab M (Nat.succ_le_of_lt hlt)
      · exact absurd (hi.1.trans_le hi.2) (not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
          · simp [gridPt, ← hM0]
          · dsimp [gridPt]
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
            have hk : ((i : ℝ) / (M : ℝ)) ≤ (((i + 1 : ℕ) : ℝ) / (M : ℝ)) := by
              apply div_le_div_of_nonneg_right _ hM_pos.le; exact_mod_cast Nat.le_succ i
            nlinarith [sub_nonpos.mpr hba]))
    exact (le_trans hi.2 hle).not_gt hj.1
  · exact absurd rfl hij
  · apply disjoint_left.mpr
    intro t hi hj
    have hle : gridPt a b M (j + 1) ≤ gridPt a b M i := by
      rcases le_total a b with hab | hba
      · exact gridPt_le_of_le hab M (Nat.succ_le_of_lt hgt)
      · exact absurd (hi.1.trans_le hi.2) (not_lt_of_ge (by
          rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
          · simp [gridPt, ← hM0]
          · dsimp [gridPt]
            have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
            have hk : ((i : ℝ) / (M : ℝ)) ≤ (((i + 1 : ℕ) : ℝ) / (M : ℝ)) := by
              apply div_le_div_of_nonneg_right _ hM_pos.le; exact_mod_cast Nat.le_succ i
            nlinarith [sub_nonpos.mpr hba]))
    exact (le_trans hj.2 hle).not_gt hi.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1134-L1139 (via LTS Wiki)
private lemma exp_mul_I_injOn_Ioo {a b : ℝ} (hba : b - a ≤ 2 * Real.pi) :
    InjOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (Ioo a b) := by
  intro x hx y hy hxy
  have hcm : circleMap 0 1 x = circleMap 0 1 y := by
    simpa [circleMap] using hxy
  exact eq_of_circleMap_eq one_ne_zero (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) hcm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1141-L1151 (via LTS Wiki)
private lemma exp_mul_I_surj_circle {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), Complex.exp ((t : ℂ) * Complex.I) = w := by
  have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hw
  have him : circleMap 0 1 '' Ioc (0 : ℝ) (2 * Real.pi) = Metric.sphere (0 : ℂ) 1 := by
    simp
  obtain ⟨θ, hθ, hθ_eq⟩ := him ▸ hw_sph
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
    simpa [circleMap] using hθ_eq
  · refine ⟨θ, ⟨hθ.1.le, hlt⟩, ?_⟩
    simpa [circleMap] using hθ_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1153-L1159 (via LTS Wiki)
private lemma finite_preimage_eval (p : ℂ[X]) (hp : 0 < p.natDegree) (w : ℂ) :
    {z : ℂ | p.eval z = w}.Finite := by
  have hdeg : (p - C w).natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hne : p - C w ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  refine ((p - C w).roots.toFinset.finite_toSet).subset fun z hz => ?_
  simpa [Polynomial.mem_roots hne, Polynomial.IsRoot, sub_eq_zero] using hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1161-L1162 (via LTS Wiki)
private def arcSet (p : ℂ[X]) (S : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ S, p.eval z = Complex.exp ((t : ℂ) * Complex.I)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1206-L1286 (via LTS Wiki)
private lemma lemniscate_inter_re_subset_finset {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) (y : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z : ℂ | ‖p.eval z‖ = 1 ∧ z.re = y} ⊆ (F : Set ℂ) := by
  let q₁ : ℂ[X] := C (y : ℂ) + C Complex.I * X
  let q₂ : ℂ[X] := C (y : ℂ) - C Complex.I * X
  let A_poly : ℂ[X] := p.comp q₁
  let B_poly : ℂ[X] := (p.map (starRingEnd ℂ)).comp q₂
  let P_poly : ℂ[X] := A_poly * B_poly - 1
  have hP_eval : ∀ t : ℝ, P_poly.eval (t : ℂ) =
      (‖p.eval ((y : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 := by
    intro t
    have hA : A_poly.eval (t : ℂ) = p.eval ((y : ℂ) + (t : ℂ) * Complex.I) := by
      simp only [A_poly, q₁, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hB : B_poly.eval (t : ℂ) = starRingEnd ℂ (p.eval ((y : ℂ) + (t : ℂ) * Complex.I)) := by
      have harg : q₂.eval (t : ℂ) = starRingEnd ℂ ((y : ℂ) + (t : ℂ) * Complex.I) := by
        simp only [q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      have hhom : Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ ((y : ℂ) + (t : ℂ) * Complex.I)) p =
          starRingEnd ℂ (p.eval ((y : ℂ) + (t : ℂ) * Complex.I)) :=
        (Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) ((y : ℂ) + (t : ℂ) * Complex.I)).symm
      rw [show B_poly.eval (t : ℂ) = (p.map (starRingEnd ℂ)).eval (q₂.eval (t : ℂ)) from
        Polynomial.eval_comp .., harg, Polynomial.eval_map, hhom]
    dsimp [P_poly]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hA, hB, Complex.mul_conj',
      Complex.ofReal_pow]
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    let S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    let T : ℝ := 2 * S + 3
    have h2T : 2 ≤ T := by
      dsimp [T]; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))]
    have hT_le : T ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := by
      calc T = |((y : ℂ) + (T : ℂ) * Complex.I).im| := by
            simp [abs_of_pos (by linarith : 0 < T)]
        _ ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have hz_norm : 1 ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := by linarith [h2T, hT_le]
    have h1 := monic_eval_div_pow_sub_one_le hn hp hdp hz_norm
    have hpos : 0 < ‖(y : ℂ) + (T : ℂ) * Complex.I‖ := by linarith
    have hS_div : S / ‖(y : ℂ) + (T : ℂ) * Complex.I‖ ≤ 1 / 2 :=
      (div_le_iff₀ hpos).mpr (by dsimp [T] at hT_le; linarith)
    have hlow : 1 / 2 ≤ ‖p.eval ((y : ℂ) + (T : ℂ) * Complex.I) / ((y : ℂ) + (T : ℂ) * Complex.I) ^ n‖ := by
      have := norm_sub_norm_le 1 (p.eval ((y : ℂ) + (T : ℂ) * Complex.I) / ((y : ℂ) + (T : ℂ) * Complex.I) ^ n)
      rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, norm_pow, le_div_iff₀ (pow_pos hpos n)] at hlow
    have hzn : (3 : ℝ) ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖ ^ n :=
      (by dsimp [T] at hT_le; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))] : (3 : ℝ) ≤ ‖(y : ℂ) + (T : ℂ) * Complex.I‖).trans (le_self_pow₀ hz_norm (by omega))
    have h_gt1 : 1 < ‖p.eval ((y : ℂ) + (T : ℂ) * Complex.I)‖ := by nlinarith
    have hev0 := congrArg (fun f : ℂ[X] => f.eval (T : ℂ)) h0
    rw [Polynomial.eval_zero, hP_eval T] at hev0
    have hsq1 : (‖p.eval ((y : ℂ) + (T : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 = 0 := by
      exact_mod_cast hev0
    nlinarith
  have hP_deg : P_poly.natDegree ≤ 2 * n := by
    have hCIX : (C Complex.I * X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hq1 : q₁.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) hCIX)
    have hq2 : q₂.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C _).le.trans zero_le_one) hCIX)
    have hA_deg : A_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by rw [hdp]; exact (Nat.mul_le_mul_left n hq1).trans_eq (mul_one n))
    have hB_deg : B_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by
        have hm : (p.map (starRingEnd ℂ)).natDegree ≤ n := Polynomial.natDegree_map_le.trans_eq hdp
        exact (Nat.mul_le_mul hm hq2).trans_eq (mul_one n))
    have hAB_deg : (A_poly * B_poly).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [hAB_deg])
  let F := P_poly.roots.toFinset.image (fun t : ℂ => (y : ℂ) + t * Complex.I)
  refine ⟨F, ?_, ?_⟩
  · exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_poly).trans hP_deg))
  · rintro z ⟨hz_n, hz_re⟩
    have hz_eq : z = (y : ℂ) + (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_re]
    have hroot : (z.im : ℂ) ∈ P_poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval z.im]
      rw [← hz_eq, hz_n]; simp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.im : ℂ), hroot, hz_eq.symm⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1288-L1364 (via LTS Wiki)
private lemma lemniscate_inter_im_subset_finset {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) (y : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z : ℂ | ‖p.eval z‖ = 1 ∧ z.im = y} ⊆ (F : Set ℂ) := by
  let q₁ : ℂ[X] := X + C ((y : ℂ) * Complex.I)
  let q₂ : ℂ[X] := X - C ((y : ℂ) * Complex.I)
  let A_poly : ℂ[X] := p.comp q₁
  let B_poly : ℂ[X] := (p.map (starRingEnd ℂ)).comp q₂
  let P_poly : ℂ[X] := A_poly * B_poly - 1
  have hP_eval : ∀ t : ℝ, P_poly.eval (t : ℂ) =
      (‖p.eval ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 := by
    intro t
    have hA : A_poly.eval (t : ℂ) = p.eval ((t : ℂ) + (y : ℂ) * Complex.I) := by
      simp only [A_poly, q₁, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hB : B_poly.eval (t : ℂ) = starRingEnd ℂ (p.eval ((t : ℂ) + (y : ℂ) * Complex.I)) := by
      have harg : q₂.eval (t : ℂ) = starRingEnd ℂ ((t : ℂ) + (y : ℂ) * Complex.I) := by
        simp only [q₂, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      have hhom : Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ ((t : ℂ) + (y : ℂ) * Complex.I)) p =
          starRingEnd ℂ (p.eval ((t : ℂ) + (y : ℂ) * Complex.I)) :=
        (Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) ((t : ℂ) + (y : ℂ) * Complex.I)).symm
      rw [show B_poly.eval (t : ℂ) = (p.map (starRingEnd ℂ)).eval (q₂.eval (t : ℂ)) from
        Polynomial.eval_comp .., harg, Polynomial.eval_map, hhom]
    dsimp [P_poly]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hA, hB, Complex.mul_conj',
      Complex.ofReal_pow]
  have hP_ne : P_poly ≠ 0 := by
    intro h0
    let S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    let T : ℝ := 2 * S + 3
    have h2T : 2 ≤ T := by
      dsimp [T]; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))]
    have hT_le : T ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := by
      calc T = |((T : ℂ) + (y : ℂ) * Complex.I).re| := by
            simp [abs_of_pos (by linarith : 0 < T)]
        _ ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have hz_norm : 1 ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := by linarith [h2T, hT_le]
    have h1 := monic_eval_div_pow_sub_one_le hn hp hdp hz_norm
    have hpos : 0 < ‖(T : ℂ) + (y : ℂ) * Complex.I‖ := by linarith
    have hS_div : S / ‖(T : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 / 2 :=
      (div_le_iff₀ hpos).mpr (by dsimp [T] at hT_le; linarith)
    have hlow : 1 / 2 ≤ ‖p.eval ((T : ℂ) + (y : ℂ) * Complex.I) / ((T : ℂ) + (y : ℂ) * Complex.I) ^ n‖ := by
      have := norm_sub_norm_le 1 (p.eval ((T : ℂ) + (y : ℂ) * Complex.I) / ((T : ℂ) + (y : ℂ) * Complex.I) ^ n)
      rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, norm_pow, le_div_iff₀ (pow_pos hpos n)] at hlow
    have hzn : (3 : ℝ) ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖ ^ n :=
      (by dsimp [T] at hT_le; linarith [Finset.sum_nonneg (s := Finset.range n) (fun k _ => norm_nonneg (p.coeff k))] : (3 : ℝ) ≤ ‖(T : ℂ) + (y : ℂ) * Complex.I‖).trans (le_self_pow₀ hz_norm (by omega))
    have h_gt1 : 1 < ‖p.eval ((T : ℂ) + (y : ℂ) * Complex.I)‖ := by nlinarith
    have hev0 := congrArg (fun f : ℂ[X] => f.eval (T : ℂ)) h0
    rw [Polynomial.eval_zero, hP_eval T] at hev0
    have hsq1 : (‖p.eval ((T : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 : ℝ) - 1 = 0 := by
      exact_mod_cast hev0
    nlinarith
  have hP_deg : P_poly.natDegree ≤ 2 * n := by
    have hq1 : q₁.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans zero_le_one))
    have hq2 : q₂.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le ((Polynomial.natDegree_C _).le.trans zero_le_one))
    have hA_deg : A_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by rw [hdp]; exact (Nat.mul_le_mul_left n hq1).trans_eq (mul_one n))
    have hB_deg : B_poly.natDegree ≤ n :=
      (Polynomial.natDegree_comp_le).trans (by
        have hm : (p.map (starRingEnd ℂ)).natDegree ≤ n := Polynomial.natDegree_map_le.trans_eq hdp
        exact (Nat.mul_le_mul hm hq2).trans_eq (mul_one n))
    have hAB_deg : (A_poly * B_poly).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp [hAB_deg])
  let F := P_poly.roots.toFinset.image (fun t : ℂ => t + (y : ℂ) * Complex.I)
  refine ⟨F, ?_, ?_⟩
  · exact (Finset.card_image_le).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P_poly).trans hP_deg))
  · rintro z ⟨hz_n, hz_im⟩
    have hz_eq : z = (z.re : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]
    have hroot : (z.re : ℂ) ∈ P_poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval z.re]
      rw [← hz_eq, hz_n]; simp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.re : ℂ), hroot, hz_eq.symm⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1366-L1416 (via LTS Wiki)
private lemma monic_sub_eval_le_exists_root {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) (z w : ℂ) :
    ∃ r ∈ (p - C w).roots.toFinset, ‖z - r‖ ^ n ≤ ‖p.eval z - w‖ := by
  have hdeg : (p - C w).natDegree = n := by rw [Polynomial.natDegree_sub_C, hdp]
  have hmon : (p - C w).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub,
      Polynomial.coeff_C, if_neg (by omega : n ≠ 0), sub_zero]
    simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  have hspl : (p - C w).Splits := IsAlgClosed.splits _
  have hcard : (p - C w).roots.card = n := by rw [← hdeg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hne : (p - C w).roots ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hprod : p - C w = ((p - C w).roots.map fun r => X - C r).prod := by
    have h := hspl.eq_prod_roots
    rw [hmon.leadingCoeff, Polynomial.C_1, one_mul] at h
    exact h
  have hev : p.eval z - w = ((p - C w).roots.map fun r => z - r).prod := by
    calc p.eval z - w = (p - C w).eval z := by simp
      _ = ((p - C w).roots.map fun r => z - r).prod := by
        conv_lhs => rw [hprod]
        rw [Polynomial.eval_multiset_prod, Multiset.map_map]
        simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hne_fin : (p - C w).roots.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  obtain ⟨r₀, hr₀_fin, hmin_fin⟩ := (p - C w).roots.toFinset.exists_min_image (fun r : ℂ => ‖z - r‖) hne_fin
  have hr₀ : r₀ ∈ (p - C w).roots := Multiset.mem_toFinset.mp hr₀_fin
  have hmin : ∀ r ∈ (p - C w).roots, ‖z - r₀‖ ≤ ‖z - r‖ := fun r hr =>
    hmin_fin r (Multiset.mem_toFinset.mpr hr)
  refine ⟨r₀, Multiset.mem_toFinset.mpr hr₀, ?_⟩
  have hnorm_m : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := by
    intro m; induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hev, hnorm_m, Multiset.map_map]
  calc ‖z - r₀‖ ^ n
      = ‖z - r₀‖ ^ (p - C w).roots.card := by rw [hcard]
    _ = ((p - C w).roots.map fun _ => ‖z - r₀‖).prod := by simp
    _ ≤ ((p - C w).roots.map (fun r => ‖z - r‖)).prod := by
        have hpr : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖z - r₀‖ ≤ ‖z - r‖) →
            (s.map fun _ => ‖z - r₀‖).prod ≤ (s.map fun r => ‖z - r‖).prod := by
          intro s; induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro h
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact mul_le_mul (h a (Multiset.mem_cons_self a s))
              (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
              (Multiset.prod_nonneg fun x hx => by
                rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact norm_nonneg _)
              (norm_nonneg _)
        exact hpr _ hmin

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1418-L1512 (via LTS Wiki)
private lemma sum_integral_abs_deriv_le {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hc : ContinuousOn f' (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∫ t in a..b, |f' t| ≤ (∑ r ∈ Finset.range K, |f (gridPt a b K (r + 1)) - f (gridPt a b K r)|) + ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (b - a)) (div_pos hε hba)
  let K₀ : ℕ := Nat.ceil ((b - a) / δ) + 1
  refine ⟨K₀, Nat.succ_pos _, fun K hK => ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le (Nat.succ_pos _) hK
  have hstep_lt : (b - a) / (K : ℝ) < δ := by
    have hK0_lt : (b - a) / δ < (K : ℝ) := by
      have h1 : (b - a) / δ ≤ Nat.ceil ((b - a) / δ) := Nat.le_ceil _
      have h2 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      dsimp [K₀] at h2; push_cast at h2; linarith
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    rw [div_lt_iff₀ hδ] at hK0_lt
    linarith
  have hadj : ∫ t in a..b, |f' t| =
      ∑ r ∈ Finset.range K, ∫ t in (gridPt a b K r)..(gridPt a b K (r + 1)), |f' t| := by
    have hint_r : ∀ r < K, IntervalIntegrable (fun t => |f' t|) volume (gridPt a b K r) (gridPt a b K (r + 1)) :=
      fun r hr =>
        (hc.abs.mono (Icc_subset_Icc (gridPt_mem_Icc hab.le hK_pos (Nat.le_of_lt hr)).1
          (gridPt_mem_Icc hab.le hK_pos hr).2)).intervalIntegrable_of_Icc
          (gridPt_le_of_le hab.le K (Nat.le_succ r))
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint_r
    rw [gridPt_zero a b K, gridPt_self a b hK_pos] at hsplit
    exact hsplit.symm
  have hterm : ∀ r ∈ Finset.range K,
      ∫ t in (gridPt a b K r)..(gridPt a b K (r + 1)), |f' t| ≤
        |f (gridPt a b K (r + 1)) - f (gridPt a b K r)| + ε / (K : ℝ) := by
    intro r hr
    have hr_lt : r < K := Finset.mem_range.mp hr
    let yr := gridPt a b K r
    let yr1 := gridPt a b K (r + 1)
    have hyr_le : yr ≤ yr1 := gridPt_le_of_le hab.le K (Nat.le_succ r)
    have hsub_ab : Icc yr yr1 ⊆ Icc a b :=
      Icc_subset_Icc (gridPt_mem_Icc hab.le hK_pos hr_lt.le).1 (gridPt_mem_Icc hab.le hK_pos hr_lt).2
    have hd_sub : ∀ t ∈ Set.uIcc yr yr1, HasDerivAt f (f' t) t := by
      intro t ht; rw [Set.uIcc_of_le hyr_le] at ht; exact hd t (hsub_ab ht)
    have hint_f' : IntervalIntegrable f' volume yr yr1 :=
      (hc.mono hsub_ab).intervalIntegrable_of_Icc hyr_le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hint_f'
    by_cases hpos : ∀ t ∈ Icc yr yr1, 0 ≤ f' t
    · have hcongr : ∫ t in yr..yr1, |f' t| = ∫ t in yr..yr1, f' t := by
        refine intervalIntegral.integral_congr_ae ?_
        exact Eventually.of_forall fun t ht => by
          rw [Set.uIoc_of_le hyr_le] at ht; exact abs_of_nonneg (hpos t (Ioc_subset_Icc_self ht))
      rw [hcongr, hFTC]
      linarith [le_abs_self (f yr1 - f yr), show (0 : ℝ) ≤ ε / (K : ℝ) by positivity]
    · by_cases hneg : ∀ t ∈ Icc yr yr1, f' t ≤ 0
      · have hcongr : ∫ t in yr..yr1, |f' t| = ∫ t in yr..yr1, -f' t := by
          refine intervalIntegral.integral_congr_ae ?_
          exact Eventually.of_forall fun t ht => by
            rw [Set.uIoc_of_le hyr_le] at ht; exact abs_of_nonpos (hneg t (Ioc_subset_Icc_self ht))
        rw [hcongr, intervalIntegral.integral_neg, hFTC]
        linarith [neg_le_abs (f yr1 - f yr), show (0 : ℝ) ≤ ε / (K : ℝ) by positivity]
      · push_neg at hpos hneg
        obtain ⟨t₁, ht₁, ht₁_lt⟩ := hpos
        obtain ⟨t₂, ht₂, ht₂_gt⟩ := hneg
        obtain ⟨t₀, ht₀, ht₀_eq⟩ : ∃ t₀ ∈ Icc yr yr1, f' t₀ = 0 := by
          rcases le_total t₁ t₂ with h12 | h21
          · have hmem : (0 : ℝ) ∈ Icc (f' t₁) (f' t₂) := ⟨ht₁_lt.le, ht₂_gt.le⟩
            obtain ⟨t₀, ht₀', hfeq⟩ := intermediate_value_Icc h12 (hc.mono (Icc_subset_Icc (hsub_ab ht₁).1 (hsub_ab ht₂).2)) hmem
            exact ⟨t₀, ⟨ht₁.1.trans ht₀'.1, ht₀'.2.trans ht₂.2⟩, hfeq⟩
          · have hmem : (0 : ℝ) ∈ Icc (f' t₁) (f' t₂) := ⟨ht₁_lt.le, ht₂_gt.le⟩
            obtain ⟨t₀, ht₀', hfeq⟩ := intermediate_value_Icc' h21 (hc.mono (Icc_subset_Icc (hsub_ab ht₂).1 (hsub_ab ht₁).2)) hmem
            exact ⟨t₀, ⟨ht₂.1.trans ht₀'.1, ht₀'.2.trans ht₁.2⟩, hfeq⟩
        have hbnd_step : ∀ t ∈ Icc yr yr1, |f' t| ≤ ε / (b - a) := by
          intro t ht
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq]
            have h1 : |t - t₀| ≤ yr1 - yr := abs_le.mpr ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₀.1]⟩
            have hstep : yr1 - yr = (b - a) / (K : ℝ) := gridPt_step_eq a b hK_pos
            linarith
          have hlt := hδ_unif t (hsub_ab ht) t₀ (hsub_ab ht₀) hdist
          rw [Real.dist_eq, ht₀_eq, sub_zero] at hlt
          exact hlt.le
        have hint_le : ∫ t in yr..yr1, |f' t| ≤ ∫ _ in yr..yr1, (ε / (b - a)) :=
          intervalIntegral.integral_mono_on hyr_le ((hc.abs.mono hsub_ab).intervalIntegrable_of_Icc hyr_le)
            intervalIntegrable_const hbnd_step
        rw [intervalIntegral.integral_const, smul_eq_mul, gridPt_step_eq a b hK_pos] at hint_le
        have hcalc : ((b - a) / (K : ℝ)) * (ε / (b - a)) = ε / (K : ℝ) := by
          field_simp [hba.ne', (Nat.cast_pos.mpr hK_pos).ne']
        rw [hcalc] at hint_le
        linarith [abs_nonneg (f yr1 - f yr)]
  rw [hadj]
  calc ∑ r ∈ Finset.range K, ∫ t in (gridPt a b K r)..(gridPt a b K (r + 1)), |f' t|
      ≤ ∑ r ∈ Finset.range K, (|f (gridPt a b K (r + 1)) - f (gridPt a b K r)| + ε / (K : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range K, |f (gridPt a b K (r + 1)) - f (gridPt a b K r)|) + (K : ℝ) * (ε / (K : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (∑ r ∈ Finset.range K, |f (gridPt a b K (r + 1)) - f (gridPt a b K r)|) + ε := by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK_pos.ne')]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1514-L1515 (via LTS Wiki)
private noncomputable def critVals_finset (p : ℂ[X]) : Finset ℂ :=
  by classical exact p.derivative.roots.toFinset.image p.eval

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1517-L1520 (via LTS Wiki)
private lemma mem_critVals_finset {p : ℂ[X]} (hp' : p.derivative ≠ 0) {w : ℂ} :
    w ∈ critVals_finset p ↔ ∃ z : ℂ, p.derivative.eval z = 0 ∧ p.eval z = w := by
  classical
  simp [critVals_finset, Polynomial.mem_roots hp', Polynomial.IsRoot]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1522-L1526 (via LTS Wiki)
private noncomputable def badAngles_finset (p : ℂ[X]) : Finset ℝ := by
  classical
  exact ((critVals_finset p).image fun w : ℂ =>
    if hw : ‖w‖ = 1 then (exp_mul_I_surj_circle hw).choose else 0).filter
      fun t : ℝ => 0 < t ∧ t < 2 * Real.pi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1534-L1550 (via LTS Wiki)
private lemma not_mem_critVals_of_not_mem_badAngles {p : ℂ[X]} {t : ℝ}
    (ht_in : t ∈ Ioo 0 (2 * Real.pi)) (ht_not : t ∉ badAngles_finset p) :
    Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p := by
  classical
  intro hcrit
  have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  let t₀ := (exp_mul_I_surj_circle hnorm).choose
  have ht₀_spec := (exp_mul_I_surj_circle hnorm).choose_spec
  have ht₀_eq : t₀ = t := by
    have hcm : circleMap 0 1 t₀ = circleMap 0 1 t := by
      simpa [circleMap, t₀] using ht₀_spec.2
    exact eq_of_circleMap_eq one_ne_zero
      (abs_lt.mpr ⟨by linarith [ht₀_spec.1.1, ht_in.2], by linarith [ht₀_spec.1.2, ht_in.1]⟩) hcm
  apply ht_not
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Complex.exp ((t : ℂ) * Complex.I), hcrit, ?_⟩, ht_in⟩
  simp only [dif_pos hnorm]
  exact ht₀_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1552-L1790 (via LTS Wiki)
private lemma regularFiberChart {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic) (hdp : p.natDegree = n)
    {w₀ : ℂ} (hreg : ∀ z : ℂ, p.eval z = w₀ → p.derivative.eval z ≠ 0) :
    ∃ (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
      0 < δ ∧ 0 < ρ ∧
      (∀ j : Fin n, p.eval (z_rt j) = w₀) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
      (∀ j : Fin n, MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, p.eval (g j w) = w) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z) = z) ∧
      (∀ j : Fin n, ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w) := by
  classical
  let f : ℂ[X] := p - C w₀
  have hf_deg : f.natDegree = n := by dsimp [f]; rw [Polynomial.natDegree_sub_C, hdp]
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg, Polynomial.coeff_sub,
      Polynomial.coeff_C, if_neg (by omega : n ≠ 0), sub_zero]
    simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
  have hf_spl : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = n := by rw [← hf_deg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hnodup : f.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_contra! hgt
    have hz1 : z ∈ f.roots := Multiset.count_pos.mp (by omega)
    let s₁ := f.roots.erase z
    have hs₁ : f.roots = z ::ₘ s₁ := (Multiset.cons_erase hz1).symm
    have hz2 : z ∈ s₁ := by
      have hc1 : s₁.count z = f.roots.count z - 1 := Multiset.count_erase_self z f.roots
      exact Multiset.count_pos.mp (by omega)
    let s₂ := s₁.erase z
    have hs₂ : s₁ = z ::ₘ s₂ := (Multiset.cons_erase hz2).symm
    have hf_prod : f = (f.roots.map fun r => X - C r).prod := by
      have h := hf_spl.eq_prod_roots
      rw [hf_mon.leadingCoeff, Polynomial.C_1, one_mul] at h
      exact h
    rw [hs₁, hs₂, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at hf_prod
    let Q := (s₂.map (fun r => X - C r)).prod
    have hfd : f.derivative = (X - C z) * Q + (X - C z) * ((X - C z) * Q).derivative := by
      rw [hf_prod]
      simp [Q, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C]
    have hz_rt : p.eval z = w₀ := by
      have : f.eval z = 0 := (Polynomial.mem_roots hf_mon.ne_zero).mp hz1
      simpa [f, sub_eq_zero] using this
    have hpz_d : p.derivative.eval z = 0 := by
      have heq_d : f.derivative = p.derivative := by dsimp [f]; simp
      rw [← heq_d, hfd]
      simp
    exact hreg z hz_rt hpz_d
  have hfin_card : f.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  let eqv := (Fintype.equivFinOfCardEq (by simpa using hfin_card : Fintype.card f.roots.toFinset = n)).symm
  let z_rt : Fin n → ℂ := fun j => (eqv j).1
  have hz_rt_eval : ∀ j : Fin n, p.eval (z_rt j) = w₀ := fun j => by
    have hm := Multiset.mem_toFinset.mp (eqv j).2
    simpa [f, sub_eq_zero] using (Polynomial.mem_roots hf_mon.ne_zero).mp hm
  have hz_inj : Function.Injective z_rt := fun i j hij =>
    eqv.injective (Subtype.ext hij)
  have h_e : ∀ j : Fin n, ∃ e : OpenPartialHomeomorph ℂ ℂ,
      (e : ℂ → ℂ) = p.eval ∧ z_rt j ∈ e.source ∧ w₀ ∈ e.target := by
    intro j
    have hpd : p.derivative.eval (z_rt j) ≠ 0 := hreg (z_rt j) (hz_rt_eval j)
    have hstrict := (p.hasStrictDerivAt (z_rt j)).hasStrictFDerivAt_equiv hpd
    refine ⟨hstrict.toOpenPartialHomeomorph p.eval, rfl,
      hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩
    simpa [hz_rt_eval j] using hstrict.image_mem_toOpenPartialHomeomorph_target
  choose e he_coe he_src he_tgt using h_e
  have h_rho : ∃ ρ > 0,
      (∀ i j : Fin n, i ≠ j → 2 * ρ < dist (z_rt i) (z_rt j)) ∧
      (∀ j : Fin n, Metric.ball (z_rt j) ρ ⊆ (e j).source) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.derivative.eval z ≠ 0) := by
    have h_each : ∀ j : Fin n, ∃ ρ_j > 0,
        Metric.ball (z_rt j) ρ_j ⊆ (e j).source ∧
        ∀ z ∈ Metric.ball (z_rt j) ρ_j, p.derivative.eval z ≠ 0 := by
      intro j
      have hop1 : IsOpen ((e j).source ∩ {z | p.derivative.eval z ≠ 0}) :=
        (e j).open_source.inter (isOpen_ne.preimage p.derivative.continuous)
      have hmem : z_rt j ∈ (e j).source ∩ {z | p.derivative.eval z ≠ 0} :=
        ⟨he_src j, hreg (z_rt j) (hz_rt_eval j)⟩
      obtain ⟨ρ_j, hρ_j, hsub⟩ := Metric.isOpen_iff.mp hop1 (z_rt j) hmem
      exact ⟨ρ_j, hρ_j, fun z hz => (hsub hz).1, fun z hz => (hsub hz).2⟩
    choose ρ_j hρ_j_pos hρ_j_src hρ_j_pd using h_each
    let ρ_min_src : ℝ := (Finset.univ.image ρ_j).min' ⟨ρ_j ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hρ_min_pos : 0 < ρ_min_src :=
      (Finset.lt_min'_iff _ _).mpr fun x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact hρ_j_pos j
    let offDiag := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
    by_cases hne_off : offDiag.Nonempty
    · let d_min : ℝ := (offDiag.image fun p : Fin n × Fin n => dist (z_rt p.1) (z_rt p.2)).min'
        (hne_off.image _)
      have hd_min_pos : 0 < d_min := by
        rw [Finset.lt_min'_iff]; intro x hx
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hx
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
        exact dist_pos.mpr (fun heq => hne (hz_inj heq))
      let ρ := min ρ_min_src (d_min / 3)
      have hρ_pos : 0 < ρ := lt_min hρ_min_pos (by positivity)
      refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_in : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        have hle : d_min ≤ dist (z_rt i) (z_rt j) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hij_in)
        have h1 : ρ ≤ d_min / 3 := min_le_right _ _
        linarith
      · intro j
        have h1 : ρ ≤ ρ_j j := (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        exact (Metric.ball_subset_ball h1).trans (hρ_j_src j)
      · intro j z hz
        have h1 : ρ ≤ ρ_j j := (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        exact hρ_j_pd j z (Metric.ball_subset_ball h1 hz)
    · refine ⟨ρ_min_src, hρ_min_pos, ?_, ?_, ?_⟩
      · intro i j hij
        exfalso; exact hne_off ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      · intro j
        have h1 : ρ_min_src ≤ ρ_j j := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        exact (Metric.ball_subset_ball h1).trans (hρ_j_src j)
      · intro j z hz
        have h1 : ρ_min_src ≤ ρ_j j := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        exact hρ_j_pd j z (Metric.ball_subset_ball h1 hz)
  obtain ⟨ρ, hρ_pos, hρ_dist, hρ_src, hρ_pd⟩ := h_rho
  let R₀ : ℝ := 2 * (1 + ‖w₀‖ + ∑ k ∈ Finset.range n, ‖p.coeff k‖) + 1
  have hR₀_bnd : ∀ z : ℂ, p.eval z ∈ Metric.ball w₀ 1 → z ∈ Metric.closedBall (0 : ℂ) R₀ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hz1 : 1 ≤ ‖z‖ := by
      have : 1 ≤ R₀ := by dsimp [R₀]; linarith [norm_nonneg w₀, Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (p.coeff k)]
      linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hdiv := monic_eval_div_pow_sub_one_le hn hp hdp hz1
    let S := ∑ k ∈ Finset.range n, ‖p.coeff k‖
    have hS_div : S / ‖z‖ < 1 / 2 := by
      rw [div_lt_iff₀ hz_pos]
      have hgt' : 2 * (1 + ‖w₀‖ + S) + 1 < ‖z‖ := by dsimp [R₀, S] at hgt; linarith
      have := norm_nonneg w₀
      nlinarith [Finset.sum_nonneg (s := Finset.range n) fun k _ => norm_nonneg (p.coeff k)]
    have hlow : 1 / 2 < ‖p.eval z / z ^ n‖ := by
      have := norm_sub_norm_le 1 (p.eval z / z ^ n); rw [norm_one, norm_sub_rev] at this; linarith
    rw [norm_div, norm_pow, lt_div_iff₀ (pow_pos hz_pos n)] at hlow
    have hzn : ‖z‖ ≤ ‖z‖ ^ n := le_self_pow₀ hz1 (by omega : n ≠ 0)
    have hpz_gt : ‖z‖ / 2 < ‖p.eval z‖ := by nlinarith
    have hpz_le : ‖p.eval z‖ ≤ ‖w₀‖ + 1 := by
      have h1 : ‖p.eval z - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have := norm_sub_norm_le (p.eval z) w₀
      linarith
    have hgt' : 2 * (1 + ‖w₀‖ + S) + 1 < ‖z‖ := hgt
    have : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R₀ \ ⋃ j : Fin n, Metric.ball (z_rt j) ρ
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall 0 R₀).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have h_delta_K : ∃ δ_K > 0, ∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ_K → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ := by
    by_cases hK_emp : K.Nonempty
    · obtain ⟨z_m, hz_m_in, hz_m_min⟩ := hK_cpt.exists_isMinOn hK_emp (p.continuous.sub continuous_const).norm.continuousOn
      have hz_m_ne : p.eval z_m - w₀ ≠ 0 := by
        intro h0
        have hm : z_m ∈ f.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_mon.ne_zero, Polynomial.IsRoot]
          simpa [f] using h0
        obtain ⟨j, hj⟩ := eqv.surjective ⟨z_m, hm⟩
        have hz_eq : z_rt j = z_m := congrArg Subtype.val hj
        exact hz_m_in.2 (mem_iUnion.mpr ⟨j, hz_eq ▸ Metric.mem_ball_self hρ_pos⟩)
      let δ_K := min 1 ‖p.eval z_m - w₀‖
      have hδ_K : 0 < δ_K := lt_min one_pos (norm_pos_iff.mpr hz_m_ne)
      refine ⟨δ_K, hδ_K, fun z hz => ?_⟩
      have hz_ball1 : p.eval z ∈ Metric.ball w₀ 1 := Metric.ball_subset_ball (min_le_left _ _) hz
      have hz_cb := hR₀_bnd z hz_ball1
      by_contra hnot
      have hz_K : z ∈ K := ⟨hz_cb, by simpa using hnot⟩
      have hmin := hz_m_min hz_K
      have hlt : ‖p.eval z - w₀‖ < ‖p.eval z_m - w₀‖ :=
        lt_of_lt_of_le (by simpa only [Metric.mem_ball, Complex.dist_eq] using hz) (min_le_right _ _)
      exact hlt.not_ge hmin
    · rw [Set.not_nonempty_iff_eq_empty] at hK_emp
      refine ⟨1, one_pos, fun z hz => ?_⟩
      have hz_cb := hR₀_bnd z hz
      by_contra hnot
      have hz_K : z ∈ K := ⟨hz_cb, by simpa using hnot⟩
      rw [hK_emp] at hz_K
      exact hz_K
  obtain ⟨δ_K, hδ_K, hcontain⟩ := h_delta_K
  have h_delta_e : ∃ δ > 0, δ ≤ δ_K ∧
      (∀ j : Fin n, Metric.ball w₀ δ ⊆ (e j).target) ∧
      (∀ j : Fin n, MapsTo (e j).symm (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) := by
    have h_each : ∀ j : Fin n, ∃ δ_j > 0,
        Metric.ball w₀ δ_j ⊆ (e j).target ∧
        MapsTo (e j).symm (Metric.ball w₀ δ_j) (Metric.ball (z_rt j) ρ) := by
      intro j
      have hval : (e j).symm w₀ = z_rt j := by
        simpa [he_coe j, hz_rt_eval j] using (e j).left_inv (he_src j)
      have hopen : IsOpen ((e j).target ∩ (e j).symm ⁻¹' Metric.ball (z_rt j) ρ) :=
        (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
      have hmem : w₀ ∈ (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z_rt j) ρ := by
        refine ⟨he_tgt j, ?_⟩
        rw [Set.mem_preimage, hval]
        exact Metric.mem_ball_self hρ_pos
      obtain ⟨δ_j, hδ_j, hsub⟩ := Metric.isOpen_iff.mp hopen w₀ hmem
      exact ⟨δ_j, hδ_j, fun w hw => (hsub hw).1, fun w hw => (hsub hw).2⟩
    choose δ_j hδ_j_pos hδ_j_tgt hδ_j_map using h_each
    let δ_min := (Finset.univ.image δ_j).min' ⟨δ_j ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hδ_min_pos : 0 < δ_min :=
      (Finset.lt_min'_iff _ _).mpr fun x hx => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact hδ_j_pos j
    let δ := min δ_K δ_min
    refine ⟨δ, lt_min hδ_K hδ_min_pos, min_le_left _ _, ?_, ?_⟩
    · intro j
      have h1 : δ ≤ δ_j j := (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact (Metric.ball_subset_ball h1).trans (hδ_j_tgt j)
    · intro j
      have h1 : δ ≤ δ_j j := (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact (hδ_j_map j).mono_left (Metric.ball_subset_ball h1)
  obtain ⟨δ, hδ_pos, hδ_le_K, hδ_tgt, hδ_map⟩ := h_delta_e
  refine ⟨δ, ρ, z_rt, fun j => (e j).symm, hδ_pos, hρ_pos, hz_rt_eval, ?_, ?_, hδ_map, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    have h1 : dist (z_rt i) (z_rt j) ≤ dist (z_rt i) z + dist z (z_rt j) := dist_triangle _ _ _
    have h2 : dist (z_rt i) z < ρ := by simpa [dist_comm] using hzi
    have h3 : dist z (z_rt j) < ρ := hzj
    linarith [hρ_dist i j hij]
  · exact fun z hz => hcontain z (Metric.ball_subset_ball hδ_le_K hz)
  · intro j w hw
    simpa [he_coe j] using (e j).right_inv (hδ_tgt j hw)
  · intro j z hz _
    simpa [he_coe j] using (e j).left_inv (hρ_src j hz)
  · intro j
    exact (e j).continuousOn_symm.mono (hδ_tgt j)
  · intro j w hw
    have hmaps := hδ_map j hw
    have hleft_loc : ∀ᶠ x in 𝓝 ((e j).symm w), (e j).symm (p.eval x) = x :=
      Eventually.mono (Metric.isOpen_ball.mem_nhds hmaps) fun x hx => by
        simpa [he_coe j] using (e j).left_inv (hρ_src j hx)
    have h1 := (p.hasStrictDerivAt ((e j).symm w)).to_local_left_inverse (hρ_pd j _ hmaps) hleft_loc
    rw [show p.eval ((e j).symm w) = w by simpa [he_coe j] using (e j).right_inv (hδ_tgt j hw)] at h1
    exact h1.hasDerivAt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L1859-L2359 (via LTS Wiki)
private lemma arcSet_Icc_measure_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {u v : ℝ} (huv : u ≤ v) (hvu : v - u < 2 * Real.pi)
    (hreg : ∀ t ∈ Icc u v, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p) :
    (μH[1] : Measure ℂ) (arcSet p (Icc u v)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (v - u) ^ (1 / (n : ℝ))) := by
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · have harc_eq : arcSet p (Icc u u) = {z : ℂ | p.eval z = Complex.exp ((u : ℂ) * Complex.I)} := by
      ext z; simp [arcSet]
    rw [harc_eq, hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by omega) _)]
    positivity
  have hp_deriv_ne : p.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
    rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
      show p.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff] at hc
    simp only [Polynomial.coeff_zero, one_mul] at hc
    have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [this] at hc
    exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
  have hchart_at : ∀ t ∈ Icc u v, ∃ (η : ℝ) (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
      0 < η ∧ 0 < δ ∧ 0 < ρ ∧
      (∀ τ ∈ Metric.ball t η, Complex.exp ((τ : ℂ) * Complex.I) ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ z : ℂ, p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
      (∀ j : Fin n, MapsTo (g j) (Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ) (Metric.ball (z_rt j) ρ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ, p.eval (g j w) = w) ∧
      (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ,
        p.eval z ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ → g j (p.eval z) = z) ∧
      (∀ j : Fin n, ContinuousOn (g j) (Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ)) ∧
      (∀ j : Fin n, ∀ w ∈ Metric.ball (Complex.exp ((t : ℂ) * Complex.I)) δ,
        HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w) := by
    intro t ht
    have hreg_t : ∀ z : ℂ, p.eval z = Complex.exp ((t : ℂ) * Complex.I) → p.derivative.eval z ≠ 0 := by
      intro z hz hpd
      exact hreg t ht ((mem_critVals_finset hp_deriv_ne).mpr ⟨z, hpd, hz⟩)
    obtain ⟨δ, ρ, z_rt, g, hδ, hρ, _, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩ :=
      regularFiberChart hn hp hdp hreg_t
    refine ⟨δ / 2, δ, ρ, z_rt, g, half_pos hδ, hδ, hρ, ?_, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm] at hτ ⊢
    have hlip : ‖Complex.exp ((τ : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ ‖τ - t‖ := by
      have hd : ∀ s ∈ Icc (min τ t) (max τ t),
          HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
            (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) s :=
          Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
      have hle := (convex_Icc (min τ t) (max τ t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hd s hs).hasDerivWithinAt)
        (fun s _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])
        (⟨min_le_right _ _, le_max_right _ _⟩ : t ∈ Icc (min τ t) (max τ t))
        (⟨min_le_left _ _, le_max_left _ _⟩ : τ ∈ Icc (min τ t) (max τ t))
      simpa using hle
    exact hlip.trans_lt (by linarith)
  let U_cov : Set ℝ → ℝ := fun _ => 0
  have hcov : Icc u v ⊆ ⋃ t : Icc u v, Metric.ball t.1 (hchart_at t.1 t.2).choose := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hchart_at t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun (_ : Icc u v) => Metric.isOpen_ball) hcov
  let M : ℕ := Nat.ceil ((v - u) / η) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hstep_lt : (v - u) / (M : ℝ) < η := by
    have h1 : (v - u) / η < (M : ℝ) := by
      have h2 := Nat.le_ceil ((v - u) / η)
      dsimp [M]; push_cast; linarith
    have h1' := (div_lt_iff₀ hη_pos).mp h1
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by linarith)
  have hchart_k : ∀ k ∈ Finset.range M,
      ∃ (w₀ : ℂ) (δ ρ : ℝ) (z_rt : Fin n → ℂ) (g : Fin n → ℂ → ℂ),
        0 < δ ∧ 0 < ρ ∧
        (∀ t ∈ Icc (gridPt u v M k) (gridPt u v M (k + 1)),
          Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball w₀ δ) ∧
        Pairwise (fun i j => Disjoint (Metric.ball (z_rt i) ρ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ z : ℂ, p.eval z ∈ Metric.ball w₀ δ → ∃ j : Fin n, z ∈ Metric.ball (z_rt j) ρ) ∧
        (∀ j : Fin n, MapsTo (g j) (Metric.ball w₀ δ) (Metric.ball (z_rt j) ρ)) ∧
        (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, p.eval (g j w) = w) ∧
        (∀ j : Fin n, ∀ z ∈ Metric.ball (z_rt j) ρ, p.eval z ∈ Metric.ball w₀ δ → g j (p.eval z) = z) ∧
        (∀ j : Fin n, ContinuousOn (g j) (Metric.ball w₀ δ)) ∧
        (∀ j : Fin n, ∀ w ∈ Metric.ball w₀ δ, HasDerivAt (g j) ((p.derivative.eval (g j w))⁻¹) w) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have hxk_in : gridPt u v M k ∈ Icc u v := gridPt_mem_Icc huv_lt.le hM_pos hk_lt.le
    obtain ⟨t₀, hball_sub⟩ := hη_sub (gridPt u v M k) hxk_in
    let spec := hchart_at t₀.1 t₀.2
    obtain ⟨δ, ρ, z_rt, g, hη0, hδ, hρ, hball_exp, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩ :=
      spec.choose_spec
    refine ⟨Complex.exp ((t₀.1 : ℂ) * Complex.I), δ, ρ, z_rt, g, hδ, hρ, ?_, hdisj, hcont, hmaps, hright, hleft, hgc, hgd⟩
    intro t ht
    apply hball_exp
    apply hball_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t - gridPt u v M k ≤ gridPt u v M (k + 1) - gridPt u v M k := sub_le_sub_right ht.2 _
    rw [gridPt_step_eq u v hM_pos] at hle
    exact hle.trans_lt hstep_lt
  choose w₀ δ_k ρ_k z_rt_k g_k hδ_k hρ_k hexp_k hdisj_k hcont_k hmaps_k hright_k hleft_k hgc_k hgd_k
    using fun k : Fin M => hchart_k k.1 (Finset.mem_range.mpr k.2)
  let γ (k : Fin M) (j : Fin n) (t : ℝ) : ℂ := g_k k j (Complex.exp ((t : ℂ) * Complex.I))
  let γ' (k : Fin M) (j : Fin n) (t : ℝ) : ℂ :=
    (p.derivative.eval (γ k j t))⁻¹ * (Complex.I * Complex.exp ((t : ℂ) * Complex.I))
  have hγ_deriv : ∀ (k : Fin M) (j : Fin n) (t : ℝ), t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) →
      HasDerivAt (γ k j) (γ' k j t) t := by
    intro k j t ht
    have hw_in := hexp_k k t ht
    have hgd' := hgd_k k j _ hw_in
    have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) t :=
        Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      exact ((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)
    exact hgd'.comp t hexp_d
  have hγ'_cont : ∀ (k : Fin M) (j : Fin n),
      ContinuousOn (γ' k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
    intro k j
    have hγc : ContinuousOn (γ k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) :=
      (hgc_k k j).comp (by fun_prop) fun t ht => hexp_k k t ht
    have hpd_ne : ∀ t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)),
        p.derivative.eval (γ k j t) ≠ 0 := by
      intro t ht hpd
      have ht_in : t ∈ Icc u v :=
        (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
          (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht
      exact hreg t ht_in ((mem_critVals_finset hp_deriv_ne).mpr
        ⟨γ k j t, hpd, hright_k k j _ (hexp_k k t ht)⟩)
    exact ((p.derivative.continuous.continuousOn.comp hγc (mapsTo_univ _ _)).inv₀ hpd_ne).mul
      (by fun_prop)
  have hγ_inj : ∀ (k : Fin M) (j : Fin n),
      InjOn (γ k j) (Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1))) := by
    intro k j t₁ ht₁ t₂ ht₂ heq
    have h1 := hright_k k j _ (hexp_k k t₁ ht₁)
    have h2 := hright_k k j _ (hexp_k k t₂ ht₂)
    have hexp_eq : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) := by
      rw [← h1, ← h2]
      exact congrArg p.eval heq
    have ht1_in : t₁ ∈ Icc u v :=
      (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
        (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht₁
    have ht2_in : t₂ ∈ Icc u v :=
      (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
        (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht₂
    exact eq_of_circleMap_eq (c := 0) one_ne_zero (abs_lt.mpr ⟨by linarith [ht1_in.1, ht2_in.2],
      by linarith [ht1_in.2, ht2_in.1]⟩) (by simpa [circleMap] using hexp_eq)
  have harc_cov : arcSet p (Icc u v) ⊆
      ⋃ k : Fin M, ⋃ j : Fin n, γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
    intro z hz
    obtain ⟨t, ht, hpz⟩ := hz
    have hk_ex : ∃ k : Fin M, t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact ⟨⟨0, hM_pos⟩, ⟨(gridPt_zero u v M).le, by simpa [gridPt_zero] using gridPt_le_of_le huv_lt.le M (Nat.zero_le 1)⟩⟩
      · have ht_ioc : t ∈ Ioc u v := ⟨hgt, ht.2⟩
        rw [Ioc_eq_biUnion_gridPt huv_lt.le hM_pos] at ht_ioc
        simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_ioc
        obtain ⟨k, hk, htk⟩ := ht_ioc
        exact ⟨⟨k, hk⟩, Ioc_subset_Icc_self htk⟩
    obtain ⟨k, htk⟩ := hk_ex
    have hpz_in : p.eval z ∈ Metric.ball (w₀ k) (δ_k k) := hpz.symm ▸ hexp_k k t htk
    obtain ⟨j, hj⟩ := hcont_k k z hpz_in
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, t, htk, ?_⟩⟩
    dsimp [γ]; rw [← hpz]; exact hleft_k k j z hj hpz_in
  have hmeas_union : (μH[1] : Measure ℂ) (arcSet p (Icc u v)) ≤
      ENNReal.ofReal (∑ k : Fin M, ∑ j : Fin n,
        ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖γ' k j t‖) := by
    refine (measure_mono harc_cov).trans ?_
    refine (measure_iUnion_le _).trans ?_
    have hsum_k : (∑' k : Fin M, (μH[1] : Measure ℂ)
          (⋃ j : Fin n, γ k j '' Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)))) ≤
        ∑ k : Fin M, ∑ j : Fin n,
          ENNReal.ofReal (∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖γ' k j t‖) := by
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun j _ => ?_
      have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) :=
        gridPt_le_of_le huv_lt.le M (Nat.le_succ _)
      rw [hausdorffMeasure_one_image_Icc_eq_integral hk_le (hγ_inj k j) (hγ_deriv k j) (hγ'_cont k j)]
    refine hsum_k.trans_eq ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      intervalIntegral.integral_nonneg (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) fun _ _ => norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun j _ =>
      intervalIntegral.integral_nonneg (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) fun _ _ => norm_nonneg _)]
  let L_tot : ℝ := ∑ k : Fin M, ∑ j : Fin n,
    ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), ‖γ' k j t‖
  have hL_bound : L_tot ≤ 8 * (n : ℝ) ^ 2 * (v - u) ^ (1 / (n : ℝ)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let ε₁ := ε / (2 * (M : ℝ) * (n : ℝ))
    have hε₁_pos : 0 < ε₁ := by positivity
    have hK_re : ∀ k : Fin M, ∀ j : Fin n, ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re| ≤
          (∑ r ∈ Finset.range K, |(γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K (r + 1))).re -
            (γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K r)).re|) + ε₁ := by
      intro k j
      exact sum_integral_abs_deriv_le (gridPt_lt_succ huv_lt hM_pos)
        (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k j t ht))
        (Complex.continuous_re.comp_continuousOn (hγ'_cont k j)) hε₁_pos
    have hK_im : ∀ k : Fin M, ∀ j : Fin n, ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀,
        ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im| ≤
          (∑ r ∈ Finset.range K, |(γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K (r + 1))).im -
            (γ k j (gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K r)).im|) + ε₁ := by
      intro k j
      exact sum_integral_abs_deriv_le (gridPt_lt_succ huv_lt hM_pos)
        (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv k j t ht))
        (Complex.continuous_im.comp_continuousOn (hγ'_cont k j)) hε₁_pos
    choose K₀_re _ hK₀_re using hK_re
    choose K₀_im _ hK₀_im using hK_im
    let K : ℕ := max 1 (max (Finset.univ.sup fun p : Fin M × Fin n => K₀_re p.1 p.2)
      (Finset.univ.sup fun p : Fin M × Fin n => K₀_im p.1 p.2))
    have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hK_ge_re : ∀ k j, K₀_re k j ≤ K := fun k j =>
      (Finset.le_sup (f := fun p : Fin M × Fin n => K₀_re p.1 p.2) (Finset.mem_univ (k, j))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hK_ge_im : ∀ k j, K₀_im k j ≤ K := fun k j =>
      (Finset.le_sup (f := fun p : Fin M × Fin n => K₀_im p.1 p.2) (Finset.mem_univ (k, j))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    let y_pt (k : Fin M) (r : ℕ) : ℝ := gridPt (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) K r
    let w_u : ℂ := Complex.exp ((u : ℂ) * Complex.I)
    let rad : ℝ := (v - u) ^ (1 / (n : ℝ))
    have hrad_nn : 0 ≤ rad := Real.rpow_nonneg (sub_nonneg.mpr huv_lt.le) _
    have hz_near_root : ∀ (k : Fin M) (j : Fin n) (t : ℝ), t ∈ Icc (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) →
        ∃ r₀ ∈ (p - C w_u).roots.toFinset, ‖γ k j t - r₀‖ ≤ rad := by
      intro k j t ht
      have ht_in : t ∈ Icc u v :=
        (Icc_subset_Icc (gridPt_mem_Icc huv_lt.le hM_pos k.2.le).1
          (gridPt_mem_Icc huv_lt.le hM_pos k.2).2) ht
      have hp_eq : p.eval (γ k j t) = Complex.exp ((t : ℂ) * Complex.I) := hright_k k j _ (hexp_k k t ht)
      obtain ⟨r₀, hr₀, hr_pow⟩ := monic_sub_eval_le_exists_root hn hp hdp (γ k j t) w_u
      refine ⟨r₀, hr₀, ?_⟩
      have hexp_lip : ‖Complex.exp ((t : ℂ) * Complex.I) - w_u‖ ≤ t - u := by
        have hd : ∀ s ∈ Icc u v,
            HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
              (Complex.I * Complex.exp ((s : ℂ) * Complex.I)) s := fun s _ => by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) (1 * Complex.I) s :=
            Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
          exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (by ring)
        have hle := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs => (hd s hs).hasDerivWithinAt)
          (fun s _ => by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one])
          ⟨le_rfl, huv_lt.le⟩ ht_in
        simpa [w_u, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_in.1)] using hle
      have hpow_le : ‖γ k j t - r₀‖ ^ n ≤ v - u := by
        calc ‖γ k j t - r₀‖ ^ n ≤ ‖p.eval (γ k j t) - w_u‖ := hr_pow
          _ = ‖Complex.exp ((t : ℂ) * Complex.I) - w_u‖ := by rw [hp_eq]
          _ ≤ t - u := hexp_lip
          _ ≤ v - u := sub_le_sub_right ht_in.2 u
      have h1 : (‖γ k j t - r₀‖ ^ n) ^ (1 / (n : ℝ)) ≤ rad :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
        Real.rpow_one] at h1
      exact h1
    have hcoord_bnd : ∀ (coord : ℂ → ℝ) (hcoord_cont : Continuous coord)
        (hcoord_lip : ∀ z w : ℂ, |coord z - coord w| ≤ ‖z - w‖)
        (hcoord_fin : ∀ y : ℝ, ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z : ℂ | ‖p.eval z‖ = 1 ∧ coord z = y} ⊆ (F : Set ℂ)),
        (∑ k : Fin M, ∑ j : Fin n, ∑ r ∈ Finset.range K,
          |coord (γ k j (y_pt k (r + 1))) - coord (γ k j (y_pt k r))|) ≤
            4 * (n : ℝ) ^ 2 * rad := by
      intro coord hcoord_cont hcoord_lip hcoord_fin
      let I_triples : Finset (Fin M × Fin n × Fin K) := Finset.univ
      let lo (p3 : Fin M × Fin n × Fin K) : ℝ :=
        min (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))))
      let hi (p3 : Fin M × Fin n × Fin K) : ℝ :=
        max (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))) (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))))
      let ind (p3 : Fin M × Fin n × Fin K) : ℝ → ℝ :=
        (Ioo (lo p3) (hi p3)).indicator (fun _ => (1 : ℝ))
      have hind_int : ∀ p3, Integrable (ind p3) := fun p3 =>
        (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
      have hind_eq : ∀ p3 : Fin M × Fin n × Fin K,
          (∫ y : ℝ, ind p3 y) =
            |coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))) - coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))| := by
        intro p3
        dsimp [ind, lo, hi]
        rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max),
          max_sub_min_eq_abs, abs_sub_comm]
      have hsum_eq_int :
          (∑ k : Fin M, ∑ j : Fin n, ∑ r ∈ Finset.range K,
            |coord (γ k j (y_pt k (r + 1))) - coord (γ k j (y_pt k r))|) =
            ∫ y : ℝ, (∑ p3 ∈ I_triples, ind p3 y) := by
        rw [MeasureTheory.integral_finsetSum _ (fun p3 _ => hind_int p3)]
        simp_rw [hind_eq]
        have h1 : (∑ k : Fin M, ∑ j : Fin n, ∑ r : Fin K,
            |coord (γ k j (y_pt k (r.1 + 1))) - coord (γ k j (y_pt k r.1))|) =
            ∑ p3 ∈ I_triples,
              |coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))) - coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))| := by
          dsimp [I_triples]; simp only [Fintype.sum_prod_type]
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun r =>
          |coord (γ k j (y_pt k (r + 1))) - coord (γ k j (y_pt k r))|) K).symm
      let S_supp : Set ℝ :=
        ⋃ r₀ ∈ (p - C w_u).roots.toFinset, Icc (coord r₀ - rad) (coord r₀ + rad)
      have hS_meas : MeasurableSet S_supp :=
        Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
      have hS_vol : volume S_supp ≤ ENNReal.ofReal (2 * (n : ℝ) * rad) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hcard_le : (p - C w_u).roots.toFinset.card ≤ n := by
          have hdeg : (p - C w_u).natDegree = n := by rw [Polynomial.natDegree_sub_C, hdp]
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
        calc ∑ r₀ ∈ (p - C w_u).roots.toFinset, volume (Icc (coord r₀ - rad) (coord r₀ + rad))
            = ∑ _r₀ ∈ (p - C w_u).roots.toFinset, ENNReal.ofReal (2 * rad) := by
                refine Finset.sum_congr rfl fun r₀ _ => ?_
                rw [Real.volume_Icc]; congr 1; ring
          _ = ((p - C w_u).roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (2 * rad) := by simp
          _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * rad) := by gcongr
          _ = ENNReal.ofReal (2 * (n : ℝ) * rad) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; ring
      have hpt_bnd : ∀ y : ℝ, (∑ p3 ∈ I_triples, ind p3 y) ≤ S_supp.indicator (fun _ => (2 * (n : ℝ))) y := by
        intro y
        let active := I_triples.filter fun p3 => y ∈ Ioo (lo p3) (hi p3)
        have hsum_active : (∑ p3 ∈ I_triples, ind p3 y) = (active.card : ℝ) := by
          simp_rw [ind, Set.indicator_apply]
          rw [← Finset.sum_filter (p := fun p3 => y ∈ Ioo (lo p3) (hi p3))]
          simp [active]
        rw [hsum_active]
        by_cases hact : active.Nonempty
        · have hmem_choose : ∀ p3 ∈ active,
              ∃ t ∈ Ioo (y_pt p3.1 p3.2.2.1) (y_pt p3.1 (p3.2.2.1 + 1)),
                coord (γ p3.1 p3.2.1 t) = y := by
            intro p3 hp3
            have hy_in := (Finset.mem_filter.mp hp3).2
            have hy_lt : y_pt p3.1 p3.2.2.1 < y_pt p3.1 (p3.2.2.1 + 1) :=
              gridPt_lt_succ (gridPt_lt_succ huv_lt hM_pos) hK_pos
            have hsub_k : Icc (y_pt p3.1 p3.2.2.1) (y_pt p3.1 (p3.2.2.1 + 1)) ⊆
                Icc (gridPt u v M p3.1.1) (gridPt u v M (p3.1.1 + 1)) :=
              Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2.le).1
                (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2).2
            have hc_p : ContinuousOn (fun t => coord (γ p3.1 p3.2.1 t))
                (Icc (y_pt p3.1 p3.2.2.1) (y_pt p3.1 (p3.2.2.1 + 1))) :=
              hcoord_cont.comp_continuousOn
                (fun t ht => (hγ_deriv p3.1 p3.2.1 t (hsub_k ht)).continuousAt.continuousWithinAt)
            rcases le_total (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1)))
                (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1)))) with hle | hge
            · have hy_mem : y ∈ Ioo (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1)))
                  (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1)))) := by
                simpa [lo, hi, min_eq_left hle, max_eq_right hle] using hy_in
              exact intermediate_value_Ioo hy_lt.le hc_p hy_mem
            · have hy_mem : y ∈ Ioo (coord (γ p3.1 p3.2.1 (y_pt p3.1 (p3.2.2.1 + 1))))
                  (coord (γ p3.1 p3.2.1 (y_pt p3.1 p3.2.2.1))) := by
                simpa [lo, hi, min_eq_right hge, max_eq_left hge] using hy_in
              exact intermediate_value_Ioo' hy_lt.le hc_p hy_mem
          choose t_of ht_in_of ht_eq_of using hmem_choose
          obtain ⟨p₀, hp₀⟩ := hact
          have hy_S : y ∈ S_supp := by
            have ht0_sub : t_of p₀ hp₀ ∈ Icc (gridPt u v M p₀.1.1) (gridPt u v M (p₀.1.1 + 1)) :=
              (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₀.2.2.2.le).1
                (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₀.2.2.2).2)
                (Ioo_subset_Icc_self (ht_in_of p₀ hp₀))
            obtain ⟨r₀, hr₀, hrad⟩ := hz_near_root p₀.1 p₀.2.1 (t_of p₀ hp₀) ht0_sub
            refine mem_biUnion hr₀ ⟨?_, ?_⟩
            · have := abs_le.mp ((hcoord_lip _ _).trans hrad)
              rw [ht_eq_of p₀ hp₀] at this; linarith [this.1]
            · have := abs_le.mp ((hcoord_lip _ _).trans hrad)
              rw [ht_eq_of p₀ hp₀] at this; linarith [this.2]
          rw [Set.indicator_of_mem hy_S]
          obtain ⟨F_y, hFy_card, hFy_sub⟩ := hcoord_fin y
          have hcard_le : active.card ≤ F_y.card := by
            let f_inj : (p3 : Fin M × Fin n × Fin K) → p3 ∈ active → ℂ := fun p3 hp3 =>
              γ p3.1 p3.2.1 (t_of p3 hp3)
            refine Finset.card_le_card_of_injOn (fun p3 => if hp3 : p3 ∈ active then f_inj p3 hp3 else 0) ?_ ?_
            · intro p3 hp3
              dsimp only
              rw [dif_pos (Finset.mem_coe.mp hp3)]
              apply hFy_sub
              have hsub_k : t_of p3 hp3 ∈ Icc (gridPt u v M p3.1.1) (gridPt u v M (p3.1.1 + 1)) :=
                (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2.le).1
                  (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p3.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p3 hp3))
              refine ⟨?_, ht_eq_of p3 hp3⟩
              rw [hright_k p3.1 p3.2.1 _ (hexp_k p3.1 _ hsub_k), Complex.norm_exp_ofReal_mul_I]
            · intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq
              rw [dif_pos (Finset.mem_coe.mp hp₁), dif_pos (Finset.mem_coe.mp hp₂)] at heq
              have hsub1 : t_of p₁ hp₁ ∈ Icc (gridPt u v M p₁.1.1) (gridPt u v M (p₁.1.1 + 1)) :=
                (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2.le).1
                  (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p₁ hp₁))
              have hsub2 : t_of p₂ hp₂ ∈ Icc (gridPt u v M p₂.1.1) (gridPt u v M (p₂.1.1 + 1)) :=
                (Icc_subset_Icc (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2.le).1
                  (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2).2)
                  (Ioo_subset_Icc_self (ht_in_of p₂ hp₂))
              have hexp_eq : Complex.exp ((t_of p₁ hp₁ : ℂ) * Complex.I) =
                  Complex.exp ((t_of p₂ hp₂ : ℂ) * Complex.I) := by
                have hg_eq : g_k p₁.1 p₁.2.1 (Complex.exp ((t_of p₁ hp₁ : ℂ) * Complex.I)) =
                    g_k p₂.1 p₂.2.1 (Complex.exp ((t_of p₂ hp₂ : ℂ) * Complex.I)) := heq
                rw [← hright_k p₁.1 p₁.2.1 _ (hexp_k p₁.1 _ hsub1),
                  ← hright_k p₂.1 p₂.2.1 _ (hexp_k p₂.1 _ hsub2), hg_eq]
              have ht1_uv : t_of p₁ hp₁ ∈ Ioo u v := by
                have hlt1 : u < t_of p₁ hp₁ :=
                  ((gridPt_mem_Icc huv_lt.le hM_pos p₁.1.2.le).1.trans
                    (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2.le).1).trans_lt
                    (ht_in_of p₁ hp₁).1
                have hlt2 : t_of p₁ hp₁ < v := (ht_in_of p₁ hp₁).2.trans_le
                  ((gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2).2.trans
                    (gridPt_mem_Icc huv_lt.le hM_pos p₁.1.2).2)
                exact ⟨hlt1, hlt2⟩
              have ht2_uv : t_of p₂ hp₂ ∈ Ioo u v := by
                have hlt1 : u < t_of p₂ hp₂ :=
                  ((gridPt_mem_Icc huv_lt.le hM_pos p₂.1.2.le).1.trans
                    (gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2.le).1).trans_lt
                    (ht_in_of p₂ hp₂).1
                have hlt2 : t_of p₂ hp₂ < v := (ht_in_of p₂ hp₂).2.trans_le
                  ((gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2).2.trans
                    (gridPt_mem_Icc huv_lt.le hM_pos p₂.1.2).2)
                exact ⟨hlt1, hlt2⟩
              have ht_eq : t_of p₁ hp₁ = t_of p₂ hp₂ := exp_mul_I_injOn_Ioo hvu.le ht1_uv ht2_uv hexp_eq
              have hk_eq : p₁.1 = p₂.1 := by
                by_contra hkne
                have hdisj := pairwiseDisjoint_Ioc_gridPt u v M (Fin.val_ne_iff.mpr hkne)
                have h1_ioc : t_of p₁ hp₁ ∈ Ioc (gridPt u v M p₁.1.1) (gridPt u v M (p₁.1.1 + 1)) :=
                  ⟨(gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₁.2.2.2.le).1.trans_lt
                    (ht_in_of p₁ hp₁).1, hsub1.2⟩
                have h2_ioc : t_of p₂ hp₂ ∈ Ioc (gridPt u v M p₂.1.1) (gridPt u v M (p₂.1.1 + 1)) :=
                  ⟨(gridPt_mem_Icc (gridPt_le_of_le huv_lt.le M (Nat.le_succ _)) hK_pos p₂.2.2.2.le).1.trans_lt
                    (ht_in_of p₂ hp₂).1, hsub2.2⟩
                exact disjoint_left.mp hdisj h1_ioc (ht_eq ▸ h2_ioc)
              have hr_eq : p₁.2.2 = p₂.2.2 := by
                by_contra hrne
                have hdisj := pairwiseDisjoint_Ioc_gridPt (gridPt u v M p₁.1.1) (gridPt u v M (p₁.1.1 + 1)) K
                  (Fin.val_ne_iff.mpr hrne)
                have h1_ioc : t_of p₁ hp₁ ∈ Ioc (y_pt p₁.1 p₁.2.2.1) (y_pt p₁.1 (p₁.2.2.1 + 1)) :=
                  Ioo_subset_Ioc_self (ht_in_of p₁ hp₁)
                have h2_ioc : t_of p₂ hp₂ ∈ Ioc (y_pt p₁.1 p₂.2.2.1) (y_pt p₁.1 (p₂.2.2.1 + 1)) := by
                  rw [hk_eq]; exact Ioo_subset_Ioc_self (ht_in_of p₂ hp₂)
                exact disjoint_left.mp hdisj h1_ioc (ht_eq ▸ h2_ioc)
              have hj_eq : p₁.2.1 = p₂.2.1 := by
                by_contra hjne
                have hdisj := hdisj_k p₁.1 hjne
                have h1_ball : f_inj p₁ hp₁ ∈ Metric.ball (z_rt_k p₁.1 p₁.2.1) (ρ_k p₁.1) :=
                  hmaps_k p₁.1 p₁.2.1 (hexp_k p₁.1 _ hsub1)
                have h2_ball : f_inj p₂ hp₂ ∈ Metric.ball (z_rt_k p₁.1 p₂.2.1) (ρ_k p₁.1) := by
                  rw [hk_eq]; exact hmaps_k p₂.1 p₂.2.1 (hexp_k p₂.1 _ hsub2)
                exact disjoint_left.mp hdisj h1_ball (heq ▸ h2_ball)
              exact Prod.ext hk_eq (Prod.ext hj_eq hr_eq)
          exact_mod_cast hcard_le.trans hFy_card
        · rw [Finset.not_nonempty_iff_eq_empty] at hact
          rw [hact, Finset.card_empty, Nat.cast_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
      rw [hsum_eq_int]
      have hint_ind : Integrable (S_supp.indicator (fun _ : ℝ => (2 * (n : ℝ)))) :=
        (integrable_indicator_iff hS_meas).mpr
          (integrableOn_const (lt_of_le_of_lt hS_vol ENNReal.ofReal_lt_top).ne)
      have hmono := MeasureTheory.integral_mono
        (integrable_finsetSum _ fun p3 _ => hind_int p3) hint_ind hpt_bnd
      refine hmono.trans ?_
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
      have hvol_real : volume.real S_supp ≤ 2 * (n : ℝ) * rad := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_vol).trans_eq
          (ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (n : ℝ) * rad))
      nlinarith [show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity]
    have hre_bnd := hcoord_bnd Complex.re Complex.continuous_re
      (fun z w => by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)
      (lemniscate_inter_re_subset_finset hn hp hdp)
    have him_bnd := hcoord_bnd Complex.im Complex.continuous_im
      (fun z w => by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _)
      (lemniscate_inter_im_subset_finset hn hp hdp)
    have hnorm_sum : L_tot ≤
        (∑ k : Fin M, ∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re|) +
        (∑ k : Fin M, ∑ j : Fin n, ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hk_le : gridPt u v M k.1 ≤ gridPt u v M (k.1 + 1) :=
        gridPt_le_of_le huv_lt.le M (Nat.le_succ _)
      have h1 : IntervalIntegrable (fun t => |(γ' k j t).re|) volume (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) :=
        (Complex.continuous_re.comp_continuousOn (hγ'_cont k j)).abs.intervalIntegrable_of_Icc hk_le
      have h2 : IntervalIntegrable (fun t => |(γ' k j t).im|) volume (gridPt u v M k.1) (gridPt u v M (k.1 + 1)) :=
        (Complex.continuous_im.comp_continuousOn (hγ'_cont k j)).abs.intervalIntegrable_of_Icc hk_le
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_mono_on hk_le ((hγ'_cont k j).norm.intervalIntegrable_of_Icc hk_le)
        (h1.add h2) fun t _ => Complex.norm_le_abs_re_add_abs_im _
    have hre_tot : (∑ k : Fin M, ∑ j : Fin n,
          ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re|) ≤
        4 * (n : ℝ) ^ 2 * rad + ε / 2 := by
      have h1 : (∑ k : Fin M, ∑ j : Fin n,
            ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).re|) ≤
          (∑ k : Fin M, ∑ j : Fin n, (∑ r ∈ Finset.range K,
            |(γ k j (y_pt k (r + 1))).re - (γ k j (y_pt k r)).re| + ε₁)) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hK₀_re k j K (hK_ge_re k j)
      have hsum_eps : (∑ _k : Fin M, ∑ _j : Fin n, ε₁) = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε₁]
        have hMn_ne : (M : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
        field_simp [hMn_ne] <;> ring
      rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib), Finset.sum_add_distrib, hsum_eps] at h1
      linarith
    have him_tot : (∑ k : Fin M, ∑ j : Fin n,
          ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im|) ≤
        4 * (n : ℝ) ^ 2 * rad + ε / 2 := by
      have h1 : (∑ k : Fin M, ∑ j : Fin n,
            ∫ t in (gridPt u v M k.1)..(gridPt u v M (k.1 + 1)), |(γ' k j t).im|) ≤
          (∑ k : Fin M, ∑ j : Fin n, (∑ r ∈ Finset.range K,
            |(γ k j (y_pt k (r + 1))).im - (γ k j (y_pt k r)).im| + ε₁)) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hK₀_im k j K (hK_ge_im k j)
      have hsum_eps : (∑ _k : Fin M, ∑ _j : Fin n, ε₁) = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε₁]
        have hMn_ne : (M : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
        field_simp [hMn_ne] <;> ring
      rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib), Finset.sum_add_distrib, hsum_eps] at h1
      linarith
    linarith
  exact hmeas_union.trans (ENNReal.ofReal_le_ofReal hL_bound)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L2361-L2430 (via LTS Wiki)
private lemma arcSet_Ioo_measure_le {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {a b : ℝ} (hab : a ≤ b) (hba : b - a < 2 * Real.pi)
    (hreg : ∀ t ∈ Ioo a b, Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo a b)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [arcSet]
  let u_m (m : ℕ) : ℝ := a + (b - a) / ((m + 3 : ℕ) : ℝ)
  let v_m (m : ℕ) : ℝ := b - (b - a) / ((m + 3 : ℕ) : ℝ)
  have hsub_m : ∀ m : ℕ, Icc (u_m m) (v_m m) ⊆ Ioo a b := fun m t ht => by
    have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab_lt) (by positivity)
    exact ⟨by dsimp [u_m] at ht; linarith [ht.1], by dsimp [v_m] at ht; linarith [ht.2]⟩
  have hIoo_eq : Ioo a b = ⋃ m : ℕ, Icc (u_m m) (v_m m) := by
    ext t
    simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hat, htb⟩
      let d := min (t - a) (b - t)
      have hd_pos : 0 < d := lt_min (sub_pos.mpr hat) (sub_pos.mpr htb)
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / d)
      refine ⟨m, ?_, ?_⟩
      · have hm3 : (b - a) / d < ((m + 3 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
        have hstep : (b - a) / ((m + 3 : ℕ) : ℝ) < d :=
          (div_lt_comm₀ hd_pos (by positivity : (0 : ℝ) < ((m + 3 : ℕ) : ℝ))).mp hm3
        dsimp [u_m]; linarith [min_le_left (t - a) (b - t)]
      · have hm3 : (b - a) / d < ((m + 3 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
        have hstep : (b - a) / ((m + 3 : ℕ) : ℝ) < d :=
          (div_lt_comm₀ hd_pos (by positivity : (0 : ℝ) < ((m + 3 : ℕ) : ℝ))).mp hm3
        dsimp [v_m]; linarith [min_le_right (t - a) (b - t)]
    · rintro ⟨m, hm⟩
      exact hsub_m m hm
  have harc_eq : arcSet p (Ioo a b) = ⋃ m : ℕ, arcSet p (Icc (u_m m) (v_m m)) := by
    ext z
    simp only [arcSet, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hpz⟩
      rw [hIoo_eq, mem_iUnion] at ht
      obtain ⟨m, hm⟩ := ht
      exact ⟨m, t, hm, hpz⟩
    · rintro ⟨m, t, hm, hpz⟩
      exact ⟨t, hIoo_eq.symm ▸ mem_iUnion.mpr ⟨m, hm⟩, hpz⟩
  have hmono : Monotone fun m : ℕ => arcSet p (Icc (u_m m) (v_m m)) := by
    intro m₁ m₂ hm z ⟨t, ht, hpz⟩
    refine ⟨t, ⟨?_, ?_⟩, hpz⟩
    · have h1 : (b - a) / ((m₂ + 3 : ℕ) : ℝ) ≤ (b - a) / ((m₁ + 3 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by positivity)
        exact_mod_cast Nat.add_le_add_right hm 3
      dsimp [u_m] at ht ⊢; linarith [ht.1]
    · have h1 : (b - a) / ((m₂ + 3 : ℕ) : ℝ) ≤ (b - a) / ((m₁ + 3 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by positivity)
        exact_mod_cast Nat.add_le_add_right hm 3
      dsimp [v_m] at ht ⊢; linarith [ht.2]
  rw [harc_eq, hmono.measure_iUnion]
  refine iSup_le fun m => ?_
  have huv_m : u_m m ≤ v_m m := by
    dsimp [u_m, v_m]
    have hm3 : (2 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 3)
    have hdiv : (b - a) / ((m + 3 : ℕ) : ℝ) ≤ (b - a) / 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab_lt.le) (by norm_num) hm3
    linarith
  have hle := arcSet_Icc_measure_le hn hp hdp huv_m
    (by
      have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab_lt) (by positivity)
      dsimp [u_m, v_m]; linarith)
    (fun t ht => hreg t (hsub_m m ht))
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsub_le : v_m m - u_m m ≤ b - a := by
    have hpos : 0 < (b - a) / ((m + 3 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab_lt) (by positivity)
    dsimp [u_m, v_m]; linarith
  gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L2686-L2692 (via LTS Wiki)
private lemma strictMonoOn_Icc_bounds {c : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (hc0 : c 0 = a) (hcN : c N = b) (hmono : StrictMonoOn c (Icc 0 N)) {s : ℕ} (hs : s < N) :
    a ≤ c s ∧ c (s + 1) ≤ b := by
  refine ⟨hc0 ▸ (if h0 : s = 0 then h0 ▸ le_rfl else
      (hmono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.pos_of_ne_zero h0)).le),
    hcN ▸ (if h1 : s + 1 = N then h1 ▸ le_rfl else
      (hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ (by omega)).le)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L2694-L2803 (via LTS Wiki)
private lemma partition_Ioo_diff_finset_ab {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ (N : ℕ) (c : ℕ → ℝ), 0 < N ∧ N ≤ S.card + 1 ∧ c 0 = a ∧ c N = b ∧
      StrictMonoOn c (Icc 0 N) ∧
      (∀ s < N, (Ioo (c s) (c (s + 1))) ∩ (S : Set ℝ) = ∅) ∧
      (Ioo a b \ (S : Set ℝ)) = ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) := by
  classical
  let S₀ : Finset ℝ := S.filter (fun x => x ∈ Ioo a b)
  have hind : ∀ (T : Finset ℝ), (∀ x ∈ T, x ∈ Ioo a b) →
      ∃ (N : ℕ) (c : ℕ → ℝ), 0 < N ∧ N ≤ T.card + 1 ∧ c 0 = a ∧ c N = b ∧
        StrictMonoOn c (Icc 0 N) ∧
        (∀ s < N, (Ioo (c s) (c (s + 1))) ∩ (T : Set ℝ) = ∅) ∧
        (Ioo a b \ (T : Set ℝ)) = ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, fun k => if k = 0 then a else b, one_pos, by simp, rfl, rfl,
        fun i hi j hj hij => by have := hi.2; have := hj.2; simp [show i = 0 by omega, show j = 1 by omega, hab],
        fun s _ => by simp, by simp⟩
    | @insert x T hx ih =>
      obtain ⟨N, c, hN, hN_card, hc0, hcN, hmono, hdisj, hcov⟩ := ih fun y hy => hT y (Finset.mem_insert_of_mem hy)
      have hx_in : x ∈ Ioo a b \ (T : Set ℝ) := ⟨hT x (Finset.mem_insert_self x T), fun h => hx (Finset.mem_coe.mp h)⟩
      rw [hcov] at hx_in
      obtain ⟨s₀, hs₀, hx_s₀⟩ := by simpa only [mem_iUnion, Finset.mem_range, exists_prop] using hx_in
      let c' : ℕ → ℝ := fun k => if k ≤ s₀ then c k else if k = s₀ + 1 then x else c (k - 1)
      have hc'_lt : ∀ k < N + 1, c' k < c' (k + 1) := fun k hk => by
        by_cases h1 : k < s₀
        · dsimp [c']; simp only [if_pos h1.le, if_pos (show k + 1 ≤ s₀ from h1)]
          exact hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self k)
        · by_cases h2 : k = s₀
          · subst h2; dsimp [c']; simp only [le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega]; exact hx_s₀.1
          · by_cases h3 : k = s₀ + 1
            · subst h3; dsimp [c']; simp only [show ¬ s₀ + 1 ≤ s₀ by omega, ↓reduceIte,
                show ¬ s₀ + 1 + 1 ≤ s₀ by omega, show s₀ + 1 + 1 ≠ s₀ + 1 by omega, Nat.add_sub_cancel]; exact hx_s₀.2
            · dsimp [c']; simp only [if_neg (show ¬ k ≤ s₀ by omega), if_neg h3,
                if_neg (show ¬ k + 1 ≤ s₀ by omega), if_neg (show k + 1 ≠ s₀ + 1 by omega),
                show k + 1 - 1 = (k - 1) + 1 by omega]
              exact hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
      have hc'_mono : StrictMonoOn c' (Icc 0 (N + 1)) := fun i hi j hj hij => by
        have hstep : ∀ d m : ℕ, m + d ≤ N + 1 → 0 < d → c' m < c' (m + d) := fun d => by
          induction d with
          | zero => intro _ _ hd; omega
          | succ d ihd =>
            intro m hmd _; rcases Nat.eq_zero_or_pos d with rfl | hdp
            · simpa using hc'_lt m (by omega)
            · exact (ihd m (by omega) hdp).trans (hc'_lt (m + d) (by omega))
        have hadd : i + (j - i) = j := Nat.add_sub_cancel' hij.le
        exact hadd ▸ hstep (j - i) i (by rw [hadd]; exact hj.2) (Nat.sub_pos_of_lt hij)
      have hc'0 : c' 0 = a := by dsimp [c']; simp [hc0]
      have hc'N : c' (N + 1) = b := by
        dsimp [c']; rw [if_neg (by omega), if_neg (by omega)]; simpa using hcN
      have hsub_old : ∀ s < N + 1, ∃ s' < N, Ioo (c' s) (c' (s + 1)) ⊆ Ioo (c s') (c (s' + 1)) := fun s hs => by
        by_cases h1 : s < s₀
        · exact ⟨s, by omega, fun u hu => by dsimp [c'] at hu; simpa [show s ≤ s₀ by omega, show s + 1 ≤ s₀ by omega] using hu⟩
        · by_cases h2 : s = s₀
          · exact ⟨s₀, hs₀, fun u hu => by
              dsimp [c'] at hu; simp only [h2, le_refl, ↓reduceIte, show ¬ s₀ + 1 ≤ s₀ by omega] at hu; exact ⟨hu.1, hu.2.trans hx_s₀.2⟩⟩
          · by_cases h3 : s = s₀ + 1
            · exact ⟨s₀, hs₀, fun u hu => by
                dsimp [c'] at hu; simp only [h3, show ¬ s₀ + 1 ≤ s₀ by omega, ↓reduceIte, show ¬ s₀ + 1 + 1 ≤ s₀ by omega,
                  show s₀ + 1 + 1 ≠ s₀ + 1 by omega, Nat.add_sub_cancel] at hu; exact ⟨hx_s₀.1.trans hu.1, hu.2⟩⟩
            · exact ⟨s - 1, by omega, fun u hu => by
                dsimp [c'] at hu
                simp only [if_neg (show ¬ s ≤ s₀ by omega), if_neg h3, if_neg (show ¬ s + 1 ≤ s₀ by omega),
                  if_neg (show s + 1 ≠ s₀ + 1 by omega)] at hu
                rwa [show s - 1 + 1 = s by omega]⟩
      have hnex : ∀ s < N + 1, x ∉ Ioo (c' s) (c' (s + 1)) := fun s hs hmem => by
        rw [show x = c' (s₀ + 1) by dsimp [c']; simp [show ¬ s₀ + 1 ≤ s₀ by omega]] at hmem
        rcases lt_or_ge s (s₀ + 1) with h1 | h1
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr (by omega : s + 1 ≤ s₀ + 1)).not_gt hmem.2
        · exact (hc'_mono.le_iff_le ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ |>.mpr h1).not_gt hmem.1
      refine ⟨N + 1, c', Nat.succ_pos N, by rw [Finset.card_insert_of_notMem hx]; omega, hc'0, hc'N, hc'_mono, fun s hs => ?_, ?_⟩
      · ext t; simp only [mem_inter_iff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
        rintro hts (rfl | htT)
        · exact hnex s hs hts
        · obtain ⟨s', hs', hsub⟩ := hsub_old s hs
          have hm : t ∈ Ioo (c s') (c (s' + 1)) ∩ (T : Set ℝ) := ⟨hsub hts, htT⟩
          rwa [hdisj s' hs'] at hm
      · ext t; simp only [mem_diff, Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or, mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨⟨ht_a, ht_b⟩, ht_nex, ht_nT⟩
          have ht_u : t ∈ ⋃ s ∈ Finset.range N, Ioo (c s) (c (s + 1)) :=
            hcov ▸ (⟨⟨ht_a, ht_b⟩, ht_nT⟩ : t ∈ Ioo a b \ (T : Set ℝ))
          obtain ⟨s, hs, ht_s⟩ := by simpa only [mem_iUnion, Finset.mem_range, exists_prop] using ht_u
          by_cases h1 : s < s₀
          · refine ⟨s, by omega, ?_⟩; dsimp [c']; simpa [show s ≤ s₀ by omega, show s + 1 ≤ s₀ by omega] using ht_s
          · by_cases h2 : s = s₀
            · subst h2; rcases lt_trichotomy t x with hlt | rfl | hgt
              · refine ⟨s, by omega, ?_⟩; dsimp [c']; simp only [le_refl, ↓reduceIte, show ¬ s + 1 ≤ s by omega]; exact ⟨ht_s.1, hlt⟩
              · exact absurd rfl ht_nex
              · refine ⟨s + 1, by omega, ?_⟩; dsimp [c']; simp only [show ¬ s + 1 ≤ s by omega, ↓reduceIte,
                  show ¬ s + 1 + 1 ≤ s by omega, show s + 1 + 1 ≠ s + 1 by omega, Nat.add_sub_cancel]; exact ⟨hgt, ht_s.2⟩
            · refine ⟨s + 1, by omega, ?_⟩; dsimp [c']
              simp only [if_neg (show ¬ s + 1 ≤ s₀ by omega), if_neg (show s + 1 ≠ s₀ + 1 by omega),
                if_neg (show ¬ s + 1 + 1 ≤ s₀ by omega), if_neg (show s + 1 + 1 ≠ s₀ + 1 by omega), Nat.add_sub_cancel]; exact ht_s
        · rintro ⟨s, hs, ht_s⟩
          have hb := strictMonoOn_Icc_bounds hc'0 hc'N hc'_mono hs
          refine ⟨⟨hb.1.trans_lt ht_s.1, ht_s.2.trans_le hb.2⟩, fun h => hnex s hs (h ▸ ht_s), fun htT => ?_⟩
          obtain ⟨s', hs', hsub⟩ := hsub_old s hs
          have hm : t ∈ Ioo (c s') (c (s' + 1)) ∩ (T : Set ℝ) := ⟨hsub ht_s, htT⟩
          rwa [hdisj s' hs'] at hm
  obtain ⟨N, c, hN, hN_card, hc0, hcN, hmono, hdisj, hcov⟩ := hind S₀ fun _ hx => (Finset.mem_filter.mp hx).2
  refine ⟨N, c, hN, hN_card.trans (Nat.succ_le_succ (Finset.card_filter_le _ _)), hc0, hcN, hmono, fun s hs => ?_, ?_⟩
  · ext t; simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
    intro ht_s htS
    have hb := strictMonoOn_Icc_bounds hc0 hcN hmono hs
    have hm : t ∈ Ioo (c s) (c (s + 1)) ∩ (S₀ : Set ℝ) := ⟨ht_s, Finset.mem_filter.mpr ⟨htS, hb.1.trans_lt ht_s.1, ht_s.2.trans_le hb.2⟩⟩
    rwa [hdisj s hs] at hm
  · ext t; simp only [mem_diff, Finset.mem_coe]
    exact ⟨fun ⟨h1, h2⟩ => hcov ▸ ⟨h1, fun h => h2 (Finset.mem_filter.mp h).1⟩,
      fun h => by rw [← hcov] at h; exact ⟨h.1, fun hs => h.2 (Finset.mem_filter.mpr ⟨hs, h.1⟩)⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L2805-L2898 (via LTS Wiki)
private lemma arcSet_Ioo_measure_le_any {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : p.Monic)
    (hdp : p.natDegree = n) {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb2pi : b ≤ 2 * Real.pi)
    (hba : b - a < 2 * Real.pi) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo a b)) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 3 * (b - a) ^ (1 / (n : ℝ))) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [arcSet]
  let S : Finset ℝ := badAngles_finset p
  have hS_card : S.card ≤ n - 1 := by
    have hp'_deg : p.derivative.natDegree ≤ n - 1 := by
      rw [← hdp]; exact Polynomial.natDegree_derivative_le p
    have hcard1 : S.card ≤ (critVals_finset p).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have hcard2 : (critVals_finset p).card ≤ p.derivative.roots.toFinset.card :=
      Finset.card_image_le
    have hcard3 : p.derivative.roots.toFinset.card ≤ p.derivative.roots.card :=
      Multiset.toFinset_card_le _
    have hp'_ne : p.derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : ℂ[X] => f.coeff (n - 1)) h0
      rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega,
        show p.coeff n = 1 from by simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff] at hc
      simp only [Polynomial.coeff_zero, one_mul] at hc
      have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [this] at hc
      exact Nat.cast_ne_zero.mpr (show n ≠ 0 by omega) hc
    have hcard4 : p.derivative.roots.card ≤ p.derivative.natDegree := Polynomial.card_roots' _
    omega
  obtain ⟨N, c, hN_pos, hN_card, hc0, hcN, hmono, hdisj, hcov⟩ :=
    partition_Ioo_diff_finset_ab hab_lt S
  have hN_le : N ≤ n := by omega
  let E_pts : Set ℂ := ⋃ t ∈ S, {z : ℂ | p.eval z = Complex.exp ((t : ℂ) * Complex.I)}
  have hE_zero : (μH[1] : Measure ℂ) E_pts = 0 :=
    (measure_biUnion_null_iff S.countable_toSet).mpr fun t _ =>
      hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by rw [hdp]; exact hn) _)
  have harc_sub : arcSet p (Ioo a b) ⊆
      (⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) ∪ E_pts := by
    rintro z ⟨t, ht_ab, hzt⟩
    by_cases htS : t ∈ S
    · exact Or.inr (mem_biUnion htS hzt)
    · have ht_diff : t ∈ Ioo a b \ (S : Set ℝ) := ⟨ht_ab, htS⟩
      rw [hcov] at ht_diff
      simp only [mem_iUnion, Finset.mem_range, exists_prop] at ht_diff
      obtain ⟨s, hs, hts⟩ := ht_diff
      exact Or.inl (mem_biUnion (Finset.mem_range.mpr hs) ⟨t, hts, hzt⟩)
  have hsub_meas : ∀ s ∈ Finset.range N,
      (μH[1] : Measure ℂ) (arcSet p (Ioo (c s) (c (s + 1)))) ≤
        ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) := by
    intro s hs
    have hs_lt : s < N := Finset.mem_range.mp hs
    have hcs_lt : c s < c (s + 1) :=
      hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (Nat.lt_succ_self s)
    have hcs_ge_a : a ≤ c s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · rw [hc0]
      · exact hc0 ▸ (hmono ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, by omega⟩ hs0).le
    have hcs1_le_b : c (s + 1) ≤ b := by
      by_cases hsn : s + 1 = N
      · rw [hsn, hcN]
      · exact hcN ▸ (hmono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, le_rfl⟩ (by omega)).le
    have hsub_Ioo : Ioo (c s) (c (s + 1)) ⊆ Ioo 0 (2 * Real.pi) := fun t ht =>
      ⟨lt_of_le_of_lt (ha0.trans hcs_ge_a) ht.1, lt_of_lt_of_le ht.2 (hcs1_le_b.trans hb2pi)⟩
    have hreg : ∀ t ∈ Ioo (c s) (c (s + 1)), Complex.exp ((t : ℂ) * Complex.I) ∉ critVals_finset p := by
      intro t ht
      refine not_mem_critVals_of_not_mem_badAngles (hsub_Ioo ht) fun hmem => ?_
      have hm : t ∈ Ioo (c s) (c (s + 1)) ∩ (S : Set ℝ) := ⟨ht, Finset.mem_coe.mpr hmem⟩
      rw [hdisj s hs_lt] at hm
      exact hm
    have hle := arcSet_Ioo_measure_le hn hp hdp hcs_lt.le (by linarith) hreg
    refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiff_le : c (s + 1) - c s ≤ b - a := by linarith
    gcongr
  calc (μH[1] : Measure ℂ) (arcSet p (Ioo a b))
      ≤ (μH[1] : Measure ℂ) ((⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) ∪ E_pts) :=
        measure_mono harc_sub
    _ ≤ (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) +
          (μH[1] : Measure ℂ) E_pts := measure_union_le _ _
    _ = (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range N, arcSet p (Ioo (c s) (c (s + 1)))) := by
        rw [hE_zero, add_zero]
    _ ≤ ∑ s ∈ Finset.range N, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s) (c (s + 1)))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) :=
        Finset.sum_le_sum hsub_meas
    _ = ENNReal.ofReal ((N : ℝ) * (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast N,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 3 * (b - a) ^ (1 / (n : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN_le
        have hpow_nn : 0 ≤ (b - a) ^ (1 / (n : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hab) _
        calc (N : ℝ) * (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ)))
            ≤ (n : ℝ) * (8 * (n : ℝ) ^ 2 * (b - a) ^ (1 / (n : ℝ))) := by gcongr
          _ = 8 * (n : ℝ) ^ 3 * (b - a) ^ (1 / (n : ℝ)) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean#L2900-L2929 (via LTS Wiki)
private lemma uniform_bound {p : ℂ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.Monic) (hdp : p.natDegree = n) :
    Erdos114.lemniscateLength p ≤ ENNReal.ofReal
      (8 * (n : ℝ) ^ 3 * Real.pi ^ (1 / (n : ℝ)) + 8 * (n : ℝ) ^ 3 * Real.pi ^ (1 / (n : ℝ))) := by
  let E_fin : Set ℂ := {z : ℂ | p.eval z = 1} ∪ {z : ℂ | p.eval z = -1}
  have hE_zero : (μH[1] : Measure ℂ) E_fin = 0 := by
    rw [measure_union_null_iff]
    exact ⟨hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by rw [hdp]; exact hn) 1),
      hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval p (by rw [hdp]; exact hn) (-1))⟩
  have hcov : Erdos114.lemniscate p ⊆
      arcSet p (Ioo 0 Real.pi) ∪ arcSet p (Ioo Real.pi (2 * Real.pi)) ∪ E_fin := by
    intro z hz
    obtain ⟨t, ht, htz⟩ := exp_mul_I_surj_circle hz
    rcases lt_trichotomy t Real.pi with hlt | rfl | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Or.inr (Or.inl (by simpa using htz.symm))
      · exact Or.inl (Or.inl ⟨t, ⟨ht0, hlt⟩, htz.symm⟩)
    · exact Or.inr (Or.inr (by simpa using htz.symm))
    · exact Or.inl (Or.inr ⟨t, ⟨hgt, ht.2⟩, htz.symm⟩)
  have h1 := arcSet_Ioo_measure_le_any hn hp hdp (a := 0) (b := Real.pi)
    Real.pi_pos.le le_rfl (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2 := arcSet_Ioo_measure_le_any hn hp hdp (a := Real.pi) (b := 2 * Real.pi)
    (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl (by linarith [Real.pi_pos])
  rw [sub_zero] at h1
  rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at h2
  refine (measure_mono hcov).trans ?_
  refine (measure_union_le _ _).trans ?_
  rw [hE_zero, add_zero, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

end MonicLemniscateBound

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn
  let A := 8 * (n : ℝ) ^ 3 * Real.pi ^ (1 / (n : ℝ))
  have hnpos : 0 < n := by omega
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A + A, add_pos hA hA, ?_⟩
  intro p hp hdp _
  exact MonicLemniscateBound.uniform_bound (by omega : 1 ≤ n) hp hdp
