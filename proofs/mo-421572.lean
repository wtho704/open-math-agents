import OMAStatements.S_mo_421572

/- The sine of frequency k has second-difference norm O(k), even at q=1.
   Its derivative has oscillation 2k at EVERY scale above π/k. -/
open OMA.S_mo_421572 MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace SineScales

noncomputable def wave (k x : ℝ) := sin (k*x)
noncomputable def slope (k x : ℝ) := cos (k*x) * k

lemma wave_smooth (k : ℝ) : ContDiff ℝ ∞ (wave k) := by
  unfold wave
  fun_prop

lemma slope_cont (k : ℝ) : Continuous (slope k) := by
  unfold slope
  fun_prop

lemma wave_gradient (k : ℝ) : WeakGradient (wave k) (slope k) := by
  refine ⟨(slope_cont k).locallyIntegrable, ?_⟩
  intro v φ hφ hc
  have hd (x : ℝ) : HasDerivAt (wave k) (slope k x) x := by
    unfold wave slope
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).sin
  have he (x : ℝ) : fderiv ℝ (wave k) x v = ⟪slope k x, v⟫_ℝ := by
    rw [(hd x).hasFDerivAt.fderiv, Real.inner_apply]
    simp [mul_comm]
  have hf := wave_smooth k
  have hD : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℝ →L[ℝ] ℝ => L v) rfl
  simp_rw [← he]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := wave k) (g := φ)
    (v := v) ((((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport hD.mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

noncomputable def weight (k h : ℝ) := 16*k^2 / (1+k*h)^2

lemma second_diff (k x v h : ℝ) (hk : 0 < k) (hh : 0 < h) (hv : ‖v‖ ≤ h) :
    |2 * wave k x - wave k (x+v) - wave k (x-v)| ≤ h * (weight k h * h) := by
  have ht : cos (k*v) = 1 - 2 * sin (k*v/2)^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      Real.cos_two_mul_eq_one_sub (k*v/2)
  have he : 2 * wave k x - wave k (x+v) - wave k (x-v) =
      sin (k*x) * (2*sin (k*v/2))^2 := by
    unfold wave
    rw [mul_add, mul_sub, sin_add, sin_sub, ht]
    ring
  have hs := Real.abs_sin_le_abs (x := k*v/2)
  rw [abs_div, abs_mul, abs_of_pos hk, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  rw [Real.norm_eq_abs] at hv
  have hu : |2*sin (k*v/2)| ≤ 4*k*h / (1+k*h) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hv hk.le,
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (k*v/2)) (show 0 ≤ k*h by positivity)]
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg (2*sin (k*v/2)))]
  calc
    _ ≤ 1 * (4*k*h / (1+k*h))^2 := by
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at hs2
      exact mul_le_mul (abs_sin_le_one _) hs2 (sq_nonneg _) zero_le_one
    _ = _ := by unfold weight; rw [div_pow]; ring

lemma weight_integral (k : ℝ) (hk : 0 < k) :
    IntegrableOn (weight k) (Ioc 0 1) ∧ (∫ h in Ioc (0:ℝ) 1, weight k h) ≤ 16*k := by
  have hn (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : 1 + k*t ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht0 := ht.1
    positivity
  have hc : ContinuousOn (weight k) (uIcc 0 1) := by
    unfold weight
    exact continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (hn t ht))
  have hint := hc.intervalIntegrable (μ := volume)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint, ?_⟩
  let F : ℝ → ℝ := fun t => (-16*k) * (1+k*t)⁻¹
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt F (weight k t) t := by
    intro t ht
    have hd₁ : HasDerivAt (fun x => 1+k*x) k t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul k).const_add 1
    have he : weight k t = (-16*k) * (-k / (1+k*t)^2) := by unfold weight; ring
    rw [he]
    exact (hd₁.inv (hn t ht)).const_mul _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [F, mul_one, mul_zero, add_zero, inv_one, neg_mul]
  nlinarith [show 0 ≤ 16*k*(1+k)⁻¹ by positivity]

lemma wave_besov (k : ℝ) (hk : 0 < k) : Besov 1 (wave k) (1 + 16*k) := by
  obtain ⟨hi, hi'⟩ := weight_integral k hk
  refine ⟨(wave_smooth k).continuous.aestronglyMeasurable, 1, 16*k, zero_le_one,
    by positivity, le_rfl, Filter.Eventually.of_forall (fun x => abs_sin_le_one _),
    fun h => weight k h * h, ?_, ?_⟩
  · intro h hh
    have hpos := hh.1
    refine ⟨by unfold weight; positivity, ?_⟩
    intro v hv
    exact Filter.Eventually.of_forall (fun x => second_diff k x v h hk hh.1 hv)
  · simp only [Real.rpow_one]
    have he : EqOn (fun h => weight k h * h / h) (weight k) (Ioc 0 1) :=
      fun h hh => mul_div_cancel_right₀ _ hh.1.ne'
    rw [setIntegral_congr_fun measurableSet_Ioc he]
    exact ⟨hi.congr_fun he.symm measurableSet_Ioc, hi'⟩

lemma amplitude {k b : ℝ} (hk : 0 < k)
    (hb : ∀ᵐ x, ‖slope k (x + π/k) - slope k x‖ ≤ b) : 2*k ≤ b := by
  have hc : Continuous (fun x => ‖slope k (x + π/k) - slope k x‖) :=
    (((slope_cont k).comp (continuous_id.add continuous_const)).sub (slope_cont k)).norm
  have hclosed : IsClosed {x | ‖slope k (x + π/k) - slope k x‖ ≤ b} :=
    isClosed_le hc continuous_const
  have h0 := Measure.dense_of_ae hb 0
  rw [hclosed.closure_eq, mem_ofPred_eq] at h0
  simp only [slope, zero_add, mul_zero, mul_div_cancel₀ _ hk.ne', Real.cos_pi,
    Real.cos_zero, Real.norm_eq_abs] at h0
  linarith [(neg_le_abs _).trans h0]

lemma derivative_cost (k R : ℝ) (hk : π < k)
    (hs : WithGradient 1 (wave k) (slope k) R) : 2*k*log (k/π) ≤ R := by
  obtain ⟨_,A,B,hA,_,hR,_,m,hm,hi,hb⟩ := hs
  simp only [Real.rpow_one] at hi hb
  have hk0 := Real.pi_pos.trans hk
  have ha : 0 < π/k := by positivity
  have ha1 : π/k ≤ 1 := (div_le_one hk0).mpr hk.le
  have hsub : Ioc (π/k) 1 ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_left ha.le
  have hn : (0:ℝ) ∉ uIcc (π/k) 1 := by
    rw [uIcc_of_le ha1]
    exact fun hz => ha.not_ge hz.1
  have hl : IntegrableOn (fun t => 2*k*t⁻¹) (Ioc (π/k) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mp
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht he => hn (he ▸ ht)))
  have hnneg : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t => m t / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (hm t ht).1 ht.1.le
  calc
    2*k*log (k/π) = ∫ t in Ioc (π/k) 1, 2*k*t⁻¹ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ha1, integral_inv hn,
        one_div, inv_div]
    _ ≤ ∫ t in Ioc (π/k) 1, m t / t := by
      apply setIntegral_mono_on hl (hi.mono_set hsub) measurableSet_Ioc
      intro t ht
      rw [← div_eq_mul_inv]
      have hle : ‖π/k‖ ≤ t := by rw [Real.norm_eq_abs, abs_of_pos ha]; exact ht.1.le
      exact div_le_div_of_nonneg_right
        (amplitude hk0 ((hm t (hsub ht)).2 (π/k) hle)) (ha.trans ht.1).le
    _ ≤ ∫ t in Ioc (0:ℝ) 1, m t / t :=
      setIntegral_mono_set hi hnneg (Filter.Eventually.of_forall hsub)
    _ ≤ R := hb.trans (by linarith)

end SineScales

open SineScales

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421572.main) := by
  intro h
  obtain ⟨C,hC,hcmp⟩ := h ℝ 1 le_rfl
  let k := π * exp (10*C)
  have hk : π < k := by
    exact lt_mul_of_one_lt_right Real.pi_pos (Real.one_lt_exp_iff.mpr (by positivity))
  have hk0 := Real.pi_pos.trans hk
  have hs := ((hcmp _ _).1 (wave_besov k hk0)).2 _ (wave_gradient k)
  have hc := derivative_cost _ _ hk hs
  have he : log (k/π) = 10*C := by
    rw [show k/π = exp (10*C) from mul_div_cancel_left₀ _ Real.pi_pos.ne', Real.log_exp]
  rw [he] at hc
  nlinarith [mul_pos hC (sub_pos.mpr (Real.pi_gt_three.trans hk))]
