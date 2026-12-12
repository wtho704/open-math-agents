import OMAStatements.S_mo_409443

open OMA.S_mo_409443 MeasureTheory Metric Set Filter
open scoped Pointwise Topology

variable {d : ℕ}

private theorem intB {f : V d → ℝ} (hf : Continuous f) (r : ℝ) :
    IntegrableOn f (B d r) := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
    ball_subset_closedBall

private noncomputable def meanSq (u : V d → ℝ) (s : ℝ) :=
  ∫ x in B d 1, u (s • x) ^ 2

private noncomputable def rate (u : V d → ℝ) (s : ℝ) (x : V d) :=
  2 * u (s • x) * fderiv ℝ u (s • x) x

private noncomputable def slopeSq (u : V d → ℝ) (s : ℝ) :=
  ∫ x in B d 1, rate u s x

private theorem meanEq (u : V d → ℝ) {s : ℝ} (hs : 0 < s) :
    meanSq u s = (s ^ d)⁻¹ * mass u s := by
  unfold meanSq mass B
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun x => u x ^ 2) _ hs,
    smul_unitBall hs.ne', Real.norm_of_nonneg hs.le, smul_eq_mul, finrank_euclideanSpace_fin]

private theorem rateCont {u : V d → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun p : ℝ × V d => rate u p.1 p.2) := by
  have hc := hu.continuous
  have hf := hu.continuous_fderiv (by norm_num)
  unfold rate
  fun_prop

private theorem diffSq {u : V d → ℝ} (hu : ContDiff ℝ 1 u) (s : ℝ) :
    HasDerivAt (meanSq u) (slopeSq u s) s := by
  have hc := hu.continuous
  have cont : ∀ t : ℝ, Continuous (fun x : V d => u (t • x) ^ 2) := by
    intro t
    fun_prop
  have hc' : Continuous (rate u s) :=
    (rateCont hu).comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod (isCompact_closedBall (0 : V d) 1)
    ).exists_bound_of_continuousOn (rateCont hu).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (B d 1)) (F := fun t x => u (t • x)^2)
    (F' := rate u) (bound := fun _ => C)
    (closedBall_mem_nhds s (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (cont t).aestronglyMeasurable)
    (intB (cont s) 1) hc'.aestronglyMeasurable ?_ (intB continuous_const 1) ?_).2
  · filter_upwards [ae_restrict_mem (show MeasurableSet (B d 1) from measurableSet_ball)]
      with x hx
    intro t ht
    exact hC (t, x) ⟨ht, ball_subset_closedBall hx⟩
  · refine Eventually.of_forall fun x t _ => ?_
    have hsm : HasDerivAt (fun z : ℝ => z • x) x t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
    have hd := (hu.differentiable (by norm_num) (t • x)).hasFDerivAt.comp_hasDerivAt t hsm
    simpa [rate, Function.comp_def, Pi.pow_def] using hd.pow 2

-- Young's inequality is used before integration. In particular this
-- estimate makes sense even on balls of zero mass.
private theorem slopeBound {u : V d → ℝ} (hu : ContDiff ℝ 1 u) {M s : ℝ}
    (hm : 0 < M) (hs : 0 < s) (h : mass (radial u) s ≤ M^2 * mass u s) :
    s * slopeSq u s ≤ 2 * M * meanSq u s := by
  have hq : meanSq (radial u) s ≤ M^2 * meanSq u s := by
    rw [meanEq _ hs, meanEq _ hs, mul_left_comm (M^2)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hc : Continuous (radial u) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_id
  have h₁ : IntegrableOn (fun x => M^2 * u (s • x)^2) (B d 1) := by
    have := hu.continuous
    apply intB
    fun_prop
  have h₂ : IntegrableOn (fun x => radial u (s • x)^2) (B d 1) := by
    apply intB
    fun_prop
  have h₃ : IntegrableOn (fun x => (M*s) * rate u s x) (B d 1) :=
    intB (continuous_const.mul ((rateCont hu).comp (continuous_const.prodMk continuous_id))) _
  have hpoint : (M*s) * slopeSq u s ≤ M^2 * meanSq u s + meanSq (radial u) s := by
    unfold slopeSq meanSq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
    refine setIntegral_mono_on h₃ (h₁.add h₂) measurableSet_ball fun x _ => ?_
    simp only [rate, radial, map_smul, smul_eq_mul]
    nlinarith only [sq_nonneg (M * u (s • x) - s * fderiv ℝ u (s • x) x)]
  apply le_of_mul_le_mul_left _ hm
  nlinarith only [hpoint, hq]

private theorem decay {u : V d → ℝ} (hu : ContDiff ℝ 1 u) {r R M : ℝ}
    (hr : 0 < r) (hm : 0 < M)
    (h : ∀ s ∈ Icc r R, mass (radial u) s ≤ M^2 * mass u s) :
    AntitoneOn (fun s => meanSq u s / s^(2*M)) (Icc r R) := by
  let g := fun s : ℝ => meanSq u s / s^(2*M)
  let D := fun s : ℝ =>
    (slopeSq u s * s^(2*M) - meanSq u s * (2*M * s^(2*M-1))) / (s^(2*M))^2
  have hd : ∀ s ∈ Icc r R, HasDerivAt g (D s) s := by
    intro s hs
    have hp := hr.trans_le hs.1
    exact (diffSq hu s).div (Real.hasDerivAt_rpow_const (Or.inl hp.ne')) (by positivity)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f := g) (f' := D) (convex_Icc _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have hi : s ∈ Icc r R := interior_subset hs
  have hp := hr.trans_le hi.1
  have hslope := slopeBound hu hm hp (h s hi)
  unfold D
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [Real.rpow_sub_one hp.ne']
  apply sub_nonpos.mpr
  have hle := mul_le_mul_of_nonneg_right hslope (Real.rpow_pos_of_pos hp (2*M)).le
  apply le_of_mul_le_mul_left _ hp
  convert hle using 1
  · ring
  · field_simp

private theorem relation (u : V d → ℝ) (M : ℝ) {s : ℝ} (hs : 0 < s) :
    meanSq u s / s^(2*M) = mass u s / s^((d : ℝ) + 2*M) := by
  rw [meanEq u hs, Real.rpow_add hs, Real.rpow_natCast]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro d A c u _ hu r R M hr hR _ hm h
  have hp := hr.trans hR
  have e := decay hu hr hm h (left_mem_Icc.mpr hR.le) (right_mem_Icc.mpr hR.le) hR.le
  change meanSq u R / R^(2*M) ≤ meanSq u r / r^(2*M) at e
  rw [relation u M hp, relation u M hr] at e
  rw [Real.div_rpow hp.le hr.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (mass u r)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp e
