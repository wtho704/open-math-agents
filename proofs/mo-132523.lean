import OMAStatements.S_mo_132523
open OMA.S_mo_132523 Set MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

set_option maxHeartbeats 500000 in
private lemma hasQuotient (n : ℕ) : (Quotients n).Nonempty := by
  let b : ContDiffBump (0 : E n) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have h : 0 < ∫ x, (b x)^2 := by
    have cs : HasCompactSupport (fun x => (b x)^2) :=
      b.hasCompactSupport.comp_left (g := fun z : ℝ => z^2) (by norm_num)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (f := fun x => (b x)^2) (x := (0 : E n))
      (b.continuous.pow 2) cs (fun x => sq_nonneg _) ?_
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    norm_num
  refine ⟨_, b, ⟨b.contDiff, b.hasCompactSupport, ?_⟩, h, rfl⟩
  rw [b.tsupport_eq]
  exact closedBall_subset_ball (show b.rOut < 1 by norm_num [b])

private lemma directional {n : ℕ} (h : E n → ℝ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (e : E n) :
    Integrable (fun x => fderiv ℝ h x e) ∧ (∫ x, fderiv ℝ h x e) = 0 := by
  have hd : Integrable (fun x => fderiv ℝ h x e) :=
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  refine ⟨hd, ?_⟩
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := e) (f := fun _ => (1:ℝ)) (g := h)
    (by simp) (by simpa using hd) (by simpa using hh.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hh.differentiable (by simp) x)

set_option maxHeartbeats 640000 in
private lemma formEstimate {n : ℕ} (f : E n → ℝ) (hf : Test f)
    (e : E n) (he : ‖e‖ = 1) :
    (∫ x, (f x)^2) ≤ 4 * ∫ x, ‖fderiv ℝ f x‖^2 := by
  let L : E n →L[ℝ] ℝ := innerSL ℝ e
  have hL : L e = 1 := by simp [L, innerSL_apply_apply, he]
  have hn : ‖L‖ = 1 := by rw [show L = innerSL ℝ e from rfl, innerSL_apply_norm, he]
  let h : E n → ℝ := (L : E n → ℝ) * (f * f)
  have hcs : HasCompactSupport (f * f) := hf.2.1.mul_right
  have hc : ContDiff ℝ ∞ h := L.contDiff.mul (hf.1.mul hf.1)
  obtain ⟨hi, hz⟩ := directional h hc hcs.mul_left e
  have hf2 : Integrable (fun x => (f x)^2) :=
    (show Continuous (fun x => (f x)^2) from hf.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hf.2.1.comp_left (g := fun z : ℝ => z^2) (by norm_num))
  have hg2 : Integrable (fun x => ‖fderiv ℝ f x‖^2) :=
    (show Continuous (fun x => ‖fderiv ℝ f x‖^2) from
      (hf.1.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      ((hf.2.1.fderiv ℝ).comp_left (g := fun z => ‖z‖^2) (by simp))
  have hpt (x : E n) : (f x)^2 ≤ 4 * ‖fderiv ℝ f x‖^2 + 2 * fderiv ℝ h x e := by
    have d := (hf.1.differentiable (by simp) x).hasFDerivAt
    rw [(L.hasFDerivAt.mul (d.mul d)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Pi.mul_apply, hL]
    by_cases z : f x = 0
    · simp [z]
    have hx : ‖x‖ ≤ 1 := by
      have hmem := hf.2.2 (subset_tsupport f (show x ∈ Function.support f from z))
      simpa [Metric.mem_ball] using (Metric.mem_ball.mp hmem).le
    have hb : ‖L x * fderiv ℝ f x e‖ ≤ ‖fderiv ℝ f x‖ := by
      rw [norm_mul]
      have hl := L.le_opNorm x
      have hd := (fderiv ℝ f x).le_opNorm e
      rw [hn, one_mul] at hl
      rw [he, mul_one] at hd
      exact (mul_le_of_le_one_left (norm_nonneg _) (hl.trans hx)).trans hd
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.norm_eq_abs, sq_abs] at hs
    nlinarith only [hs, sq_nonneg (f x + 2 * (L x * fderiv ℝ f x e))]
  have b := integral_mono hf2 ((hg2.const_mul 4).add (hi.const_mul 2)) hpt
  simp only [Pi.add_apply] at b
  rw [integral_add (hg2.const_mul 4) (hi.const_mul 2),
    integral_const_mul, integral_const_mul, hz, mul_zero, add_zero] at b
  exact b
theorem OMA.solution : type_of% @OMA.S_mo_132523.main := by
  intro n hn
  let e := EuclideanSpace.single (𝕜 := ℝ) (⟨0, hn⟩ : Fin n) 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨fun _ => 0, ⟨contDiff_const, ?_⟩, hasQuotient n, ?_⟩
  · intro x _
    simp
  · refine lt_of_lt_of_le (show (0 : ℝ) < 1/4 by norm_num) (le_csInf (hasQuotient n) ?_)
    rintro _ ⟨f, hf, hp, rfl⟩
    rw [le_div_iff₀ hp]
    linarith only [formEstimate f hf e he]
