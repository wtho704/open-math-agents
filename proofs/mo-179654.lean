import OMAStatements.S_mo_179654

open OMA.S_mo_179654 MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace MaximumPlateau

noncomputable def θ (t : ℝ) := 1 - Real.smoothTransition (t - 1)
noncomputable def u (z : X 1) := θ z.1
noncomputable def rate (z : X 1) := deriv θ z.1
def D : Set (V 1) := Metric.ball 0 1
def Q : Set (X 1) := Ioo (0 : ℝ) 3 ×ˢ D

lemma smooth : ContDiff ℝ ∞ θ :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma decreasing : Antitone θ :=
  fun _ _ h => sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right h 1)) _

lemma du (z w : X 1) : fderiv ℝ u z w = rate z * w.1 := by
  have h : HasDerivAt θ (deriv θ z.1) z.1 :=
    (smooth.differentiable (by simp) _).hasDerivAt
  have hz : HasFDerivAt (@Prod.fst ℝ (V 1)) (ContinuousLinearMap.fst ℝ ℝ (V 1)) z :=
    hasFDerivAt_fst
  change fderiv ℝ (θ ∘ Prod.fst) z w = _
  rw [(h.comp_hasFDerivAt z hz).fderiv]
  rfl

lemma uc : ContDiff ℝ ∞ u := smooth.comp contDiff_fst

lemma square_integrable {g : X 1 → ℝ} (h : Continuous g) :
    MemLp g 2 (volume.restrict Q) := by
  rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
  have compact := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).prod
    (isCompact_closedBall (0 : V 1) 1)
  exact ((h.pow 2).continuousOn.integrableOn_compact compact).mono_set
    (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)

lemma sub : Subsolution Q u := by
  refine ⟨fun _ => ContinuousLinearMap.id ℝ (V 1), fun _ => 0, fun _ => 0, fun _ => 0,
    rate, fun _ => 0, memLp_top_const _, memLp_top_const _, memLp_top_const _,
    ⟨1, zero_lt_one, Eventually.of_forall fun z => ⟨le_rfl, fun v => ?_⟩⟩,
    square_integrable uc.continuous, MemLp.zero,
    square_integrable ((smooth.continuous_deriv (by simp)).comp continuous_fst),
    MemLp.zero, ?_, ?_⟩
  · simp
  · rintro φ ⟨hφ, hcomp, _⟩ w
    let : (volume : Measure (X 1)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod ℝ (V 1)]
      infer_instance
    have hv : Continuous (fun z => fderiv ℝ u z w) :=
      (uc.continuous_fderiv (by simp)).clm_apply continuous_const
    have hw : Continuous (fun z => fderiv ℝ φ z w) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := w) (f := u) (g := φ)
      ((hv.mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left)
      ((uc.continuous.mul hw).integrable_of_hasCompactSupport
        (hcomp.fderiv_apply ℝ w).mul_left)
      ((uc.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcomp.mul_left)
      (fun z _ => uc.differentiable (by simp) z)
      (fun z _ => hφ.differentiable (by simp) z)).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [du, inner_zero_left, add_zero, zero_mul]
    ring
  · intro φ _ hn
    apply integral_nonpos
    intro z
    simpa [rate] using mul_nonpos_of_nonpos_of_nonneg
      (decreasing.deriv_nonpos (x := z.1)) (hn z)

end MaximumPlateau

open MaximumPlateau
theorem OMA.solution : type_of% @OMA.S_mo_179654.main := by
  intro h
  have hd : D.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have ho : IsOpen D := Metric.isOpen_ball
  have hc : IsConnected D := ⟨hd, (convex_ball (0 : V 1) 1).isPreconnected⟩
  have hmax : 0 < volume (Q ∩ {z | u z = 1}) := by
    have hp := (isOpen_Ioo.prod ho).measure_pos volume
      ((nonempty_Ioo.mpr (show (0 : ℝ) < 1 by norm_num)).prod hd)
    refine hp.trans_le (measure_mono ?_)
    rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx⟩
    exact ⟨⟨⟨ht, ht'.trans (by norm_num)⟩,hx⟩,
      show θ t = 1 by rw [θ, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]⟩
  have hdiff : 0 < volume (Q ∩ {z | u z ≠ 1}) := by
    have hp := (isOpen_Ioo.prod ho).measure_pos volume
      ((nonempty_Ioo.mpr (show (2 : ℝ) < 3 by norm_num)).prod hd)
    refine hp.trans_le (measure_mono ?_)
    rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx⟩
    exact ⟨⟨⟨lt_trans (by norm_num) ht, ht'⟩, hx⟩,
      show θ t ≠ 1 by rw [θ, Real.smoothTransition.one_of_one_le (by linarith)]; norm_num⟩
  exact hdiff.ne' (h 1 zero_lt_one D ho hc 3 (by norm_num) u 1 zero_le_one sub
    (Eventually.of_forall fun z => sub_le_self _ (Real.smoothTransition.nonneg _)) hmax)
