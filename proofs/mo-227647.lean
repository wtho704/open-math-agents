import OMAStatements.S_mo_227647

open OMA.S_mo_227647 MeasureTheory UnitAddTorus Filter
open scoped ENNReal ComplexConjugate Topology

namespace TorusEmbedding

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {b : ι → E} {K : ℝ}

-- Equivalence with testing on polynomials, including convergence of the series.
private theorem finite_test : Embeds b K ↔ ∀ (t : Finset ι) (a : ι → ℂ),
    ‖∑ i ∈ t, a i • b i‖ ^ 2 ≤ K ^ 2 * ∑ i ∈ t, ‖a i‖ ^ 2 := by
  classical
  constructor
  · intro h t a
    let c := fun i => if i ∈ t then a i else 0
    have h₁ : HasSum (fun i => ‖c i‖ ^ 2) (∑ i ∈ t, ‖a i‖ ^ 2) := by
      convert hasSum_sum_of_ne_finset_zero (L := .unconditional ι) (s := t) (f := fun i => ‖c i‖ ^ 2)
        (fun i hi => by simp [c, hi]) using 1
      exact Finset.sum_congr rfl fun i hi => by simp [c, hi]
    have h₂ : HasSum (fun i => c i • b i) (∑ i ∈ t, a i • b i) := by
      convert hasSum_sum_of_ne_finset_zero (L := .unconditional ι) (s := t) (f := fun i => c i • b i)
        (fun i hi => by simp [c, hi]) using 1
      exact Finset.sum_congr rfl fun i hi => by simp [c, hi]
    obtain ⟨f, hf, hb⟩ := h c h₁.summable
    rwa [hf.unique h₂, h₁.tsum_eq] at hb
  · intro h a ha
    have hs : Summable (fun i => a i • b i) := by
      apply summable_iff_vanishing_norm.mpr
      intro ε hε
      have hpos : 0 < ε ^ 2 / (K ^ 2 + 1) := by positivity
      obtain ⟨s, hsmall⟩ := summable_iff_vanishing_norm.mp ha _ hpos
      refine ⟨s, fun t ht => ?_⟩
      have hu := hsmall t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        lt_div_iff₀ (by positivity)] at hu
      have hn : 0 ≤ ∑ i ∈ t, ‖a i‖ ^ 2 := by positivity
      have hlt : ‖∑ i ∈ t, a i • b i‖ ^ 2 < ε ^ 2 := by nlinarith [h t a]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
    refine ⟨_, hs.hasSum, ?_⟩
    have hx : Tendsto (fun t : Finset ι => ∑ i ∈ t, a i • b i) atTop
        (𝓝 (∑' i, a i • b i)) := hs.hasSum
    have hy : Tendsto (fun t : Finset ι => ∑ i ∈ t, ‖a i‖ ^ 2) atTop
        (𝓝 (∑' i, ‖a i‖ ^ 2)) := ha.hasSum
    exact le_of_tendsto_of_tendsto (hx.norm.pow 2) (hy.const_mul (K ^ 2))
      (Eventually.of_forall fun t => h t a)

private theorem dual_test :
    Embeds b K ↔ dualSeries b ≤ ENNReal.ofReal (K ^ 2) := by
  rw [finite_test, dualSeries]
  simp only [iSup_le_iff, ENNReal.tsum_eq_iSup_sum]
  constructor
  · intro h ℓ hℓ t
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    let R := ∑ i ∈ t, ‖ℓ (b i)‖ ^ 2
    let a := fun i => conj (ℓ (b i))
    have hz : ℓ (∑ i ∈ t, a i • b i) = (R : ℂ) := by
      simp only [map_sum, map_smul, a, smul_eq_mul, Complex.conj_mul', R,
        Complex.ofReal_sum, Complex.ofReal_pow]
    have hR : 0 ≤ R := by unfold R; positivity
    have hu := ℓ.le_of_opNorm_le hℓ (∑ i ∈ t, a i • b i)
    rw [hz, Complex.norm_of_nonneg hR, one_mul] at hu
    have hsq : R ^ 2 ≤ K ^ 2 * R := by
      refine le_trans ((sq_le_sq₀ hR (norm_nonneg _)).mpr hu) ?_
      simpa only [a, Complex.norm_conj] using h t a
    change R ≤ K ^ 2
    by_contra! ht
    rw [sq] at hsq
    exact (not_lt_of_ge hsq) (mul_lt_mul_of_pos_right ht (lt_of_le_of_lt (sq_nonneg _) ht))
  · intro h t a
    obtain ⟨ℓ, hℓ, he⟩ := exists_dual_vector'' ℂ (∑ i ∈ t, a i • b i)
    have hr := h ℓ hℓ t
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hr
    have hu : ‖∑ i ∈ t, a i • b i‖ ≤ ∑ i ∈ t, ‖ℓ (b i)‖ * ‖a i‖ := by
      calc
        _ = ‖ℓ (∑ i ∈ t, a i • b i)‖ := by
          rw [he]
          exact (Complex.norm_of_nonneg (norm_nonneg (∑ i ∈ t, a i • b i))).symm
        _ ≤ _ := by
          rw [map_sum]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, norm_smul, mul_comm]
    exact le_trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hu)
      ((Finset.sum_mul_sq_le_sq_mul_sq t (fun i => ‖ℓ (b i)‖) (fun i => ‖a i‖)).trans
        (mul_le_mul_of_nonneg_right hr (by positivity)))

variable {d : ℕ}

private theorem sup_value (w : Freq d → ℝ) :
    dualSeries (waves w) = ∑' k, ENNReal.ofReal (w k ^ 2) := by
  apply le_antisymm
  · refine iSup_le fun ℓ => iSup_le fun hℓ => ENNReal.tsum_le_tsum fun k => ?_
    have hu := ℓ.le_of_opNorm_le hℓ (waves w k)
    rw [one_mul, waves, norm_smul, mFourier_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at hu
    exact ENNReal.ofReal_le_ofReal (((sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr hu).trans_eq
      (sq_abs _))
  · let ev : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ 0
    have hev : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one (fun f => by
      rw [one_mul]
      exact f.norm_coe_le_norm 0)
    refine le_iSup_of_le ev (le_iSup_of_le hev ?_)
    refine ENNReal.tsum_le_tsum fun k => le_of_eq ?_
    change ENNReal.ofReal _ = ENNReal.ofReal (‖waves w k 0‖ ^ 2)
    simp [waves, mFourier, Complex.norm_real, Real.norm_eq_abs]

end TorusEmbedding
open TorusEmbedding

namespace TorusEmbedding

-- Use the same probability measure instance as Mathlib's mFourierLp.
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]

private theorem character_unit (n : Fin d → ℤ) : ‖mFourierLp q n‖ = 1 := by
  have hq : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  have ha : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      ‖mFourierLp q n x‖ = ‖(1 : ℂ)‖ := by
    filter_upwards [coeFn_mFourierLp q n] with x hx
    rw [hx]
    simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
      Finset.prod_const_one, norm_one]
  rw [Lp.norm_def, eLpNorm_congr_norm_ae ha, eLpNorm_const _ hq (by exact NeZero.ne _)]
  simp

private theorem toLp_le (hq : q ≤ 2) (f : C(UnitAddTorus (Fin d), ℂ)) :
    ‖ContinuousMap.toLp q volume ℂ f‖ ≤ ‖ContinuousMap.toLp 2 volume ℂ f‖ := by
  rw [← enorm_le_iff_norm_le, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _),
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _)]
  exact eLpNorm_le_eLpNorm_of_exponent_le hq f.continuous.aestronglyMeasurable

private theorem low_value (w : Freq d → ℝ) (K : ℝ) (hq : q ≤ 2) :
    Embeds (modes q w) K ↔ ∀ k, w k ^ 2 ≤ K ^ 2 := by
  rw [finite_test]
  constructor
  · intro he k
    simpa only [Finset.sum_singleton, one_smul, norm_one, one_pow, modes, norm_smul,
      character_unit, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
      using he {k} (fun _ => 1)
  · intro hw t a
    let c := fun i => a i * (w i : ℂ)
    let v := fun i : Freq d => mFourierLp 2 i.val
    have hor : Orthonormal ℂ v :=
      orthonormal_mFourier.comp (fun i : Freq d => i.val) Subtype.val_injective
    have hp : ‖∑ i ∈ t, c i • v i‖ ^ 2 = ∑ i ∈ t, ‖c i‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum]
      have h := hor.inner_sum c c t
      rw [inner_self_eq_norm_sq_to_K] at h
      simpa only [Complex.conj_mul', Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
        using h
    have hu : ‖∑ i ∈ t, a i • modes q w i‖ ≤ ‖∑ i ∈ t, c i • v i‖ := by
      simpa only [map_sum, map_smul, modes, v, c, mFourierLp, mul_smul] using
        toLp_le hq (∑ i ∈ t, c i • mFourier i.val)
    refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hu).trans ?_
    rw [hp, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [c, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)

end TorusEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_227647.main := by
  intro d _ L _ s full K _
  let w : Freq d → ℝ := weight full L s
  exact ⟨fun q _ => ⟨dual_test, low_value w K⟩, by rw [dual_test, sup_value]⟩
