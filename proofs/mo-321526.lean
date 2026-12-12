import OMAStatements.S_mo_321526

open OMA.S_mo_321526 MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace GramA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ} {m : ℕ}

private noncomputable def synth (K : Segment B → H) (z : Fin m → Segment B)
    (c : Fin m → ℝ) : H := ∑ i, c i • K (z i)

private theorem values (K : Segment B → H) (z : Fin m → Segment B)
    (c : Fin m → ℝ) (i : Fin m) :
    ⟪synth K z c, K (z i)⟫ = gridValues (gram K z) c i := by
  simp only [synth, sum_inner, real_inner_smul_left, gridValues, gram]

private theorem energy (K : Segment B → H) (z : Fin m → Segment B)
    (c : Fin m → ℝ) :
    (∑ i, c i * gridValues (gram K z) c i) = ‖synth K z c‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change _ = ⟪synth K z c, ∑ i, c i • K (z i)⟫
  simp only [inner_sum, real_inner_smul_right, values]

private theorem project (K : Segment B → H) (z : Fin m → Segment B)
    (v : H) (hv : ‖v‖ ≤ 1) :
    ∃ c : Fin m → ℝ, (∑ i, c i * gridValues (gram K z) c i) ≤ 1 ∧
      ∀ i, ⟪v, K (z i)⟫ = gridValues (gram K z) c i := by
  let S := Submodule.span ℝ (Set.range fun i => K (z i))
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hs := S.starProjection_apply_mem v
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ
    (v := fun i => K (z i))).mp hs
  change synth K z c = S.starProjection v at hc
  refine ⟨c, ?_, fun i => ?_⟩
  · rw [energy, hc]
    exact pow_le_one₀ (norm_nonneg _) ((S.norm_starProjection_apply_le v).trans hv)
  · rw [← values, hc, ← sub_eq_zero, ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero v _
      (show K (z i) ∈ S from Submodule.subset_span (Set.mem_range_self i))

private theorem normBound {μ : Measure (Segment B)} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u w : Segment B → ℝ} (hu : AEStronglyMeasurable u μ)
    (hw : AEStronglyMeasurable w μ) {r : ℝ} (hb : ∀ t, ‖u t - w t‖ ≤ r) :
    eLpNorm u q μ ≤ eLpNorm w q μ + eLpNorm (fun _ : Segment B => r) q μ := by
  have h := eLpNorm_add_le hw (hu.sub hw) hq
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (eLpNorm_mono fun t =>
    (hb t).trans (le_abs_self _)))

private theorem sample (μ : Measure (Segment B)) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {K : Segment B → H} (hc : Continuous K)
    (hk : ∀ s t, ‖K s - K t‖ ≤ Real.sqrt |s.val-t.val|)
    (z : Fin m → Segment B) {tag : Segment B → Fin m} (ht : Measurable tag)
    {h : ℝ} (hh : ∀ t, |t.val - (z (tag t)).val| ≤ h) (v : H) (hv : ‖v‖ ≤ 1) :
    let f := fun t => ⟪v, K t⟫
    let g := fun t => ⟪v, K (z (tag t))⟫
    let E := eLpNorm (fun _ : Segment B => Real.sqrt h) q μ
    eLpNorm f q μ ≤ eLpNorm g q μ + E ∧ eLpNorm g q μ ≤ eLpNorm f q μ + E := by
  have hf : AEStronglyMeasurable (fun t => ⟪v, K t⟫) μ :=
    (continuous_const.inner hc).aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun t => ⟪v, K (z (tag t))⟫) μ :=
    ((measurable_of_finite (fun i => ⟪v, K (z i)⟫)).comp ht).aestronglyMeasurable
  have he (t : Segment B) : ‖⟪v,K t⟫ - ⟪v,K (z (tag t))⟫‖ ≤ Real.sqrt h := by
    rw [← inner_sub_right]
    refine (norm_inner_le_norm v _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans
      ((hk t _).trans (Real.sqrt_le_sqrt (hh t)))
  exact ⟨normBound hq hf hg he, normBound hq hg hf fun t => by
    rw [norm_sub_rev]; exact he t⟩

end GramA

open GramA

theorem OMA.solution : type_of% @OMA.S_mo_321526.main := by
  intro H _ _ B hB μ _ q hq K hc h0 hk
  constructor
  · refine lt_of_le_of_lt ?_ (memLp_const (μ := μ) (p := q) (Real.sqrt B)).2
    refine iSup₂_le fun v hv => eLpNorm_mono fun t => ?_
    have hh := hk t ⟨0,le_rfl,hB.le⟩
    rw [h0, sub_zero, sub_zero, abs_of_nonneg t.property.1] at hh
    rw [Real.norm_eq_abs (Real.sqrt B), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (norm_inner_le_norm v _).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
      (hh.trans (Real.sqrt_le_sqrt t.property.2)))
  · intro m z tag ht h _ hh
    constructor
    · refine iSup₂_le fun v hv => ?_
      obtain ⟨c,hc',he⟩ := project K z v hv
      refine (sample μ hq hc hk z ht hh v hv).1.trans (add_le_add ?_ le_rfl)
      exact le_iSup₂_of_le c hc' (by simp only [he]; exact le_rfl)
    · refine iSup₂_le fun c hc' => ?_
      rw [energy] at hc'
      have hv : ‖synth K z c‖ ≤ 1 := by nlinarith
      have hs := (sample μ hq hc hk z ht hh (synth K z c) hv).2
      simp only [values] at hs
      exact hs.trans (add_le_add (le_iSup₂_of_le (synth K z c) hv le_rfl) le_rfl)
