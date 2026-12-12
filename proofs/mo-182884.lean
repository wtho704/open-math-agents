import OMAStatements.S_mo_182884

open OMA.S_mo_182884 Topology Set
open scoped ContDiff InnerProductSpace

namespace CurvatureScaling

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  {F N : M → E (n+1)} {H : M → ℝ} {G : M → E (n+1)}

/-- Under a spatial dilation by r, the Weingarten operator scales by
1/r and the intrinsic gradient of its normalized trace by 1/r². -/
lemma dilate (h : Geometry n F N H G) (r : ℝ) (hr : 0 < r) :
    Geometry n (r • F) N (r⁻¹ • H) ((r⁻¹ ^ 2) • G) := by
  rcases h with ⟨hF, hH, hG, hc⟩
  refine ⟨(Homeomorph.smulOfNeZero r hr.ne').isEmbedding.comp hF,
    hH.const_smul _, hG.const_smul _, ?_⟩
  intro p
  obtain ⟨φ, hφ, hp, hX, hN, hτ, hi, h1, hperp, ⟨A, ha, hd, ht⟩, hg, de⟩ := hc p
  refine ⟨φ, hφ, hp, hX.const_smul r, hN, hτ.const_smul r⁻¹, ?_⟩
  have hx : fderiv ℝ ((r • F) ∘ φ) 0 = r • fderiv ℝ (F ∘ φ) 0 :=
    fderiv_const_smul (hX.differentiable (by simp) 0) r
  have hh : fderiv ℝ ((r⁻¹ • H) ∘ φ) 0 = r⁻¹ • fderiv ℝ (H ∘ φ) 0 :=
    fderiv_const_smul (hτ.differentiable (by simp) 0) r⁻¹
  dsimp only
  rw [hx, hh]
  refine ⟨(smul_right_injective _ hr.ne').comp hi, h1, ?_,
    ⟨r⁻¹ • A, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    rw [smul_apply, real_inner_smul_right, hperp, mul_zero]
  · rw [LinearMap.smul_apply, ha, smul_zero]
  · intro v
    rw [LinearMap.smul_apply, smul_apply, map_smul,
      inv_smul_smul₀ hr.ne', hd]
  · rw [map_smul, ht, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Pi.smul_apply, real_inner_smul_left, hg, mul_zero]
  · intro v
    rw [Pi.smul_apply, smul_apply, smul_apply,
      real_inner_smul_left, real_inner_smul_right, de, smul_eq_mul]
    field_simp

end CurvatureScaling

open CurvatureScaling

theorem OMA.solution : type_of% @OMA.S_mo_182884.main := by
  intro n _ M _ _ _ ε hε
  constructor
  · rintro ⟨F, N, H, G, h, hn⟩
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.2.2.1.norm.continuousOn
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.2.1.abs.continuousOn
    have hpos := mul_pos hε (abs_pos.mpr (hn b))
    let r := ‖G a‖ / (ε * |H b|) + 1
    have hr : 0 < r := by unfold r; positivity
    have hlt : ‖G a‖ < r * (ε * |H b|) := (div_lt_iff₀ hpos).mp (lt_add_one _)
    refine ⟨_, _, _, _, dilate h r hr, ?_⟩
    intro p q
    have l : ‖G p‖ ≤ ‖G a‖ := ha (mem_univ p)
    have m : |H b| ≤ |H q| := hb (mem_univ q)
    have key := (l.trans_lt hlt).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m hε.le) hr.le)
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hr), abs_of_pos (pow_pos (inv_pos.mpr hr) 2)]
    field_simp
    nlinarith only [key]
  · rintro ⟨F, N, H, G, h, hsmall⟩
    refine ⟨F, N, H, G, h, ?_⟩
    intro p hz
    have hk := hsmall p p
    rw [hz, abs_zero, mul_zero] at hk
    exact (norm_nonneg _).not_gt hk
