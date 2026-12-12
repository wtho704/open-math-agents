import OMAStatements.S_mo_199039

open OMA.S_mo_199039 MeasureTheory Filter
open scoped ENNReal SchwartzMap

namespace WhiteLaw

private theorem temperate (a : ℝ) : (weight a).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (a/2)

private theorem invert (a : ℝ) (f : Test) : mult (-a) (mult a f) = f := by
  ext x
  rw [mult, mult, SchwartzMap.smulLeftCLM_apply_apply (temperate _),
    SchwartzMap.smulLeftCLM_apply_apply (temperate _), smul_smul]
  have hx : 0 < (1 : ℝ) + ‖x‖ ^ 2 := by positivity
  rw [weight, weight, ← Real.rpow_add hx, show -a / 2 + a / 2 = 0 by ring, Real.rpow_zero, one_smul]

private theorem integrableWeight {q a : ℝ} (hq : 0 < q) (ha : 1 < a*q) :
    MemLp (weight (-a)) (ENNReal.ofReal q) volume := by
  have hq0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hm : AEStronglyMeasurable (weight (-a)) volume :=
    (temperate _).1.continuous.aestronglyMeasurable
  rw [← memLp_norm_rpow_iff hm hq0 ENNReal.ofReal_ne_top,
    ENNReal.div_self hq0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  have hd : (Module.finrank ℝ ℝ : ℝ) < a*q := by simpa using ha
  refine (integrable_rpow_neg_one_add_norm_sq hd).congr (Eventually.of_forall fun x => ?_)
  have hx : 0 < (1 : ℝ) + ‖x‖ ^ 2 := by positivity
  change (1 + ‖x‖ ^ 2) ^ (-(a*q)/2) = ‖weight (-a) x‖ ^ (ENNReal.ofReal q).toReal
  rw [weight, Real.norm_eq_abs ((1 + ‖x‖ ^ 2) ^ (-a / 2)), abs_of_pos (Real.rpow_pos_of_pos hx _),
    ENNReal.toReal_ofReal hq.le, ← Real.rpow_mul hx.le]
  congr 1
  ring

private theorem multiplierBound (p a : ℝ) (hp : 1 ≤ p) (hp' : p < 2) (ha : 1/p-1/2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Test,
      (eLpNorm (⇑(mult (-a) f)) (ENNReal.ofReal p) volume).toReal ≤
        C * (eLpNorm (⇑f) 2 volume).toReal := by
  have hp0 : 0 < p := by linarith
  have hx : 0 < 1/p - 1/2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hp')
  let q := (1/p-1/2)⁻¹
  have hq : 0 < q := inv_pos.mpr hx
  have he : 1/q + 1/2 = 1/p := by simp [q, one_div]
  have hprod : 1 < a*q := by
    change 1 < a * (1/p-1/2)⁻¹
    rw [← div_eq_mul_inv, lt_div_iff₀ hx, one_mul]
    exact ha
  have hw := integrableWeight hq hprod
  have : ENNReal.HolderTriple (ENNReal.ofReal q) 2 (ENNReal.ofReal p) := by
    constructor
    have h := congrArg ENNReal.ofReal he
    rw [ENNReal.ofReal_add (by positivity) (by positivity), one_div, one_div, one_div,
      ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos hp0] at h
    simpa using h
  let B := eLpNorm (weight (-a)) (ENNReal.ofReal q) volume
  refine ⟨B.toReal + 1, by positivity, fun f => ?_⟩
  have hf := f.memLp 2 volume
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal q) (q := 2)
    (r := ENNReal.ofReal p) hf.1 hw.1
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.2.ne hf.2.ne) h
  rw [ENNReal.toReal_mul] at hb
  have eq : ⇑(mult (-a) f) = weight (-a) • (⇑f : ℝ → ℝ) :=
    SchwartzMap.smulLeftCLM_apply (temperate _) f
  rw [eq]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ENNReal.toReal_nonneg)

end WhiteLaw

open WhiteLaw

theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro Ω _ μ _ u hu p a hp hp' ha hχ
  let v := fun ω => (u ω).comp (mult (-a))
  have hv : RandomField v := fun f => hu (mult (-a) f)
  obtain ⟨C,hC,hm⟩ := multiplierBound p a hp hp' ha
  have hc : LpContinuous μ v 2 := by
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hχ ε hε
    refine ⟨δ/C, div_pos hδ hC, fun f hf => ?_⟩
    apply hd (mult (-a) f)
    exact (hm f).trans_lt ((lt_div_iff₀' hC).mp hf)
  refine ⟨hc, fun N hn => ?_⟩
  filter_upwards [hn v hv hc] with ω h
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K,hK, fun f => ?_⟩
  simpa only [v, ContinuousLinearMap.comp_apply, invert] using hb (mult a f)
