import OMAStatements.S_mo_496171

open OMA.S_mo_496171 MeasureTheory Filter Topology Set
open scoped ContDiff

namespace ExteriorGreen

variable {n : ℕ} {s C : ℝ} {Ω : Set (E n)} {G : E n → ℝ}

/-- The sign obstruction needs only nonnegativity and zero exterior values.
In particular it does not rely on evaluating a singularity at the pole. -/
private theorem sign (hC : 0 < C) (hp : ∀ y, 0 ≤ G y)
    {z : E n} (hz : G z = 0) : normal s C Ω G z ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos hC.le
  apply integral_nonpos
  intro y
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.le.trans (hp y)))
    (Real.rpow_nonneg dist_nonneg _)

private theorem reject (hC : 0 < C) (ho : IsOpen Ω) (hp : ∀ y, 0 ≤ G y)
    (hz : ∀ z ∈ Ωᶜ, G z = 0) (x : E n) :
    ¬ Representation s C Ω x G (fun _ => 1) (fun _ => 0) := by
  intro h
  have eq := h.2.2.2
  have hpos : 0 ≤ ∫ z in Ωᶜ, G z * normal s C Ω (fun _ => 1) z -
      (1 : ℝ) * normal s C Ω G z := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem ho.measurableSet.compl] with z hzo
    have hn : normal s C Ω G z ≤ 0 := sign hC hp (hz z hzo)
    simpa [hz z hzo] using hn
  have hle := eq.symm ▸ hpos
  norm_num at hle

/-- Away from the domain the singular kernel is bounded by d^(-n-2s).
We prove absolute convergence as well as the bound. -/
private theorem estimate (hs : 0 < s) (hC : 0 < C) (ho : IsOpen Ω)
    (hp : ∀ y, 0 ≤ G y) {z : E n} (hz : G z = 0)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ y ∈ Ω, d ≤ dist z y)
    (hg : IntegrableOn G Ω) :
    IntegrableOn (difference s G z) Ω ∧ normal s C Ω G z ≤ 0 ∧
    |normal s C Ω G z| ≤ C * ((∫ y in Ω, G y) / d ^ ((n : ℝ) + 2 * s)) := by
  let p : ℝ := (n : ℝ) + 2 * s
  have hpow : 0 ≤ p := by unfold p; positivity
  have hb := hg.div_const (d ^ p)
  have hdom : ∀ᵐ y ∂volume.restrict Ω, ‖difference s G z y‖ ≤ G y / d ^ p := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    change ‖(G z - G y) / dist z y ^ p‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, hz, zero_sub, abs_neg,
      abs_of_nonneg (hp y), abs_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    exact div_le_div_of_nonneg_left (hp y) (Real.rpow_pos_of_pos hd _)
      (Real.rpow_le_rpow hd.le (hsep y hy) hpow)
  have hmeas : AEStronglyMeasurable (difference s G z) (volume.restrict Ω) := by
    have hm : Measurable (fun y => dist z y ^ p) :=
      (measurable_const.dist measurable_id).pow_const p
    exact ((aemeasurable_const.sub hg.aestronglyMeasurable.aemeasurable).div
      hm.aemeasurable).aestronglyMeasurable
  have hint := hb.mono' hmeas hdom
  refine ⟨hint, sign hC hp hz, ?_⟩
  unfold normal
  rw [abs_mul, abs_of_pos hC]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← Real.norm_eq_abs, ← integral_div]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hb hdom)

end ExteriorGreen

open ExteriorGreen

theorem OMA.solution : type_of% @OMA.S_mo_496171.main := by
  intro n _ s C hs _ hC Ω ho x hx
  constructor
  · intro c hc z hz
    have hne : x ≠ z := by
      intro h
      exact hz (h ▸ hx)
    exact div_ne_zero hc (Real.rpow_pos_of_pos (dist_pos.mpr hne) _).ne'
  intro G hG
  constructor
  · refine ⟨fun _ => 1, fun _ => 0, contDiff_const, ?_, reject hC ho hG.1 hG.2.1 x⟩
    intro y _
    have he : difference s (fun _ => 1) y = fun _ => 0 := by funext t; simp [difference]
    constructor
    · intro r _
      simp [he, IntegrableOn]
    · simp [difference]
  · intro z hz d hd hsep hg
    exact estimate hs hC ho hG.1 (hG.2.1 z hz) hd hsep hg
