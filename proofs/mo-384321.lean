import OMAStatements.S_mo_384321
open OMA.S_mo_384321 Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

private lemma mustInject (p : ℝ≥0∞) : CornerTest p := by
  intro E _ _ m L F A h0 hd ha hmap
  suffices ker : ∀ v, L v = 0 → v = 0 by
    intro u v huv
    exact sub_eq_zero.mp (ker _ (by rw [map_sub, huv, sub_self]))
  intro v hv
  apply ha
  rw [map_zero]
  ext x
  have line : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have df := hd.comp_hasDerivAt_of_eq (0:ℝ) line (by simp)
  have dg : HasDerivAt (fun t : ℝ => F (t • v) x) (A v x) 0 :=
    (ContinuousMap.evalCLM ℝ x : C(unitInterval, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) df
  have hm : IsLocalMin (fun t : ℝ => F (t • v) x) 0 := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using line.continuousAt.tendsto
    filter_upwards [ht.eventually hmap] with t h
    have h' : 0 ≤ L (t • v) := by rw [map_smul, hv, smul_zero]
    simpa [h0] using ((h h').2 x).1
  exact hm.hasDerivAt_eq_zero dg

private lemma separation (D : Finset unitInterval) (x : unitInterval) (hx : x ∉ D) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ t ∈ D, c ≤ (t.val-x.val)^2 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | @insert y d _ ih =>
    rw [Finset.mem_insert, not_or] at hx
    obtain ⟨hy, hd⟩ := hx
    obtain ⟨c, hc, h1, ht⟩ := ih hd
    have h : y.val - x.val ≠ 0 := sub_ne_zero.mpr (fun e => hy (Subtype.ext e.symm))
    refine ⟨min c ((y.val-x.val)^2), lt_min hc (sq_pos_of_ne_zero h),
      (min_le_left _ _).trans h1, ?_⟩
    intro t htd
    rcases Finset.mem_insert.mp htd with rfl | htd
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ht t htd)
private lemma missedTest (p : ℝ≥0∞) : Missed p := by
  intro D x hx ε hε
  obtain ⟨c, hc, h1, he⟩ := separation D x hx
  let a := min ε 1 / 4
  have ha : 0 < a := by unfold a; positivity
  have hae : 2 * a < ε := by unfold a; linarith [min_le_left ε (1:ℝ)]
  have ha1 : a ≤ 1 := by unfold a; linarith [min_le_right ε (1:ℝ)]
  let f := fun t : ℝ => a * ((t-x.val)^2 - c)
  let g := fun t : ℝ => a * (2 * (t-x.val))
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have df (t : ℝ) : HasDerivAt f (g t) t := by
    simpa [f, g] using ((((hasDerivAt_id' t).sub_const x.val).pow 2).sub_const c).const_mul a
  have bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |f t| ≤ a ∧ |g t| ≤ 2*a := by
    have hl : -1 ≤ t-x.val := by linarith [ht.1, x.property.2]
    have hu : t-x.val ≤ 1 := by linarith [ht.2, x.property.1]
    have hs : (t-x.val)^2 ≤ 1 := by nlinarith
    constructor
    · unfold f
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_le.mpr
        ⟨by linarith [sq_nonneg (t-x.val)], by linarith⟩)
    · unfold g
      rw [abs_mul, abs_of_pos ha, mul_comm (2:ℝ) a]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) ha.le
  refine ⟨f, cf, ?_, ⟨fun t => f t, cf.continuous.comp continuous_subtype_val⟩,
    fun _ => rfl, ⟨g, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [(df t).deriv]
    exact ⟨lt_of_le_of_lt (bounds t ht).1 (by linarith), (bounds t ht).2.trans_lt hae⟩
  · apply MemLp.of_bound cg.aestronglyMeasurable (2*a)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact (bounds t ht).2
  · intro y
    change f y = f 0 + ∫ t in (0 : ℝ)..y.val, g t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
      (cg.intervalIntegrable _ _)]
    ring
  · intro t ht
    exact ⟨mul_nonneg ha.le (sub_nonneg.mpr (he t ht)),
      (le_abs_self (f t)).trans ((bounds t t.property).1.trans ha1)⟩
  · change f x < 0
    simp only [f, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      mul_neg, neg_lt_zero]
    exact mul_pos ha hc
theorem OMA.solution : type_of% @OMA.S_mo_384321.main := by
  exact fun p _ => ⟨mustInject p, missedTest p⟩
