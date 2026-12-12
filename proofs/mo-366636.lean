import OMAStatements.S_mo_366636

open OMA.S_mo_366636 Set Filter Topology MeasureTheory

namespace KahlerAxis

private theorem vertical (μ t : ℝ) : speed μ t = 1 / (1 + t ^ 2) := by
  have f (x : ℝ) (hx : 0 < 1 + x) :
      deriv (potential μ 0) x = 1 / (1+x) := by
    have h := ((hasDerivAt_id' x).const_add 1).log hx.ne'
    unfold potential
    simpa using h.deriv
  have hg : 0 < 1 + t ^ 2 := by positivity
  have he : deriv (potential μ 0) =ᶠ[𝓝 (t ^ 2)] (fun x => 1 / (1+x)) := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < t ^ 2 by nlinarith)] with x hx
    exact f x (by linarith)
  have hd := (hasDerivAt_const (t ^ 2) (1 : ℝ)).div
    ((hasDerivAt_id' (t ^ 2)).const_add 1) hg.ne'
  have h2 : deriv (fun x : ℝ => 1 / (1+x)) (t ^ 2) = -1 / (1+t^2)^2 := by
    simpa [Pi.div_def] using hd.deriv
  unfold speed
  dsimp only
  rw [he.deriv_eq, h2, f _ hg]
  rw [show 1 / (1 + t^2) + t^2 * (-1 / (1+t^2)^2) = (1 / (1 + t^2))^2 by
        field_simp; ring]
  exact Real.sqrt_sq (by positivity)

private theorem horizontal {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    sectional μ t = 2 + 2 * (1 - μ) / μ * (1 + t ^ 2) := by
  let f := fun x => potential μ x (t ^ 2)
  let g := fun x : ℝ => μ * (1 + x) ^ (μ - 1) / ((1 + x) ^ μ + t ^ 2)
  have h (x : ℝ) (hx : 0 < 1+x) : deriv f x = g x := by
    have hd := (((hasDerivAt_id' x).const_add 1).rpow_const (p := μ)
      (Or.inl hx.ne')).add_const (t ^ 2)
    have hpos : 0 < (1 + x) ^ μ + t ^ 2 :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) (sq_nonneg _)
    simpa [f, g, potential] using (hd.log hpos.ne').deriv
  have he : deriv f =ᶠ[𝓝 0] g := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    exact h x (by linarith)
  have h0 : deriv f 0 = μ / (1+t^2) := by rw [h 0 (by norm_num)]; simp [g]
  have hp (r : ℝ) : HasDerivAt (fun x : ℝ => (1+x)^r) r 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const
      (p := r) (Or.inl (by norm_num)))
  have hgg : deriv g 0 = (μ * (μ - 1) * (1 + t^2) - μ * μ) / (1 + t^2)^2 := by
    have hd := ((hp (μ - 1)).const_mul μ).div ((hp μ).add_const (t ^ 2))
      (by simp; positivity)
    simpa [g, Pi.div_def] using hd.deriv
  change -2 * deriv (deriv f) 0 / (deriv f 0) ^ 2 = _
  rw [he.deriv_eq, hgg, h0]
  have hg : 0 < 1 + t^2 := by positivity
  field_simp
  ring

private theorem ray {μ : ℝ} {M : Type} [MetricSpace M] [CompleteSpace M] (ι : ℂ × ℂ → M)
    (h : ∀ s t : ℝ, dist (ι (axis s)) (ι (axis t)) ≤ |∫ u in s..t, speed μ u|) :
    ∃ p, Tendsto (fun n : ℕ => ι (axis n)) atTop (𝓝 p) := by
  have hi (s t : ℝ) : (∫ u in s..t, speed μ u) = Real.arctan t - Real.arctan s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      rw [vertical]
      exact Real.hasDerivAt_arctan u
    · rw [show speed μ = fun x => 1 / (1+x^2) by funext x; exact vertical μ x]
      exact (show Continuous (fun x : ℝ => 1 / (1+x^2)) by fun_prop (disch := intro x; positivity)).intervalIntegrable _ _
  have ht : Tendsto (fun n : ℕ => Real.arctan n) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  refine ⟨N,fun m hm n hn => (h m n).trans_lt ?_⟩
  rw [hi]
  simpa [Real.dist_eq] using hN n hn m hm

private theorem rigid (c K : ℝ) (h : ∀ n : ℕ, |2 + c * (1 + (n : ℝ)^2)| ≤ K) :
    c = 0 := by
  by_contra hc
  have hp := abs_pos.mpr hc
  obtain ⟨n,hn⟩ := exists_nat_gt ((K + 2) / |c|)
  have hh := (div_lt_iff₀ hp).mp hn
  have hle : (n : ℝ) ≤ 1 + (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hub : |c * (1 + (n : ℝ)^2)| ≤ K + 2 := by
    have hw := abs_le.mp (h n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (show 0 < 1 + (n : ℝ)^2 by positivity)] at hub
  nlinarith [mul_le_mul_of_nonneg_left hle hp.le]

end KahlerAxis

open KahlerAxis

theorem OMA.solution : type_of% @OMA.S_mo_366636.main := by
  intro μ hμ
  refine ⟨fun t => ⟨vertical μ t, horizontal hμ t⟩, ?_⟩
  intro M _ _ ι hd
  constructor
  · rintro ⟨B,hB,hsec⟩
    obtain ⟨p,hp⟩ := ray ι hd
    have hlim := (hB.tendsto p).comp hp
    obtain ⟨K,hK⟩ := hlim.bddAbove_range
    have hz : 2 * (1 - μ) / μ = 0 := by
      apply rigid _ K
      intro n
      rw [← horizontal hμ]
      exact (hsec n).trans (hK ⟨n,rfl⟩)
    have h := (div_eq_zero_iff.mp hz).resolve_right hμ.ne'
    linarith
  · rintro rfl
    refine ⟨fun _ => 2, continuous_const, fun t => ?_⟩
    rw [horizontal hμ]
    norm_num
