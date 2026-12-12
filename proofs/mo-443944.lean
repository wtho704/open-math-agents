import OMAStatements.S_mo_443944

open OMA.S_mo_443944 MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace RobinObstruction

private lemma pointBound (x y t z l : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : 1 ≤ z) (hl : z ^ 2 ≤ 1 + l) :
    z * (x ^ 2 + (t - 1) * (2 * x * y)) ≤ 2 * ((1 + l) * x ^ 2 + y ^ 2) := by
  have ht' : (t - 1) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hzz : z ≤ z ^ 2 := by nlinarith
  nlinarith only [sq_nonneg (z * x - (t - 1) * y), sq_nonneg y,
    mul_le_mul_of_nonneg_right ht' (sq_nonneg y),
    mul_le_mul_of_nonneg_right hzz (sq_nonneg x),
    mul_le_mul_of_nonneg_right hl (sq_nonneg x)]

private lemma endpoint {a : ℝ → ℝ} {z l : ℝ}
    (ha : ContDiff ℝ 1 a) (hz : 1 ≤ z) (hl : z ^ 2 ≤ 1 + l) :
    z * (a 0) ^ 2 ≤ 2 * energy l a := by
  let F := fun t : ℝ => z * ((t - 1) * (a t) ^ 2)
  let G := fun t : ℝ => z * ((a t) ^ 2 + (t - 1) * (2 * a t * deriv a t))
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (G t) t := by
    intro t _
    have h := (ha.differentiable (by norm_num) t).hasDerivAt
    simpa [F, G] using (((hasDerivAt_id' t).sub_const 1).mul (h.pow 2)).const_mul z
  have hc := ha.continuous
  have hc' := ha.continuous_deriv le_rfl
  have hG : Continuous G := by unfold G; fun_prop
  have hi := hG.intervalIntegrable (μ := volume) 0 1
  have hE : Continuous (fun t => 2 * ((1 + l) * (a t) ^ 2 + (deriv a t) ^ 2)) := by
    fun_prop
  have h := intervalIntegral.integral_mono_on zero_le_one hi
    (hE.intervalIntegrable _ _) (fun t ht => pointBound _ _ t _ _ ht hz hl)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    intervalIntegral.integral_const_mul] at h
  simpa [F, energy] using h

private lemma badData (l : ℕ → ℝ) (hl : Tendsto l atTop atTop) :
    ∃ g : Boundary, ∀ C : ℝ, ∃ (i : ℕ) (z : ℝ),
      1 ≤ z ∧ z ^ 2 ≤ 1 + l i ∧ C < z * (g i) ^ 2 := by
  let w := fun k : ℕ => (k + 1 : ℝ) * 4 ^ k
  obtain ⟨j, hj, hw⟩ := extraction_forall_of_eventually
    (P := fun k i => w k ^ 2 ≤ l i) (fun k => hl.eventually (eventually_ge_atTop _))
  let a := fun k : ℕ => (1 / 2 : ℝ) ^ k
  let b := Function.extend j a (fun _ => (0 : ℝ))
  have hb (k : ℕ) : b (j k) = a k := hj.injective.extend_apply _ _ _
  have hs : Summable (fun i => (b i) ^ 2) := by
    refine (hj.injective.summable_iff (fun i hi => ?_)).mp ?_
    · simp [b, Function.extend_apply' a (fun _ => (0 : ℝ)) i hi]
    · have h := summable_geometric_of_lt_one (r := (1 / 2 : ℝ) ^ 2)
        (by norm_num) (by norm_num)
      refine h.congr (fun k => ?_)
      simp only [Function.comp_apply, hb, a]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hm : Memℓp b 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa [Real.rpow_two] using hs
  refine ⟨⟨b, hm⟩, fun C => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  refine ⟨j k, w k, one_le_mul_of_one_le_of_one_le (by simp)
    (one_le_pow₀ (by norm_num)), (hw k).trans (by linarith), ?_⟩
  change C < w k * b (j k) ^ 2
  rw [hb]
  unfold w a
  rw [mul_assoc, ← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow]
  norm_num
  linarith

variable {n : ℕ} {D : Annulus n} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma identify (P : Realization D H) (g : Boundary) (u : H)
    (hw : ∀ v, ⟪u, v⟫_ℝ = ⟪g, P.T v⟫_ℝ)
    {f : ℕ → Trial D} {a : Bulk D} {b : Boundary}
    (hu : Tendsto (fun m => P.lift (f m)) atTop (𝓝 u))
    (ha : Tendsto (fun m => P.A (f m)) atTop (𝓝 a))
    (hb : Tendsto (fun m => P.B (f m)) atTop (𝓝 b)) : b = g := by
  have he (v : H) : ⟪a, P.I v⟫_ℝ + ⟪b, P.T v⟫_ℝ = ⟪g, P.T v⟫_ℝ := by
    rw [← hw]
    apply tendsto_nhds_unique
      ((ha.inner tendsto_const_nhds).add (hb.inner tendsto_const_nhds))
    simpa only [P.green] using
      (hu.inner (tendsto_const_nhds (x := v)) (𝕜 := ℝ))
  have hd : (fun z : Bulk D × Boundary => ⟪a, z.1⟫_ℝ + ⟪b, z.2⟫_ℝ) =
      (fun z => ⟪g, z.2⟫_ℝ) :=
    P.joint.equalizer (by fun_prop) (by fun_prop) (funext he)
  have hz := congrFun hd (0, b - g)
  simp only [inner_zero_right, zero_add] at hz
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, hz, sub_self]

end RobinObstruction

open RobinObstruction

theorem OMA.solution : type_of% @OMA.S_mo_443944.main := by
  intro n hn D H inst ih hc P
  obtain ⟨g, hg⟩ := badData D.lam D.spectrum.2
  let u := ContinuousLinearMap.adjoint P.T g
  have hw (v : H) : ⟪u, v⟫_ℝ = ⟪g, P.T v⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left P.T v g
  refine ⟨g, u, hw, ?_⟩
  rintro ⟨f, a, b, C, hu, ha, hb, _, hE⟩
  have hbg := identify P g u hw hu ha hb
  subst b
  obtain ⟨i, z, hz, hl, hbad⟩ := hg (2 * C)
  have hlim : Tendsto (fun m => P.B (f m) i) atTop (𝓝 (g i)) :=
    ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.tendsto g).comp hb
  apply (not_le.mpr hbad)
  refine le_of_tendsto' ((hlim.pow 2).const_mul z) ?_
  intro m
  simp only [P.robin]
  exact (endpoint (P.regular (f m) i) hz hl).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Finset.sum_singleton] using hE m {i})
      (by norm_num))
