import OMAStatements.S_mo_485609

open OMA.S_mo_485609 MeasureTheory Set Metric Real
open scoped ContDiff

namespace CuspEstimate
noncomputable section

abbrev P := E 2
def cusp : Set P := {p | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo 0 (p 0 ^ 6)}

lemma cusp_open : IsOpen cusp := by
  exact (isOpen_Ioo.preimage (continuous_apply (0 : Fin 2))).inter
    ((isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).inter
      (isOpen_lt (continuous_apply (1 : Fin 2)) (by fun_prop)))

lemma cusp_conn : IsConnected cusp := by
  let Φ (q : ℝ × ℝ) : P := ![q.1, q.2 * q.1 ^ 6]
  have hc : Continuous Φ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.mul (continuous_fst.pow 6)
  have he : cusp = Φ '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨hx, hy, h⟩
      have hp := pow_pos hx.1 6
      refine ⟨(p 0, p 1 / p 0 ^ 6), ⟨hx, div_pos hy hp, (div_lt_one hp).mpr h⟩, ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact div_mul_cancel₀ _ hp.ne'
    · rintro ⟨⟨x,y⟩, ⟨hx, hy, h⟩, rfl⟩
      have hp := pow_pos hx.1 6
      exact ⟨hx, mul_pos hy hp, mul_lt_of_lt_one_left hp h⟩
  rw [he]
  exact ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo zero_lt_one)).image Φ hc.continuousOn

lemma cusp_bdd : Bornology.IsBounded cusp := by
  rw [isBounded_iff_subset_closedBall (0 : P)]
  refine ⟨1, ?_⟩
  rintro p ⟨hx, hy⟩
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  fin_cases i
  · simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2.le
  · simpa [Real.dist_eq, abs_of_pos hy.1] using
      hy.2.le.trans (pow_le_one₀ hx.1.le hx.2.le)

lemma thin {p : P} (hp : p ∈ cusp) : infDist p cuspᶜ ≤ p 0 ^ 6 := by
  let q : P := ![p 0, 0]
  have hq : q ∈ cuspᶜ := by
    intro h
    exact (lt_irrefl 0) (show (0 : ℝ) < 0 from h.2.1)
  refine (infDist_le_dist_of_mem hq).trans ((dist_pi_le_iff (by positivity)).mpr ?_)
  intro i
  fin_cases i
  · change dist (p 0) (p 0) ≤ _
    rw [dist_self]
    positivity
  · change dist (p 1) (0 : ℝ) ≤ _
    rw [Real.dist_eq, sub_zero, abs_of_pos hp.2.1]
    exact hp.2.2.le

def profile (t c : ℝ) (p : P) : ℝ := c * exp (-(t * p 0))

lemma smooth (t c : ℝ) : ContDiff ℝ ∞ (profile t c) := by
  unfold profile
  fun_prop

def D (i : Fin 2) (f : P → ℝ) (p : P) := fderiv ℝ f p (Pi.single i 1)

lemma D_cont {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) : Continuous (D i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

lemma D_weak {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    Weak cusp i f (D i f) := by
  intro φ hφ hc _
  have hD : HasCompactSupport (D i φ) :=
    (hc.fderiv ℝ).comp_left (g := fun L : P →L[ℝ] ℝ => L (Pi.single i 1)) rfl
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := f) (g := φ)
    (v := Pi.single i 1)
    (((D_cont hf i).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.continuous.mul (D_cont hφ i)).integrable_of_hasCompactSupport hD.mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

lemma D_profile (t c : ℝ) (i : Fin 2) :
    D i (profile t c) = profile t (if i = 0 then c * (-t) else 0) := by
  ext p
  unfold D profile
  erw [(((((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).const_mul t).neg).exp).const_mul c).fderiv]
  fin_cases i <;> simp
  ring

def R : ℝ := Real.sqrt (volume.real cusp * 720 ^ 2)

lemma uniform {t c : ℝ} (ht : 1 ≤ t) (hc : |c| ≤ t ^ 6) :
    Weighted cusp 1 (profile t c) R := by
  let w (x : P) := (infDist x cuspᶜ ^ 1 * profile t c x) ^ 2
  have hw : Continuous w :=
    (((continuous_infDist_pt cuspᶜ).pow 1).mul (smooth t c).continuous).pow 2
  have hi : IntegrableOn w cusp :=
    (hw.continuousOn.integrableOn_compact cusp_bdd.isCompact_closure).mono_set subset_closure
  refine ⟨(smooth t c).continuous.aestronglyMeasurable, hi, ?_⟩
  change (∫ x in cusp, w x) ≤ R ^ 2
  have htop : volume cusp ≠ ⊤ := cusp_bdd.measure_lt_top.ne
  calc
    _ ≤ ∫ _x in cusp, (720 : ℝ) ^ 2 := by
      apply setIntegral_mono_on hi (integrableOn_const htop) cusp_open.measurableSet
      intro x hx
      have hx0 := hx.1.1
      have hex := Real.pow_div_factorial_le_exp (t * x 0) (show 0 ≤ t * x 0 by
        exact mul_nonneg (by linarith) hx0.le) 6
      norm_num [Nat.factorial] at hex
      unfold w profile
      rw [pow_one, ← sq_abs, abs_mul, abs_of_nonneg infDist_nonneg, abs_mul,
        abs_of_pos (exp_pos _)]
      apply pow_le_pow_left₀ (mul_nonneg infDist_nonneg (by positivity))
      refine (mul_le_mul (thin hx) (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
        (by positivity) (by positivity)).trans ?_
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
      apply (div_le_iff₀ (exp_pos _)).mpr
      rw [mul_pow] at hex
      linarith
    _ = R ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, R, Real.sq_sqrt (by positivity)]

lemma profile_levels {t : ℝ} (ht : 1 ≤ t) (m : ℕ) (c : ℝ)
    (hc : |c| * t ^ m ≤ t ^ 6) : Levels cusp 1 R m (profile t c) := by
  induction m generalizing c with
  | zero =>
    exact uniform ht (by simpa using hc)
  | succ m ih =>
    rw [Levels]
    refine ⟨uniform ht ((le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ ht)).trans hc),
      fun i => ⟨_, D_weak (smooth t c) i, ?_⟩⟩
    rw [D_profile]
    apply ih
    split
    · rw [abs_mul, abs_neg, abs_of_pos (show 0 < t by linarith), mul_assoc, ← pow_succ']
      exact hc
    · simp only [abs_zero, zero_mul]
      positivity

lemma test_bound {t : ℝ} (ht : 1 ≤ t) : Bound cusp 1 (profile t (t ^ 4)) R := by
  refine ⟨sqrt_nonneg _, profile_levels ht 2 _ ?_⟩
  rw [abs_of_nonneg (by positivity), ← pow_add]

def box (t : ℝ) : Set P := univ.pi fun i =>
  Ioo (![t⁻¹, 0] i) (![2 * t⁻¹, (t⁻¹) ^ 6] i)

lemma inside {t : ℝ} (ht : 2 < t) : box t ⊆ cusp := by
  have hp : 0 < t := by linarith
  intro x hx
  have h0 : x 0 ∈ Ioo t⁻¹ (2 * t⁻¹) := hx 0 (mem_univ _)
  have h1 : x 1 ∈ Ioo 0 ((t⁻¹) ^ 6) := hx 1 (mem_univ _)
  refine ⟨⟨lt_trans (by positivity) h0.1, lt_trans h0.2 ?_⟩, h1.1,
    h1.2.trans_le (pow_le_pow_left₀ (by positivity) h0.1.le 6)⟩
  rwa [← div_eq_mul_inv, div_lt_one hp]

lemma box_size {t : ℝ} (ht : 0 < t) : volume.real (box t) = (t⁻¹) ^ 7 := by
  rw [measureReal_def, box, Real.volume_pi_Ioo, Fin.prod_univ_two, ENNReal.toReal_mul]
  change (ENNReal.ofReal (2 * t⁻¹ - t⁻¹)).toReal *
    (ENNReal.ofReal ((t⁻¹) ^ 6 - 0)).toReal = _
  rw [show 2 * t⁻¹ - t⁻¹ = t⁻¹ by ring, sub_zero, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma lower_bound {t : ℝ} (ht : 2 < t) :
    t * exp (-2) ^ 2 ≤ ∫ p in cusp, profile t (t ^ 4) p ^ 2 := by
  have hp : 0 < t := by linarith
  have hi : IntegrableOn (fun p => profile t (t ^ 4) p ^ 2) cusp :=
    (((smooth t (t ^ 4)).continuous.pow 2).continuousOn.integrableOn_compact
      cusp_bdd.isCompact_closure).mono_set subset_closure
  have hm : MeasurableSet (box t) := MeasurableSet.pi countable_univ
    (fun i _ => measurableSet_Ioo)
  calc
    _ = ∫ _p in box t, (t ^ 4 * exp (-2)) ^ 2 := by
      rw [setIntegral_const, box_size hp, smul_eq_mul]
      field_simp
    _ ≤ ∫ p in box t, profile t (t ^ 4) p ^ 2 := by
      apply setIntegral_mono_on (integrableOn_const
        (cusp_bdd.subset (inside ht)).measure_lt_top.ne) (hi.mono_set (inside ht)) hm
      intro x hx
      have h0 : x 0 ∈ Ioo t⁻¹ (2 * t⁻¹) := hx 0 (mem_univ _)
      have hh : t * x 0 < 2 := by
        rw [mul_comm, ← lt_div_iff₀ hp, div_eq_mul_inv]
        exact h0.2
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity)) _
    _ ≤ _ := setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (fun _ hx => inside ht hx))

lemma combine {u v : Fn 2} (hu : Continuous u) {A : ℝ}
    (hv : Bound cusp 0 v A) (he : Bound cusp 0 (v - u) A) :
    (∫ p in cusp, u p ^ 2) ≤ 4 * A ^ 2 := by
  have hi : IntegrableOn (fun p => u p ^ 2) cusp :=
    ((hu.pow 2).continuousOn.integrableOn_compact
      cusp_bdd.isCompact_closure).mono_set subset_closure
  simp only [Bound, Levels, Weighted, pow_zero, one_mul, Pi.sub_apply] at hv he
  have hf := hv.2.2.1
  have hg := he.2.2.1
  calc
    _ ≤ ∫ p in cusp, 2 * (v p ^ 2 + (v p - u p) ^ 2) := by
      apply setIntegral_mono_on hi ((hf.add hg).const_mul 2) cusp_open.measurableSet
      intro p _
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (2 * v p - u p)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hf hg]
      linarith only [hv.2.2.2, he.2.2.2]

end
end CuspEstimate

open CuspEstimate

theorem OMA.solution : type_of% @OMA.S_mo_485609.main := by
  intro h
  obtain ⟨S, hS⟩ := h 2 (by decide) cusp cusp_open cusp_conn cusp_bdd
  obtain ⟨C, _, hC⟩ := hS 1 0
  obtain ⟨t, ht⟩ := exists_gt (max 2 (4 * (C * R) ^ 2 / exp (-2) ^ 2))
  obtain ⟨ht2, hb⟩ := max_lt_iff.mp ht
  have hu := test_bound (t := t) (by linarith)
  obtain ⟨hfirst, hsecond, _⟩ := hC 1 le_rfl _ _ hu
  specialize hsecond (by decide)
  simp only [one_pow, one_rpow, mul_one] at hfirst hsecond
  have hh := (lower_bound ht2).trans (combine (smooth t (t^4)).continuous hfirst hsecond)
  exact (not_lt.mpr hh) ((div_lt_iff₀ (by positivity : 0 < exp (-2) ^ 2)).mp hb)
