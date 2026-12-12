import OMAStatements.S_mo_394033

open OMA.S_mo_394033 Set Filter Topology
open scoped NNReal

namespace MixedLog

noncomputable section

def r (x y : ℝ) := x^2 + y^2
def u (x y : ℝ) := x*y*Real.log (r x y)
def p (x y : ℝ) := y * (Real.log (r x y) + 2 * x^2 / r x y)
def a (x y : ℝ) := (x*y / r x y) * (6 - 4 * (x^2 / r x y))
def b (x y : ℝ) := Real.log (r x y) + 2 - 4 * (x^2 / r x y) * (y^2 / r x y)
def D (x y : ℝ) := 1 + (p x y)^2 + (p y x)^2

private theorem rs (x y : ℝ) : r x y = r y x := add_comm _ _
private theorem rp (x y : ℝ) : 0 ≤ r x y := by unfold r; positivity
private theorem dp (x y : ℝ) : 1 ≤ D x y := by unfold D; nlinarith [sq_nonneg (p x y), sq_nonneg (p y x)]
private theorem us (x y : ℝ) : u x y = u y x := by unfold u; rw [rs, mul_comm x y]

private theorem dsq (x y : ℝ) : HasDerivAt (fun t => r t y) (2*x) x := by
  simpa [r] using ((hasDerivAt_id' x).pow 2).add_const (y^2)

private theorem derivativeU (x y : ℝ) : HasDerivAt (fun t => u t y) (p x y) x := by
  by_cases hy : y = 0
  · subst y
    simpa [u, p] using (hasDerivAt_const x (0 : ℝ))
  have hs : 0 < r x y := by unfold r; positivity
  apply (((hasDerivAt_id' x).mul_const y).mul ((dsq x y).log hs.ne')).congr_deriv
  unfold p
  ring

private theorem ratio (x y : ℝ) : x^2 / r x y ≤ 1 := by
  rcases (rp x y).eq_or_lt with h|h
  · simp [← h]
  · exact (div_le_one h).2 (by unfold r; nlinarith [sq_nonneg y])

private theorem size (x y : ℝ) :
    |p x y| ≤ Real.sqrt (r x y) * (|Real.log (r x y)| + 2) := by
  have hy : |y| ≤ Real.sqrt (r x y) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; unfold r; nlinarith [sq_nonneg x])
  have hn : 0 ≤ 2*x^2/r x y := div_nonneg (by positivity) (rp x y)
  rw [p, abs_mul]
  apply mul_le_mul hy _ (abs_nonneg _) (Real.sqrt_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hn, mul_div_assoc]
  linarith [ratio x y]

private theorem continuousP : Continuous (Function.uncurry p) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,y⟩
  by_cases hs : r x y = 0
  · have hx : x = 0 := by unfold r at hs; nlinarith [sq_nonneg y]
    have hy : y = 0 := by unfold r at hs; nlinarith [sq_nonneg x]
    subst x
    subst y
    let g (z : ℝ × ℝ) := Real.sqrt (r z.1 z.2)
    have hg : Continuous g := by unfold g r; fun_prop
    have hb : Continuous (fun z => 2 * |g z * Real.log (g z)| + 2 * g z) :=
      (continuous_const.mul (Real.continuous_mul_log.comp hg).abs).add (continuous_const.mul hg)
    change Tendsto (Function.uncurry p) _ (𝓝 (p 0 0))
    rw [show p 0 0 = 0 by simp [p], tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun z => 2 * |g z * Real.log (g z)| + 2 * g z)
    · rintro ⟨x,y⟩
      rw [Real.norm_eq_abs]
      apply (size x y).trans
      dsimp only [g]
      rw [Real.log_sqrt (rp x y), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      exact le_of_eq (by ring)
    · simpa [g, r] using hb.tendsto (0,0)
  · change ContinuousAt (fun z : ℝ × ℝ => z.2 *
      (Real.log (r z.1 z.2) + 2*z.1^2/r z.1 z.2)) (x,y)
    have hr : Continuous (fun z : ℝ × ℝ => r z.1 z.2) := by unfold r; fun_prop
    exact continuous_snd.continuousAt.mul ((hr.continuousAt.log hs).add
      ((continuous_const.mul (continuous_fst.pow 2)).continuousAt.div hr.continuousAt hs))

private theorem irregular (ε L : ℝ) (he : 0 < ε) (hl : 0 ≤ L) :
    ∃ t ∈ Ioo 0 ε, L * t < |p 0 t - p 0 0| := by
  obtain ⟨t,ht,hε,hlog⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t < ε from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)).and
      (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-L))))).exists
  refine ⟨t,⟨ht,hε⟩,?_⟩
  simp only [p, r, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, zero_div, add_zero,
    zero_mul, sub_zero, abs_mul, abs_of_pos ht, Real.log_pow]
  rw [mul_comm L]
  apply mul_lt_mul_of_pos_left _ ht
  norm_num
  linarith [neg_le_abs (Real.log t)]

private theorem dpFirst {x y : ℝ} (hs : 0 < r x y) :
    HasDerivAt (fun t => p t y) (a x y) x := by
  have hc := dsq x y
  have hnum : HasDerivAt (fun t : ℝ => 2*t^2) (2*(2*x)) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_mul 2
  have he := ((hc.log hs.ne').add (hnum.fun_div hc hs.ne')).const_mul y
  apply he.congr_deriv
  unfold a
  field_simp
  ring

private theorem dpSecond {x y : ℝ} (hs : 0 < r x y) :
    HasDerivAt (fun t => p y t) (b x y) x := by
  have hc := dsq x y
  have ht := (hasDerivAt_const x (2*y^2)).fun_div hc hs.ne'
  have he := (hasDerivAt_id' x).mul ((hc.log hs.ne').add ht)
  have hx : (fun t => p y t) = fun t => t * (Real.log (r t y) + 2*y^2 / r t y) := by
    funext t
    rw [p, rs y t]
  rw [hx]
  apply he.congr_deriv
  unfold b
  simp only [Pi.add_apply]
  field_simp
  unfold r
  ring

private theorem df {x y : ℝ} (hs : 0 < r x y) :
    HasDerivAt (fun t => flux p t y)
      (((1 + p y x ^ 2) * a x y - p x y * p y x * b x y) /
        (D x y * Real.sqrt (D x y))) x := by
  have h₁ := dpFirst hs
  have h₂ := dpSecond hs
  have hd : 0 < D x y := lt_of_lt_of_le zero_lt_one (dp x y)
  have hz := Real.sqrt_pos_of_pos hd
  have hr : HasDerivAt (fun t => D t y)
      (2 * p x y * a x y + 2 * p y x * b x y) x := by
    simpa [D,Pi.pow_def,Pi.add_def] using (((h₁.pow 2).const_add 1).add (h₂.pow 2))
  apply (h₁.fun_div (hr.sqrt hd.ne') hz.ne').congr_deriv
  field_simp
  have he := Real.sq_sqrt hd.le
  rw [he]
  unfold D
  ring

private theorem diagonalBound {x y : ℝ} (hs : 0 < r x y) : |a x y| ≤ 6 := by
  have hxy : |x*y| ≤ r x y := by
    rw [abs_le]
    unfold r
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have hr := ratio x y
  have hn : 0 ≤ x^2/r x y := by positivity
  rw [a, abs_mul, abs_div, abs_of_pos hs]
  have hf : |6 - 4 * (x^2/r x y)| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul ((div_le_one hs).2 hxy) hf (abs_nonneg _) zero_le_one).trans (by norm_num)

private theorem mixedBound {x y : ℝ} (hs : 0 < r x y) :
    |b x y| ≤ |Real.log (r x y)| + 6 := by
  have hr := ratio x y
  have hr' := ratio y x
  rw [rs y x] at hr'
  have hn : 0 ≤ x^2 / r x y := by positivity
  have hn' : 0 ≤ y^2 / r x y := by positivity
  have hlt := mul_le_mul hr hr' hn' zero_le_one
  have hge := mul_nonneg hn hn'
  have hl := abs_le.mp (le_refl |Real.log (r x y)|)
  rw [b, abs_le]
  constructor <;> linarith

private theorem small {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    s * (|Real.log s| + 6)^3 ≤ 216 := by
  rw [abs_of_nonpos (Real.log_nonpos hs.le hu)]
  have hl := Real.log_nonpos hs.le hu
  have hb : -Real.log s + 6 ≤ 6 * Real.exp (-Real.log s / 3) := by
    linarith [Real.add_one_le_exp (-Real.log s / 3)]
  have ht := pow_le_pow_left₀ (by linarith) hb 3
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (-Real.log s / 3) =
      -Real.log s by norm_num; ring, Real.exp_neg, Real.exp_log hs] at ht
  calc
    _ ≤ s * (6^3 * s⁻¹) := mul_le_mul_of_nonneg_left ht hs.le
    _ = _ := by field_simp; norm_num

private theorem large {x y : ℝ} (hs : 1 ≤ r x y) :
    |Real.log (r x y)| ≤ Real.sqrt (D x y) := by
  let L := Real.log (r x y)
  have hn : 0 ≤ L := Real.log_nonneg hs
  have hc : 0 < r x y := zero_lt_one.trans_le hs
  have hp (t : ℝ) : L^2 ≤ (L + 2*t^2 / r x y)^2 :=
    pow_le_pow_left₀ hn (le_add_of_nonneg_right (by positivity)) 2
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ ≤ r x y * L^2 := le_mul_of_one_le_left (sq_nonneg _) hs
    _ = y^2 * L^2 + x^2 * L^2 := by unfold r; ring
    _ ≤ y^2 * (L + 2*x^2/r x y)^2 + x^2 * (L + 2*y^2/r x y)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hp x) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hp y) (sq_nonneg _))
    _ ≤ _ := by
      unfold D p
      rw [rs y x, mul_pow, mul_pow]
      dsimp only [L]
      linarith

private theorem middle {x y : ℝ} (hs : 0 < r x y) :
    |p x y * p y x * b x y| ≤ 216 * (D x y * Real.sqrt (D x y)) := by
  have hd := dp x y
  have hh : 1 ≤ Real.sqrt (D x y) := Real.le_sqrt_of_sq_le (by simpa using hd)
  have hv : 1 ≤ D x y * Real.sqrt (D x y) := one_le_mul_of_one_le_of_one_le hd hh
  have hb := mixedBound hs
  rw [abs_mul, abs_mul]
  rcases le_total (r x y) 1 with hu | hu
  · let U := |Real.log (r x y)| + 6
    have un : 0 ≤ U := by unfold U; positivity
    have hx : |p x y| ≤ Real.sqrt (r x y) * U :=
      (size x y).trans (mul_le_mul_of_nonneg_left (by unfold U; linarith) (Real.sqrt_nonneg _))
    have hy : |p y x| ≤ Real.sqrt (r x y) * U := by
      have hz := size y x
      rw [rs y x] at hz
      exact hz.trans (mul_le_mul_of_nonneg_left (by unfold U; linarith) (Real.sqrt_nonneg _))
    calc
      _ ≤ Real.sqrt (r x y) * U * (Real.sqrt (r x y) * U) * U :=
        mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (by positivity)) hb
          (abs_nonneg _) (by positivity)
      _ = r x y * U^3 := by
        rw [show Real.sqrt (r x y) * U * (Real.sqrt (r x y) * U) * U =
              (Real.sqrt (r x y))^2 * U^3 by ring, Real.sq_sqrt hs.le]
      _ ≤ 216 := small hs hu
      _ ≤ _ := le_mul_of_one_le_right (by norm_num) hv
  · have hm : |p x y| * |p y x| ≤ D x y := by
      unfold D
      nlinarith [sq_nonneg (|p x y| - |p y x|), sq_abs (p x y), sq_abs (p y x),
        sq_nonneg (p x y), sq_nonneg (p y x)]
    have hz : |b x y| ≤ 216 * Real.sqrt (D x y) := by linarith [large hu]
    exact (mul_le_mul hm hz (abs_nonneg _) (by linarith)).trans_eq (by ring)

private theorem uniform (x y : ℝ) :
    ∃ v : ℝ, HasDerivAt (fun t => flux p t y) v x ∧ |v| ≤ 222 := by
  by_cases hy : y = 0
  · subst y
    refine ⟨0, ?_, by norm_num⟩
    simpa [flux,p] using (hasDerivAt_const x (0 : ℝ))
  have hs : 0 < r x y := by unfold r; positivity
  have hd := dp x y
  have hd' : 0 < D x y := zero_lt_one.trans_le hd
  have hh : 1 ≤ Real.sqrt (D x y) := Real.le_sqrt_of_sq_le (by simpa using hd)
  have hl : 1 + p y x ^ 2 ≤ D x y := by unfold D; linarith [sq_nonneg (p x y)]
  have hu : |(1 + p y x ^ 2) * a x y| ≤ 6 * (D x y * Real.sqrt (D x y)) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + p y x ^ 2)]
    have h1 := hl.trans (le_mul_of_one_le_right hd'.le hh)
    exact (mul_le_mul h1 (diagonalBound hs) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  refine ⟨_,df hs,?_⟩
  rw [abs_div, abs_of_pos (show 0 < D x y * Real.sqrt (D x y) by positivity)]
  apply (div_le_iff₀ (by positivity)).2
  apply (abs_sub _ _).trans
  linarith [middle hs]

end
end MixedLog

open MixedLog

theorem OMA.solution : type_of% @OMA.S_mo_394033.main := by
  refine ⟨u,p,us,?_,continuousP,irregular,222,?_⟩
  · intro x y
    exact ⟨derivativeU x y, by
      rw [show u x = fun t => u t x from funext (us x)]
      exact derivativeU y x⟩
  · intro y
    have h (x : ℝ) := uniform x y
    constructor
    · apply lipschitzWith_of_nnnorm_deriv_le (𝕜 := ℝ)
      · intro x
        obtain ⟨v,hv,_⟩ := h x
        exact hv.differentiableAt
      · intro x
        obtain ⟨v,hv,hb⟩ := h x
        rw [hv.deriv]
        change (‖v‖₊ : ℝ) ≤ ((222 : ℝ≥0) : ℝ)
        simpa [Real.norm_eq_abs] using hb
    · intro x
      simpa using h x
