import OMAStatements.S_mo_177134

open OMA.S_mo_177134 MeasureTheory Filter Set
open scoped Topology

namespace ShiftZero

noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/arxiv-2304.04823.lean#L37-L43 (via LTS Wiki)
lemma tanh_eq_alt (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have he : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos x
  rw [Real.tanh_eq, he, Real.exp_neg]
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/arxiv-2304.04823.lean#L45-L54 (via LTS Wiki)
lemma tendsto_tanh_atTop' : Tendsto Real.tanh atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (2 * x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have h2 : Tendsto (fun x : ℝ => 2 / (Real.exp (2 * x) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  refine h3.congr (fun x => ?_)
  rw [tanh_eq_alt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/arxiv-2304.04823.lean#L56-L65 (via LTS Wiki)
lemma tendsto_tanh_atBot' : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (2 * x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have h2 : Tendsto (fun x : ℝ => 1 - 2 / (Real.exp (2 * x) + 1)) atBot
      (𝓝 (1 - 2 / (0 + 1))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div (h1.add tendsto_const_nhds) (by norm_num))
  have h4 : (1 : ℝ) - 2 / (0 + 1) = -1 := by norm_num
  rw [h4] at h2
  refine h2.congr (fun x => ?_)
  rw [tanh_eq_alt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-500956.lean#L363-L363 (via LTS Wiki)
lemma tanh_quotient : Real.sinh / Real.cosh = Real.tanh := funext fun x => (Real.tanh_eq_sinh_div_cosh (x := x)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-500956.lean#L365-L367 (via LTS Wiki)
lemma tanh_derivative (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  simpa [tanh_quotient, ← sq, Real.cosh_sq_sub_sinh_sq] using
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'

open Real (tanh cosh)

private def V (x : ℝ) := 1 - tanh x ^ 2

private theorem vel (x : ℝ) : V x = 1 / cosh x ^ 2 := by
  have hp := Real.cosh_pos x
  rw [V, Real.tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

private theorem pos (x : ℝ) : 0 < V x := sub_pos.mpr (Real.tanh_sq_lt_one x)

private theorem tanhD (t : ℝ) : HasDerivAt tanh (V t) t := by
  rw [vel]
  exact tanh_derivative t

private theorem tanhC : Continuous tanh := continuous_iff_continuousAt.mpr
  fun t => (tanhD t).continuousAt

private theorem inj : Function.Injective tanh :=
  (strictMono_of_deriv_pos (f := tanh) fun t => by rw [(tanhD t).deriv]; exact pos t).injective

private theorem Fq (q p : ℝ) : HasDerivAt (fun x => F x p) 1 q :=
  (hasDerivAt_id' q).sub_const _

private theorem Fp (q p : ℝ) : HasDerivAt (F q) (-(2*p)) p := by
  convert ((hasDerivAt_id' p).pow 2).const_sub q using 1 <;> try rfl
  norm_num

private theorem fieldP (ε q p : ℝ) : pdot ε q p = 1-ε-p^2 := by
  have h := (Fq q p).mul_const (p^2-1+ε)
  change -deriv (fun x => F x p * (p^2-1+ε)) q = _
  rw [h.deriv]
  ring

private theorem fieldQ (ε q p : ℝ) :
    qdot ε q p = 2*p*(1-ε-p^2) + 2*p*(q-p^2) := by
  have h : HasDerivAt (fun x : ℝ => x^2-1+ε) (2*p) p := by
    convert (((hasDerivAt_id' p).pow 2).sub_const 1).add_const ε using 1 <;> try rfl
    norm_num
  unfold qdot H
  change deriv (F q * fun x => x^2-1+ε) p = _
  rw [((Fp q p).mul h).deriv]
  unfold F
  ring

private theorem bracketEq (q p : ℝ) : bracket q p = 2*p*(q-p^2) := by
  rw [bracket, (Fq q p).deriv, (Fp q p).deriv, fieldQ, fieldP]
  ring

private theorem orbit (t : ℝ) : OrbitAt 0 (fun x => tanh x ^ 2) tanh t := by
  unfold OrbitAt
  rw [fieldP, fieldQ]
  constructor
  · convert (tanhD t).pow 2 using 1 <;> try rfl
    norm_num [V]
  · simpa [V] using tanhD t

private theorem velInt : Integrable V := by
  have hc : Continuous V := continuous_const.sub (tanhC.pow 2)
  refine integrable_of_intervalIntegral_norm_bounded 2
    (fun i => (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot (tendsto_id (α := ℝ)) ?_
  filter_upwards with i
  simp only [Real.norm_eq_abs, abs_of_pos (pos _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => tanhD x)
    (hc.intervalIntegrable _ _)]
  change tanh i - tanh (-i) ≤ 2
  linarith [(abs_lt.mp (Real.abs_tanh_lt_one i)).2,
    (abs_lt.mp (Real.abs_tanh_lt_one (-i))).1]

private theorem mixedInt (a : ℝ) : Integrable (mixed a) := by
  unfold mixed
  simp only [bracketEq]
  have hm : Continuous (fun t : ℝ => 2 * tanh (t+a) * (tanh t ^ 2 - tanh (t+a) ^ 2)) := by
    have hh := tanhC
    fun_prop
  refine ((velInt.add (velInt.comp_add_right a)).const_mul 2).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change _ ≤ 2 * (V t + V (t+a))
  refine mul_le_mul (by linarith [Real.abs_tanh_lt_one (t+a)]) ?_ (abs_nonneg _) (by norm_num)
  unfold V
  exact abs_le.mpr (by constructor <;>
    linarith [Real.tanh_sq_lt_one t, Real.tanh_sq_lt_one (t+a)])

private def D (a t : ℝ) :=
  2 * V (t+a) * (tanh t ^ 2 - 3 * tanh (t+a) ^ 2)

private theorem D_eq (a t : ℝ) : HasDerivAt (fun x => mixed x t) (D a t) a := by
  have h : HasDerivAt (fun x => tanh (t+x)) (V (t+a)) a := by
    simpa [Function.comp_def] using
      (tanhD (t+a)).comp a ((hasDerivAt_id' a).const_add t)
  simp only [mixed, bracketEq]
  convert (h.const_mul 2).mul ((h.pow 2).const_sub (tanh t ^ 2)) using 1 <;> try rfl
  norm_num [D]
  ring

private def U : Set ℝ := {a | 1/2 < Real.exp a ∧ 1/2 < Real.exp (-a)}

private theorem U_mem : U ∈ 𝓝 (0 : ℝ) := by
  exact inter_mem (Real.continuous_exp.continuousAt (lt_mem_nhds (by norm_num)))
    ((Real.continuous_exp.comp continuous_neg).continuousAt (lt_mem_nhds (by norm_num)))

private theorem dom (t a : ℝ) (ha : a ∈ U) : ‖D a t‖ ≤ 8 * (4 * V t) := by
  have hc : cosh t ≤ 2 * cosh (t+a) := by
    rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
    linarith [mul_lt_mul_of_pos_left ha.1 (Real.exp_pos t),
      mul_lt_mul_of_pos_left ha.2 (Real.exp_pos (-t))]
  have hv : V (t+a) ≤ 4 * V t := by
    rw [vel, vel]
    have h1 := Real.cosh_pos t
    have h2 := Real.cosh_pos (t+a)
    field_simp
    nlinarith [sq_le_sq₀ h1.le (by positivity : 0 ≤ 2*cosh (t+a)) |>.mpr hc]
  have hb : |tanh t ^ 2 - 3 * tanh (t+a)^2| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> linarith [Real.tanh_sq_lt_one t, Real.tanh_sq_lt_one (t+a),
      sq_nonneg (tanh t), sq_nonneg (tanh (t+a))]
  rw [D, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos two_pos (pos (t+a)))]
  calc
    _ ≤ 2 * (4 * V t) * 4 := mul_le_mul (by linarith) hb (abs_nonneg _)
      (by have := pos t; positivity)
    _ = _ := by ring

private theorem shiftDeriv : HasDerivAt M (-8/3) 0 := by
  have hC : Continuous (D 0) := by
    have hc := tanhC
    unfold D V
    fun_prop
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := mixed) (F' := D)
    U_mem (Eventually.of_forall fun a => (mixedInt a).aestronglyMeasurable)
    (mixedInt 0) hC.aestronglyMeasurable (Eventually.of_forall dom)
    ((velInt.const_mul 4).const_mul 8) (Eventually.of_forall fun t a _ => D_eq a t)
  have hd (t : ℝ) : HasDerivAt (fun x => (-4/3 : ℝ) * tanh x ^ 3) (D 0 t) t := by
    convert ((tanhD t).pow 3).const_mul (-4/3 : ℝ) using 1 <;> try rfl
    norm_num [D]
    ring
  have hi := integral_of_hasDerivAt_of_tendsto hd hh.1
    ((tendsto_tanh_atBot'.pow 3).const_mul (-4/3 : ℝ))
    ((tendsto_tanh_atTop'.pow 3).const_mul (-4/3 : ℝ))
  norm_num at hi
  rw [neg_div, ← hi]
  exact hh.2

-- Strict Lyapunov function on the whole plane.
private def L (ε q p : ℝ) := (1-ε)*p - p^3/3 + p*(q-p^2)^2

private def W (ε q p : ℝ) :=
  (1-ε-p^2)^2 + (1-ε+3*p^2)*(q-p^2)^2

private theorem growth {ε t : ℝ} {q p : ℝ → ℝ} (h : OrbitAt ε q p t) :
    HasDerivAt (fun x => L ε (q x) (p x)) (W ε (q t) (p t)) t := by
  obtain ⟨hq,hp⟩ := h
  rw [fieldQ] at hq
  rw [fieldP] at hp
  have hw : HasDerivAt (fun x => q x - p x ^ 2) (2*p t*(q t-p t^2)) t := by
    convert hq.sub (hp.pow 2) using 1 <;> try rfl
    norm_num
  convert ((hp.const_mul (1-ε)).sub ((hp.pow 3).div_const 3)).add
    (hp.mul (hw.pow 2)) using 1 <;> try rfl
  norm_num [W]
  ring

private theorem fixedOnRay (f : ℝ → ℝ) (hc : ContinuousOn f (Ici 0))
    (hd : ∀ s > 0, HasDerivAt f 0 s) (t : ℝ) (ht : 0 ≤ t) : f t = f 0 := by
  rcases ht.eq_or_lt with he | hl
  · rw [he]
  obtain ⟨c,_,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hl
    (hc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1)
  exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr hl).ne').mp hh).symm)

private theorem noReturn (ε : ℝ) (he : |ε| < 1) (q p : ℝ → ℝ)
    (h : ∀ t ≥ 0, OrbitAt ε q p t) (hr : Recurrent q p) :
    ∀ t ≥ 0, q t = q 0 ∧ p t = p 0 := by
  have ha : 0 < 1-ε := sub_pos.mpr (abs_lt.mp he).2
  let l := fun t => L ε (q t) (p t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt l (W ε (q t) (p t)) t :=
    growth (h t ht)
  have hm : MonotoneOn l (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hd t (interior_subset ht)).deriv, W]
    positivity
  obtain ⟨u,hu,hq,hp⟩ := hr
  have hl : Tendsto (l ∘ u) atTop (𝓝 (l 0)) :=
    ((hp.const_mul (1-ε)).sub ((hp.pow 3).div_const 3)).add
      (hp.mul ((hq.sub (hp.pow 2)).pow 2))
  have heq (t : ℝ) (ht : 0 ≤ t) : l t = l 0 := by
    refine le_antisymm (ge_of_tendsto hl ?_) (hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht)
    filter_upwards [hu.eventually (eventually_ge_atTop t)] with i hi
    exact hm ht (ht.trans hi) hi
  have rest (t : ℝ) (ht : 0 < t) : HasDerivAt q 0 t ∧ HasDerivAt p 0 t := by
    have hz : HasDerivAt l 0 t := by
      refine (hasDerivAt_const t (l 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact heq x (le_of_lt hx)
    have hw := (hd t ht.le).unique hz
    unfold W at hw
    have ha' : 0 < 1-ε+3*p t^2 := by positivity
    obtain ⟨hv,hf⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg ha'.le (sq_nonneg _))).mp hw
    have hv' := sq_eq_zero_iff.mp hv
    have hf' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_left ha'.ne')
    have hor := h t ht.le
    simpa [OrbitAt, fieldP, fieldQ, hv', hf'] using hor
  intro t ht
  exact ⟨fixedOnRay q (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (rest x hx).1) t ht,
    fixedOnRay p (fun x hx => (h x hx).2.continuousAt.continuousWithinAt)
    (fun x hx => (rest x hx).2) t ht⟩

end
end ShiftZero

open ShiftZero

theorem OMA.solution : type_of% @OMA.S_mo_177134.main := by
  exact ⟨orbit, inj, tendsto_tanh_atBot', tendsto_tanh_atTop', mixedInt,
    by simp [M, mixed, bracketEq], shiftDeriv, noReturn⟩
