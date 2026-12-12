import OMAStatements.S_mo_336047

/-!
# A product outside L² on an exponential horn

Write the planar coordinates as x and y. On the open horn of height
exp(-4x) above x > 0, the function exp(x) belongs to every integer-order
intrinsic Sobolev space. Yet its square has infinite squared integral.
We use input orders 1 and 2 and output order 1/2.
-/

namespace SobolevHorn

open OMA.S_mo_336047 MeasureTheory Set Real
open scoped ContDiff

noncomputable section

abbrev P := E 2

def horn : Set P :=
  {p | 0 < p 0 ∧ p 1 ∈ Ioo 0 (exp (-4 * p 0))}

lemma horn_open : IsOpen horn := by
  exact (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).inter
    ((isOpen_lt continuous_const (continuous_apply (1 : Fin 2))).inter
      (isOpen_lt (continuous_apply (1 : Fin 2)) (by fun_prop)))

lemma horn_conn : IsConnected horn := by
  let Φ (q : ℝ × ℝ) : P := ![q.1, q.2 * exp (-4 * q.1)]
  have hc : Continuous Φ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.mul ((continuous_const.mul continuous_fst).rexp)
  have he : horn = Φ '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨hx, hy, h⟩
      have hp := exp_pos (-4 * p 0)
      refine ⟨(p 0, p 1 / exp (-4 * p 0)), ⟨hx, div_pos hy hp, (div_lt_one hp).mpr h⟩, ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact div_mul_cancel₀ _ hp.ne'
    · rintro ⟨⟨x,y⟩, ⟨hx, hy, h⟩, rfl⟩
      exact ⟨hx, mul_pos hy (exp_pos _), mul_lt_of_lt_one_left (exp_pos _) h⟩
  rw [he]
  exact (isConnected_Ioi.prod (isConnected_Ioo zero_lt_one)).image Φ hc.continuousOn

lemma slices (a : ℝ) :
    IntegrableOn (fun p : P => exp (a * p 0)) horn ↔
    IntegrableOn (fun x : ℝ => exp ((a - 4) * x)) (Ioi 0) := by
  let e := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  let g := horn.indicator (fun p : P => exp (a * p 0))
  let F := g ∘ e
  have hm : Measurable F := by
    have hg : Measurable g := Measurable.indicator (by fun_prop) horn_open.measurableSet
    exact hg.comp e.measurable
  have hs (x : ℝ) : (fun y => F (x, y)) =
      if 0 < x then (Ioo 0 (exp (-4*x))).indicator (fun _ => exp (a*x)) else 0 := by
    funext y
    have e0 : e (x,y) 0 = x := rfl
    have e1 : e (x,y) 1 = y := rfl
    simp only [F, Function.comp_apply, g, indicator, horn, mem_ofPred_eq, e0, e1]
    by_cases hx : 0 < x <;> simp [hx, indicator]
  have h1 (x : ℝ) : Integrable (fun y => F (x,y)) := by
    rw [hs]
    split
    · exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
    · exact integrable_zero _ _ _
  have h2 : (fun x => ∫ y, ‖F (x,y)‖) =
      (Ioi (0 : ℝ)).indicator (fun x => exp ((a-4)*x)) := by
    funext x
    refine (congrArg (fun h : ℝ → ℝ => ∫ y, ‖h y‖) (hs x)).trans ?_
    by_cases hx : 0 < x
    · rw [if_pos hx, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      simp_rw [norm_indicator_eq_indicator_norm, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, volume_real_Ioo,
        sub_zero, max_eq_left (exp_pos _).le, smul_eq_mul, ← exp_add]
      congr 1
      ring
    · simp [hx]
  rw [← integrable_indicator_iff horn_open.measurableSet,
    ← ((volume_preserving_finTwoArrow ℝ).symm _).integrable_comp_emb e.measurableEmbedding]
  change Integrable F ((volume : Measure ℝ).prod volume) ↔ _
  rw [integrable_prod_iff hm.aestronglyMeasurable, h2, integrable_indicator_iff measurableSet_Ioi]
  exact and_iff_right (.of_forall h1)

def u (p : P) := exp (p 0)

lemma u_smooth : ContDiff ℝ ∞ u := by unfold u; fun_prop

lemma u_L2 : MemLp u 2 (volume.restrict horn) := by
  rw [memLp_two_iff_integrable_sq u_smooth.continuous.aestronglyMeasurable]
  have h : (fun p => u p ^ 2) = (fun p : P => exp (2 * p 0)) := by
    funext p
    rw [two_mul, exp_add, sq]
    rfl
  rw [h]
  exact (slices 2).mpr (integrableOn_exp_mul_Ioi (by norm_num) _)

lemma square_not_L2 : ¬ MemLp (fun p => u p * u p) 2 (volume.restrict horn) := by
  intro h
  have hi := (memLp_two_iff_integrable_sq h.1).mp h
  have he : (fun p => (u p * u p)^2) = (fun p : P => exp (4 * p 0)) := by
    funext p
    unfold u
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [he] at hi
  have he' := (slices 4).mp hi
  simp only [sub_self, zero_mul, exp_zero] at he'
  have := (integrableOn_const_iff (by finiteness)).mp he'
  simp [Real.volume_Ioi] at this

def D (i : Fin 2) (f : P → ℝ) (p : P) := fderiv ℝ f p (Pi.single i 1)

lemma D_cont {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) : Continuous (D i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

lemma D_weak {f : P → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    Weak horn i f (D i f) := by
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

lemma D_cases {f : P → ℝ} (hf : f = u ∨ f = 0) (i : Fin 2) :
    D i f = u ∨ D i f = 0 := by
  rcases hf with rfl | rfl
  · have hd (p : P) : D i u p = u p * (Pi.single i 1 : P) 0 := by
      unfold D u
      rw [((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p).exp).fderiv]
      rfl
    by_cases hi : (0 : Fin 2) = i
    · left
      subst i
      ext p
      simp [hd]
    · right
      ext p
      simp [hd, Pi.single_eq_of_ne hi]
  · right
    ext p
    simp [D]

lemma all_orders (m : ℕ) (f : P → ℝ) (hf : f = u ∨ f = 0) :
    ∃ A, Bound horn 0 m f A := by
  induction m generalizing f with
  | zero =>
    refine ⟨mass horn f, ?_⟩
    rw [Bound, if_pos rfl]
    exact ⟨hf.elim (fun h => h.symm ▸ u_L2) (fun h => h.symm ▸ MemLp.zero), le_rfl⟩
  | succ m ih =>
    have hs : ContDiff ℝ ∞ f := by
      rcases hf with rfl | rfl
      · exact u_smooth
      · exact contDiff_const
    have hm : MemLp f 2 (volume.restrict horn) := by
      rcases hf with rfl | rfl
      · exact u_L2
      · exact MemLp.zero
    choose B hB using fun i => ih (D i f) (D_cases hf i)
    refine ⟨mass horn f + ∑ i, B i, ?_⟩
    rw [Bound]
    exact ⟨hm, fun i => D i f, B, fun i => ⟨D_weak hs i, hB i⟩, le_rfl⟩

end
end SobolevHorn

open SobolevHorn OMA.S_mo_336047 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336047.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 2 (by decide) horn horn_open horn_conn (1/2) 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A, hA⟩ := all_orders 1 u (Or.inl rfl)
  obtain ⟨B, hB⟩ := all_orders 2 u (Or.inl rfl)
  have hm : H horn 1 u A := by simpa [H] using hA
  have hn : H horn 2 u B := by simpa [H] using hB
  have hout := hC u u A B hm hn
  unfold H at hout
  generalize ⌊(1 / 2 : ℝ)⌋₊ = k at hout
  cases k <;> rw [Bound] at hout <;> exact square_not_L2 hout.1
