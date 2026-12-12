import OMAStatements.S_mo_286972

open OMA.S_mo_286972 MeasureTheory

namespace JointBrackets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem polar {B : Form E} (hs : ∀ x y, B x y = B y x) (x y : E) :
    (B (x+y) (x+y) - B x x - B y y) / 2 = B x y := by
  simp only [map_add, add_apply]
  rw [hs y x]
  ring

private theorem control {B : Form E} (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) (x y : E) : ‖B x y‖ ≤ B x x + B y y := by
  have h₁ := hp (x+y)
  have h₂ := hp (x-y)
  simp only [map_add, add_apply, map_sub, sub_apply, hs y x] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hp x, hp y]

variable {U H V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure ℝ} {Φ : ℝ → U →L[ℝ] H} {Q : ℝ → Form (U × V)} {P : Form (H × V)}

private theorem cross_block (hj : Joint μ Φ Q P) (h : H) (v : V) :
    Integrable (density Φ Q h v) μ ∧ P (h,0) (0,v) = ∫ s, density Φ Q h v s ∂μ := by
  let x : H × V := (h,0)
  let y : H × V := (0,v)
  let D := fun z : H × V => fun s => Q s (pull Φ s z) (pull Φ s z)
  have hplus (s : ℝ) : pull Φ s (x+y) = pull Φ s x + pull Φ s y := by
    simp [pull]
  have he : (fun s => (D (x+y) s - D x s - D y s) / 2) =ᵐ[μ] density Φ Q h v := by
    filter_upwards [hj.1] with s hs
    dsimp only [D]
    rw [hplus, polar hs.1]
    simp [x, y, pull, density]
  have hi (z) : Integrable (D z) μ := (hj.2.2 z).1
  have hd (z) : (∫ s, D z s ∂μ) = P z z := (hj.2.2 z).2.symm
  refine ⟨((((hi (x+y)).sub (hi x)).sub (hi y)).div_const 2).congr he, ?_⟩
  have hint : Integrable (fun s => D (x+y) s - D x s) μ := (hi (x+y)).sub (hi x)
  rw [← integral_congr_ae he, integral_div, integral_sub hint (hi y),
    integral_sub (hi (x+y)) (hi x), hd, hd, hd]
  exact (polar hj.2.1 x y).symm

end JointBrackets
open JointBrackets

theorem OMA.solution : type_of% @OMA.S_mo_286972.main := by
  constructor
  · intro U H V _ _ _ _ _ _ _ _ _ μ Φ Q P hj
    exact cross_block hj
  · intro U H _ _ _ _ _ _ μ Φ Q P hj ι _ e hx hy
    let F := fun i => density Φ Q (e i) (e i)
    have hi (i) : Integrable (F i) μ := (cross_block hj (e i) (e i)).1
    have hs : Summable (fun i => ∫ s, ‖F i s‖ ∂μ) := by
      refine (hx.add hy).of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) ?_
      intro i
      let x : H × H := (e i,0)
      let y : H × H := (0,e i)
      change (∫ s, ‖F i s‖ ∂μ) ≤ P x x + P y y
      rw [(hj.2.2 x).2, (hj.2.2 y).2, ← integral_add (hj.2.2 x).1 (hj.2.2 y).1]
      refine integral_mono_ae (hi i).norm ((hj.2.2 x).1.add (hj.2.2 y).1) ?_
      filter_upwards [hj.1] with s hp
      simpa [F, density, x, y, pull] using control hp.1 hp.2 (pull Φ s x) (pull Φ s y)
    refine ⟨hs, ?_⟩
    have he : (fun i => P (e i,0) (0,e i)) = fun i => ∫ s, F i s ∂μ :=
      funext fun i => (cross_block hj (e i) (e i)).2
    rw [he]
    exact hasSum_integral_of_summable_integral_norm hi hs
