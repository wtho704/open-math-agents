import OMAStatements.S_mo_470186

open OMA.S_mo_470186 MeasureTheory
open scoped ComplexConjugate

namespace SpectralDecay

variable {ι X : Type} {r m : ℕ} {C : ℝ} {l : ι → ℝ} {u : ι → X → Fin r → ℂ}

private theorem wp (l : ι → ℝ) (i : ι) : 0 < w l i :=
  add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)

-- Squared norm of the evaluation functional restricted to finitely many modes.
private theorem diagonal (hC : 0 ≤ C) (he : EvalBound l u m C) (s : Finset ι) (x : X) (j : Fin r) :
    ∑ i ∈ s, ((w l i ^ m) ^ 2)⁻¹ * ‖u i x j‖ ^ 2 ≤ C := by
  let p := fun i => w l i ^ m
  let z := fun i => u i x j
  let a := fun i => (((p i ^ 2)⁻¹ : ℝ) : ℂ) * conj (z i)
  let R := ∑ i ∈ s, (p i ^ 2)⁻¹ * ‖z i‖ ^ 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hz : (∑ i ∈ s, a i * z i) = (R : ℂ) := by
    simp only [a, mul_assoc, Complex.conj_mul', R, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  have ha : (∑ i ∈ s, (p i * ‖a i‖) ^ 2) = R := by
    apply Finset.sum_congr rfl
    intro i _
    have hp : 0 < p i := pow_pos (wp l i) _
    simp only [a, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg
      (inv_nonneg.mpr (sq_nonneg (p i)))]
    field_simp
  have h := he x j s a
  change ‖∑ i ∈ s, a i * z i‖ ^ 2 ≤ C * ∑ i ∈ s, (p i * ‖a i‖) ^ 2 at h
  rw [hz, Complex.norm_of_nonneg hR, ha, sq] at h
  change R ≤ C
  rcases hR.eq_or_lt with h0 | hp
  · exact h0.symm.le.trans hC
  · exact le_of_mul_le_mul_right h hp

private theorem trace_bound [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hC : 0 ≤ C) (hi : ∀ i j, Integrable (fun x => ‖u i x j‖ ^ 2) μ)
    (hn : ∀ i, ∑ j, (∫ x, ‖u i x j‖ ^ 2 ∂μ) = 1)
    (he : EvalBound l u m C) (s : Finset ι) :
    (∑ i ∈ s, ((w l i ^ m) ^ 2)⁻¹) ≤ (r : ℝ) * (μ.real Set.univ * C) := by
  let a := fun i => ((w l i ^ m) ^ 2)⁻¹
  have hstep (j : Fin r) : (∑ i ∈ s, a i * ∫ x, ‖u i x j‖ ^ 2 ∂μ) ≤ μ.real Set.univ * C := by
    have hf (i) (_ : i ∈ s) : Integrable (fun x => a i * ‖u i x j‖ ^ 2) μ :=
      (hi i j).const_mul _
    have hb := integral_mono (integrable_finsetSum s hf) (integrable_const C)
      (fun x => diagonal hC he s x j)
    rw [integral_finsetSum s hf, integral_const, smul_eq_mul] at hb
    simpa only [integral_const_mul] using hb
  calc
    _ = ∑ i ∈ s, ∑ j, a i * (∫ x, ‖u i x j‖ ^ 2 ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hn i, mul_one]
    _ = ∑ j, ∑ i ∈ s, a i * (∫ x, ‖u i x j‖ ^ 2 ∂μ) := Finset.sum_comm
    _ ≤ ∑ _j : Fin r, μ.real Set.univ * C := Finset.sum_le_sum (fun j _ => hstep j)
    _ = _ := by simp

private theorem absolute {b : ι → ℝ}
    (hs : Summable (fun i => ((w l i ^ m) ^ 2)⁻¹)) (hb : Rapid l b) (k : ℕ) :
    Summable (fun i => w l i ^ k * |b i|) := by
  obtain ⟨B, _, hB⟩ := hb (k + m * 2)
  refine (hs.mul_left B).of_nonneg_of_le (fun i => mul_nonneg
    (pow_nonneg (wp l i).le _) (abs_nonneg _)) ?_
  intro i
  have hw := wp l i
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h := hB i
  rw [pow_add, pow_mul] at h
  exact (le_of_eq (by ring : w l i ^ k * |b i| * (w l i ^ m) ^ 2 =
    w l i ^ k * (w l i ^ m) ^ 2 * |b i|)).trans h

private theorem all_squares {b : ι → ℝ}
    (hs : Summable (fun i => ((w l i ^ m) ^ 2)⁻¹)) (hb : Rapid l b) : GraphFinite l b := by
  intro j
  obtain ⟨B, _, hB⟩ := hb j
  refine ((absolute hs hb j).mul_left B).of_nonneg_of_le (fun _ => sq_nonneg _) ?_
  intro i
  have h : |l i| ^ j * |b i| ≤ w l i ^ j * |b i| :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_left zero_le_one) _) (abs_nonneg _)
  have hx := wp l i
  rw [sq]
  exact mul_le_mul (h.trans (hB i)) h (by positivity) (le_trans (by positivity) (hB i))

private theorem back {b : ι → ℝ} (hg : GraphFinite l b) : Rapid l b := by
  let A := fun j : ℕ => Real.sqrt (∑' i, (|l i| ^ j * |b i|) ^ 2)
  have ha (j : ℕ) : 0 ≤ A j := Real.sqrt_nonneg _
  have hl (j : ℕ) (i : ι) : |l i| ^ j * |b i| ≤ A j :=
    Real.le_sqrt_of_sq_le ((hg j).le_tsum i fun _ _ => sq_nonneg _)
  intro k
  refine ⟨2 ^ k * (A 0 + A k), mul_nonneg (by positivity) (add_nonneg (ha 0) (ha k)), ?_⟩
  intro i
  rcases le_total |l i| 1 with hi | hi
  · have h : w l i ≤ 2 := by unfold w; linarith
    have h0 : |b i| ≤ A 0 := by simpa only [pow_zero, one_mul] using hl 0 i
    exact mul_le_mul (pow_le_pow_left₀ (wp l i).le h _)
      (h0.trans (le_add_of_nonneg_right (ha k))) (abs_nonneg _) (by positivity)
  · have h : w l i ≤ 2 * |l i| := by unfold w; linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wp l i).le h k)
      (abs_nonneg (b i))).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hl k i).trans (le_add_of_nonneg_left (ha 0)))
      (by positivity)

end SpectralDecay
open SpectralDecay

theorem OMA.solution : type_of% @OMA.S_mo_470186.main := by
  intro ι X _ μ _ r m C l u hC hi hn he
  have hp : 0 ≤ fun i => ((w l i ^ m) ^ 2)⁻¹ := fun _ => inv_nonneg.mpr (sq_nonneg _)
  have ht := trace_bound hC hi hn he
  have hs := summable_of_sum_le hp ht
  exact ⟨hs, Real.tsum_le_of_sum_le hp ht, fun _ => ⟨⟨all_squares hs, back⟩, absolute hs⟩⟩
