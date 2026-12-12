import OMAStatements.S_mo_263479

open OMA.S_mo_263479 MeasureTheory
open scoped ENNReal ComplexConjugate

namespace SmoothingBound

variable {M : Type*} [MeasurableSpace M] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure M}
  {v : ℕ → Lp ℂ p μ}

private lemma contraction {F : StrongDual ℂ (Lp ℂ p μ)} (h : ‖F‖ ≤ 1)
    (x : Lp ℂ p μ) : ‖F x‖ ≤ ‖x‖ :=
  (F.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h)

private lemma zeroTest (v : ℕ → Lp ℂ p μ) : 0 ∈ tests v :=
  ⟨0, by simp, ∅, by simp⟩

private lemma crude (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    ∀ r ∈ tests v, r ≤ Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
  rintro _ ⟨F, hF, S, rfl⟩
  apply Real.sqrt_le_sqrt
  refine le_trans (Finset.sum_le_sum ?_) (hv.sum_le_tsum S (fun i _ => sq_nonneg _))
  exact fun i _ => pow_le_pow_left₀ (norm_nonneg _) (contraction hF _) 2

private lemma lower {B : ℝ} (hB : B ∈ Bounds v) :
    sSup (tests v) ≤ B := by
  refine csSup_le ⟨0, zeroTest _⟩ ?_
  rintro _ ⟨F, hF, S, rfl⟩
  let a : ℕ → ℂ := fun i => if i ∈ S then conj (F (v i)) else 0
  let Q := ∑ i ∈ S, ‖F (v i)‖ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hz : ∀ i ∉ S, ‖a i‖ ^ 2 = 0 := by
    intro i hi
    simp [a, hi]
  have hp : (∑' i, ‖a i‖ ^ 2) = Q := by
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, hi]
  have he : F (∑' i, a i • v i) = (Q : ℂ) := by
    rw [tsum_eq_sum (s := S) (fun i hi => by simp [a, hi]), map_sum]
    unfold Q
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, hi, Complex.conj_mul']
  have hm := (contraction hF _).trans (hB.2 a (summable_of_ne_finset_zero hz)).2
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hQ, hp] at hm
  change Real.sqrt Q ≤ B
  by_cases h : 0 < Real.sqrt Q
  · apply le_of_mul_le_mul_right _ h
    rwa [Real.mul_self_sqrt hQ]
  · exact (le_of_not_gt h).trans hB.1

private lemma upper (hv : Summable (fun i => ‖v i‖ ^ 2)) :
    sSup (tests v) ∈ Bounds v := by
  have hb : BddAbove (tests v) := ⟨_, crude hv⟩
  refine ⟨le_csSup hb (zeroTest v), ?_⟩
  intro a ha
  have hsum : Summable (fun i => a i • v i) := by
    refine (ha.add hv).of_norm_bounded ?_
    intro i
    rw [norm_smul]
    nlinarith [sq_nonneg (‖a i‖ - ‖v i‖), sq_nonneg ‖a i‖, sq_nonneg ‖v i‖]
  refine ⟨hsum, ?_⟩
  apply le_of_tendsto' hsum.hasSum.norm
  intro S
  obtain ⟨F, hF, he⟩ := exists_dual_vector'' ℂ (∑ i ∈ S, a i • v i)
  change ‖∑ i ∈ S, a i • v i‖ ≤ _
  calc
    _ = ‖F (∑ i ∈ S, a i • v i)‖ := by
      rw [he, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ∑ i ∈ S, ‖F (v i)‖ * ‖a i‖ := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [map_smul, norm_smul, mul_comm]
    _ ≤ Real.sqrt (∑ i ∈ S, ‖F (v i)‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖a i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S (fun i => ‖F (v i)‖) (fun i => ‖a i‖)
    _ ≤ _ := mul_le_mul (le_csSup hb ⟨F, hF, S, rfl⟩)
      (Real.sqrt_le_sqrt (ha.sum_le_tsum S (fun i _ => sq_nonneg _)))
      (Real.sqrt_nonneg _) (le_csSup hb (zeroTest v))

end SmoothingBound

open SmoothingBound

theorem OMA.solution : type_of% @OMA.S_mo_263479.main := by
  intro M inst μ fin s p hp hs hp2 lam hlam K hK n
  exact ⟨⟨upper (hK n), fun _ h => lower h⟩, csSup_le ⟨_, zeroTest _⟩ (crude (hK n))⟩
