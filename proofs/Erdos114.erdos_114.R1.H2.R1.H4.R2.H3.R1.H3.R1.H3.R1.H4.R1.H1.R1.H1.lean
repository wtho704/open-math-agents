import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/- A rotation by π/n in the source changes the leading coefficient by
   a sign, which we absorb in the target. The interval of integration
   is symmetric, so this rotation preserves the length at every radius. -/
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
namespace Normalization

private lemma chooseRotation (n : ℕ) (hn : 0 < n) (z : ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ (w^n = 1 ∨ w^n = -1) ∧
    ∃ φ ∈ Icc (0:ℝ) (2*Real.pi/n), z*w^2 = (‖z‖:ℂ)*Complex.exp ((φ:ℂ)*I) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico
    (show 0 < 2*Real.pi/(n:ℝ) by positivity) z.arg 0).exists
  rw [zero_add, zsmul_eq_mul] at hk
  let t : ℝ := -(k:ℝ)*Real.pi/n
  let w := Complex.exp ((t:ℂ)*I)
  have h : (w ^ n)^2 = 1 := by
    rw [show w = Complex.exp ((t:ℂ)*I) from rfl, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I (-k) using 2
    dsimp [t]
    push_cast
    field_simp
    <;> ring
  refine ⟨w, Complex.norm_exp_ofReal_mul_I _, sq_eq_one_iff.mp h, _, Set.Ico_subset_Icc_self hk, ?_⟩
  have e : arg z - k * (2 * Real.pi / n) = arg z + (t+t) := by dsimp [t]; ring
  rw [e, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I, Complex.ofReal_add, add_mul, Complex.exp_add, sq]

private lemma symmSegment (b : ℝ) (z : ℂ) :
    -z ∈ Complex.ofReal '' Icc (-b) b ↔ z ∈ Complex.ofReal '' Icc (-b) b := by
  constructor
  · rintro ⟨x, ⟨hx,hy⟩, e⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, by rw [ofReal_neg, e, neg_neg]⟩
  · rintro ⟨x, ⟨hx,hy⟩, rfl⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, ofReal_neg _⟩

private lemma rotateLength (F : ℂ[X]) (w : ℂ) (hw : ‖w‖ = 1)
    (hs : w^F.natDegree = 1 ∨ w^F.natDegree = -1) (b : ℝ) :
    μH[1] ((F.scaleRoots w).eval ⁻¹' (Complex.ofReal '' Icc (-b) b)) =
      μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-b) b)) := by
  have hiso : Isometry (fun z : ℂ => w*z) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hw, one_mul]
  rw [← hiso.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 1))
    (F.eval ⁻¹' (Complex.ofReal '' Icc (-b) b))]
  congr 1
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  ext z
  obtain ⟨x,rfl⟩ : ∃ x, w*x = z := ⟨z/w, mul_div_cancel₀ z hn⟩
  have hi (T : Set ℂ) : w*x ∈ (fun z => w*z) '' T ↔ x ∈ T := by
    constructor
    · rintro ⟨y, hy, e⟩
      exact hiso.injective e ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hi]
  simp only [Set.mem_preimage, Polynomial.scaleRoots_eval_mul]
  rcases hs with h|h
  · rw [h, one_mul]
  · rw [h, neg_one_mul, symmSegment]

end Normalization

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro F hF hdeg htop
  obtain ⟨w, hw, hs, φ, hφ, he⟩ :=
    Normalization.chooseRotation 6 (by decide) (F.coeff 4)
  refine ⟨F.scaleRoots w, (Polynomial.monic_scaleRoots_iff w).mpr hF,
    by rw [natDegree_scaleRoots, hdeg], by simp [htop], ?_, ?_, ?_⟩
  · apply congrArg (limUnder atTop)
    funext R
    rw [Normalization.rotateLength F w hw (by rw [hdeg]; exact hs)]
  · intro j _
    rw [coeff_scaleRoots, norm_mul, norm_pow, hw, one_pow, mul_one]
  · refine ⟨φ, hφ, ?_⟩
    rw [coeff_scaleRoots, hdeg, norm_mul, norm_pow, hw, one_pow, mul_one]
    exact he
