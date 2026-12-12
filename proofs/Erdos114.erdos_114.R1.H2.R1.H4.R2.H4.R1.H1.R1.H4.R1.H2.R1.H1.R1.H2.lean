import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/- The short-arc estimate in Zhang, arXiv:2611.12830, §3.6.
   We use the Gram determinant in the plane to avoid choosing arguments. -/
namespace ShortArc

private def dot (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

private lemma unit {z : ℂ} (h : ‖z‖ = 1) : dot z z = 1 := by
  change Complex.normSq z = 1
  rw [Complex.normSq_eq_norm_sq, h, one_pow]

private lemma dist {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖v - w‖ ^ 2 = 2 - 2 * dot v w := by
  have a := unit hv
  have b := unit hw
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  unfold dot at *
  linear_combination a + b

private lemma gram {v w z : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) :
    (‖z-v‖ ^ 2 + ‖z-w‖ ^ 2 - ‖v-w‖ ^ 2) ^ 2 =
      ‖z-v‖ ^ 2 * ‖z-w‖ ^ 2 * (4 - ‖v-w‖ ^ 2) := by
  have h : dot v v * dot w w * dot z z + 2 * dot z v * dot z w * dot v w -
      dot v v * dot z w ^ 2 - dot w w * dot z v ^ 2 - dot z z * dot v w ^ 2 = 0 := by
    unfold dot
    ring
  rw [unit hv, unit hw, unit hz] at h
  rw [dist hz hv, dist hz hw, dist hv hw]
  linear_combination -4 * h

private lemma chords {x y d : ℝ} (hx : x ≤ d) (hy : y ≤ d) (hd : d < 3)
    (h : (x + y - d)^2 = x * y * (4 - d)) : x + y ≤ d := by
  by_contra! hlt
  have hp : 0 < x + y - d := sub_pos.mpr hlt
  have h1 : (x + y - d)^2 ≤ x*y := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hp.le (by linarith)
  have hp' : 0 < x*y := lt_of_lt_of_le (pow_pos hp 2) h1
  exact (not_lt.mpr h1) (h.symm ▸ lt_mul_of_one_lt_right hp' (by linarith : (1:ℝ) < 4-d))

end ShortArc

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro n hn q _ hq hu δ hδ hmax
  let V := q.eval '' {z | q.derivative.IsRoot z}
  change δ = Metric.diam V / 2 at hδ
  have hfin : V.Finite :=
    (Polynomial.finite_setOfPred_isRoot (Polynomial.derivative_ne_zero.mpr
      (show q.natDegree ≠ 0 by omega))).image q.eval
  have hunit : ∀ z ∈ V, ‖z‖ = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hu _ hz
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg Metric.diam_nonneg (by norm_num)
  by_cases hv0 : V.Nonempty
  · obtain ⟨⟨v,w⟩, ⟨hv,hw⟩, hm⟩ := (hfin.isCompact.prod hfin.isCompact).exists_isMaxOn
      (hv0.prod hv0) (continuous_fst.dist continuous_snd).continuousOn
    have hvw : ‖v-w‖ = 2 * δ := by
      rw [← dist_eq_norm, hδ, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact le_antisymm (Metric.dist_le_diam_of_mem hfin.isBounded hv hw)
        (Metric.diam_le_of_forall_dist_le dist_nonneg (fun x hx y hy => hm (show (x,y) ∈ V ×ˢ V from ⟨hx,hy⟩)))
    refine ⟨(v+w)/2, ?_, ?_⟩
    · have hp := parallelogram_law_with_norm ℝ v w
      rw [hunit v hv, hunit w hw, hvw] at hp
      rw [norm_div, Complex.norm_two]
      linarith
    intro a ha
    let z := q.eval a
    have hz : z ∈ V := ⟨a,ha,rfl⟩
    have hle (b : ℂ) (hb : b ∈ V) : ‖z-b‖ ≤ 2 * δ := by
      rw [← dist_eq_norm, hδ, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact Metric.dist_le_diam_of_mem hfin.isBounded hz hb
    have hzv := hle v hv
    have hzw := hle w hw
    change ‖z-(v+w)/2‖ ≤ δ
    have hbound : ‖v-w‖ ^ 2 < 3 := by
      rw [hvw]
      nlinarith
    have hl := ShortArc.chords (d := ‖v-w‖^2) (x := ‖z-v‖^2) (y := ‖z-w‖^2)
      (pow_le_pow_left₀ (norm_nonneg _) (hzv.trans_eq hvw.symm) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hzw.trans_eq hvw.symm) 2)
      hbound (ShortArc.gram (hunit v hv) (hunit w hw) (hunit z hz))
    rw [hvw] at hl
    have hp := parallelogram_law_with_norm ℝ (z - w) (z - v)
    rw [show z - w - (z - v) = v - w by ring, hvw] at hp
    rw [show z - (v+w)/2 = (z - w + (z-v))/2 by ring, norm_div, Complex.norm_two]
    nlinarith [norm_nonneg (z - w + (z - v))]
  · rw [Set.not_nonempty_iff_eq_empty.mp hv0, Metric.diam_empty] at hδ
    exact ⟨1, by simp [hδ], fun a ha => (hv0 ⟨q.eval a,a,ha,rfl⟩).elim⟩
