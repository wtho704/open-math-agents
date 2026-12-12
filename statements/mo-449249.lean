import Mathlib

/-!
# Well-posedness of a terminal-boundary problem on the quadrant

Source: Fawen90, MathOverflow 449249 (CC BY-SA)
https://mathoverflow.net/questions/449249
Credit: @wtho704

The main question allows any solution concept. Use bounded viscosity
solutions with continuous traces on the faces specified in the problem.
The operator is written in backward time, so a test touching from above
gives a nonnegative value. At final time the sum of indicators is 2 on
the open quadrant. No matching is imposed where the terminal face meets
a lateral face, or along the spatial vertex. Uniqueness is asserted
only where the problem determines values. Symmetry and the bounds are
asked for on the whole closed quadrant, using an extension at omitted
points. The alternative data in the postscript are separate variants.
-/

namespace OMA.S_mo_449249

open Set Filter MeasureTheory
open scoped Topology

abbrev Point := ℝ × ℝ × ℝ

def region (T : ℝ) : Set Point :=
  (Icc 0 T ×ˢ Ioi 0 ×ˢ Ioi 0) ∪
  (Ioo 0 T ×ˢ Ioi 0 ×ˢ {0}) ∪ (Ioo 0 T ×ˢ {0} ×ˢ Ioi 0)

noncomputable def datum (T t x : ℝ) : ℝ :=
  ∫ s in Ioi (T - t),
    x * Real.exp (-((x + s) ^ 2) / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3)

noncomputable def hjb (φ : Point → ℝ) (z : Point) : ℝ :=
  let d := fderiv ℝ φ z
  let h := fderiv ℝ (fderiv ℝ φ) z
  let X : Point := (0, 1, 0)
  let Y : Point := (0, 0, 1)
  d (1, 0, 0) + max (d X) (d Y) + (h X X + h Y Y) / 2

def Solution (T : ℝ) (v : Point → ℝ) : Prop :=
  ContinuousOn v (region T) ∧ (∃ C : ℝ, ∀ z ∈ region T, |v z| ≤ C) ∧
  (∀ x y : ℝ, 0 < x → 0 < y → v (T, x, y) = 2) ∧
  (∀ t ∈ Ioo 0 T, ∀ x : ℝ, 0 < x →
    v (t, x, 0) = datum T t x ∧ v (t, 0, x) = datum T t x) ∧
  ∀ z ∈ Ioo 0 T ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    ∀ φ : Point → ℝ, ContDiffAt ℝ 2 φ z → v z = φ z →
      ((∀ᶠ q in 𝓝 z, v q ≤ φ q) → 0 ≤ hjb φ z) ∧
      ((∀ᶠ q in 𝓝 z, φ q ≤ v q) → hjb φ z ≤ 0)

theorem main : ∀ T : ℝ, 0 < T → ∃ v : Point → ℝ, Solution T v ∧
    (∀ t ∈ Icc 0 T, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      v (t, x, y) = v (t, y, x) ∧ v (t, x, y) ∈ Icc 0 2) ∧
    (∀ w, Solution T w → EqOn v w (region T)) := by
  sorry

end OMA.S_mo_449249
