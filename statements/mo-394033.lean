import Mathlib

/-!
# Bounded weak mean curvature without C¹,¹ boundary regularity

Source: Jullienne Franz, MathOverflow 394033 and the author's comments
https://mathoverflow.net/questions/394033 (CC BY-SA)
Credit: @wtho704

We answer the necessity question by a counterexample. Take the domain
above the entire graph z = f(x,y). A graph is C¹ when both partial
derivatives exist and are continuous. It is C¹,¹ locally only if its
gradient is locally Lipschitz. We exhibit failure already along one line.

For a C¹ graph the weak scalar mean curvature (sum convention, up to
orientation) is the distributional divergence of ∇f / √(1 + |∇f|²).
A sufficient condition is uniform Lipschitz continuity of each component
along lines in its own coordinate direction. Indeed the one-dimensional
weak derivative is bounded by that constant, and integration on the other
variable gives the distributional assertion on the plane. The example
satisfies this stronger condition. We also bound each corresponding
pointwise derivative, including at the exceptional point. By symmetry
f_y(x,y) = f_x(y,x), so interchanging the arguments gives the other flux.
-/

namespace OMA.S_mo_394033
open Set
open scoped NNReal

noncomputable section

def flux (p : ℝ → ℝ → ℝ) (x y : ℝ) :=
  p x y / Real.sqrt (1 + (p x y) ^ 2 + (p y x) ^ 2)

theorem main :
    ∃ f p : ℝ → ℝ → ℝ,
      (∀ x y, f x y = f y x) ∧
      (∀ x y, HasDerivAt (fun t => f t y) (p x y) x ∧
        HasDerivAt (f x) (p y x) y) ∧
      Continuous (Function.uncurry p) ∧
      (∀ r L : ℝ, 0 < r → 0 ≤ L →
        ∃ t ∈ Ioo (0 : ℝ) r, L * t < |p 0 t - p 0 0|) ∧
      ∃ K : ℝ≥0, ∀ y : ℝ,
        LipschitzWith K (fun x => flux p x y) ∧
        ∀ x : ℝ, ∃ a : ℝ, HasDerivAt (fun z => flux p z y) a x ∧ |a| ≤ (K : ℝ) := by
  sorry

end
end OMA.S_mo_394033
