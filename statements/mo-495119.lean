import Mathlib

/-!
# A touching limit of connected mean-convex tori

Source: JMK, MathOverflow 495119 (CC BY-SA)
https://mathoverflow.net/questions/495119
Credit: @wtho704

We test the proposed multiplicity-one graphical conclusion in the stated
generality of a fixed Riemannian ambient manifold. This counterexample
concerns that question. The more restrictive Euclidean sphere case mentioned
at the end of the post is separate.

Take the flat quotient of ℝ × ℂ by (t,z) ↦ (t+π,-z), with global coordinates
(e^(2it), e^(it) z) in S¹ × ℂ. These identify the quotient smoothly with the
product, endowed with the quotient metric. In the coordinates (e^(iβ),w)
it is dβ²/4 + |dw - i w dβ/2|². Over the line take the two unit cylinders
with axes through ±c. The deck transformation exchanges them. One cylinder
parametrized for 0 ≤ t ≤ 2π thus gives the entire quotient torus.

The lifts have the form (t,profile c θ). The first tangent is the constant
unit axial vector. The profile identities below give unit angular speed
and acceleration equal to the negative outward unit normal. Hence the
principal curvatures are 0 and 1, the mean curvature is constant in either
positive normalization, and the area form is dt dθ. The normal in global
coordinates has zero base component and complex component s u. Testing
the resulting oriented measures against continuous functions includes all
unoriented varifold tests by forgetting the sign.

As c decreases to 1 the two sheets become tangent over (1,0) with common
normal line the real axis. In every neighborhood there are distinct points
on the same normal coordinate line. The limiting support thus fails even
the single graph test over its forced tangent plane. The full parameter
torus is the support of the area measure, so its compact image is the
support of the pushforward.
-/

namespace OMA.S_mo_495119
open Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

abbrev Ambient := Circle × ℂ
abbrev Torus := Circle × Circle

def tube (c : ℝ) (p : Torus) : Ambient :=
  (p.1 ^ 2, (p.1 : ℂ) * ((c : ℂ) + (p.2 : ℂ)))

def normal (p : Torus) : ℂ := (p.1 : ℂ) * (p.2 : ℂ)

def profile (c t : ℝ) : ℂ := (c : ℂ) + (Circle.exp t : ℂ)

def angles (p : ℝ × ℝ) : Torus := (Circle.exp p.1, Circle.exp p.2)

def box := Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π)

def test (c : ℝ) (f : Ambient × ℂ → ℝ) : ℝ :=
  ∫ p in box, f (tube c (angles p), normal (angles p))
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ))

def tangentCoordinates (x : Ambient) : Circle × ℝ := (x.1, x.2.im)

theorem main :
    (∀ c : ℝ, 1 < c → IsClosedEmbedding (tube c) ∧ IsConnected (range (tube c))) ∧
    (∀ c t : ℝ,
      HasDerivAt (profile c) ((Circle.exp t : ℂ) * Complex.I) t ∧
      ‖deriv (profile c) t‖ = 1 ∧
      HasDerivAt (deriv (profile c)) (-(Circle.exp t : ℂ)) t) ∧
    (∀ p, ‖normal p‖ = 1) ∧
    (∀ c : ℝ, test c (fun _ => 1) = 4 * π ^ 2) ∧
    (∀ f : Ambient × ℂ → ℝ, Continuous f →
      Tendsto (fun c => test c f) (𝓝[>] 1) (𝓝 (test 1 f))) ∧
    ((1, 0) ∈ range (tube 1) ∧
      ∀ U ∈ 𝓝 ((1, 0) : Ambient),
        ∃ x ∈ U ∩ range (tube 1), ∃ y ∈ U ∩ range (tube 1),
          x ≠ y ∧ tangentCoordinates x = tangentCoordinates y) := by
  sorry

end
end OMA.S_mo_495119
