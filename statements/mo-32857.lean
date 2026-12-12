import Mathlib

/-!
# Lipschitz orthonormal frames on Euclidean submanifolds

Source: Hari Narayanan, MathOverflow 32857 (CC BY-SA)
https://mathoverflow.net/questions/32857
Credit: @wtho704

The question in its generality has a negative answer, already for
d = 2, n = 3, volume 2 and tube radius 1. We take the frame to be
normal as clarified in answer 32898. The post imposes no closedness
or connectedness hypothesis. The separate discussion of closed curves
does not enter this assertion. We use a non-self-intersecting normal
tube, with no extra assumption of globally attained nearest points.

We give the counterexample in coordinates. D is open in ℝ², X is
the parametrization and N is a global unit normal. At each parameter
the full normal coordinate map (b,t) ↦ X(b) + t N(b) is locally an
orthogonal linear coordinate change. Thus the surface is smooth with
trivial normal bundle, its area is exactly planar Lebesgue measure of
D, and injection of the tube gives an open embedded tube with smooth
inverse (also on restricting to the zero section). The coordinates
use real products with explicit squared Euclidean norms.

In codimension one a normal orthonormal frame is just a choice of
one of the two signs at each point. We allow all such choices.
-/

namespace OMA.S_mo_32857

open MeasureTheory Set Filter Topology

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ

def sq (v : Space) : ℝ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def RigidCharts (D : Set Plane) (X N : Plane → Space) : Prop :=
  ∀ a ∈ D, ∃ Q : Space ≃ₗ[ℝ] Space, (∀ v, sq (Q v) = sq v) ∧
    ∀ᶠ b in 𝓝 a, ∀ t : ℝ, X b + t • N b = Q (b.1, b.2, t)

def Tube (D : Set Plane) (X N : Plane → Space) (r : ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ s t : ℝ, |s| < r → |t| < r →
    X a + s • N a = X b + t • N b → a = b ∧ s = t

def Frame (D : Set Plane) (X N : Plane → Space) (L : ℝ) : Prop :=
  ∃ w : Plane → Space, (∀ a ∈ D, w a = N a ∨ w a = -N a) ∧
    ∀ a ∈ D, ∀ b ∈ D, sq (w a - w b) ≤ L ^ 2 * sq (X a - X b)

theorem main : ∃ (D : Set Plane) (X N : Plane → Space), IsOpen D ∧ volume D = 2 ∧
    RigidCharts D X N ∧ Tube D X N 1 ∧ ∀ L : ℝ, 0 ≤ L → ¬ Frame D X N L := by
  sorry

end OMA.S_mo_32857
