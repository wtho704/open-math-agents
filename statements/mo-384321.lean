import Mathlib

/-!
# Corners of the space of Sobolev maps between intervals

Source: Somnath Basu, MathOverflow 384321 (CC BY-SA)
https://mathoverflow.net/questions/384321
Credit: @wtho704

Can the usual embedded Banach manifold with finite corners model work
in general? The question specifically asks about the case M=N with
boundary. Even M=N=[0,1] obstructs such a model. For all 1 ≤ p ≤ ∞
use the absolutely continuous representatives, specified by an initial
value and an Lp derivative. The inclusion into C([0,1],ℝ) is continuous
linear on the ambient real-valued Sobolev space by the integral formula.

A finite corner parametrization at the constant zero map would extend
differentiably at the origin of its model space E, with injective
derivative even after this inclusion. Near zero the part cut out by
the finitely many linear inequalities L y ≥ 0 must take values in the
mapping space. We show that L itself must be injective, forcing E to
have dimension at most m. This rules out every infinite-dimensional
model of this kind. It concerns differentiable embedded models, leaving
open abstract changes of topology or smooth structure.

In the natural convex model one really does have infinitely many
inequalities. Even on arbitrarily small smooth maps, any finite list
of evaluations misses a violation at any prescribed other point.
-/

namespace OMA.S_mo_384321

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

def InW (p : ℝ≥0∞) (u : C(unitInterval, ℝ)) : Prop :=
  ∃ g : ℝ → ℝ, MemLp g p (volume.restrict (Icc 0 1)) ∧
    ∀ x : unitInterval, u x = u 0 + ∫ t in (0 : ℝ)..x.val, g t

def Maps (p : ℝ≥0∞) (u : C(unitInterval, ℝ)) : Prop :=
  InW p u ∧ ∀ x, u x ∈ Icc (0 : ℝ) 1

def CornerTest (p : ℝ≥0∞) : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (L : E →L[ℝ] (Fin m → ℝ)) (F : E → C(unitInterval, ℝ))
    (A : E →L[ℝ] C(unitInterval, ℝ)), F 0 = 0 → HasFDerivAt F A 0 →
    Function.Injective A → (∀ᶠ y in 𝓝 (0 : E), 0 ≤ L y → Maps p (F y)) →
    Function.Injective L

def Missed (p : ℝ≥0∞) : Prop :=
  ∀ D : Finset unitInterval, ∀ x : unitInterval, x ∉ D →
  ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |f t| < ε ∧ |deriv f t| < ε) ∧
    ∃ u : C(unitInterval, ℝ), (∀ t, u t = f t) ∧ InW p u ∧
      (∀ t ∈ D, u t ∈ Icc (0 : ℝ) 1) ∧ u x < 0

theorem main : ∀ p : ℝ≥0∞, 1 ≤ p → CornerTest p ∧ Missed p := by
  sorry

end OMA.S_mo_384321
