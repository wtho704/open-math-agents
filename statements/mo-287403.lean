import Mathlib

/-!
# Differentiable dependence on the data for parabolic equations

Source: Richard Muniz, MathOverflow question 287403 (CC BY-SA)
https://mathoverflow.net/questions/287403
Credit: @wtho704

Use the global coordinate chart of the open unit disk. With the
Ricci-flow convention in the question, R denotes scalar curvature and
Δ is the trace of the covariant Hessian. In two dimensions a bound on
R is equivalent to a bound on sectional curvature. By Hopf-Rinow we
can express completeness by existence of geodesics for all real times.

We work locally in the parameter, on any open interval, with a common
time of existence. We read the question as asking for smooth dependence
of classical solutions, i.e. joint smoothness at positive times. No
growth or uniform boundedness condition on u is specified in the post.
-/

namespace OMA.S_mo_287403

open Set
open scoped ContDiff

abbrev I := Fin 2
abbrev P := EuclideanSpace ℝ I
abbrev MetricField := P → Matrix I I ℝ

def disk : Set P := Metric.ball 0 1

noncomputable def d (i : I) (f : P → ℝ) (x : P) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

noncomputable def Γ (g : MetricField) (k i j : I) (x : P) : ℝ :=
  (1/2) * ∑ l, (g x)⁻¹ k l *
    (d i (fun y => g y j l) x + d j (fun y => g y i l) x - d l (fun y => g y i j) x)

noncomputable def ricci (g : MetricField) (i j : I) (x : P) : ℝ :=
  ∑ k, (d k (Γ g k i j) x - d j (Γ g k i k) x +
    ∑ l, (Γ g k k l x * Γ g l i j x - Γ g k j l x * Γ g l i k x))

noncomputable def R (g : MetricField) (x : P) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * ricci g i j x

noncomputable def lap (g : MetricField) (f : P → ℝ) (x : P) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * (d i (d j f) x - ∑ k, Γ g k i j x * d k f x)

def Complete (g : MetricField) : Prop :=
  ∀ x ∈ disk, ∀ v : P, ∃ γ : ℝ → P,
    ContDiff ℝ ∞ γ ∧ (∀ t, γ t ∈ disk) ∧ γ 0 = x ∧ deriv γ 0 = v ∧
    ∀ t k, deriv (deriv γ) t k +
      (∑ i, ∑ j, Γ g k i j (γ t) * deriv γ t i * deriv γ t j) = 0

def Family (J : Set ℝ) (g : ℝ → MetricField) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun z : ℝ × P => g z.1 z.2 i j) (J ×ˢ disk)) ∧
  ∀ a ∈ J, (∀ x ∈ disk, (g a x).PosDef) ∧ Complete (g a) ∧
    ∃ C : ℝ, ∀ x ∈ disk, |R (g a) x| ≤ C

def Solves (T r : ℝ) (g : MetricField) (u : ℝ → P → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ disk) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (Ioo 0 T ×ˢ disk) ∧
  (∀ x ∈ disk, u 0 x = 0) ∧
  ∀ t ∈ Ioo 0 T, ∀ x ∈ disk, deriv (fun s => u s x) t =
    Real.exp (-u t x) * (lap g (u t) x - R g x) + r

theorem main : ∀ (a b T r : ℝ), a < b → 0 < T →
    ∀ (g : ℝ → MetricField) (u : ℝ → ℝ → P → ℝ),
      Family (Ioo a b) g → (∀ s ∈ Ioo a b, Solves T r (g s) (u s)) →
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × P => u z.1 z.2.1 z.2.2)
        (Ioo a b ×ˢ Ioo 0 T ×ˢ disk) := by
  sorry

end OMA.S_mo_287403
