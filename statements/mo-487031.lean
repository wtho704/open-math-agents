import Mathlib

/-!
# Large-time Hessian estimate for the heat kernel

Source: Bedovlat, MathOverflow 487031 (CC BY-SA)
https://mathoverflow.net/questions/487031
Credit: @wtho704

The question permits bounded geometry and seeks subexponential growth
in time and distance. Use the estimate already cited in the question
(Cao, Cheng and Thalmaier, arXiv:2108.13058, Proposition 2.10) just at
one fixed positive time τ, e.g. τ = 1. Bounded geometry gives its
curvature hypotheses and a positive uniform lower bound on the volumes
of balls of radius √τ. Thus it supplies a finite uniform bound B at τ.
We take this fixed-time estimate as input and prove a bound with no
growth at all for t ≥ τ. The cited short-time estimate is unchanged.

Let γ be any complete unit-speed geodesic and set
P t s y = p_t(γ(s), y). Its second derivative in s is the Hessian in
the corresponding unit direction. Bounding all these quadratic forms
bounds the operator norm of the Hessian, hence also the Hilbert-Schmidt
norm up to the square root of the dimension. The theorem works for any
such profile. It needs only twice differentiability and the usual
semigroup identity with transition measure Q h y = p_h(z,y) dvol(z).
We allow total mass at most one. No volume doubling or sign condition
on Ricci curvature is used in the propagation.
-/

namespace OMA.S_mo_487031

open MeasureTheory Set

def Profile {M : Type*} [MeasurableSpace M] (P : ℝ → ℝ → M → ℝ)
    (Q : ℝ → M → Measure M) : Prop :=
  (∀ t : ℝ, 0 < t → ∀ y, Differentiable ℝ (fun s => P t s y) ∧
    Differentiable ℝ (deriv (fun s => P t s y))) ∧
  ∀ h : ℝ, 0 < h → ∀ y, Q h y univ ≤ 1 ∧
    ∀ t : ℝ, 0 < t → ∀ s, Integrable (P t s) (Q h y) ∧
      P (t+h) s y = ∫ z, P t s z ∂Q h y

def HessianBound {M : Type*} (P : ℝ → ℝ → M → ℝ) (t B : ℝ) : Prop :=
  ∀ y s, |deriv (deriv (fun u => P t u y)) s| ≤ B

theorem main : ∀ {M : Type*} [MeasurableSpace M] (P : ℝ → ℝ → M → ℝ)
    (Q : ℝ → M → Measure M), Profile P Q → ∀ τ B : ℝ, 0 < τ → 0 ≤ B →
    HessianBound P τ B → ∀ t ≥ τ, HessianBound P t B := by
  sorry

end OMA.S_mo_487031
