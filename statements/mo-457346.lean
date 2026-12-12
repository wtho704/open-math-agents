import Mathlib

/-!
# Interior regularity for a countable Bellman equation

Source: mnmn1993, MathOverflow 457346 (CC BY-SA)
https://mathoverflow.net/questions/457346
Credit: @wtho704

The question leaves the coefficient regularity unspecified. Is it enough
that each coefficient be smooth, with common bounds on the coefficients
and uniform ellipticity? We give a counterexample to that reading. The
distinction is between individual smoothness and regularity uniform over
the control set. The question under a uniform Hölder condition is separate.

Use the unit ball in dimension one, constant diffusion 1, controls ℕ and
stationary data. The equation is
  u_t + sup_n (u_xx + b_n(x) u_x) = f(x).
Take u(x,t) = w(x) on the cylinder, with its trace as the parabolic
boundary data. We require w to be Lipschitz even on the whole closed
ball, so both choices of time boundary work. All times are equivalent
for the local tests below.

Jet uses the parabolic superjet for sign +1 and subjet for sign -1,
with increments h in space and k in time. The sign convention is for
the displayed plus sign in front of the second derivative. At the only
jump of the optimized drift we require the inequalities even for every
limiting drift between 0 and 1. The conclusion excludes a simultaneous
upper and lower jet at an interior point, hence even a second order
parabolic Taylor expansion there, which C^{2,1} regularity would give.
-/

namespace OMA.S_mo_457346

open Set
open scoped ContDiff

def Lip (g : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
    |g x - g y| ≤ L * |x - y|

def Jet (w : ℝ → ℝ) (x σ q p z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h k : ℝ, |h| < δ → |k| < δ →
    σ * (w (x + h) - w x - q * k - p * h - z / 2 * h ^ 2) ≤ ε * (h ^ 2 + |k|)

def Solves (b : ℕ → ℝ → ℝ) (f w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    ∀ q p z : ℝ, Jet w x σ q p z →
    0 ≤ σ * (q + sSup (range (fun n => z + b n x * p)) - f x) ∧
    (x = 0 → ∀ c ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (q + z + c * p - f x))

theorem main : ∃ (b : ℕ → ℝ → ℝ) (f w : ℝ → ℝ),
    (∀ n, ContDiff ℝ ∞ (b n) ∧ ∀ x, b n x ∈ Icc (0 : ℝ) 1) ∧
    Lip f ∧ Lip w ∧ Solves b f w ∧
    ¬ ∃ q p z : ℝ, Jet w 0 1 q p z ∧ Jet w 0 (-1) q p z := by
  sorry

end OMA.S_mo_457346
