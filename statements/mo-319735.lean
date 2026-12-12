import Mathlib

/-!
# Parabolic regularity for the 2D Navier–Stokes equations in a bounded domain

Source: Khoa Le, MathOverflow question 319735 (CC BY-SA)
https://mathoverflow.net/questions/319735
Credit: @wtho704

We ask whether the displayed heat-type a priori estimate holds for
the unknown of the vorticity equation, i.e. ω in place of the scalar
heat unknown. Read the repeated t subscript as L^q in time and space,
and the initial datum in spatial L^q (equivalently extend it constantly
in time for fixed T). The constant may depend on the domain, q and T.

The question leaves the boundary conditions open. We use homogeneous
slip conditions with zero vorticity and no normal flow. The velocity is
(∂y ψ, -∂x ψ), so ω = -Δψ, and the stream function vanishes on the
boundary. We ask for the estimate on smooth solutions up to the boundary.
-/

namespace OMA.S_mo_319735

open MeasureTheory Set
open scoped ContDiff

abbrev Point := ℝ × ℝ
abbrev Scalar := ℝ → Point → ℝ

noncomputable def dx (v : Scalar) (t : ℝ) (z : Point) :=
  deriv (fun s => v t (s, z.2)) z.1

noncomputable def dy (v : Scalar) (t : ℝ) (z : Point) :=
  deriv (fun s => v t (z.1, s)) z.2

noncomputable def dt (v : Scalar) (t : ℝ) (z : Point) :=
  deriv (fun s => v s z) t

noncomputable def lap (v : Scalar) (t : ℝ) (z : Point) :=
  dx (dx v) t z + dy (dy v) t z

def Solves (Ω : Set Point) (T : ℝ) (ψ vort f : Scalar) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc 0 T ×ˢ closure Ω) ∧
  ContDiffOn ℝ ∞ (Function.uncurry vort) (Icc 0 T ×ˢ closure Ω) ∧
  ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ closure Ω) ∧
  (∀ t ∈ Icc 0 T, ∀ z ∈ frontier Ω, ψ t z = 0 ∧ vort t z = 0) ∧
  ∀ t ∈ Ioo 0 T, ∀ z ∈ Ω, vort t z = -lap ψ t z ∧
    dt vort t z - lap vort t z + (dy ψ t z * dx vort t z - dx ψ t z * dy vort t z) = f t z

noncomputable def spaceTime (Ω : Set Point) (T q : ℝ) (v : Scalar) : ℝ :=
  (∫ z in Ω, ∫ t in Ioc 0 T, |v t z| ^ q) ^ (1 / q)

noncomputable def initial (Ω : Set Point) (q : ℝ) (v : Scalar) : ℝ :=
  (∫ z in Ω, |v 0 z| ^ q) ^ (1 / q)

theorem main : ∀ (Ω : Set Point), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ T q : ℝ, 0 < T → 1 < q → ∃ C : ℝ, 0 < C ∧
    ∀ ψ vort f : Scalar, Solves Ω T ψ vort f →
      spaceTime Ω T q (dt vort) + spaceTime Ω T q (lap vort) ≤
        C * (spaceTime Ω T q f + initial Ω q vort) := by
  sorry

end OMA.S_mo_319735
