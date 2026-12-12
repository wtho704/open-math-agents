import Mathlib

/-!
# Small parabolic energy and weak harmonic map heat flow

Source: Luis Yanka Annalisc, MathOverflow 451013 (CC BY-SA)
https://mathoverflow.net/questions/451013
Credit: @wtho704

The question asks if small energy on one cylinder implies smoothness
on the half cylinder for weak solutions. Take "weak" in the distributional
sense with finite Dirichlet energy. No local energy inequality or domain
stationarity is imposed in the question. We state the negative answer
by asking for a counterexample on the unit ball in ℝ³ with target S².
The sphere equation is ∂ₜu - Δu = |∇u|²u. The time independent witness
has a classical time derivative, so testing in space on each slice suffices.
Its spatial values and weak derivatives use L² extensions (e.g. by zero),
and only their restrictions to Ω enter the equation.

The energy is the time integral of the spatial mean of |∇u|² on the
backward cylinder ending at time 1. It differs from the parabolic scaling
r⁻³ ∫∫ |∇u|² only by the fixed volume factor of the unit ball. This
normalization also agrees up to that factor with the question's elliptic
energy for a constant-in-time flow. A continuous representative must agree
almost everywhere, so changing point values cannot give a counterexample.
-/

namespace OMA.S_mo_451013

open MeasureTheory Metric Set
open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Grad := Fin 3 → E → E

noncomputable def Ω : Set E := ball 0 1

noncomputable def energy (g : Grad) (x : E) : ℝ := ∑ j, ‖g j x‖ ^ 2

def Test (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

noncomputable def dx (φ : E → ℝ) (j : Fin 3) (x : E) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

def Slice (u : E → E) (g : Grad) (v : E → E) : Prop :=
  Integrable (energy g) ∧ MemLp u 2 volume ∧
  (∀ᵐ x ∂volume.restrict Ω, ‖u x‖ = 1) ∧
  (∀ j, MemLp (g j) 2 volume ∧ ∀ φ, Test φ →
    (∫ x in Ω, φ x • g j x) = -(∫ x in Ω, dx φ j x • u x)) ∧
  ∀ φ, Test φ → (∫ x in Ω, φ x • v x) + (∑ j, ∫ x in Ω, dx φ j x • g j x) =
    ∫ x in Ω, (φ x * energy g x) • u x

def Heat (U : ℝ → E → E) (G : ℝ → Grad) : Prop :=
  ∀ t, Slice (U t) (G t) (fun x => deriv (fun s => U s x) t) ∧
    ∀ x, DifferentiableAt ℝ (fun s => U s x) t

def HasContinuousRep (U : ℝ → E → E) (x : E) (r : ℝ) : Prop :=
  ∃ w : ℝ × E → E, ContinuousOn w (Ioo (1-r^2) 1 ×ˢ ball x r) ∧
    ∀ᵐ t ∂volume.restrict (Ioo (1-r^2) 1),
      (fun y => w (t,y)) =ᵐ[volume.restrict (ball x r)] U t

noncomputable def scaled (G : ℝ → Grad) (x : E) (r : ℝ) : ℝ :=
  ∫ t in Ioo (1-r^2) 1, ⨍ y in closedBall x r, energy (G t) y

theorem main : ∃ (U : ℝ → E → E) (G : ℝ → Grad), Heat U G ∧
    (∀ t, U t = U 0 ∧ G t = G 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (x : E) (r : ℝ), 0 < r ∧ r < 1 ∧
      closedBall x r ⊆ Ω ∧ scaled G x r < ε ∧ ¬HasContinuousRep U x (r/2) := by
  sorry

end OMA.S_mo_451013
