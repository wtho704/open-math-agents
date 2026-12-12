import Mathlib

/-!
# Sobolev regularity for a coupled elliptic system with Neumann data

Source: Romain Gicquaud, MathOverflow 414368 (CC BY-SA)
https://mathoverflow.net/questions/414368
Credit: @wtho704

We use the target in the author's comment of 21 January 2022.
The exponent N is 2n/(n-2). The energy assumption concerns w = u^(N/2+1).
Its Sobolev trace is given by interior averages at almost every boundary
point, and the boundary value of u^N is the corresponding power of that
trace. Mathlib's Hausdorff measure uses powers of diameters. Multiplying
by the volume of a Euclidean ball of diameter one in dimension n-1
gives the usual surface measure.

Use the weak Neumann formulation with integrable first derivatives
and integrable right hand sides. The tests can meet the boundary.
The zero flux in the first equation contributes nothing, and the
outward flux in the second equation gives a positive boundary term.
No regularity estimate for either equation is assumed.
-/

namespace OMA.S_mo_414368

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Fn (n : ℕ) := E n → ℝ
abbrev Grad (n : ℕ) := Fin n → Fn n

variable {n : ℕ}

def SmoothBoundary (Ω : Set (E n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set (E n)) (ρ : Fn n),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0

noncomputable def surface (Ω : Set (E n)) : Measure (E n) :=
  volume (ball (0 : E (n-1)) (1/2)) •
    (μH[((n-1 : ℕ) : ℝ)] : Measure (E n)).restrict (frontier Ω)

noncomputable def dx (i : Fin n) (φ : Fn n) (x : E n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

def First (Ω : Set (E n)) (p : ℝ≥0∞) (u : Fn n) (g : Grad n) : Prop :=
  MemLp u p (volume.restrict Ω) ∧ ∀ i, MemLp (g i) p (volume.restrict Ω) ∧
    ∀ φ : Fn n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, u x * dx i φ x) = -(∫ x in Ω, g i x * φ x)

def Second (Ω : Set (E n)) (p : ℝ≥0∞) (u : Fn n) : Prop :=
  ∃ g, First Ω p u g ∧ ∀ i, ∃ h, First Ω p (g i) h

noncomputable def form (Ω : Set (E n)) (u : Fn n) (g : Grad n) (φ : Fn n) :=
  ∫ x in Ω, (∑ i, g i x * dx i φ x) + u x * φ x

def WeakSolution (Ω : Set (E n)) (N : ℝ) (u v : Fn n) : Prop :=
  let a := N / 2 + 1
  let w := fun x => u x ^ a
  (∀ᵐ x ∂volume.restrict Ω, 0 < u x ∧ 0 < v x) ∧
  (∃ k, First Ω 2 w k) ∧
  ∃ (g h : Grad n) (b : Fn n),
    let f := fun x => (∑ i, h i x ^ 2) * u x ^ (-N-1)
    let data := fun y => b y ^ (N / a)
    First Ω 1 u g ∧ First Ω 1 v h ∧
    (∀ᵐ y ∂surface Ω, 0 ≤ b y ∧ Tendsto (fun r => ⨍ x in Ω ∩ ball y r, w x)
      (𝓝[>] 0) (𝓝 (b y))) ∧
    IntegrableOn f Ω ∧ IntegrableOn (fun x => u x ^ N) Ω ∧ Integrable data (surface Ω) ∧
    ∀ φ : Fn n, ContDiff ℝ ∞ φ →
      form Ω u g φ = (∫ x in Ω, f x * φ x) ∧
      form Ω v h φ = (∫ x in Ω, u x ^ N * φ x) + ∫ y, data y * φ y ∂surface Ω

theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ Ω : Set (E n), IsOpen Ω → Bornology.IsBounded Ω →
      SmoothBoundary Ω → ∀ u v : Fn n, WeakSolution Ω (2*(n : ℝ)/(n-2)) u v →
      ∃ p : ℝ, (n : ℝ)/2 < p ∧ Second Ω (ENNReal.ofReal p) u := by
  sorry

end OMA.S_mo_414368
