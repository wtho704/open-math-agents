import Mathlib

/-!
# Continuity in time of the functional I for the semilinear heat equation

Source: pxchg1200, MathOverflow question 339246 (CC BY-SA)
https://mathoverflow.net/questions/339246
Credit: @wtho704

We use the usual weak equation tested against smooth compactly supported
spatial functions, for almost every time. The time derivative is in L² of
the cylinder. Its integral with initial value u₀ specifies the continuous
L² representative, avoiding any ambiguity from changing a single slice.
The essential H¹₀ bound then holds at every time by weak compactness and
lower semicontinuity. H¹₀ and the gradient are given together by closure
of the graph of the gradient on test functions. No continuity into H¹₀
is assumed. We ask for continuity on the lifetime [0,T).
-/

namespace OMA.S_mo_339246

open Set MeasureTheory
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def SmoothDomain (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ (U : Set (E n)) (ρ : E n → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0

def Test (Ω : Set (E n)) (v : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω

noncomputable def partialD (i : Fin n) (v : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i 1)

noncomputable def mass (Ω : Set (E n)) (v : E n → ℝ) : ℝ :=
  ∫ x in Ω, v x ^ 2

abbrev Grad (n : ℕ) := Fin n → E n → ℝ

def Dirichlet (Ω : Set (E n)) (v : E n → ℝ) (g : Grad n) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧ (∀ i, MemLp (g i) 2 (volume.restrict Ω)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ φ, Test Ω φ ∧
    mass Ω (v - φ) + (∑ i, mass Ω (g i - partialD i φ)) < ε

noncomputable def I (Ω : Set (E n)) (p : ℝ) (v : E n → ℝ) (g : Grad n) : ℝ :=
  (∑ i, mass Ω (g i)) - ∫ x in Ω, |v x| ^ (p + 1)

def WeakSolution (Ω : Set (E n)) (p T : ℝ) (u₀ : E n → ℝ)
    (u w : ℝ → E n → ℝ) (g : ℝ → Grad n) : Prop :=
  MemLp (Function.uncurry w) 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) ∧
  (∀ t ∈ Ico 0 T, ∀ᵐ x ∂volume.restrict Ω,
    u t x = u₀ x + ∫ s in Ioo 0 t, w s x) ∧
  (∃ B : ℝ, ∀ t ∈ Ico 0 T, Dirichlet Ω (u t) (g t) ∧
    mass Ω (u t) + (∑ i, mass Ω (g t i)) ≤ B) ∧
  ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ φ, Test Ω φ →
    (∫ x in Ω, w t x * φ x) +
      (∑ i, ∫ x in Ω, g t i x * partialD i φ x) =
      ∫ x in Ω, u t x * |u t x| ^ (p - 1) * φ x

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ Ω : Set (E n), SmoothDomain Ω →
    ∀ p T : ℝ, 2 < p + 1 → p + 1 ≤ 2 * (n : ℝ) / (n - 2 : ℝ) → 0 < T →
    ∀ (u₀ : E n → ℝ) (u w : ℝ → E n → ℝ) (g : ℝ → Grad n),
      WeakSolution Ω p T u₀ u w g →
        ContinuousOn (fun t => I Ω p (u t) (g t)) (Ico 0 T) := by
  sorry

end OMA.S_mo_339246
