import Mathlib

/-!
# Strong maximum principle for weak solutions

Source: LapLace, MathOverflow 179654 (CC BY-SA)
https://mathoverflow.net/questions/179654
Credit: @wtho704

We test the implication in the author's explicit definition, with constancy
on the cylinder. This is distinct from propagation of a maximum to earlier
times. In the follow-up comment the author accepts an almost-everywhere
formulation. Accordingly the maximum is an essential upper bound attained
on an interior set of positive volume. The conclusion is constancy a.e.

Use the standard weak divergence-form sign convention
  u_t - div(A ∇u) + b · ∇u + c u ≤ 0,
with bounded coefficients, uniform parabolicity, c ≥ 0 and a nonnegative
maximum. The heat operator is included. The L² data G and (f,B) represent
the spatial gradient and time derivative respectively, u_t = f - div B.
This describes L²(0,T;H¹) with time derivative in L²(0,T;H⁻¹), using the
dual of H¹₀. Testing the derivative in a general space-time direction
packages the spatial and temporal weak identities together.
-/

namespace OMA.S_mo_179654

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev X (n : ℕ) := ℝ × V n
variable {n : ℕ}

def Test (Q : Set (X n)) (φ : X n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Q

noncomputable def dx (φ : X n → ℝ) (z : X n) : V n :=
  gradient (fun x => φ (z.1, x)) z.2

def Subsolution (Q : Set (X n)) (u : X n → ℝ) : Prop :=
  ∃ (A : X n → V n →L[ℝ] V n) (b : X n → V n) (c : X n → ℝ)
    (G : X n → V n) (f : X n → ℝ) (B : X n → V n),
    MemLp A ⊤ (volume.restrict Q) ∧ MemLp b ⊤ (volume.restrict Q) ∧
    MemLp c ⊤ (volume.restrict Q) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ᵐ z ∂(volume.restrict Q),
      0 ≤ c z ∧ ∀ v, a * ‖v‖ ^ 2 ≤ ⟪A z v, v⟫_ℝ) ∧
    MemLp u 2 (volume.restrict Q) ∧ MemLp G 2 (volume.restrict Q) ∧
    MemLp f 2 (volume.restrict Q) ∧ MemLp B 2 (volume.restrict Q) ∧
    (∀ φ, Test Q φ → ∀ w : X n, (∫ z, u z * fderiv ℝ φ z w) =
      -∫ z, w.1 * (f z * φ z + ⟪B z, dx φ z⟫_ℝ) + ⟪G z, w.2⟫_ℝ * φ z) ∧
    (∀ φ, Test Q φ → (∀ z, 0 ≤ φ z) →
      (∫ z, (f z + ⟪b z, G z⟫_ℝ + c z * u z) * φ z +
        ⟪B z + A z (G z), dx φ z⟫_ℝ) ≤ 0)

theorem main : ¬ (∀ n : ℕ, 0 < n → ∀ Ω : Set (V n), IsOpen Ω → IsConnected Ω →
    ∀ T : ℝ, 0 < T → ∀ u : X n → ℝ, ∀ m : ℝ, 0 ≤ m →
    let Q := Ioo 0 T ×ˢ Ω
    Subsolution Q u → (∀ᵐ z ∂(volume.restrict Q), u z ≤ m) →
    0 < volume (Q ∩ {z | u z = m}) → volume (Q ∩ {z | u z ≠ m}) = 0) := by
  sorry

end OMA.S_mo_179654
