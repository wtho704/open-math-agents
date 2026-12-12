import Mathlib

/-!
# Testing the proposed Green identity for the fractional Laplacian

Source: Martinmath, MathOverflow 496171 (CC BY-SA)
https://mathoverflow.net/questions/496171
Credit: @wtho704

Use the integral fractional Laplacian with positive normalization C = C(n,s).
For the unspecified exterior derivative and dσ use the outward convention of
Dipierro, Ros-Oton and Valdinoci, *Nonlocal problems with Neumann boundary
conditions*, and Lebesgue measure on the full exterior. Reversing the normal
would change the question.

The proposed free-space power and a Dirichlet Green function are distinguished
here. The latter is the usual nonnegative Green kernel with pole x, zero exterior
values and distributional fractional Laplacian δₓ in Ω. The question assumes
that we are given such a kernel. We use global functions since the operator is
nonlocal. To disprove the proposed universal formula we give a smooth witness
(hence locally of class C^(2s+ε) for every ε > 0) whose fractional Laplacian
exists pointwise. We also ask for a bound wherever the exterior point has
positive separation d from Ω and the Green kernel has finite mass.
-/

namespace OMA.S_mo_496171

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def difference (s : ℝ) (u : E n → ℝ) (y z : E n) : ℝ :=
  (u y - u z) / dist y z ^ ((n : ℝ) + 2 * s)

def HasLaplacian (s C : ℝ) (Ω : Set (E n)) (u L : E n → ℝ) : Prop :=
  ∀ y ∈ Ω, (∀ r : ℝ, 0 < r → IntegrableOn (difference s u y) {z | r < dist y z}) ∧
    Tendsto (fun r : ℝ => C * ∫ z in {z | r < dist y z}, difference s u y z)
      (𝓝[>] 0) (𝓝 (L y))

def IsGreen (s C : ℝ) (Ω : Set (E n)) (x : E n) (G : E n → ℝ) : Prop :=
  (∀ y, 0 ≤ G y) ∧ (∀ z ∈ Ωᶜ, G z = 0) ∧ LocallyIntegrable G volume ∧
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∃ L, HasLaplacian s C Ω φ L ∧ IntegrableOn (fun y => G y * L y) Ω ∧
      (∫ y in Ω, G y * L y) = φ x

def normal (s C : ℝ) (Ω : Set (E n)) (u : E n → ℝ) (z : E n) : ℝ :=
  C * ∫ y in Ω, difference s u z y

/-- Both sides of the proposed equality, with convergence included. -/
def Representation (s C : ℝ) (Ω : Set (E n)) (x : E n) (G f L : E n → ℝ) : Prop :=
  let boundary := fun z => G z * normal s C Ω f z - f z * normal s C Ω G z
  (∀ᵐ z ∂volume.restrict Ωᶜ,
    IntegrableOn (difference s f z) Ω ∧ IntegrableOn (difference s G z) Ω) ∧
  IntegrableOn (fun y => G y * L y) Ω ∧ IntegrableOn boundary Ωᶜ ∧
  (∫ y in Ω, G y * L y) - f x = ∫ z in Ωᶜ, boundary z

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s C : ℝ), 0 < s → s < 1 → 0 < C →
    ∀ (Ω : Set (E n)), IsOpen Ω → ∀ x ∈ Ω,
      (∀ c : ℝ, c ≠ 0 → ∀ z ∈ Ωᶜ, c / dist x z ^ ((n : ℝ) - 2 * s) ≠ 0) ∧
      ∀ G, IsGreen s C Ω x G →
        (∃ f L, ContDiff ℝ ∞ f ∧ HasLaplacian s C Ω f L ∧
          ¬ Representation s C Ω x G f L) ∧
        (∀ z ∈ Ωᶜ, ∀ d : ℝ, 0 < d → (∀ y ∈ Ω, d ≤ dist z y) →
          IntegrableOn G Ω →
          IntegrableOn (difference s G z) Ω ∧ normal s C Ω G z ≤ 0 ∧
            |normal s C Ω G z| ≤ C * ((∫ y in Ω, G y) / d ^ ((n : ℝ) + 2 * s))) := by
  sorry

end
end OMA.S_mo_496171
