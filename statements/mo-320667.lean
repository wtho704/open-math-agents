import Mathlib

/-!
# Interpolation of some Sobolev spaces

Source: Saj_Eda, MathOverflow question 320667 (CC BY-SA), 11 January 2019
https://mathoverflow.net/questions/320667
Credit: @wtho704

The proposed identity is (L², H⁴ ∩ H²₀)_{1/2,2} = H²₀ on the open unit
interval. We use the real interpolation method with the quadratic version
of the K-functional, which gives an equivalent norm. On the intersection
the H⁴ norm already dominates the H² norm. We test membership on function
representatives, with all conditions invariant under a.e. equality on (0,1).
The scalar field can be either real or complex.
-/

namespace OMA.S_mo_320667

open MeasureTheory Set
open scoped ContDiff

def I : Set ℝ := Ioo 0 1

variable {𝕂 : Type} [RCLike 𝕂]

def Test (φ : ℝ → 𝕂) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ I

noncomputable def energy (f : ℝ → 𝕂) : ℝ :=
  ∫ x in I, ‖f x‖ ^ 2

/-- A choice of all the weak derivatives through order m, including f at order zero. -/
def Jet (m : ℕ) (f : ℝ → 𝕂) (u : ℕ → ℝ → 𝕂) : Prop :=
  u 0 = f ∧
  (∀ j ≤ m, MemLp (u j) 2 (volume.restrict I)) ∧
  ∀ j ≤ m, ∀ φ : ℝ → 𝕂, Test φ →
    (∫ x in I, f x * iteratedDeriv j φ x) =
      (-1 : 𝕂) ^ j * ∫ x in I, u j x * φ x

/-- The closure of test functions in H², so that both boundary traces vanish. -/
def H20 (f : ℝ → 𝕂) : Prop :=
  ∃ u, Jet 2 f u ∧ ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → 𝕂, Test φ ∧
    (∑ j ∈ Finset.range 3, energy (u j - iteratedDeriv j φ)) < ε

/-- Infimize over f = (f - g) + g with g in H⁴ ∩ H²₀. The result is K(t,f)². -/
noncomputable def Ksq (f : ℝ → 𝕂) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (g : ℝ → 𝕂) (u : ℕ → ℝ → 𝕂),
    H20 g ∧ Jet 4 g u ∧
    r = energy (f - g) + t ^ 2 * ∑ j ∈ Finset.range 5, energy (u j)}

/-- With θ = 1/2 and q = 2, the interpolation integral is ∫ K(t,f)² dt / t². -/
def InterpolationSpace (f : ℝ → 𝕂) : Prop :=
  MemLp f 2 (volume.restrict I) ∧
  IntegrableOn (fun t : ℝ => Ksq f t / t ^ 2) (Ioi 0)

theorem main : ∀ (𝕂 : Type) [RCLike 𝕂] (f : ℝ → 𝕂),
    InterpolationSpace f ↔ H20 f := by
  sorry

end OMA.S_mo_320667
