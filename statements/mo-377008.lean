import Mathlib

/-!
# Interior regularity for normally elliptic parabolic systems

Source: Keba, MathOverflow 377008 (CC BY-SA)
https://mathoverflow.net/questions/377008
Credit: @wtho704

We ask for the interior smoothness in the question. No boundary condition
is imposed. Testing the time derivative uses W^{-1,p} in the sense of the
dual of W₀^{1,q}, where 1/p + 1/q = 1 (the two indices denote order and
integrability). The latter space is the completion of test functions
for the product Lᑫ norm on a function and its first derivatives.
For the solution itself we use the full weak-derivative graph in Lᵖ.
Continuity on the half-line and C¹ on the open half-line encode the
hypotheses on all finite time intervals.

Smooth coefficients on D mean locally smoothly extendible there.
Normal ellipticity is tested on complex eigenvectors. The conclusion
uses the continuous representative mentioned by the author, so the
requirement on the range of u in D is pointwise.
-/

namespace OMA.S_mo_377008

open MeasureTheory Set
open scoped ContDiff ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V (N : ℕ) := Fin N → ℝ
abbrev Coeff (N : ℕ) := V N → Fin N → Fin N → ℝ

variable {n N : ℕ}

def Domain (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ x ∈ frontier Ω, ∃ (U : Set (E n)) (ρ : E n → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ fderiv ℝ ρ x ≠ 0 ∧
    ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0

def Coefficients (D : Set (V N)) (a : Coeff N) : Prop :=
  (∀ y ∈ D, ∃ (U : Set (V N)) (b : Coeff N), IsOpen U ∧ y ∈ U ∧
    ContDiffOn ℝ ∞ b U ∧ EqOn a b (D ∩ U)) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D, ∀ (z : ℂ) (v : Fin N → ℂ), v ≠ 0 →
    (∀ i, ∑ j, (a y i j : ℂ) * v j = z * v i) → c ≤ z.re

def Test (Ω : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

noncomputable def dx (φ : E n → ℝ) (k : Fin n) (x : E n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single k 1)

noncomputable abbrev L (Ω : Set (E n)) (p : ℝ≥0∞) := Lp ℝ p (volume.restrict Ω)
noncomputable abbrev Jet (Ω : Set (E n)) (p : ℝ≥0∞) := L Ω p × (Fin n → L Ω p)

variable {Ω : Set (E n)} {p q : ℝ≥0∞}

def Represents (j : Jet Ω q) (φ : E n → ℝ) : Prop :=
  (j.1 : E n → ℝ) =ᵐ[volume.restrict Ω] φ ∧
  ∀ k, (j.2 k : E n → ℝ) =ᵐ[volume.restrict Ω] dx φ k

noncomputable def Wzero (Ω : Set (E n)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Submodule ℝ (Jet Ω q) :=
  (Submodule.span ℝ {j | ∃ φ, Test Ω φ ∧ Represents j φ}).topologicalClosure

noncomputable abbrev Dual (Ω : Set (E n)) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  ↥(Wzero Ω q) →L[ℝ] ℝ

def WeakGraph (j : Jet Ω p) (f : E n → ℝ) : Prop :=
  (j.1 : E n → ℝ) =ᵐ[volume.restrict Ω] f ∧
  ∀ k, ∀ φ, Test Ω φ →
    (∫ x in Ω, j.2 k x * φ x) = -(∫ x in Ω, f x * dx φ k x)

def Solves [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : Coeff N)
    (u : ℝ → E n → V N) (U : Fin N → ℝ → Jet Ω p) (F : Fin N → ℝ → Dual Ω q) : Prop :=
  ∀ i, ContinuousOn (U i) (Ici 0) ∧ ContDiffOn ℝ 1 (F i) (Ioi 0) ∧
    (∀ t ≥ 0, WeakGraph (U i t) (fun x => u t x i)) ∧
    ∀ t > 0, ∀ φ, Test Ω φ → ∀ w : ↥(Wzero Ω q), Represents w.val φ →
      F i t w = (∫ x in Ω, u t x i * φ x) ∧
      (∀ j, IntegrableOn (fun x => a (u t x) i j *
        ∑ k, (U j t).2 k x * dx φ k x) Ω) ∧
      deriv (F i) t w = -(∑ j, ∫ x in Ω, a (u t x) i j *
        ∑ k, (U j t).2 k x * dx φ k x)

theorem main :
    ∀ (n N : ℕ), 0 < n → 0 < N → ∀ (Ω : Set (E n)) (D : Set (V N)) (a : Coeff N),
      Domain Ω → Coefficients D a →
      ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], (n : ℝ≥0∞) < p → p ≠ ⊤ →
      ENNReal.HolderConjugate p q →
      ∀ (u : ℝ → E n → V N) (U : Fin N → ℝ → Jet Ω p) (F : Fin N → ℝ → Dual Ω q),
      (∀ t ≥ 0, MapsTo (u t) Ω D) → ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ Ω) →
      Solves a u U F → ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ Ω) := by
  sorry

end OMA.S_mo_377008
