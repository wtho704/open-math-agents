import Mathlib

/-!
# Interior C² regularity of the half-space iterates

Source: user192837465, MathOverflow 454561 (CC BY-SA)
https://mathoverflow.net/questions/454561
Credit: @wtho704

This is the question about the construction of Fila, Ishige and Kawakami
in J. Math. Pures Appl., DOI 10.1016/j.matpur.2015.11.014.
Write N = n + 1. Use product Lebesgue measure in tangential and normal
coordinates, and the Euclidean radius for the cutoff. The boundary datum
in the first integral takes the cutoff at height zero.

The half-space Green kernel of -Δ is half the integral of the Poisson
kernel from the difference of heights in absolute value to their sum.
Integrating gives the usual difference of reflected fundamental solutions,
including the logarithmic formula in dimension two. Its value on the
diagonal does not affect the Lebesgue integrals.

Only spatial regularity at positive time in the open half-space is asked
for. In particular the nonlinearity is just continuous and nondecreasing.
-/

namespace OMA.S_mo_454561

open Set MeasureTheory
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Space (n : ℕ) := E n × ℝ
variable {n : ℕ}

def upper (n : ℕ) : Set (Space n) := {x | 0 < x.2}

noncomputable def radius (x : Space n) : ℝ := Real.sqrt (‖x.1‖ ^ 2 + x.2 ^ 2)

def Cutoff (ζ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ ζ ∧ (∀ x, ζ x ∈ Icc 0 1) ∧
  (∀ x, radius x < 1 → ζ x = 1) ∧ (∀ x, 2 ≤ radius x → ζ x = 0)

noncomputable def poisson (z : E n) (a : ℝ) : ℝ :=
  let d : ℝ := ((n : ℝ) + 1) / 2
  Real.Gamma d / Real.pi ^ d * a / (‖z‖ ^ 2 + a ^ 2) ^ d

noncomputable def green (x y : Space n) : ℝ :=
  (∫ a in |x.2 - y.2|..(x.2 + y.2), poisson (x.1 - y.1) a) / 2

noncomputable def cut (ζ : Space n → ℝ) (k : ℕ) (x : Space n) : ℝ :=
  ζ (((2 : ℝ) ^ k)⁻¹ • x)

noncomputable def iterate (ζ : Space n → ℝ) (φ : E n → ℝ) (f : ℝ → ℝ) :
    ℕ → ℝ → Space n → ℝ
  | 0 => fun _ _ => 0
  | j + 1 => fun t x =>
    let k := j + 1
    let b := fun y : E n => cut ζ k (y, 0) * min (φ y) (k : ℝ)
    let F := fun (y : Space n) (s : ℝ) =>
      cut ζ k y * min (f (iterate ζ φ f j s y)) (k : ℝ)
    (∫ y : E n, poisson (x.1 - y) (x.2 + t) * b y) +
    (∫ y in upper n, green x y * F y t) +
    ∫ s in (0 : ℝ)..t, ∫ y in upper n,
      poisson (x.1 - y.1) (x.2 + y.2 + t - s) * F y s

theorem main : ∀ (n : ℕ) (ζ : Space n → ℝ) (φ : E n → ℝ) (f : ℝ → ℝ),
    Cutoff ζ → AEMeasurable φ volume → (∀ y, 0 ≤ φ y) →
    Continuous f → Monotone f → 0 ≤ f 0 →
    ∀ k : ℕ, ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (iterate ζ φ f k t) (upper n) := by
  sorry

end OMA.S_mo_454561
