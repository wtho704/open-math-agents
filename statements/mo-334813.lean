import Mathlib

/-!
# The constant in the Green function estimate under a conformal change

Source: Rohil Prasad, MathOverflow 334813 (CC BY-SA)
https://mathoverflow.net/questions/334813
Credit: @wtho704

The question gives no normalization. Even with the very same metric, adding
a constant preserves all the weak tests against Laplacians (of integral zero
on a closed manifold) and can force any proposed bound to fail. We also give
a quantitative answer for mean-zero Green functions in the power-law regime
n > 2. Work with the weak Green identities, so no curvature assumptions enter.

Here e = n-2, μ = dvol_g, V = vol_g(M), d' is the new distance. For g' = ρ²g
use a = ρ^e and b = ρ^n / vol_{g'}(M), so b dμ is the new probability volume.
G p and H q have poles p and q in the old and new metric respectively.
In the old metric put J p q = ⟨∇G_p,∇H_q⟩ and R p = ⟨∇G_p,∇a⟩.
We state the estimate at the level of these scalar pairings. The two weak tests
at distinct poles are the new Green equation on G_p and the old one on a H_q
(expand its derivative by the product rule). We require the pairings to exist.

For any comparable distances there is an exact comparison formula. For a
bound from old data alone we quantify "nice" by a smallness condition K < m
on the weighted integral of the perturbation kernel, where a ≥ m. Both B
and K can be computed without H. For a constant rescaling, B and K can
both be zero. Only finiteness of some Green estimate for H is needed in
the argument, as in the question. Its unknown constant drops out.
-/

namespace OMA.S_mo_334813

open MeasureTheory Set

noncomputable section

variable {X : Type} [MetricSpace X] [MeasurableSpace X]

def Bound (e : ℕ) (d G : X → X → ℝ) (A : ℝ) : Prop :=
  ∀ p q, p ≠ q → |G p q| * d p q ^ e ≤ A

def mean (μ : Measure X) (b f : X → ℝ) := ∫ z, b z * f z ∂μ

def errorKernel (V : ℝ) (a b : X → ℝ) (R : X → X → ℝ) (p z : X) :=
  R p z + a z / V - a p * b z

structure GreenTests (μ : Measure X) (V : ℝ) (a b : X → ℝ)
    (G H R : X → X → ℝ) (J : X → X → X → ℝ) : Prop where
  centered : ∀ q, mean μ b (H q) = 0
  zeroOld : ∀ p, (∫ z, G p z ∂μ) = 0
  finiteNew : ∀ q, Integrable (fun z => b z * H q z) μ
  finiteOld : ∀ p, Integrable (fun z => b z * G p z) μ
  finiteMass : ∀ q, Integrable (fun z => a z / V * H q z) μ
  finiteGrad : ∀ p q, p ≠ q → Integrable (fun z => R p z * H q z) μ
  finitePair : ∀ p q, p ≠ q → Integrable (fun z => a z * J p q z) μ
  newTest : ∀ p q, p ≠ q →
    (∫ z, a z * J p q z ∂μ) = G p q - mean μ b (G p)
  oldTest : ∀ p q, p ≠ q →
    (∫ z, a z * J p q z + R p z * H q z ∂μ) =
      a p * H q p - ∫ z, a z / V * H q z ∂μ

def Perturbation (μ : Measure X) (e : ℕ) (D : X → X → ℝ) (K : ℝ) : Prop :=
  ∀ p q, p ≠ q → Integrable (fun z => |D p z| / dist q z ^ e) μ ∧
    (∫ z, |D p z| / dist q z ^ e ∂μ) * dist p q ^ e ≤ K

theorem main :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] (μ : Measure X) [NullSingletonClass μ]
      (e : ℕ), 0 < e → ∀ G : X → X → ℝ,
    (∀ p q : X, p ≠ q → ∀ T : ℝ, ∃ c : ℝ,
      T < |G p q + c| * dist p q ^ e ∧
      ∀ (x : X) (L : X → ℝ), Integrable L μ → Integrable (fun z => G x z * L z) μ →
        (∫ z, L z ∂μ) = 0 →
        (∫ z, (G x z + c) * L z ∂μ) = ∫ z, G x z * L z ∂μ) ∧
    ∀ (V : ℝ) (a b : X → ℝ) (H R : X → X → ℝ) (J : X → X → X → ℝ),
      GreenTests μ V a b G H R J →
      let D := errorKernel V a b R
      (∀ p q, p ≠ q → a p * H q p = G p q - mean μ b (G p) +
        ∫ z, D p z * H q z ∂μ) ∧
      ∀ (d' : X → X → ℝ) (C A B K m : ℝ), 1 ≤ C →
        (∀ p q, dist p q / C ≤ d' p q ∧ d' p q ≤ C * dist p q) →
        Bound e dist G A → (∃ M, Bound e d' H M) →
        (∀ p q, p ≠ q → |mean μ b (G p)| * dist p q ^ e ≤ B) →
        (∀ p, m ≤ a p) → 0 ≤ K → K < m → Perturbation μ e D K →
        Bound e d' H (((A + B) / (m - K)) * C ^ e) := by
  sorry

end
end OMA.S_mo_334813
