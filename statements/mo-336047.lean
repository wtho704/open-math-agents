import Mathlib

/-!
# Products of functions in fractional-order Sobolev spaces

Source: olih, MathOverflow question 336047 (CC BY-SA)
https://mathoverflow.net/questions/336047
Credit: @wtho704

We take "domain" in its usual sense of a nonempty connected open set.
No extension property or boundary regularity is assumed in the question.
We use intrinsic H^t = W^{t,2}, with the Slobodeckij seminorm for the
fractional part. This choice matters on arbitrary open sets. See Remark
2.6 of Behzadan and Holst, arXiv:1512.07379, cited in the comments,
for equivalence with the restriction norm on bounded Lipschitz domains.

The predicate Bound says that the squared norm is at most A. Iterating
over coordinate directions counts mixed derivatives with multiplicities,
giving an equivalent norm. All functions are represented by ambient
functions whose values off the domain are immaterial. Test functions
and their derivatives vanish off the domain, so the weak derivative
pairing can be integrated over the whole space.
-/

namespace OMA.S_mo_336047

open MeasureTheory Set
open scoped ContDiff

abbrev E (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def Weak (Ω : Set (E n)) (i : Fin n) (f g : E n → ℝ) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, f x * fderiv ℝ φ x (Pi.single i 1)) = -∫ x, g x * φ x

noncomputable def mass (Ω : Set (E n)) (f : E n → ℝ) : ℝ :=
  ∫ x in Ω, f x ^ 2

noncomputable def kernel (σ : ℝ) (f : E n → ℝ) (p : E n × E n) : ℝ :=
  (f p.1 - f p.2)^2 / Real.rpow (∑ i, (p.1 i - p.2 i)^2) ((n : ℝ)/2 + σ)

def Bound (Ω : Set (E n)) (σ : ℝ) : ℕ → (E n → ℝ) → ℝ → Prop
  | 0, f, A =>
    MemLp f 2 (volume.restrict Ω) ∧
    if σ = 0 then mass Ω f ≤ A
    else IntegrableOn (kernel σ f) (Ω ×ˢ Ω) ∧
      mass Ω f + (∫ p in Ω ×ˢ Ω, kernel σ f p) ≤ A
  | m+1, f, A =>
    MemLp f 2 (volume.restrict Ω) ∧
    ∃ (g : Fin n → E n → ℝ) (B : Fin n → ℝ),
      (∀ i, Weak Ω i f (g i) ∧ Bound Ω σ m (g i) (B i)) ∧
      mass Ω f + ∑ i, B i ≤ A

def H (Ω : Set (E n)) (t : ℝ) (f : E n → ℝ) (A : ℝ) : Prop :=
  Bound Ω (t - ⌊t⌋₊) ⌊t⌋₊ f A

theorem main : ∀ n : ℕ, 0 < n → ∀ Ω : Set (E n), IsOpen Ω → IsConnected Ω →
    ∀ s s₁ s₂ : ℝ, 0 ≤ s → s ≤ s₁ → s ≤ s₂ → s ≤ s₁ + s₂ - (n : ℝ)/2 →
      ∃ C : ℝ, 0 < C ∧ ∀ f g A B, H Ω s₁ f A → H Ω s₂ g B →
        H Ω s (fun x => f x * g x) (C * A * B) := by
  sorry

end OMA.S_mo_336047
