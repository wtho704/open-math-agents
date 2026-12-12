import Mathlib

/-!
# Intrinsic Taylor coefficients of maps in source normal coordinates

Source: Ryan Vaughn, MathOverflow 323251 (CC BY-SA)
https://mathoverflow.net/questions/323251
Credit: @wtho704

We use the scalar-test description of a jet. For every smooth scalar
observable on the target, expand its pullback on each source geodesic.
This determines the map jet since local coordinate functions are among
the tests and all initial directions are allowed. This is a finite-order
Taylor theorem with Peano remainder, with no analyticity assumption.

In source normal coordinates the geodesic is t ↦ tX. Write Φ for the
local expression of the map in any target chart, c(t) = Φ(tX), and f
for the local expression of the observable. Thus h = f ∘ c near zero
is intrinsic. We need only smoothness along the ray, so in particular
the result applies to every smooth isometric embedding.

A(t) is the matrix of the pulled-back connection along c, i.e. the
Christoffel term Γ(c(t))(c'(t),·) in a coordinate frame. Along a
geodesic, successive covariant derivatives of c' are the repeated
directional covariant derivatives of the map, since the source velocity
is parallel. The dual connection acts on df along c. Start with the
pairing df(c') and at each step differentiate one slot covariantly.
The resulting coefficients are proved equal to derivatives of the
same h in every presentation. No vanishing of derivatives of Christoffel
symbols is required. The last formula recovers df(∇_X Y) from X(Yf)
and the scalar Hessian evaluated on X and Y.
-/

namespace OMA.S_mo_323251

open Set Filter Asymptotics
open scoped ContDiff Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Along (n : ℕ) := ℝ → E n
abbrev Form (n : ℕ) := ℝ → E n →L[ℝ] ℝ
abbrev Conn (n : ℕ) := ℝ → E n →L[ℝ] E n

variable {n : ℕ}

noncomputable def D (A : Conn n) (Y : Along n) (t : ℝ) :=
  deriv Y t + A t (Y t)

noncomputable def dualD (A : Conn n) (α : Form n) (t : ℝ) :=
  deriv α t - (α t).comp (A t)

noncomputable def pair (A : Conn n) : ℕ → Form n → Along n → ℝ → ℝ
  | 0, α, Y, t => α t (Y t)
  | k+1, α, Y, t => pair A k (dualD A α) Y t + pair A k α (D A Y) t

noncomputable def jet (A : Conn n) (c : Along n) (f : E n → ℝ) : ℕ → ℝ
  | 0 => f (c 0)
  | k+1 => pair A k (fderiv ℝ f ∘ c) (deriv c) 0

theorem main :
    ∀ (m n : ℕ) (Φ : E m → E n) (X : E m) (r : ℝ), 0 < r →
    let I := Ioo (-r) r
    let c := fun t : ℝ => Φ (t • X)
    ∀ (U : Set (E n)) (f : E n → ℝ) (h : ℝ → ℝ) (A : Conn n),
      IsOpen U → MapsTo c I U → ContDiffOn ℝ ∞ c I → ContDiffOn ℝ ∞ f U →
      EqOn h (f ∘ c) I → ContDiffOn ℝ ∞ A I →
      (∀ k, jet A c f k = iteratedDeriv k h 0) ∧
      (∀ k : ℕ, (fun t => h t - ∑ i ∈ Finset.range (k+1),
        ((i.factorial : ℝ)⁻¹ * t ^ i) * jet A c f i) =o[𝓝 0] fun t => t ^ k) ∧
      (∀ Y : Along n, DifferentiableAt ℝ Y 0 →
        fderiv ℝ f (c 0) (D A Y 0) =
          deriv (fun t => fderiv ℝ f (c t) (Y t)) 0 -
            dualD A (fderiv ℝ f ∘ c) 0 (Y 0)) := by
  sorry

end OMA.S_mo_323251
