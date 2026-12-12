import Mathlib

/-!
# Flow interpretation of 2-conformal vector fields

Source: Semsem, MathOverflow 225366 (CC BY-SA)
https://mathoverflow.net/questions/225366
Credit: @wtho704

Use the pullback definition of the Lie derivative. We work directly with
the local flow Φ of the vector field and its tangent maps, so the result
also applies to incomplete vector fields. M indexes the tangent spaces V x.
The metric pairing at x is the real inner product on V x. A tensor is
evaluated on a pair of tangent vectors based at the same point.

The hypotheses record precisely the local flow law and differentiability
used here. For an actual smooth flow take base x t = Φ_t(x), push x t =
dΦ_t at x and times x the open interval of existence through x. Values
outside this interval are immaterial.

The interpretation is an acceleration law. Along any trajectory all
pairings of transported vectors solve the same scalar second-order ODE.
There is a conserved Wronskian comparing any two such pairings, e.g. two
squared lengths. This formulation also identifies the second Lie derivative
at every time without assuming the 2-conformal equation.
-/

namespace OMA.S_mo_225366
open Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

variable {M : Type} (V : M → Type)

structure Pair where
  point : M
  u : V point
  v : V point

variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

structure Motion where
  times : M → Set ℝ
  base : M → ℝ → M
  push : ∀ x t, V x →ₗ[ℝ] V (base x t)

variable {V}

def move (F : Motion V) (P : Pair V) (t : ℝ) : Pair V :=
  ⟨F.base P.point t, F.push P.point t P.u, F.push P.point t P.v⟩

def metric (P : Pair V) : ℝ := ⟪P.u, P.v⟫

def drag (F : Motion V) (f : Pair V → ℝ) (P : Pair V) : ℝ :=
  deriv (fun h => f (move F P h)) 0

def pairing (F : Motion V) (P : Pair V) (t : ℝ) : ℝ := metric (move F P t)

structure LocalLaw (F : Motion V) : Prop where
  openTimes : ∀ x, IsOpen (F.times x)
  interval : ∀ x, IsPreconnected (F.times x)
  start : ∀ x, 0 ∈ F.times x
  identity : ∀ P, move F P 0 = P
  iterate : ∀ P t, t ∈ F.times P.point →
    ∀ᶠ h in 𝓝 0, move F (move F P t) h = move F P (t + h)
  first : ∀ P, DifferentiableAt ℝ (pairing F P) 0
  second : ∀ P, DifferentiableAt ℝ (fun h => drag F metric (move F P h)) 0

def twiceConformal (F : Motion V) (ρ : M → ℝ) : Prop :=
  ∀ P, drag F (drag F metric) P = ρ P.point * metric P

def area (f g : ℝ → ℝ) (t : ℝ) := f t * deriv g t - deriv f t * g t

theorem main :
    ∀ (M : Type) (V : M → Type) [∀ x, NormedAddCommGroup (V x)]
      [∀ x, InnerProductSpace ℝ (V x)] (F : Motion V), LocalLaw F →
    (∀ P t, t ∈ F.times P.point →
      HasDerivAt (deriv (pairing F P)) (drag F (drag F metric) (move F P t)) t) ∧
    ∀ ρ : M → ℝ,
      (twiceConformal F ρ ↔ ∀ P t, t ∈ F.times P.point →
        HasDerivAt (deriv (pairing F P)) (ρ (F.base P.point t) * pairing F P t) t) ∧
      (twiceConformal F ρ → ∀ P Q : Pair V, P.point = Q.point →
        ∀ t ∈ F.times P.point, area (pairing F P) (pairing F Q) t =
          area (pairing F P) (pairing F Q) 0) := by
  sorry

end
end OMA.S_mo_225366
