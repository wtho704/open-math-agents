import Mathlib

/-!
# Shifting just one coordinate can give a spurious Melnikov zero

Source: Redmond, MathOverflow 177134 (CC BY-SA)
https://mathoverflow.net/questions/177134
Credit: @wtho704

We address the explicit proposed implication at the end of the question,
with a counterexample. No claim about the specific vortex model is needed.
Use the autonomous Hamiltonian H + ε F with H = (q-p²)(p²-1), F = q-p².
At ε = 0 the orbit (tanh² t, tanh t) on the zero energy level connects
(1,-1) to (1,1). Both are saddles. Indeed in canonical coordinates
(w,p) = (q-p²,p) the equations are w' = 2pw and p' = 1-p², giving
diagonal entries 2p and -2p at either equilibrium. The separatrix has
injective p. We use the Poisson bracket and the mixed time arguments
exactly as in the proposed criterion.

Despite a simple zero, for every |ε| < 1 even forward recurrence forces
a constant trajectory. In particular there is no nonconstant periodic
orbit and no horseshoe. This rules out the kind of chaos detected by
a transverse-intersection argument. The example illustrates why a time
shift in one state variable cannot in general replace a shift in a
genuinely time-dependent perturbation.
-/

namespace OMA.S_mo_177134

open Filter MeasureTheory
open scoped Topology

noncomputable section

def F (q p : ℝ) := q-p^2
def H (ε q p : ℝ) := F q p * (p^2-1+ε)

def qdot (ε q p : ℝ) := deriv (H ε q) p
def pdot (ε q p : ℝ) := -deriv (fun x => H ε x p) q

def OrbitAt (ε : ℝ) (q p : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt q (qdot ε (q t) (p t)) t ∧ HasDerivAt p (pdot ε (q t) (p t)) t

def bracket (q p : ℝ) :=
  deriv (fun x => F x p) q * qdot 0 q p + deriv (F q) p * pdot 0 q p

def mixed (a t : ℝ) := bracket (Real.tanh t ^ 2) (Real.tanh (t+a))
def M (a : ℝ) := ∫ t : ℝ, mixed a t

def Recurrent (q p : ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
    Tendsto (q ∘ u) atTop (𝓝 (q 0)) ∧ Tendsto (p ∘ u) atTop (𝓝 (p 0))

theorem main : (∀ t, OrbitAt 0 (fun x => Real.tanh x ^ 2) Real.tanh t) ∧
    Function.Injective Real.tanh ∧ Tendsto Real.tanh atBot (𝓝 (-1)) ∧
    Tendsto Real.tanh atTop (𝓝 1) ∧ (∀ a, Integrable (mixed a)) ∧
    M 0 = 0 ∧ HasDerivAt M (-8/3) 0 ∧
    ∀ (ε : ℝ), |ε| < 1 → ∀ q p, (∀ t ≥ 0, OrbitAt ε q p t) → Recurrent q p →
      ∀ t ≥ 0, q t = q 0 ∧ p t = p 0 := by
  sorry

end
end OMA.S_mo_177134
