import Mathlib

/-!
# Average minimal index of cyclic cubic fields

Source: Stanley Yao Xiao, MathOverflow question 331284 (CC BY-SA)
https://mathoverflow.net/questions/331284
Credit: @wtho704

We state the final guess as an order of magnitude, for both averaging
regions in the post. The discriminant is (b² - 3ab + 9a²)². Its fourth
root has scale X in the coefficient box and √X in the region cut out
by b² - 3ab + 9a² ≤ X.

The question defines the average over parameters in T₃. Irreducibility
and maximality occur only in the explanation of the field correspondence.
We take the minimum over positive values, as befits an index, since
F(0,0) always vanishes. Only the zero form is omitted. For a ≠ 0 one
can use (±1,0), and when a = 0 and b ≠ 0 one can use ±(1,1).
-/

namespace OMA.S_mo_331284

abbrev Params := ℤ × ℤ

def cubic (p : Params) (u v : ℤ) : ℤ :=
  p.1*u^3 + p.2*u^2*v + (p.2 - 3*p.1)*u*v^2 - p.1*v^3

noncomputable def g (p : Params) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∃ u v : ℤ, cubic p u v = (m : ℤ)}

noncomputable def box (X : ℕ) : Finset Params :=
  let r := Finset.Icc (-(X : ℤ)) (X : ℤ)
  (r ×ˢ r).erase (0, 0)

def height (p : Params) : ℤ := p.2^2 - 3*p.1*p.2 + 9*p.1^2

/-- The height is at least 27a²/4 and at least 3b²/4 by completing squares,
so the auxiliary box of radius 2X contains the whole ellipse for integer X. -/
noncomputable def ellipse (X : ℕ) : Finset Params :=
  (box (2*X)).filter (fun p => height p ≤ (X : ℤ))

noncomputable def average (s : Finset Params) : ℝ :=
  (∑ p ∈ s, (g p : ℝ)) / (s.card : ℝ)

def HasOrder (family : ℕ → Finset Params) (scale : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N,
    c * scale X ≤ average (family X) ∧ average (family X) ≤ C * scale X

theorem main : HasOrder box (fun X => (X : ℝ)) ∧
    HasOrder ellipse (fun X => Real.sqrt (X : ℝ)) := by
  sorry

end OMA.S_mo_331284
