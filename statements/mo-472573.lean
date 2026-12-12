import Mathlib

/-!
# Free coefficients and jet growth for a scalar formal PDE in two variables

Source: HASouza, MathOverflow 472573 (CC BY-SA)
https://mathoverflow.net/questions/472573
Credit: @wtho704

Take "looks locally like" in the sense of the degree filtration requested
in the author's comments. The solution space is a filtered vector space.
It need not be a subring. Over any characteristic-zero field we describe
it by one-variable series, with an exact count of free coefficients in
each degree, under the ordinary-point condition on the principal symbol.

A series f is recorded by its Taylor derivatives f(i,j), so the actual
coefficient of X^i Y^j is f(i,j)/(i! j!). A term c X^u Y^v ∂X^a ∂Y^b
then acts by the formula below. At an ordinary point of a positive-order
operator at least one leading coefficient has nonzero constant term.
Choose the leading derivative with greatest Y-order among these, say
∂X^r ∂Y^s. Collect constants, divide by its constant coefficient and move
everything else to the right. Regular is exactly the restriction on the
remaining monomials in this presentation. No change of variables is needed.

The free indices form r columns followed by s rows, hence give r+s
one-variable series (with degree shifts). Restriction is linear. We show
it is bijective, preserves and reflects equality of arbitrary finite jets,
and in degree n gives min(n+1,r+s) independent scalars. Thus for d ≥ r+s
the dimension up to degree d is (r+s)(d+1) - (r+s)(r+s-1)/2.
-/

namespace OMA.S_mo_472573

abbrev Index := ℕ × ℕ
abbrev Series (K : Type*) := Index → K

structure Term (K : Type*) where
  c : K
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

variable {K : Type*} [Field K] {k : ℕ}

def Regular (r s : ℕ) (T : Fin k → Term K) : Prop :=
  0 < r + s ∧ ∀ i, (T i).a + (T i).b ≤ r + s ∧
    ((T i).a + (T i).b = r + s → 0 < (T i).u + (T i).v ∨ (T i).b < s)

def act (t : Term K) (f : Series K) (x y : ℕ) : K :=
  if t.u ≤ x ∧ t.v ≤ y then
    t.c * (x.descFactorial t.u : K) * (y.descFactorial t.v : K) *
      f (x - t.u + t.a, y - t.v + t.b)
  else 0

def Solves (r s : ℕ) (T : Fin k → Term K) (f : Series K) : Prop :=
  ∀ x y, f (x+r,y+s) = ∑ i, act (T i) f x y

abbrev Free (r s : ℕ) := {p : Index // p.1 < r ∨ p.2 < s}

theorem main : ∀ {K : Type*} [Field K] [CharZero K] {k r s : ℕ} (T : Fin k → Term K),
    Regular r s T →
    (∀ g : Free r s → K, ∃! f : Series K, Solves r s T f ∧ ∀ p : Free r s, f p.val = g p) ∧
    (∀ f h : Series K, Solves r s T f → Solves r s T h → ∀ d : ℕ,
      (∀ p : Index, p.1 + p.2 ≤ d → f p = h p) ↔
      (∀ p : Free r s, p.val.1 + p.val.2 ≤ d → f p.val = h p.val)) ∧
    (∀ n : ℕ, Nonempty ({p : Free r s // p.val.1 + p.val.2 = n} ≃ Fin (min (n+1) (r+s)))) := by
  sorry

end OMA.S_mo_472573
