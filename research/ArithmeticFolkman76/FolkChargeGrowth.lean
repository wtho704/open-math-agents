import research.ArithmeticFolkmanBudget

/-! Optimal finite-color coefficients and the effect of the published uniform refutation. -/
namespace FolkPrice
open ArithmeticFolkman Finset Erdos142

/-- Every fixed number of colors admits a coefficient from the interval length alone. -/
theorem fixed_price (q : ℕ) : charge q (4*q^2) := by
  intro L _ _ Z inside _ _ _ _
  have le : Z.card ≤4*L := (Finset.card_mono inside).trans_eq (Nat.card_Icc 1 (4*L))
  calc
    q^2*Z.card ≤ q^2*(4*L) := Nat.mul_le_mul_left _ le
    _ = (4*q^2)*L := by ring

theorem price_mono {q A B : ℕ} (h : charge q A) (le : A≤B) : charge q B := by
  intro L bad first Z inside free big dense no
  exact (h L bad first Z inside free big dense no).trans (Nat.mul_le_mul_right L le)

/-- Arbitrarily large coefficients are needed beyond every finite set of color counts. -/
theorem fails_on_every_tail
    (refuted : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2)
    (A B : ℕ) : ∃ q, B<q ∧ ¬charge q A := by
  by_contra! all
  apply refuted (reviewed_price_iff.mpr ?_)
  refine ⟨max A (4*B^2),?_⟩
  intro q _
  by_cases small : q≤B
  · apply price_mono (fixed_price q)
    exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left small 2)).trans (le_max_right ..)
  · exact price_mono (all q (by omega)) (le_max_left ..)

/-- A coefficient of a/b is tested by clearing its denominator b in the two-color inequality. -/
def rationalPrice (a b : ℕ) :=
  ∀ L, bad 2 L → (∀ j<L, ¬bad 2 j) → ∀ Z : Finset ℕ, Z⊆Icc 1 (4*L) →
    (Z : Set ℕ).IsAPOfLengthFree 4 → r 4 (4*L) ≤4*Z.card → 4*L < Z.card^2 →
    ¬paint 2 Z → 4*b*Z.card ≤ a*L

theorem rational_sharp_of_size35 (bound : r 4 76≤35) (a b : ℕ) : rationalPrice a b ↔ 140*b≤19*a := by
  constructor
  · intro h
    obtain ⟨size,free,no⟩ := dense_pattern
    have price := h 19 first_obstruction_two.1 first_obstruction_two.2 (decode densePattern)
      (decode_subset _) free (by change r 4 76≤_; rw [size]; omega) (by rw [size]; decide) no
    rw [size] at price
    omega
  · intro h L occurs first Z inside free _ _ _
    have le := (bad_two_iff L).mp occurs
    have eq : L=19 := by by_contra ne; exact first 19 (by omega) first_obstruction_two.1
    subst L
    have cap := (OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard inside free).trans bound
    calc
      4*b*Z.card ≤4*b*35 := Nat.mul_le_mul_left _ cap
      _ = 140*b := by ring
      _ ≤19*a := h
      _ = a*19 := Nat.mul_comm ..
end FolkPrice
#print axioms FolkPrice.fails_on_every_tail
#print axioms FolkPrice.rational_sharp_of_size35
