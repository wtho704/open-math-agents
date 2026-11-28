import OMAStatements.S_oeis_a011558
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.IntervalCases

/-!
A binary expansion fixes the choice of all parts b, 2b, 4b, ... . For b ≥ 4,
choosing 1 and 2 independently realizes each of the remainders 0, 1, 2, 3
exactly once. Mathar's partition identity is the case b = 5.

Sources: https://oeis.org/A011558 and https://oeis.org/A084215
-/

open OMA.S_oeis_a011558

namespace OMA.BinaryParts

def small (p : Selection) : ℕ := p.one.toNat + 2 * p.two.toNat

def decode (r q : ℕ) : Selection :=
  ⟨decide (r % 2 = 1), decide (2 ≤ r), q.bitIndices.toFinset⟩

theorem small_lt (p : Selection) : small p < 4 := by
  obtain ⟨u, v, s⟩ := p
  cases u <;> cases v <;> simp [small]

theorem weight_split (b : ℕ) (p : Selection) :
    weight b p = small p + b * (∑ j ∈ p.exponents, 2 ^ j) := by
  rw [weight, ← Finset.mul_sum]
  rfl

theorem weight_mod (b : ℕ) (hb : 4 ≤ b) (p : Selection) : weight b p % b = small p := by
  rw [weight_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le (small_lt p) hb)]

theorem weight_div (b : ℕ) (hb : 4 ≤ b) (p : Selection) :
    weight b p / b = ∑ j ∈ p.exponents, 2 ^ j := by
  rw [weight_split, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (lt_of_lt_of_le (small_lt p) hb), Nat.zero_add]

/-- The remainder recovers the two small choices, and the quotient recovers
the high exponents as the positions of its binary ones. -/
theorem decode_weight (b : ℕ) (hb : 4 ≤ b) (p : Selection) :
    decode (weight b p % b) (weight b p / b) = p := by
  rw [weight_mod b hb, weight_div b hb]
  obtain ⟨u, v, s⟩ := p
  cases u <;> cases v <;> simp [small, decode]

theorem weight_decode (b n : ℕ) (hr : n % b < 4) :
    weight b (decode (n % b) (n / b)) = n := by
  have hs (r q : ℕ) (h : r < 4) : small (decode r q) = r := by
    interval_cases r <;> rfl
  rw [weight_split, hs _ _ hr]
  change n % b + b * (∑ j ∈ (n / b).bitIndices.toFinset, 2 ^ j) = n
  rw [Finset.sum_toFinset_bitIndices_two_pow, Nat.mod_add_div]

/-- Count the selections of distinct parts 1, 2, b, 2b, 4b, ... for every b ≥ 4. -/
theorem count_partitions (b : ℕ) (hb : 4 ≤ b) (n : ℕ) :
    ({p : Selection | weight b p = n} : Set Selection).ncard =
    if n % b < 4 then 1 else 0 := by
  by_cases hr : n % b < 4
  · rw [if_pos hr]
    apply Set.ncard_eq_one.mpr
    refine ⟨decode (n % b) (n / b), ?_⟩
    ext p
    change weight b p = n ↔ p = decode (n % b) (n / b)
    constructor
    · intro h
      rw [← h]
      exact (decode_weight b hb p).symm
    · rintro rfl
      exact weight_decode b n hr
  · rw [if_neg hr]
    have empty : {p : Selection | weight b p = n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      change weight b p = n at hp
      have hm := weight_mod b hb p
      rw [hp] at hm
      exact hr (hm.trans_lt (small_lt p))
    rw [empty, Set.ncard_empty]

/-- Multiplication by 1+x+x²+x³+x⁴ over the field of two elements gives
the numerator x+x³. Negative index terms are zero because a(0)=0. -/
theorem defining_series_coefficients (n : ℕ) :
    (a n + a (n - 1) + a (n - 2) + a (n - 3) + a (n - 4)) % 2 =
    if n = 1 ∨ n = 3 then 1 else 0 := by
  by_cases h : n < 4
  · interval_cases n <;> decide
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    rw [if_neg (by omega)]
    change (a (j + 4) + a (j + 3) + a (j + 2) + a (j + 1) + a j) % 2 = 0
    have ht := Nat.mod_lt j (show 0 < 5 by decide)
    generalize he : j % 5 = r at *
    interval_cases r <;> simp [a, Nat.add_mod, he]

end OMA.BinaryParts

theorem OMA.solution : type_of% @OMA.S_oeis_a011558.main := by
  intro n
  rw [OMA.BinaryParts.count_partitions 5 (by decide)]
  unfold a
  split <;> split <;> omega
