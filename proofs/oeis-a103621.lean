import OMAStatements.S_oeis_a103621
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Peter Munn identified the exceptional input 2^37 - 37 in the OEIS entry.
The eight residues below describe the actual orbit up to that input. They
certify the first failure of both conjectures without enumerating the orbit.

Sources: https://oeis.org/A103621 and https://oeis.org/A102370
-/

open OMA.S_oeis_a103621

namespace OMA.SlopingBinary

/-- The conjectured block starts at 7 and translates by 64 every eight steps. -/
def offset : ℕ → ℕ
  | 0 => 7
  | 1 => 9
  | 2 => 11
  | 3 => 13
  | 4 => 23
  | 5 => 25
  | 6 => 27
  | _ => 61

def model (j : ℕ) : ℕ := 64 * (j / 8) + offset (j % 8)

def increment : ℕ → ℕ
  | 3 | 7 => 10
  | 6 => 34
  | _ => 2

def contribution (x i : ℕ) : ℕ :=
  if (x + (i + 1)) % 2 ^ (i + 1) = 0 then 2 ^ (i + 1) else 0

def lowJump (x : ℕ) : ℕ := ∑ i ∈ Finset.range 5, contribution x i

theorem lowJump_period (q r : ℕ) : lowJump (64 * q + r) = lowJump r := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hd : 2 ^ (i + 1) ∣ 64 := Nat.pow_dvd_pow 2 (show i + 1 ≤ 6 by omega)
  have hm : (64 * q + r + (i + 1)) % 2 ^ (i + 1) = (r + (i + 1)) % 2 ^ (i + 1) := by
    rw [Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd q),
      Nat.zero_add, Nat.mod_mod]
  simp only [contribution, hm]

theorem lowJump_offset (r : ℕ) (hr : r < 8) : lowJump (offset r) = increment r := by
  interval_cases r <;> decide

/-- Before the exceptional input, bits 6 through 36 cannot contribute on
these residues. Bit 37 cannot contribute yet, and every higher bit is absent. -/
theorem sloping_block (q r : ℕ) (hr : r < 8)
    (hx : 64 * q + offset r < 137438953435) :
    sloping (64 * q + offset r) = 64 * q + offset r + increment r := by
  by_cases hq : q = 0
  · subst q
    interval_cases r <;> decide
  let x := 64 * q + offset r
  have hxpos : x ≠ 0 := by dsimp [x]; omega
  have hlo : 4 ≤ x.log2 := (Nat.le_log2 hxpos).2 (by dsimp [x]; omega)
  have hhi : x.log2 < 37 := (Nat.log2_lt hxpos).2 (by dsimp [x]; omega)
  have hsum : lowJump x = ∑ i ∈ Finset.range (x.log2 + 1), contribution x i := by
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_range] at *
      omega
    · intro i hi hnot
      simp only [Finset.mem_range] at hi hnot
      apply if_neg
      intro hzero
      by_cases h37 : i + 1 = 37
      · have hlt : x + (i + 1) < 2 ^ (i + 1) := by rw [h37]; dsimp [x]; omega
        rw [Nat.mod_eq_of_lt hlt] at hzero
        omega
      · have hd : 64 ∣ 2 ^ (i + 1) := Nat.pow_dvd_pow 2 (show 6 ≤ i + 1 by omega)
        have hz := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero hzero))
        dsimp [x] at hz
        interval_cases r <;> simp only [offset] at hz <;> omega
  change x + (∑ i ∈ Finset.range (x.log2 + 1), contribution x i) = x + increment r
  rw [← hsum, lowJump_period, lowJump_offset r hr]

theorem model_succ (j : ℕ) : model (j + 1) = model j + increment (j % 8) := by
  have hmod : (j + 1) % 8 = (j % 8 + 1) % 8 := by omega
  have hlt : j % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold model
  rw [hmod]
  generalize he : j % 8 = r at *
  interval_cases r <;> simp [offset, increment] <;> omega

theorem model_eight (j : ℕ) : model (j + 8) = model j + 64 := by
  have hmod : (j + 8) % 8 = j % 8 := by omega
  have hdiv : (j + 8) / 8 = j / 8 + 1 := by omega
  simp only [model, hmod, hdiv, Nat.mul_add, Nat.mul_one]
  omega

theorem model_before (j : ℕ) (hj : j < 17179869182) : model j < 137438953435 := by
  have hlt : j % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold model
  generalize he : j % 8 = r at *
  interval_cases r <;> simp only [offset] <;> omega

/-- Exact agreement through time 2^34 - 2, indexed from the seed at time 0. -/
theorem orbit_until (j : ℕ) (hj : j ≤ 17179869182) : orbit j = model j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [orbit, ih (by omega), model_succ]
    exact sloping_block (j / 8) (j % 8) (Nat.mod_lt _ (by decide)) (model_before j (by omega))

theorem orbit_exception : orbit 17179869183 = 274877906941 := by
  change sloping (orbit 17179869182) = _
  rw [orbit_until 17179869182 (by decide)]
  change sloping 137438953435 = _
  decide

theorem recurrence_before (n : ℕ) (hn : 9 < n) (ht : n < 2 ^ 34) :
    a n + a (n - 9) = a (n - 1) + a (n - 8) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  change orbit (j + 9) + orbit j = orbit (j + 8) + orbit (j + 1)
  rw [orbit_until (j + 9) (by omega), orbit_until j (by omega),
    orbit_until (j + 8) (by omega), orbit_until (j + 1) (by omega)]
  have h : model (j + 9) = model (j + 1) + 64 := model_eight (j + 1)
  have h' := model_eight j
  omega

theorem numerator_after (n : ℕ) (hn : 9 < n) : numerator n = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  rfl

theorem generating_before (n : ℕ) (ht : n < 2 ^ 34) :
    a n + a (n - 9) = numerator n + a (n - 1) + a (n - 8) := by
  by_cases hn : 9 < n
  · simpa [numerator_after n hn] using recurrence_before n hn ht
  · have hsmall : n ≤ 9 := by omega
    clear ht hn
    interval_cases n <;> decide

theorem forecast_model (n : ℕ) (hn : 9 < n) (ht : n ≤ 2 ^ 34) :
    a (n - 1) + a (n - 8) - a (n - 9) =
    model (n - 2) + model (n - 9) - model (n - 10) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  change orbit (j + 8) + orbit (j + 1) - orbit j = model (j + 8) + model (j + 1) - model j
  rw [orbit_until (j + 8) (by omega), orbit_until (j + 1) (by omega),
    orbit_until j (by omega)]

/-- At index 2^34 the true value is 2^38 - 3 and the recurrence gives 2^37 - 3. -/
theorem boundary_values :
    a (2 ^ 34) = 2 ^ 38 - 3 ∧
    a (2 ^ 34 - 1) + a (2 ^ 34 - 8) - a (2 ^ 34 - 9) = 2 ^ 37 - 3 := by
  constructor
  · exact orbit_exception
  · exact (forecast_model (2 ^ 34) (by decide) (by decide)).trans (by decide)

theorem recurrence_fails :
    a (2 ^ 34) + a (2 ^ 34 - 9) ≠ a (2 ^ 34 - 1) + a (2 ^ 34 - 8) := by
  intro heq
  have consequence {w x y z actual forecast : ℕ}
      (h₁ : w = actual) (h₂ : x + y - z = forecast) (h₃ : w + z = x + y) :
      actual = forecast := by omega
  exact (by decide : (2 : ℕ) ^ 38 - 3 ≠ 2 ^ 37 - 3)
    (consequence boundary_values.1 boundary_values.2 heq)

theorem generating_fails :
    a (2 ^ 34) + a (2 ^ 34 - 9) ≠
      numerator (2 ^ 34) + a (2 ^ 34 - 1) + a (2 ^ 34 - 8) := by
  intro h
  have convertCoefficient (n : ℕ) (hn : 9 < n)
      (hc : a n + a (n - 9) = numerator n + a (n - 1) + a (n - 8)) :
      a n + a (n - 9) = a (n - 1) + a (n - 8) := by
    rwa [numerator_after n hn, Nat.zero_add] at hc
  exact recurrence_fails (convertCoefficient (2 ^ 34) (by decide) h)

end OMA.SlopingBinary

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103621.main) := by
  intro h
  exact OMA.SlopingBinary.recurrence_fails (h.1 (2 ^ 34) (by decide))
