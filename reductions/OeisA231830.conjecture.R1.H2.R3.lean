import OMAReductions.R_OeisA231830_conjecture_R1

/-! A reduction using the cubic orbit bound and the verified intermediate prime band. -/

-- Credit: @wtho704
-- The cubic x ↦ x^3 + x bounds the number of nonzero squared states.
-- A separate finite certificate excludes squares of primes up to 100000.

namespace OMA.R_OeisA231830_conjecture_R1_H2_R3

open OeisA231830

private theorem a_pos (n : ℕ) : 0 < a n := by
  cases n with
  | zero => exact Nat.one_pos
  | succ n =>
    cases n with
    | zero => decide
    | succ n => exact Nat.zero_lt_succ _

private theorem recurrence_mod (m n : ℕ) :
    let x := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) n
    a (n + 1) % m = (x + 1) % m := by
  let x := fun k => Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) k
  have hEq (k : ℕ) : a (k + 1) - 1 ≡ x k [MOD m] := by
    induction k with
    | zero => exact (Nat.mod_modEq 4 m).symm
    | succ k ih =>
      have hpos : 1 ≤ a (k + 1) := a_pos _
      have hc : a (k + 1) ≡ x k + 1 [MOD m] := by
        simpa only [Nat.sub_add_cancel hpos] using ih.add_right 1
      change (a (k + 1) - 1) * a (k + 1) ^ 2 + 1 - 1 ≡
        (x k * (x k + 1) ^ 2) % m [MOD m]
      rw [Nat.add_sub_cancel]
      exact (ih.mul (hc.pow 2)).trans (Nat.mod_modEq _ _).symm
  simpa only [Nat.ModEq, Nat.sub_add_cancel (a_pos (n + 1))] using (hEq n).add_right 1

/-- A prime dividing a term bounds the index by a third of the prime. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → 5 ≤ p → p ∣ a n → 3 * n ≤ p

/-- Finite coverage above the parent reduction's cutoff. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → 1000 < p → p ≤ 100000 → ¬ p ^ 2 ∣ a n

/-- The remaining prime range with the shorter orbit test. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 100000 < p → ∀ n : ℕ, 3 * (n + 1) ≤ p →
    let m := p ^ 2
    let x := Nat.rec (motive := fun _ => ℕ) (4 % m) (fun _ x => (x * (x + 1) ^ 2) % m) n
    (x + 1) % m ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_OeisA231830_conjecture_R1.H2 := by
  intro hCut hBand hTail p hp hmod hlo n _
  dsimp only
  intro hz
  have hd : p ^ 2 ∣ a (n + 1) := Nat.dvd_of_mod_eq_zero ((recurrence_mod (p ^ 2) n).trans hz)
  by_cases hhi : p ≤ 100000
  · exact hBand p (n + 1) hp hlo hhi hd
  · have hpd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    exact hTail p hp hmod (by omega) n (hCut p (n + 1) hp (by omega) hpd) hz

end OMA.R_OeisA231830_conjecture_R1_H2_R3
