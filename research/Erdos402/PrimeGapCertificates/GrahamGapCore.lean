import Mathlib
import Mathlib.Tactic.ReduceModChar

namespace GrahamPrimeGaps

private theorem primeDvdListProd {q : ℕ} (hq : q.Prime) {xs : List ℕ}
    (hd : q ∣ xs.prod) : ∃ x ∈ xs, q ∣ x := by
  induction xs with
  | nil =>
    exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hdy⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hdy⟩

theorem primeOfLucasCertificate (p base : ℕ) (factors : List (ℕ × ℕ))
    (hprod : (factors.map fun t => t.1 ^ t.2).prod = p - 1)
    (hpow : (base : ZMod p) ^ (p - 1) = 1)
    (hfactors : ∀ t ∈ factors, t.1.Prime ∧ (base : ZMod p) ^ ((p - 1) / t.1) ≠ 1) :
    p.Prime := by
  refine lucas_primality p _ hpow ?_
  intro q hq hqd
  rw [← hprod] at hqd
  obtain ⟨y, hy, hqY⟩ := primeDvdListProd hq hqd
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  obtain ⟨htPrime, htTest⟩ := hfactors t ht
  have he := (Nat.prime_dvd_prime_iff_eq hq htPrime).mp (hq.dvd_of_dvd_pow hqY)
  simpa only [he] using htTest

theorem certifyGapIntervals (low high : ℕ) (rows : List ({p : ℕ // p.Prime} × ℕ))
    (hChecked :
      rows.foldr (fun row rest start =>
        decide (row.1.val ≤ start ∧ start ≤ row.2 ∧
          (3 * (row.2 - row.1.val)) ^ 2 ≤ row.1.val) && rest (row.2 + 1))
        (fun start => decide (high < start)) low = true) :
    ∀ x : ℕ, low ≤ x → x ≤ high →
      ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (3 * (x - p)) ^ 2 ≤ x := by
  induction rows generalizing low with
  | nil =>
    simp only [List.foldr_nil, decide_eq_true_eq] at hChecked
    intro x hlow hhigh
    omega
  | cons row rows ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_eq] at hChecked
    rcases hChecked with ⟨⟨hstart, _hfinish, hgap⟩, hrest⟩
    intro x hlow hhigh
    by_cases hx : x ≤ row.2
    · have hpx : row.1.val ≤ x := hstart.trans hlow
      have hle : (3 * (x - row.1.val)) ^ 2 ≤ (3 * (row.2 - row.1.val)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hx _)) _
      exact ⟨row.1.val, row.1.property, hpx, hle.trans (hgap.trans hpx)⟩
    · exact ih (row.2 + 1) hrest x (by omega) hhigh

end GrahamPrimeGaps
