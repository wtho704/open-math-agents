import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-!
Eliminating v from the norm equation and the quartic gives
a^20 + 4 = 5 (2b - a^10)^2.  Use the Sophie Germain factorization
at r = a^5. Both odd factors are one more than a positive square,
but their coprimality forces one of them to be a square.
-/

namespace BealQuartic

private lemma gap {x : ℕ} (hx : 0 < x) : ¬ ∃ u : ℕ, x^2 + 1 = u^2 := by
  rintro ⟨u,hu⟩
  rcases le_or_gt u x with h|h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have h' := Nat.pow_le_pow_left (show x+1 ≤ u by omega) 2
    nlinarith

private lemma split {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hc : Nat.Coprime (x^2+1) (y^2+1))
    (he : (x^2+1) * (y^2+1) = 5*z^2) : False := by
  have hd : 5 ∣ (x^2+1) * (y^2+1) := ⟨_, he⟩
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hd with ⟨t,ht⟩|⟨t,ht⟩
  · have ht' : t ∣ x^2+1 := by rw [ht]; exact dvd_mul_left _ _
    have co := hc.symm.coprime_dvd_right ht'
    have h : (y^2+1)*t = z^2 := by rw [ht] at he; nlinarith
    exact gap hy (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) h)
  · have ht' : t ∣ y^2+1 := by rw [ht]; exact dvd_mul_left _ _
    have co := hc.coprime_dvd_right ht'
    have h : (x^2+1)*t = z^2 := by rw [ht] at he; nlinarith
    exact gap hx (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) h)

private lemma obstruct (r : ℕ) (hr : 2 ≤ r) (ho : Odd r) (w : ℤ)
    (h : (r:ℤ)^4 + 4 = 5*w^2) : False := by
  let P := (r-1)^2+1
  let Q := (r+1)^2+1
  have id : P * (r+2) = Q * (r-2) + 8 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hr
    unfold P Q
    rw [hn, show 2+n-1 = n+1 by omega, show 2+n-2 = n by omega]
    ring
  have h8 : Nat.gcd P Q ∣ 8 := by
    have h1 := dvd_mul_of_dvd_left (Nat.gcd_dvd_left P Q) (r+2)
    have h2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right P Q) (r-2)
    rw [id] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hodd : Odd P := by
    obtain ⟨k, hk⟩ := ho
    refine ⟨2*k^2, ?_⟩
    unfold P
    rw [show r-1 = 2*k by omega]
    ring
  have hc : P.Coprime Q := by
    have hp : P.Coprime 8 := (Nat.coprime_two_right.mpr hodd).pow_right 3
    have hh := (hp.coprime_dvd_right h8).gcd_eq_one
    rwa [Nat.gcd_eq_right (Nat.gcd_dvd_left P Q)] at hh
  have hpq : P*Q = 5*w.natAbs^2 := by
    unfold P Q
    zify [show 1 ≤ r by omega]
    rw [sq_abs, ← h]
    ring
  exact split (by omega : 0 < r-1) (by omega : 0 < r+1) hc hpq

lemma no_quartic {a b : ℕ} {v : ℤ} (ha : 7 ≤ a) (ho : Odd a)
    (hn : 4 * (b : ℤ) = (a : ℤ)^10 + 3 * v^2)
    (hq : (b : ℤ)^2 - 9*(b:ℤ)*v^2 + 9*v^4 = 1) : False := by
  apply obstruct (a^5) (le_trans (by decide : 2 ≤ 7^5) (Nat.pow_le_pow_left ha 5))
    ho.pow (2*(b:ℤ) - (a:ℤ)^10)
  push_cast
  calc
    ((a:ℤ)^5)^4 + 4 = ((a:ℤ)^10)^2 + 4 := by ring
    _ = _ := by
      rw [show (a:ℤ)^10 = 4 * (b:ℤ) - 3 * v^2 by linarith]
      linear_combination -4 * hq

end BealQuartic

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro a b t u v ha ho _ _ _ _ _ _ _ _ _ _ _ hn _ _ _ _ _ _ hq
  exact BealQuartic.no_quartic ha ho hn hq
