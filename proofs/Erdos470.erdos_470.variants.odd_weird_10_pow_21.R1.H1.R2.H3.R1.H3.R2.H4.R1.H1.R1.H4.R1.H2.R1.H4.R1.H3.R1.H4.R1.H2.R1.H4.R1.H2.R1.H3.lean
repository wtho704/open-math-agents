import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

open ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

private lemma sigma_mul {a b : ℕ} (h : a.Coprime b) :
    sigma 1 (a*b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

/-- Use only one copy of each of the first few large primes.
The omitted prime r witnesses that this divisor is proper. -/
private lemma proper_bound {n A P r K m S : ℕ}
    (defic : ∀ d ∈ n.properDivisors, d.Deficient)
    (hn : 0 < n) (hd : 0 < A * P) (hr : 1 < r) (dvd : A * P * r ∣ n)
    (hK : 0 < K) (enough : 2 * A * K ≤ S * (K + m))
    (lower : S * (K + m) * P ≤ K * sigma 1 (A * P)) : False := by
  have hlt : A * P < n :=
    lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hr hd) (Nat.le_of_dvd hn dvd)
  have h := defic (A * P) (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right _ _) dvd, hlt⟩)
  unfold Nat.Deficient at h
  have hσ : sigma 1 (A * P) < 2 * (A * P) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right h _
  apply (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_left hσ hK))
  calc
    K * (2 * (A * P)) = 2 * A * K * P := by ring
    _ ≤ S * (K + m) * P := Nat.mul_le_mul_right _ enough
    _ ≤ _ := lower

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H1.lean#L23-L30 (via LTS Wiki)
private lemma am_gm_3 (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  zify
  have h1 : 0 ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have h2 : 0 ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h3 : 0 ≤ (b : ℤ) * ((c : ℤ) - a) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h4 : 0 ≤ (c : ℤ) * ((a : ℤ) - b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  nlinarith

/-- The geometric mean of the three smaller primes is at most K.
Apply AM–GM to the three pair products to bound the reciprocal sum. -/
private lemma tail_bound {x y z w K : ℕ} (hK : 0 < K) (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w)
    (h : x*y*z*w ≤ K^4) : (K+3)*(x*y*z) ≤ K*((x+1)*(y+1)*(z+1)) := by
  have hprod : x*y*z ≤ K^3 := by
    by_cases hw : w ≤ K
    · have hz := hzw.trans hw
      have hy := hyz.trans hz
      simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul (hxy.trans hy) hy) hz
    · exact Nat.le_of_mul_le_mul_right
        (calc x*y*z*K ≤ x*y*z*w := Nat.mul_le_mul_left _ (by omega)
              _ ≤ K^3*K := by simpa [pow_succ] using h) (by omega)
  have harm : 3*(x*y*z) ≤ K*(x*y+y*z+z*x) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      (3*(x*y*z))^3 = x*y*z*(27*(x*y)*(y*z)*(z*x)) := by ring
      _ ≤ K^3 * (x*y+y*z+z*x)^3 := Nat.mul_le_mul hprod (am_gm_3 _ _ _)
      _ = _ := by ring
  nlinarith only [harm, Nat.zero_le (K*(x+y+z+1))]


set_option maxHeartbeats 1200000 in
/-- Remove the largest prime. The product bound gives geometric mean at most 2773
for the other 3 free primes. Their divisor sums already preclude deficiency. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro xs0 ys data _ n bound _ defic
  rcases data with ⟨fixed0, tail, len⟩
  obtain ⟨⟨p0, e0⟩, xs1, ⟨_, hp, he0, _⟩, fixed1, rfl⟩ := List.forall₂_cons_left_iff.mp fixed0
  change 3 = p0 at hp
  subst p0
  change 4 ≤ e0 at he0
  obtain ⟨⟨p1, e1⟩, xs2, ⟨_, hp, he1, _⟩, fixed2, rfl⟩ := List.forall₂_cons_left_iff.mp fixed1
  change 5 = p1 at hp
  subst p1
  change 2 ≤ e1 at he1
  obtain ⟨⟨p2, e2⟩, xs3, ⟨_, hp, he2, _⟩, fixed3, rfl⟩ := List.forall₂_cons_left_iff.mp fixed2
  change 13 = p2 at hp
  subst p2
  change 1 ≤ e2 at he2
  obtain ⟨⟨p3, e3⟩, xs4, ⟨_, hp, he3, _⟩, fixed4, rfl⟩ := List.forall₂_cons_left_iff.mp fixed3
  change 643 = p3 at hp
  subst p3
  change 1 ≤ e3 at he3
  have := List.forall₂_nil_left_iff.mp fixed4
  subst xs4
  rcases ys with _ | ⟨⟨x, ex⟩, ys⟩
  · simp at len
  rcases ys with _ | ⟨⟨y, ey⟩, ys⟩
  · simp at len
  rcases ys with _ | ⟨⟨z, ez⟩, ys⟩
  · simp at len
  rcases ys with _ | ⟨⟨w, ew⟩, ys⟩
  · simp at len
  have : ys = [] := by simpa using len
  subst ys
  simp only [List.foldr_cons, List.foldr_nil] at tail
  obtain ⟨hx, _, px, _, hex, hy, _, py, _, hey, hz, _, pz, _, hez, hw, _, pw, _, hew, _⟩ := tail
  change 645 ≤ x at hx
  change Nat.Prime x at px
  change 0 < ex at hex
  have hxpos := px.pos
  change x + 2 ≤ y at hy
  change Nat.Prime y at py
  change 0 < ey at hey
  have hypos := py.pos
  change y + 2 ≤ z at hz
  change Nat.Prime z at pz
  change 0 < ez at hez
  have hzpos := pz.pos
  change z + 2 ≤ w at hw
  change Nat.Prime w at pw
  change 0 < ew at hew
  have hwpos := pw.pos
  have hn : 0 < n := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    positivity
  have all : 16926975 * (x*y*z) * w ∣ n := by
    rw [show 16926975 * (x*y*z) * w = (3^4 * (5^2 * (13^1 * (643^1 * (x^1 * (y^1 * (z^1 * w^1))))))) by ring]
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact (mul_dvd_mul (Nat.pow_dvd_pow 3 he0)
      (mul_dvd_mul (Nat.pow_dvd_pow 5 he1)
      (mul_dvd_mul (Nat.pow_dvd_pow 13 he2)
      (mul_dvd_mul (Nat.pow_dvd_pow 643 he3)
      (mul_dvd_mul (Nat.pow_dvd_pow x hex)
      (mul_dvd_mul (Nat.pow_dvd_pow y hey)
      (mul_dvd_mul (Nat.pow_dvd_pow z hez) (Nat.pow_dvd_pow w hew))))))))
  have prodBound : x*y*z*w ≤ 2773^4 := by
    apply Nat.le_of_mul_le_mul_left (c := 16926975) _ (by decide)
    rw [show 16926975 * (x*y*z*w) = 16926975 * (x*y*z) * w by ring]
    exact (Nat.le_of_dvd hn all).trans (bound.le.trans (by decide))
  have hsum := tail_bound (by decide : 0 < 2773) (show x ≤ y by omega) (show y ≤ z by omega) (show z ≤ w by omega) prodBound
  have base : sigma 1 16926975 = 33819016 := by
    rw [show 16926975 = 3^4 * 5^2 * 13^1 * 643^1 by decide]
    rw [sigma_mul (by decide : Nat.Coprime (3^4 * 5^2 * 13^1) (643^1))]
    rw [sigma_mul (by decide : Nat.Coprime (3^4 * 5^2) (13^1))]
    rw [sigma_mul (by decide : Nat.Coprime (3^4) (5^2))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 643)]
    norm_num [Finset.sum_range_succ]
  have copBase (p : ℕ) (hp : p.Prime) (hle : 643 < p) : Nat.Coprime 16926975 p := by
    rw [show 16926975 = 3^4 * 5^2 * 13^1 * 643^1 by decide]
    have c0 := ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hp).mpr (by omega)).pow_left 4
    have c1 := ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hp).mpr (by omega)).pow_left 2
    have c2 := ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hp).mpr (by omega)).pow_left 1
    have c3 := ((Nat.coprime_primes (by norm_num : Nat.Prime 643) hp).mpr (by omega)).pow_left 1
    exact ((c0.mul_left c1).mul_left c2).mul_left c3
  have copx := copBase x px (by omega)
  have copy := copBase y py (by omega)
  have copz := copBase z pz (by omega)
  have copxy : Nat.Coprime x y := (Nat.coprime_primes px py).mpr (by omega)
  have copxz : Nat.Coprime x z := (Nat.coprime_primes px pz).mpr (by omega)
  have copyz : Nat.Coprime y z := (Nat.coprime_primes py pz).mpr (by omega)
  have hsig : sigma 1 (16926975 * (x*y*z)) = 33819016 * ((x+1)*(y+1)*(z+1)) := by
    rw [sigma_mul ((copx.mul_right copy).mul_right copz), base]
    rw [sigma_mul (copxz.mul_left copyz)]
    rw [sigma_mul copxy, sigma_prime px, sigma_prime py, sigma_prime pz]
  apply proper_bound (K := 2773) (m := 3) (S := 33819016) defic hn
    (by positivity : 0 < 16926975 * (x*y*z)) pw.one_lt all (by decide) (by decide)
  rw [hsig]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    Nat.mul_le_mul_left 33819016 hsum
