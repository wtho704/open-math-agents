import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1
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


/-- The geometric mean of the two smaller primes is at most K.
Consequently their reciprocal sum is at least 2/K. -/
private lemma tail_bound {x y z K : ℕ} (hK : 0 < K) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x*y*z ≤ K^3) : (K+2)*(x*y) ≤ K*((x+1)*(y+1)) := by
  have hprod : x*y ≤ K^2 := by
    by_cases hz : z ≤ K
    · simpa [pow_two] using Nat.mul_le_mul (hxy.trans (hyz.trans hz)) (hyz.trans hz)
    · exact Nat.le_of_mul_le_mul_right
        (calc x*y*K ≤ x*y*z := Nat.mul_le_mul_left _ (by omega)
              _ ≤ K^2*K := by simpa [pow_succ] using h) (by omega)
  have harm : 2*(x*y) ≤ K*(x+y) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      (2*(x*y))^2 = 4*(x*y)*(x*y) := by ring
      _ ≤ 4*K^2*(x*y) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod)
      _ = K^2*(4*x*y) := by ring
      _ ≤ K^2*(x+y)^2 := Nat.mul_le_mul_left _ (by zify; nlinarith [sq_nonneg ((x : ℤ) - y)])
      _ = _ := by ring
  nlinarith only [harm, Nat.zero_le K]


set_option maxHeartbeats 1200000 in
/-- Remove the largest prime. The product bound gives geometric mean at most 7517
for the other 2 free primes. Their divisor sums already preclude deficiency. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs0 ys data _ n bound _ defic
  rcases data with ⟨fixed0, tail, len⟩
  obtain ⟨⟨p0, e0⟩, xs1, ⟨_, hp, he0, _⟩, fixed1, rfl⟩ := List.forall₂_cons_left_iff.mp fixed0
  change 3 = p0 at hp
  subst p0
  change 2 ≤ e0 at he0
  obtain ⟨⟨p1, e1⟩, xs2, ⟨_, hp, he1, _⟩, fixed2, rfl⟩ := List.forall₂_cons_left_iff.mp fixed1
  change 5 = p1 at hp
  subst p1
  change 2 ≤ e1 at he1
  obtain ⟨⟨p2, e2⟩, xs3, ⟨_, hp, he2, _⟩, fixed3, rfl⟩ := List.forall₂_cons_left_iff.mp fixed2
  change 11 = p2 at hp
  subst p2
  change 2 ≤ e2 at he2
  obtain ⟨⟨p3, e3⟩, xs4, ⟨_, hp, he3, _⟩, fixed4, rfl⟩ := List.forall₂_cons_left_iff.mp fixed3
  change 67 = p3 at hp
  subst p3
  change 1 ≤ e3 at he3
  obtain ⟨⟨p4, e4⟩, xs5, ⟨_, hp, he4, _⟩, fixed5, rfl⟩ := List.forall₂_cons_left_iff.mp fixed4
  change 1291 = p4 at hp
  subst p4
  change 1 ≤ e4 at he4
  have := List.forall₂_nil_left_iff.mp fixed5
  subst xs5
  rcases ys with _ | ⟨⟨x, ex⟩, ys⟩
  · simp at len
  rcases ys with _ | ⟨⟨y, ey⟩, ys⟩
  · simp at len
  rcases ys with _ | ⟨⟨z, ez⟩, ys⟩
  · simp at len
  have : ys = [] := by simpa using len
  subst ys
  simp only [List.foldr_cons, List.foldr_nil] at tail
  obtain ⟨hx, _, px, _, hex, hy, _, py, _, hey, hz, _, pz, _, hez, _⟩ := tail
  change 1293 ≤ x at hx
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
  have hn : 0 < n := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    positivity
  have all : 2354880825 * (x*y) * z ∣ n := by
    rw [show 2354880825 * (x*y) * z = (3^2 * (5^2 * (11^2 * (67^1 * (1291^1 * (x^1 * (y^1 * z^1))))))) by ring]
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact (mul_dvd_mul (Nat.pow_dvd_pow 3 he0)
      (mul_dvd_mul (Nat.pow_dvd_pow 5 he1)
      (mul_dvd_mul (Nat.pow_dvd_pow 11 he2)
      (mul_dvd_mul (Nat.pow_dvd_pow 67 he3)
      (mul_dvd_mul (Nat.pow_dvd_pow 1291 he4)
      (mul_dvd_mul (Nat.pow_dvd_pow x hex)
      (mul_dvd_mul (Nat.pow_dvd_pow y hey) (Nat.pow_dvd_pow z hez))))))))
  have prodBound : x*y*z ≤ 7517^3 := by
    apply Nat.le_of_mul_le_mul_left (c := 2354880825) _ (by decide)
    rw [show 2354880825 * (x*y*z) = 2354880825 * (x*y) * z by ring]
    exact (Nat.le_of_dvd hn all).trans (bound.le.trans (by decide))
  have hsum := tail_bound (by decide : 0 < 7517) (show x ≤ y by omega) (show y ≤ z by omega) prodBound
  have base : sigma 1 2354880825 = 4708993744 := by
    rw [show 2354880825 = 3^2 * 5^2 * 11^2 * 67^1 * 1291^1 by decide]
    rw [sigma_mul (by decide : Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1) (1291^1))]
    rw [sigma_mul (by decide : Nat.Coprime (3^2 * 5^2 * 11^2) (67^1))]
    rw [sigma_mul (by decide : Nat.Coprime (3^2 * 5^2) (11^2))]
    rw [sigma_mul (by decide : Nat.Coprime (3^2) (5^2))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1291)]
    norm_num [Finset.sum_range_succ]
  have copBase (p : ℕ) (hp : p.Prime) (hle : 1291 < p) : Nat.Coprime 2354880825 p := by
    rw [show 2354880825 = 3^2 * 5^2 * 11^2 * 67^1 * 1291^1 by decide]
    have c0 := ((Nat.coprime_primes (by norm_num : Nat.Prime 3) hp).mpr (by omega)).pow_left 2
    have c1 := ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hp).mpr (by omega)).pow_left 2
    have c2 := ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hp).mpr (by omega)).pow_left 2
    have c3 := ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hp).mpr (by omega)).pow_left 1
    have c4 := ((Nat.coprime_primes (by norm_num : Nat.Prime 1291) hp).mpr (by omega)).pow_left 1
    exact (((c0.mul_left c1).mul_left c2).mul_left c3).mul_left c4
  have copx := copBase x px (by omega)
  have copy := copBase y py (by omega)
  have copxy : Nat.Coprime x y := (Nat.coprime_primes px py).mpr (by omega)
  have hsig : sigma 1 (2354880825 * (x*y)) = 4708993744 * ((x+1)*(y+1)) := by
    rw [sigma_mul (copx.mul_right copy), base]
    rw [sigma_mul copxy, sigma_prime px, sigma_prime py]
  apply proper_bound (K := 7517) (m := 2) (S := 4708993744) defic hn
    (by positivity : 0 < 2354880825 * (x*y)) pz.one_lt all (by decide) (by decide)
  rw [hsig]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    Nat.mul_le_mul_left 4708993744 hsum
