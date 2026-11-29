import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-!
# Further exponent restrictions for the repeated-257 branch

Each residue exclusion is witnessed by a prime divisor of the applicable
power sum and, when needed, a short chain of prime divisors of successors.
The numerical certificates use modular exponentiation and Lucas primality
in Lean. The simple primes 5, 19 and 223 already supply 3, 5 and 7.
-/

namespace OMA.ExponentGaps257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

private theorem prime_from_factors (p a : ℕ) (F : List (ℕ × ℕ))
    (hF : p - 1 = (F.map fun g => g.1 ^ g.2).prod)
    (hprime : ∀ g ∈ F, g.1.Prime) (hpower : (a : ZMod p) ^ (p - 1) = 1)
    (horder : ∀ g ∈ F, (a : ZMod p) ^ ((p - 1) / g.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpower (fun q hq hd => ?_)
  rw [hF] at hd
  obtain ⟨x, hx, hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprime g hg)).mp (hq.dvd_of_dvd_pow hxq)
  subst q
  exact horder g hg

private theorem prime_22253377 : Nat.Prime 22253377 := by norm_num

set_option maxRecDepth 12000 in
private theorem prime_4278255361 : Nat.Prime 4278255361 := by
  apply prime_from_factors 4278255361 23
    [(2, 8), (3, 1), (5, 1), (17, 1), (65537, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (23 : ZMod 4278255361) ^ 4278255360 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_2139127681 : Nat.Prime 2139127681 := by
  apply prime_from_factors 2139127681 14
    [(2, 7), (3, 1), (5, 1), (17, 1), (65537, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (14 : ZMod 2139127681) ^ 2139127680 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply prime_from_factors 78919881726271091143763623681 47
    [(2, 8), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (47 : ZMod 78919881726271091143763623681) ^ 78919881726271091143763623680 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply prime_from_factors 39459940863135545571881811841 23
    [(2, 7), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (23 : ZMod 39459940863135545571881811841) ^ 39459940863135545571881811840 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply prime_from_factors 19729970431567772785940905921 22
    [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (22 : ZMod 19729970431567772785940905921) ^ 19729970431567772785940905920 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply prime_from_factors 9864985215783886392970452961 22
    [(2, 5), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (22 : ZMod 9864985215783886392970452961) ^ 9864985215783886392970452960 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_549675408461419937 : Nat.Prime 549675408461419937 := by
  apply prime_from_factors 549675408461419937 3
    [(2, 5), (23, 1), (79, 1), (3388727, 1), (2789747, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (3 : ZMod 549675408461419937) ^ 549675408461419936 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_18093927039368350337 : Nat.Prime 18093927039368350337 := by
  apply prime_from_factors 18093927039368350337 3
    [(2, 7), (41, 1), (139, 1), (554887, 1), (44701249, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (3 : ZMod 18093927039368350337) ^ 18093927039368350336 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  apply prime_from_factors 25342605037666235678081 3
    [(2, 7), (5, 1), (59, 1), (69439, 1), (41771, 1), (231388057, 1)]
  · decide +kernel
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_22253377 | norm_num
  · change (3 : ZMod 25342605037666235678081) ^ 25342605037666235678080 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

private abbrev Balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p

/-- Odd-multiple exclusions for the exponent of two when 5 and 19 are already
present as simple primes. -/
theorem odd_multiplier_exclusions {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∈ P) (h19 : 19 ∈ P) (E : Balance a e P) :
    ∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} : Finset ℕ), a % (16*d) ≠ 8*d := by
  have hz : Nat.Prime 257 := by norm_num
  have hKernel (p : ℕ) (hp : p.Prime) (hd : p ∣ 257 ^ e) : p ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨supply, numerator, unique, -, -, square, -, -⟩ := facts hP hKernel E
  have enter {q d : ℕ} (hp : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hdiv : q ∣ 1 + 2 ^ (8*d)) (hm : a % (16*d) = 8*d) : q ∈ P := by
    have hm' : a % (2*(8*d)) = 8*d := by
      simpa only [← mul_assoc, show (2 : ℕ) * 8 = 16 by decide] using hm
    have hd := hdiv.trans (one_add_pow_dvd_of_odd_mul (z := 2) hm')
    exact numerator q hp hq2 (by simpa only [Finset.mem_singleton] using hqz)
      (by simpa only [add_comm] using hd)
  have next {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hp : p ∈ P) (hd : q ∣ p+1) : q ∈ P :=
    supply q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have clash {p : ℕ} (hp : p ∈ P) (hd : 3 ∣ p + 1) (hne : p ≠ 5) : False :=
    hne (unique 3 (by norm_num) (by decide) (by decide) p hp 5 h5 hd (by decide))
  have clash19 {p : ℕ} (hp : p ∈ P) (hd : 5 ∣ p + 1) (hne : p ≠ 19) : False :=
    hne (unique 5 (by norm_num) (by decide) (by decide) p hp 19 h19 hd (by decide))
  have sq {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hp : p ∈ P) (hd : q*q ∣ p+1) : False :=
    square q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  intro d hd hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := enter (q := 97) (d := 3) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact sq (q := 7) (by norm_num) (by decide) (by decide) h0 (by decide)
  · have h0 := enter (q := 4278255361) (d := 5) prime_4278255361 (by decide) (by decide)
      (by decide +kernel) hm
    have h1 := next (q := 2139127681) prime_2139127681 (by decide) (by decide) h0 (by decide)
    have h2 := next (q := 101) (by norm_num) (by decide) (by decide) h1 (by decide)
    exact clash h2 (by decide) (by decide)
  · have h0 := enter (q := 5153) (d := 7) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)
  · have h0 := enter (q := 229153) (d := 11) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    have h1 := next (q := 114577) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := next (q := 59) (by norm_num) (by decide) (by decide) h1 (by decide)
    exact clash h2 (by decide) (by decide)
  · have h0 := enter (q := 78919881726271091143763623681) (d := 13) prime_78919881726271091143763623681 (by decide) (by decide)
      (by decide +kernel) hm
    have h1 := next (q := 39459940863135545571881811841) prime_39459940863135545571881811841 (by decide) (by decide) h0 (by decide)
    have h2 := next (q := 19729970431567772785940905921) prime_19729970431567772785940905921 (by decide) (by decide) h1 (by decide)
    have h3 := next (q := 9864985215783886392970452961) prime_9864985215783886392970452961 (by decide) (by decide) h2 (by decide)
    have h4 := next (q := 11) (by norm_num) (by decide) (by decide) h3 (by decide)
    exact clash h4 (by decide) (by decide)
  · have h0 := enter (q := 383521) (d := 17) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    have h1 := next (q := 113) (by norm_num) (by decide) (by decide) h0 (by decide)
    exact clash h1 (by decide) (by decide)
  · have h0 := enter (q := 27361) (d := 19) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    have h1 := next (q := 13681) (by norm_num) (by decide) (by decide) h0 (by decide)
    have h2 := next (q := 6841) (by norm_num) (by decide) (by decide) h1 (by decide)
    have h3 := next (q := 11) (by norm_num) (by decide) (by decide) h2 (by decide)
    exact clash h3 (by decide) (by decide)
  · have h0 := enter (q := 549675408461419937) (d := 23) prime_549675408461419937 (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)
  · have h0 := enter (q := 929) (d := 29) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)
  · have h0 := enter (q := 8929) (d := 31) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact clash19 h0 (by decide) (by decide)
  · have h0 := enter (q := 80513) (d := 37) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact sq (q := 3) (by norm_num) (by decide) (by decide) h0 (by decide)
  · have h0 := enter (q := 18093927039368350337) (d := 41) prime_18093927039368350337 (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)
  · have h0 := enter (q := 4129) (d := 43) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact clash19 h0 (by decide) (by decide)
  · have h0 := enter (q := 3308801) (d := 47) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)
  · have h0 := enter (q := 1697) (d := 53) (by norm_num) (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)
  · have h0 := enter (q := 25342605037666235678081) (d := 59) prime_25342605037666235678081 (by decide) (by decide)
      (by decide +kernel) hm
    exact clash h0 (by decide) (by decide)

set_option maxRecDepth 12000 in
private theorem prime_10272247 : Nat.Prime 10272247 := by
  refine prime_from_factors 10272247 3 [(2, 1), (3, 1), (83, 1), (20627, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 10272247) ^ 10272246 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_41088989 : Nat.Prime 41088989 := by
  refine prime_from_factors 41088989 2 [(2, 2), (10272247, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · exact by norm_num
    · exact prime_10272247
  · change (2 : ZMod 41088989) ^ 41088988 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_23913791599 : Nat.Prime 23913791599 := by
  refine prime_from_factors 23913791599 3 [(2, 1), (3, 1), (97, 1), (41088989, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_41088989
  · change (3 : ZMod 23913791599) ^ 23913791598 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_30003977429 : Nat.Prime 30003977429 := by
  refine prime_from_factors 30003977429 2 [(2, 2), (107, 1), (1051, 1), (66701, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 30003977429) ^ 30003977428 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_11795239 : Nat.Prime 11795239 := by
  refine prime_from_factors 11795239 6 [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (379, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (6 : ZMod 11795239) ^ 11795238 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_39654649898881 : Nat.Prime 39654649898881 := by
  refine prime_from_factors 39654649898881 11 [(2, 7), (3, 1), (5, 1), (17, 1), (103, 1), (11795239, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_11795239
  · change (11 : ZMod 39654649898881) ^ 39654649898880 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine prime_from_factors 406910649418155548474076559 3 [(2, 1), (3, 2), (19, 1), (30003977429, 1), (39654649898881, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_30003977429
    · exact prime_39654649898881
  · change (3 : ZMod 406910649418155548474076559) ^ 406910649418155548474076558 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine prime_from_factors 1035817877926014488587133818491976759389034764353 3 [(2, 6), (23, 1), (29, 1), (61, 1), (40879, 1), (23913791599, 1), (406910649418155548474076559, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_23913791599
    · exact prime_406910649418155548474076559
  · change (3 : ZMod 1035817877926014488587133818491976759389034764353) ^ 1035817877926014488587133818491976759389034764352 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_14254355329 : Nat.Prime 14254355329 := by
  refine prime_from_factors 14254355329 13 [(2, 7), (3, 1), (71, 1), (522827, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (13 : ZMod 14254355329) ^ 14254355328 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_2643581 : Nat.Prime 2643581 := by
  refine prime_from_factors 2643581 2 [(2, 2), (5, 1), (131, 1), (1009, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 2643581) ^ 2643580 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_31722973 : Nat.Prime 31722973 := by
  refine prime_from_factors 31722973 5 [(2, 2), (3, 1), (2643581, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_2643581
  · change (5 : ZMod 31722973) ^ 31722972 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  refine prime_from_factors 32871186029052837857 3 [(2, 5), (13, 1), (73, 1), (163, 1), (209333, 1), (31722973, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_31722973
  · change (3 : ZMod 32871186029052837857) ^ 32871186029052837856 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine prime_from_factors 286297736737 7 [(2, 5), (3, 1), (11, 1), (79, 2), (43441, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (7 : ZMod 286297736737) ^ 286297736736 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_2607359 : Nat.Prime 2607359 := by
  refine prime_from_factors 2607359 29 [(2, 1), (13, 1), (17, 2), (347, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (29 : ZMod 2607359) ^ 2607358 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_15751691 : Nat.Prime 15751691 := by
  refine prime_from_factors 15751691 2 [(2, 1), (5, 1), (17, 1), (92657, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 15751691) ^ 15751690 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  refine prime_from_factors 3508428556083287152033 5 [(2, 5), (3, 1), (71, 1), (83, 1), (151, 1), (2607359, 1), (15751691, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_2607359
    · exact prime_15751691
  · change (5 : ZMod 3508428556083287152033) ^ 3508428556083287152032 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_12062621 : Nat.Prime 12062621 := by
  refine prime_from_factors 12062621 2 [(2, 2), (5, 1), (603131, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 12062621) ^ 12062620 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_4443181 : Nat.Prime 4443181 := by
  refine prime_from_factors 4443181 10 [(2, 2), (3, 1), (5, 1), (7, 1), (71, 1), (149, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (10 : ZMod 4443181) ^ 4443180 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_33137243899 : Nat.Prime 33137243899 := by
  refine prime_from_factors 33137243899 2 [(2, 1), (3, 1), (11, 1), (113, 1), (4443181, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_4443181
  · change (2 : ZMod 33137243899) ^ 33137243898 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  refine prime_from_factors 17547835073985096343806660481 11 [(2, 7), (3, 2), (5, 1), (109, 1), (881, 1), (2687, 1), (356299, 1), (33137243899, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_33137243899
  · change (11 : ZMod 17547835073985096343806660481) ^ 17547835073985096343806660480 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_4032409 : Nat.Prime 4032409 := by
  refine prime_from_factors 4032409 7 [(2, 3), (3, 1), (19, 1), (37, 1), (239, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (7 : ZMod 4032409) ^ 4032408 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_131101681409 : Nat.Prime 131101681409 := by
  refine prime_from_factors 131101681409 3 [(2, 8), (127, 1), (4032409, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_4032409
  · change (3 : ZMod 131101681409) ^ 131101681408 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_457024161409 : Nat.Prime 457024161409 := by
  refine prime_from_factors 457024161409 11 [(2, 7), (3, 1), (19, 1), (137, 1), (457229, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (11 : ZMod 457024161409) ^ 457024161408 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_17504303 : Nat.Prime 17504303 := by
  refine prime_from_factors 17504303 5 [(2, 1), (229, 1), (38219, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 17504303) ^ 17504302 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_934309676929 : Nat.Prime 934309676929 := by
  refine prime_from_factors 934309676929 11 [(2, 7), (3, 1), (139, 1), (17504303, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_17504303
  · change (11 : ZMod 934309676929) ^ 934309676928 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_286314449 : Nat.Prime 286314449 := by
  refine prime_from_factors 286314449 3 [(2, 4), (7, 4), (29, 1), (257, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 286314449) ^ 286314448 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_17599749180031 : Nat.Prime 17599749180031 := by
  refine prime_from_factors 17599749180031 3 [(2, 1), (3, 2), (5, 1), (683, 1), (286314449, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_286314449
  · change (3 : ZMod 17599749180031) ^ 17599749180030 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  refine prime_from_factors 255373980342366346612993 5 [(2, 8), (3, 3), (73, 1), (149, 1), (193, 1), (17599749180031, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_17599749180031
  · change (5 : ZMod 255373980342366346612993) ^ 255373980342366346612992 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  refine prime_from_factors 127686990171183173306497 5 [(2, 7), (3, 3), (73, 1), (149, 1), (193, 1), (17599749180031, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_17599749180031
  · change (5 : ZMod 127686990171183173306497) ^ 127686990171183173306496 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_173624569 : Nat.Prime 173624569 := by
  refine prime_from_factors 173624569 7 [(2, 3), (3, 1), (13, 1), (97, 1), (5737, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (7 : ZMod 173624569) ^ 173624568 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_35790914947 : Nat.Prime 35790914947 := by
  refine prime_from_factors 35790914947 2 [(2, 1), (3, 1), (17, 1), (53, 1), (431, 1), (15361, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 35790914947) ^ 35790914946 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 := by
  refine prime_from_factors 53058511043237064262021661839681 19 [(2, 6), (3, 3), (5, 1), (7, 1), (151, 1), (677, 1), (1381, 1), (173624569, 1), (35790914947, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_173624569
    · exact prime_35790914947
  · change (19 : ZMod 53058511043237064262021661839681) ^ 53058511043237064262021661839680 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_609912029 : Nat.Prime 609912029 := by
  refine prime_from_factors 609912029 2 [(2, 2), (11, 1), (59, 1), (103, 1), (2281, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 609912029) ^ 609912028 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_2024020769633129857 : Nat.Prime 2024020769633129857 := by
  refine prime_from_factors 2024020769633129857 5 [(2, 7), (3, 1), (83, 1), (157, 1), (907, 1), (20897, 1), (21341, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 2024020769633129857) ^ 2024020769633129856 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_13762841 : Nat.Prime 13762841 := by
  refine prime_from_factors 13762841 12 [(2, 3), (5, 1), (7, 1), (13, 1), (19, 1), (199, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (12 : ZMod 13762841) ^ 13762840 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_67878331813 : Nat.Prime 67878331813 := by
  refine prime_from_factors 67878331813 5 [(2, 2), (3, 2), (137, 1), (13762841, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_13762841
  · change (5 : ZMod 67878331813) ^ 67878331812 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_1849934249 : Nat.Prime 1849934249 := by
  refine prime_from_factors 1849934249 3 [(2, 3), (199, 1), (397, 1), (2927, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 1849934249) ^ 1849934248 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_981444652784527 : Nat.Prime 981444652784527 := by
  refine prime_from_factors 981444652784527 5 [(2, 1), (3, 1), (7, 1), (937, 1), (48989, 1), (509071, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 981444652784527) ^ 981444652784526 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 := by
  refine prime_from_factors 128272710617725286334033004951 3 [(2, 1), (3, 2), (5, 2), (157, 1), (1849934249, 1), (981444652784527, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1849934249
    · exact prime_981444652784527
  · change (3 : ZMod 128272710617725286334033004951) ^ 128272710617725286334033004950 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 := by
  refine prime_from_factors 109857033950628973150800380121227622775122904993 5 [(2, 5), (3, 1), (167, 1), (787, 1), (67878331813, 1), (128272710617725286334033004951, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_67878331813
    · exact prime_128272710617725286334033004951
  · change (5 : ZMod 109857033950628973150800380121227622775122904993) ^ 109857033950628973150800380121227622775122904992 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_6925153 : Nat.Prime 6925153 := by
  refine prime_from_factors 6925153 5 [(2, 5), (3, 1), (13, 1), (31, 1), (179, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 6925153) ^ 6925152 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_54788053 : Nat.Prime 54788053 := by
  refine prime_from_factors 54788053 5 [(2, 2), (3, 1), (11, 1), (415061, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 54788053) ^ 54788052 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_328728319 : Nat.Prime 328728319 := by
  refine prime_from_factors 328728319 3 [(2, 1), (3, 1), (54788053, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_54788053
  · change (3 : ZMod 328728319) ^ 328728318 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_7889479657 : Nat.Prime 7889479657 := by
  refine prime_from_factors 7889479657 5 [(2, 3), (3, 1), (328728319, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_328728319
  · change (5 : ZMod 7889479657) ^ 7889479656 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_20481089189573 : Nat.Prime 20481089189573 := by
  refine prime_from_factors 20481089189573 2 [(2, 2), (11, 1), (59, 1), (7889479657, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_7889479657
  · change (2 : ZMod 20481089189573) ^ 20481089189572 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_1869149729 : Nat.Prime 1869149729 := by
  refine prime_from_factors 1869149729 3 [(2, 5), (17, 1), (53, 1), (241, 1), (269, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 1869149729) ^ 1869149728 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_2692629810207157 : Nat.Prime 2692629810207157 := by
  refine prime_from_factors 2692629810207157 2 [(2, 2), (3, 1), (120047, 1), (1869149729, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_1869149729
  · change (2 : ZMod 2692629810207157) ^ 2692629810207156 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 := by
  refine prime_from_factors 314001128134468111824455232504871308929 3 [(2, 7), (53, 1), (181, 1), (4637, 1), (20481089189573, 1), (2692629810207157, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_20481089189573
    · exact prime_2692629810207157
  · change (3 : ZMod 314001128134468111824455232504871308929) ^ 314001128134468111824455232504871308928 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_1854165013 : Nat.Prime 1854165013 := by
  refine prime_from_factors 1854165013 2 [(2, 2), (3, 1), (7, 1), (281, 1), (78553, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 1854165013) ^ 1854165012 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_585916144109 : Nat.Prime 585916144109 := by
  refine prime_from_factors 585916144109 2 [(2, 2), (79, 1), (1854165013, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_1854165013
  · change (2 : ZMod 585916144109) ^ 585916144108 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_34878073 : Nat.Prime 34878073 := by
  refine prime_from_factors 34878073 5 [(2, 3), (3, 1), (19, 1), (76487, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 34878073) ^ 34878072 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_16887877 : Nat.Prime 16887877 := by
  refine prime_from_factors 16887877 5 [(2, 2), (3, 1), (1407323, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 16887877) ^ 16887876 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_203948178144992163293 : Nat.Prime 203948178144992163293 := by
  refine prime_from_factors 203948178144992163293 2 [(2, 2), (107, 1), (809, 1), (34878073, 1), (16887877, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_34878073
    · exact prime_16887877
  · change (2 : ZMod 203948178144992163293) ^ 203948178144992163292 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_78628716829994155080184337578036547 : Nat.Prime 78628716829994155080184337578036547 := by
  refine prime_from_factors 78628716829994155080184337578036547 2 [(2, 1), (7, 1), (47, 1), (585916144109, 1), (203948178144992163293, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_585916144109
    · exact prime_203948178144992163293
  · change (2 : ZMod 78628716829994155080184337578036547) ^ 78628716829994155080184337578036546 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_991350861792566307250964128183884784577 : Nat.Prime 991350861792566307250964128183884784577 := by
  refine prime_from_factors 991350861792566307250964128183884784577 3 [(2, 6), (197, 1), (78628716829994155080184337578036547, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact prime_78628716829994155080184337578036547
  · change (3 : ZMod 991350861792566307250964128183884784577) ^ 991350861792566307250964128183884784576 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_1835550529 : Nat.Prime 1835550529 := by
  refine prime_from_factors 1835550529 11 [(2, 6), (3, 1), (7, 1), (199, 1), (6863, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (11 : ZMod 1835550529) ^ 1835550528 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_9046459 : Nat.Prime 9046459 := by
  refine prime_from_factors 9046459 2 [(2, 1), (3, 3), (233, 1), (719, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 9046459) ^ 9046458 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_819892943 : Nat.Prime 819892943 := by
  refine prime_from_factors 819892943 5 [(2, 1), (11, 1), (3121, 1), (11941, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 819892943) ^ 819892942 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_1126551269 : Nat.Prime 1126551269 := by
  refine prime_from_factors 1126551269 2 [(2, 2), (19, 1), (131, 1), (113153, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (2 : ZMod 1126551269) ^ 1126551268 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_162572854498429799226432792434768268308737 : Nat.Prime 162572854498429799226432792434768268308737 := by
  refine prime_from_factors 162572854498429799226432792434768268308737 7 [(2, 8), (3, 1), (23, 1), (67, 1), (251, 1), (2797, 1), (9046459, 1), (23417, 1), (819892943, 1), (1126551269, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact prime_9046459
    · exact by norm_num
    · exact prime_819892943
    · exact prime_1126551269
  · change (7 : ZMod 162572854498429799226432792434768268308737) ^ 162572854498429799226432792434768268308736 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_143430431 : Nat.Prime 143430431 := by
  refine prime_from_factors 143430431 19 [(2, 1), (5, 1), (11, 1), (13, 1), (19, 1), (5279, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (19 : ZMod 143430431) ^ 143430430 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_124665857 : Nat.Prime 124665857 := by
  refine prime_from_factors 124665857 3 [(2, 14), (7, 1), (1087, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 124665857) ^ 124665856 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_11272193 : Nat.Prime 11272193 := by
  refine prime_from_factors 11272193 3 [(2, 18), (43, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 11272193) ^ 11272192 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_409993217 : Nat.Prime 409993217 := by
  refine prime_from_factors 409993217 3 [(2, 20), (17, 1), (23, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 409993217) ^ 409993216 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_26214401 : Nat.Prime 26214401 := by
  refine prime_from_factors 26214401 3 [(2, 20), (5, 2)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 26214401) ^ 26214400 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_163577857 : Nat.Prime 163577857 := by
  refine prime_from_factors 163577857 23 [(2, 22), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (23 : ZMod 163577857) ^ 163577856 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_81788929 : Nat.Prime 81788929 := by
  refine prime_from_factors 81788929 7 [(2, 21), (3, 1), (13, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (7 : ZMod 81788929) ^ 81788928 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_10410262529 : Nat.Prime 10410262529 := by
  refine prime_from_factors 10410262529 3 [(2, 23), (17, 1), (73, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact by norm_num
    · exact by norm_num
    · exact by norm_num
  · change (3 : ZMod 10410262529) ^ 10410262528 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_2717908993 : Nat.Prime 2717908993 := by
  refine prime_from_factors 2717908993 5 [(2, 25), (3, 4)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl
    · exact by norm_num
    · exact by norm_num
  · change (5 : ZMod 2717908993) ^ 2717908992 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

private theorem dvd_one_add_pow {p b n : ℕ}
    (h : (1 : ZMod p) + (b : ZMod p) ^ n = 0) : p ∣ 1 + b ^ n := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 12000 in
/-- Divisibility witnesses for the two exponents under the 13-absent support. -/
theorem excluded_residues {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h13 : 13 ∉ P) :
    (∀ d ∈ ([61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251] : List ℕ), a % (16 * d) ≠ 8 * d) ∧
    (∀ s ∈ ([11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24] : List ℕ), e % (2 ^ (s + 1)) ≠ 2 ^ s) := by
  have h257 : Nat.Prime 257 := by norm_num
  have hKernel (p : ℕ) (hp : p.Prime) (hd : p ∣ 257 ^ e) : p ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp h257).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨supply, numerator, unique, -, -, -, repeated, -⟩ := facts hP hKernel E
  have next {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P :=
    supply q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have enterTwo {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hd : q ∣ 1 + 2 ^ (8 * d)) (hm : a % (16 * d) = 8 * d) : q ∈ P := by
    have hm' : a % (2 * (8 * d)) = 8 * d := by
      simpa only [← mul_assoc, show (2 : ℕ) * 8 = 16 by decide] using hm
    have hDvd := hd.trans (one_add_pow_dvd_of_odd_mul (z := 2) hm')
    exact numerator q hq hq2 (by simpa only [Finset.mem_singleton] using hqz)
      (by simpa only [add_comm] using hDvd)
  have enterRepeated {q s : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257)
      (hd : q ∣ 1 + 257 ^ (2 ^ s)) (hm : e % (2 ^ (s + 1)) = 2 ^ s) : q ∈ P := by
    have hm' : e % (2 * 2 ^ s) = 2 ^ s := by simpa only [pow_succ'] using hm
    exact repeated q hq hq2 (by simpa only [Finset.mem_singleton] using hqz)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 257) hm'))
  have clash {p c q : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257)
      (hp : p ∈ P) (hq : q ∈ P) (hd : c ∣ p + 1) (hqDvd : c ∣ q + 1)
      (hne : p ≠ q) : False :=
    hne (unique c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) p hp q hq hd hqDvd)
  constructor
  · intro d hd hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := enterTwo (q := 1035817877926014488587133818491976759389034764353) (d := 61) prime_1035817877926014488587133818491976759389034764353
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 1035817877926014488587133818491976759389034764353) + (2 : ZMod 1035817877926014488587133818491976759389034764353) ^ 488 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 4289) (d := 67) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 4289) + (2 : ZMod 4289) ^ 536 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 14254355329) (d := 71) prime_14254355329
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 14254355329) + (2 : ZMod 14254355329) ^ 568 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 32871186029052837857) (d := 73) prime_32871186029052837857
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 32871186029052837857) + (2 : ZMod 32871186029052837857) ^ 584 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 286297736737) (d := 79) prime_286297736737
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 286297736737) + (2 : ZMod 286297736737) ^ 632 = 0
          reduce_mod_char) hm
      have h1 := next (q := 13) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact h13 h1
    · have h0 := enterTwo (q := 3508428556083287152033) (d := 83) prime_3508428556083287152033
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 3508428556083287152033) + (2 : ZMod 3508428556083287152033) ^ 664 = 0
          reduce_mod_char) hm
      have h1 := next (q := 12062621) prime_12062621 (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 290497) (d := 89) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 290497) + (2 : ZMod 290497) ^ 712 = 0
          reduce_mod_char) hm
      have h1 := next (q := 13) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact h13 h1
    · have h0 := enterTwo (q := 782209) (d := 97) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 782209) + (2 : ZMod 782209) ^ 776 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 203617) (d := 101) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 203617) + (2 : ZMod 203617) ^ 808 = 0
          reduce_mod_char) hm
      have h1 := next (q := 1669) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h1 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 19777) (d := 103) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 19777) + (2 : ZMod 19777) ^ 824 = 0
          reduce_mod_char) hm
      have h1 := next (q := 11) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 1489441) (d := 107) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 1489441) + (2 : ZMod 1489441) ^ 856 = 0
          reduce_mod_char) hm
      have h1 := next (q := 744721) (by norm_num) (by decide) (by decide) h0
        (by decide)
      have h2 := next (q := 11) (by norm_num) (by decide) (by decide) h1
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h2 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 17547835073985096343806660481) (d := 109) prime_17547835073985096343806660481
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 17547835073985096343806660481) + (2 : ZMod 17547835073985096343806660481) ^ 872 = 0
          reduce_mod_char) hm
      have h1 := next (q := 11) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 3617) (d := 113) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 3617) + (2 : ZMod 3617) ^ 904 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 131101681409) (d := 127) prime_131101681409
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 131101681409) + (2 : ZMod 131101681409) ^ 1016 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 1211489) (d := 131) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 1211489) + (2 : ZMod 1211489) ^ 1048 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 457024161409) (d := 137) prime_457024161409
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 457024161409) + (2 : ZMod 457024161409) ^ 1096 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 934309676929) (d := 139) prime_934309676929
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 934309676929) + (2 : ZMod 934309676929) ^ 1112 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 255373980342366346612993) (d := 149) prime_255373980342366346612993
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 255373980342366346612993) + (2 : ZMod 255373980342366346612993) ^ 1192 = 0
          reduce_mod_char) hm
      have h1 := next (q := 127686990171183173306497) prime_127686990171183173306497 (by decide) (by decide) h0
        (by decide)
      have h2 := next (q := 13) (by norm_num) (by decide) (by decide) h1
        (by decide)
      exact h13 h2
    · have h0 := enterTwo (q := 53058511043237064262021661839681) (d := 151) prime_53058511043237064262021661839681
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 53058511043237064262021661839681) + (2 : ZMod 53058511043237064262021661839681) ^ 1208 = 0
          reduce_mod_char) hm
      have h1 := next (q := 609912029) prime_609912029 (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 2024020769633129857) (d := 157) prime_2024020769633129857
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 2024020769633129857) + (2 : ZMod 2024020769633129857) ^ 1256 = 0
          reduce_mod_char) hm
      have h1 := next (q := 167) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 41729) (d := 163) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 41729) + (2 : ZMod 41729) ^ 1304 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 109857033950628973150800380121227622775122904993) (d := 167) prime_109857033950628973150800380121227622775122904993
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 109857033950628973150800380121227622775122904993) + (2 : ZMod 109857033950628973150800380121227622775122904993) ^ 1336 = 0
          reduce_mod_char) hm
      exact clash (c := 7) (by norm_num) (by decide) (by decide) h0 h223
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 166081) (d := 173) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 166081) + (2 : ZMod 166081) ^ 1384 = 0
          reduce_mod_char) hm
      exact clash (c := 7) (by norm_num) (by decide) (by decide) h0 h223
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 6925153) (d := 179) prime_6925153
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 6925153) + (2 : ZMod 6925153) ^ 1432 = 0
          reduce_mod_char) hm
      have h1 := next (q := 17) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 314001128134468111824455232504871308929) (d := 181) prime_314001128134468111824455232504871308929
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 314001128134468111824455232504871308929) + (2 : ZMod 314001128134468111824455232504871308929) ^ 1448 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 6113) (d := 191) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 6113) + (2 : ZMod 6113) ^ 1528 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 37057) (d := 193) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 37057) + (2 : ZMod 37057) ^ 1544 = 0
          reduce_mod_char) hm
      exact clash (c := 7) (by norm_num) (by decide) (by decide) h0 h223
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 991350861792566307250964128183884784577) (d := 197) prime_991350861792566307250964128183884784577
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 991350861792566307250964128183884784577) + (2 : ZMod 991350861792566307250964128183884784577) ^ 1576 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 1835550529) (d := 199) prime_1835550529
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 1835550529) + (2 : ZMod 1835550529) ^ 1592 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 94529) (d := 211) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 94529) + (2 : ZMod 94529) ^ 1688 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 784961) (d := 223) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 784961) + (2 : ZMod 784961) ^ 1784 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 50849) (d := 227) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 50849) + (2 : ZMod 50849) ^ 1816 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 43969) (d := 229) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 43969) + (2 : ZMod 43969) ^ 1832 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 7457) (d := 233) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 7457) + (2 : ZMod 7457) ^ 1864 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 7649) (d := 239) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 7649) + (2 : ZMod 7649) ^ 1912 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterTwo (q := 162572854498429799226432792434768268308737) (d := 251) prime_162572854498429799226432792434768268308737
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 162572854498429799226432792434768268308737) + (2 : ZMod 162572854498429799226432792434768268308737) ^ 2008 = 0
          reduce_mod_char) hm
      have h1 := next (q := 143430431) prime_143430431 (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
  · intro d hd hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := enterRepeated (q := 114689) (s := 11) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 114689) + (257 : ZMod 114689) ^ 2048 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 319489) (s := 12) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 319489) + (257 : ZMod 319489) ^ 4096 = 0
          reduce_mod_char) hm
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h0 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 124665857) (s := 13) prime_124665857
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 124665857) + (257 : ZMod 124665857) ^ 8192 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 163841) (s := 14) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 163841) + (257 : ZMod 163841) ^ 16384 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 11272193) (s := 15) prime_11272193
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 11272193) + (257 : ZMod 11272193) ^ 32768 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 786433) (s := 16) (by norm_num)
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 786433) + (257 : ZMod 786433) ^ 65536 = 0
          reduce_mod_char) hm
      have h1 := next (q := 11) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 409993217) (s := 17) prime_409993217
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 409993217) + (257 : ZMod 409993217) ^ 131072 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 26214401) (s := 18) prime_26214401
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 26214401) + (257 : ZMod 26214401) ^ 262144 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 163577857) (s := 20) prime_163577857
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 163577857) + (257 : ZMod 163577857) ^ 1048576 = 0
          reduce_mod_char) hm
      have h1 := next (q := 81788929) prime_81788929 (by decide) (by decide) h0
        (by decide)
      exact clash (c := 5) (by norm_num) (by decide) (by decide) h1 h19
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 10410262529) (s := 21) prime_10410262529
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 10410262529) + (257 : ZMod 10410262529) ^ 2097152 = 0
          reduce_mod_char) hm
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h0 h5
        (by decide) (by decide) (by decide)
    · have h0 := enterRepeated (q := 2717908993) (s := 24) prime_2717908993
        (by decide) (by decide) (by
          apply dvd_one_add_pow
          change (1 : ZMod 2717908993) + (257 : ZMod 2717908993) ^ 16777216 = 0
          reduce_mod_char) hm
      have h1 := next (q := 281) (by norm_num) (by decide) (by decide) h0
        (by decide)
      exact clash (c := 3) (by norm_num) (by decide) (by decide) h1 h5
        (by decide) (by decide) (by decide)

/-- For a positive exponent that is divisible by 1024, the first eight
possible higher 2-adic valuations are excluded. -/
theorem repeated_exponent_gap {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h13 : 13 ∉ P)
    (hm : e % 1024 = 0) :
    e % 2048 = 1024 ∨ e % 524288 = 0 := by
  by_cases h0 : e % 2048 = 1024
  · exact Or.inl h0
  · right
    have hx := (excluded_residues hP E h5 h19 h223 h13).2
    have h2048 : e % 2048 = 0 := by omega
    have h4096 : e % 4096 = 0 := by
      have h := hx 11 (by decide)
      norm_num at h
      omega
    have h8192 : e % 8192 = 0 := by
      have h := hx 12 (by decide)
      norm_num at h
      omega
    have h16384 : e % 16384 = 0 := by
      have h := hx 13 (by decide)
      norm_num at h
      omega
    have h32768 : e % 32768 = 0 := by
      have h := hx 14 (by decide)
      norm_num at h
      omega
    have h65536 : e % 65536 = 0 := by
      have h := hx 15 (by decide)
      norm_num at h
      omega
    have h131072 : e % 131072 = 0 := by
      have h := hx 16 (by decide)
      norm_num at h
      omega
    have h262144 : e % 262144 = 0 := by
      have h := hx 17 (by decide)
      norm_num at h
      omega
    have h524288 : e % 524288 = 0 := by
      have h := hx 18 (by decide)
      norm_num at h
      omega
    exact h524288

set_option maxRecDepth 12000 in
/-- If the exponent of two exceeds eight, it is at least 1928. -/
theorem lower_bound {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h13 : 13 ∉ P)
    (hm : a % 16 = 8) (ha : 8 < a) : 1928 ≤ a := by
  have old := odd_multiplier_exclusions hP h5 h19 E
  have recent := (excluded_residues hP E h5 h19 h223 h13).1
  let u := a / 8
  have hu : a = 8 * u := by dsimp [u]; omega
  have hOdd : u % 2 = 1 := by omega
  have hOne : u ≠ 1 := by omega
  by_contra! hSmall
  let d := u.minFac
  have hd : d.Prime := Nat.minFac_prime hOne
  have hd2 := hd.two_le
  have hdu : d ≤ u := Nat.minFac_le (n := u) (by omega)
  obtain ⟨v, huv⟩ : d ∣ u := Nat.minFac_dvd u
  have hProduct : (d * v) % 2 = 1 := huv ▸ hOdd
  have hv : v % 2 = 1 := by
    by_contra! hEven
    have hv0 : v % 2 = 0 := by omega
    rw [Nat.mul_mod, hv0, Nat.mul_zero] at hProduct
    contradiction
  have hv' : v = 2 * (v / 2) + 1 := by omega
  have hEq : a = 8 * d + (16 * d) * (v / 2) := by
    calc
      a = 8 * (d * v) := hu.trans (congrArg (8 * ·) huv)
      _ = 8 * (d * (2 * (v / 2) + 1)) := congrArg (fun x => 8 * (d * x)) hv'
      _ = _ := by ring
  have hRes : a % (16 * d) = 8 * d := by
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 8 * d < 16 * d)]
  have hd3 : 3 ≤ d := by
    by_contra! h
    have hdEq : d = 2 := by omega
    rw [hdEq, Nat.mul_mod] at hProduct
    simp at hProduct
  have hTable : ∀ p ∈ Finset.Icc 3 240, Nat.Prime p →
      p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} : Finset ℕ) ∨ p ∈ ([61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251] : List ℕ) := by decide +kernel
  rcases hTable d (Finset.mem_Icc.mpr ⟨hd3, by omega⟩) hd with h | h
  · exact old d h hRes
  · exact recent d h hRes

/-- The exponent gaps for unitary perfect numbers with sole repeated odd prime 257. -/
theorem unitary_exponent_gaps {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h13 : ¬ 13 ∣ n)
    (ha : padicValNat 2 n % 16 = 8) (he : n.factorization 257 % 1024 = 0) :
    (padicValNat 2 n = 8 ∨ 1928 ≤ padicValNat 2 n) ∧
    (n.factorization 257 % 2048 = 1024 ∨ n.factorization 257 % 524288 = 0) := by
  have hn0 := hn.2.ne'
  have hPrime : Nat.Prime 257 := by norm_num
  have hSquare := ((hRepeated 257).mpr rfl).2.2
  have hMem := Nat.mem_primeFactors.mpr ⟨hPrime, (dvd_pow_self 257 two_ne_zero).trans hSquare, hn0⟩
  have hSimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p = 1 := by
    intro p hp hp2 hp257
    have hPrimeP := Nat.prime_of_mem_primeFactors hp
    have hPos := hPrimeP.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hBad
    exact hp257 ((hRepeated p).mp ⟨hPrimeP, hp2,
      (hPrimeP.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn hMem (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257} : Finset ℕ))
  have mem_of_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 257)
      (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩⟩,
      fun h => hz (Finset.mem_singleton.mp h)⟩
  have hp5 := mem_of_dvd (by norm_num) (by decide) (by decide) h5
  have hp19 := mem_of_dvd (by norm_num) (by decide) (by decide) h19
  have hp223 := mem_of_dvd (by norm_num) (by decide) (by decide) h223
  have hp13 : 13 ∉ P := fun hp => h13 (Nat.dvd_of_mem_primeFactors
    (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  refine ⟨?_, repeated_exponent_gap hP E hp5 hp19 hp223 hp13 he⟩
  by_cases h8 : padicValNat 2 n = 8
  · exact Or.inl h8
  · exact Or.inr (lower_bound hP E hp5 hp19 hp223 hp13 ha (by omega))

end OMA.ExponentGaps257
