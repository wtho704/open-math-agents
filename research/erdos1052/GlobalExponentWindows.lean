import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Totient

/-!
# Uniform exponent bounds for unitary perfect numbers

Suppose 3 is the only odd prime whose square divides a unitary perfect number.
Write the exponent of 2 as four times an odd integer t. Then no odd prime through
79 divides t, and the exponent is at least 332. In any one million consecutive
odd integers, at most 289879 can occur as t. In any one hundred million, at
most 25971773 can occur.

The count over a complete period is exact. For an arbitrary interval,
`estimate_list` gives an explicit discrepancy bound for a squarefree modulus.
The proof counts multiples of each new prime by dividing the interval endpoints.
It applies at every starting point.

The arithmetic uses @adammcarter's unitary balance and the Lucas certificate
criterion from @Pixelstorm44. The successor collisions, the exponent sieve and
the uniform counts were developed for Erdős 1052. This file imports the earlier
kernel reduction.
-/
namespace OMA.Erdos1052SaturatedSeven
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

/-! The exponent sieve below applies for every exponent of the repeated prime 3.
A prime factor of the odd multiplier supplies a divisor of the binary source.
An ordinary prime can enter that source and the successors at most once in total.
A square or two successor paths ending at the same ordinary prime yields a contradiction.
The modular powering and Lucas certificate criterion are adapted from @Pixelstorm44 in reduction 55485. -/

private def residue (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e%M
  | fuel+1, e =>
    if e=0 then 1%M else
      let v := residue a M fuel (e/2)
      (v*v*a^(e%2))%M

private theorem residue_spec (a M fuel e : ℕ) : residue a M fuel e = a^e%M := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [residue]
    split
    next he => simp [he]
    next he =>
      rw [ih]
      have eqn : a^e=(a^(e/2)*a^(e/2))*a^(e%2) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
      rw [eqn]
      exact ((Nat.mod_modEq _ M).mul (Nat.mod_modEq _ M)).mul_right _


private theorem primeCert (p g : ℕ) (L : List (ℕ × ℕ))
    (hp : ∀ a ∈ L, Nat.Prime a.1) (hl : p-1 = (L.map (fun a => a.1^a.2)).prod)
    (h1 : residue g p 256 (p-1)=1)
    (ht : L.all (fun a => decide (residue g p 256 ((p-1)/a.1) ≠ 1%p)) = true) :
    Nat.Prime p := by
  refine lucas_primality p (g : ZMod p) ?_ (fun q hq hd => ?_)
  · rw [residue_spec] at h1
    have H := congrArg (fun t : ℕ => (t : ZMod p)) h1
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using H
  · rw [hl] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have eqn : q = a.1 := (Nat.prime_dvd_prime_iff_eq hq (hp a ha)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    have ht' := List.all_eq_true.mp ht a ha
    simp only [decide_eq_true_eq,residue_spec] at ht'
    intro he
    apply ht'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using he

private structure PrattRow where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)

private def prattOK (listed : List ℕ) (c : PrattRow) : Bool :=
  if c.p=2 then true else
    decide (c.p-1 = (c.factors.map (fun z => z.1^z.2)).prod ∧ residue c.a c.p 256 (c.p-1) = 1) &&
    c.factors.all (fun z => decide (z.1 < c.p ∧ z.1 ∈ listed ∧
      residue c.a c.p 256 ((c.p-1)/z.1) ≠ 1%c.p))

private theorem table_sound (listed : List ℕ) (table : List PrattRow)
    (keys : table.map PrattRow.p = listed) (ok : table.all (prattOK listed) = true) :
    ∀ n ∈ listed, Nat.Prime n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro mem
    rw [← keys] at mem
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    have hrow := List.all_eq_true.mp ok c hc
    by_cases two : c.p=2
    · rw [two]; exact Nat.prime_two
    rw [prattOK,if_neg two] at hrow
    obtain ⟨nums,ds⟩ := Bool.and_eq_true_iff.mp hrow
    obtain ⟨hprod,hpow⟩ := of_decide_eq_true nums
    have each (z : ℕ × ℕ) (hz : z ∈ c.factors) :=
      of_decide_eq_true (List.all_eq_true.mp ds z hz)
    apply primeCert c.p c.a c.factors (fun z hz => ih z.1 (each z hz).1 (each z hz).2.1) hprod hpow
    apply List.all_eq_true.mpr
    intro z hz
    exact decide_eq_true (each z hz).2.2


private theorem appendChecks {α : Type} {f : α → Bool} {xs ys : List α}
    (left : xs.all f = true) (right : ys.all f = true) : (xs ++ ys).all f = true := by
  simp [left, right]

private def listed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 109, 151, 179, 193, 197, 239, 241, 257, 269, 277, 293, 313, 353, 359, 367, 379, 397, 431, 433, 457, 521, 577, 641, 673, 683, 967, 1091, 1217, 1283, 1451, 1459, 1721, 1889, 1913, 2113, 2203, 2273, 2347, 3511, 3719, 4057, 4993, 5801, 6679, 8707, 9391, 9973, 11329, 16453, 16943, 19973, 26717, 28751, 30841, 38737, 59393, 61681, 75041, 86201, 148961, 252169, 266837, 271919, 290657, 504337, 517207, 858001, 1016581, 1416167, 1438057, 2175353, 4350707, 15790321, 48795889, 97591777, 160214521, 423161329, 599053729, 846322657, 1198107457, 1692645313, 2931542417, 3855260977, 8562191377, 11855874553, 37831175201, 487824887233, 19602880710043505617, 291280009243618888211558641, 20988936657440586486151264256610222593863921]

private def primeRows0 : List PrattRow :=
  [⟨2, 0, []⟩,
   ⟨3, 2, [(2, 1)]⟩,
   ⟨5, 2, [(2, 2)]⟩,
   ⟨7, 3, [(2, 1), (3, 1)]⟩,
   ⟨11, 2, [(2, 1), (5, 1)]⟩,
   ⟨13, 2, [(2, 2), (3, 1)]⟩,
   ⟨17, 3, [(2, 4)]⟩,
   ⟨19, 2, [(2, 1), (3, 2)]⟩,
   ⟨23, 5, [(2, 1), (11, 1)]⟩,
   ⟨29, 2, [(2, 2), (7, 1)]⟩,
   ⟨31, 3, [(2, 1), (3, 1), (5, 1)]⟩,
   ⟨37, 2, [(2, 2), (3, 2)]⟩,
   ⟨41, 6, [(2, 3), (5, 1)]⟩,
   ⟨43, 3, [(2, 1), (3, 1), (7, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows0_ok : primeRows0.all (prattOK listed) = true := by decide +kernel

private def primeRows1 : List PrattRow :=
  [⟨47, 5, [(2, 1), (23, 1)]⟩,
   ⟨53, 2, [(2, 2), (13, 1)]⟩,
   ⟨59, 2, [(2, 1), (29, 1)]⟩,
   ⟨61, 2, [(2, 2), (3, 1), (5, 1)]⟩,
   ⟨67, 2, [(2, 1), (3, 1), (11, 1)]⟩,
   ⟨71, 7, [(2, 1), (5, 1), (7, 1)]⟩,
   ⟨73, 5, [(2, 3), (3, 2)]⟩,
   ⟨79, 3, [(2, 1), (3, 1), (13, 1)]⟩,
   ⟨83, 2, [(2, 1), (41, 1)]⟩,
   ⟨89, 3, [(2, 3), (11, 1)]⟩,
   ⟨97, 5, [(2, 5), (3, 1)]⟩,
   ⟨109, 6, [(2, 2), (3, 3)]⟩,
   ⟨151, 6, [(2, 1), (3, 1), (5, 2)]⟩,
   ⟨179, 2, [(2, 1), (89, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows1_ok : primeRows1.all (prattOK listed) = true := by decide +kernel

private def primeRows2 : List PrattRow :=
  [⟨193, 5, [(2, 6), (3, 1)]⟩,
   ⟨197, 2, [(2, 2), (7, 2)]⟩,
   ⟨239, 7, [(2, 1), (7, 1), (17, 1)]⟩,
   ⟨241, 7, [(2, 4), (3, 1), (5, 1)]⟩,
   ⟨257, 3, [(2, 8)]⟩,
   ⟨269, 2, [(2, 2), (67, 1)]⟩,
   ⟨277, 5, [(2, 2), (3, 1), (23, 1)]⟩,
   ⟨293, 2, [(2, 2), (73, 1)]⟩,
   ⟨313, 10, [(2, 3), (3, 1), (13, 1)]⟩,
   ⟨353, 3, [(2, 5), (11, 1)]⟩,
   ⟨359, 7, [(2, 1), (179, 1)]⟩,
   ⟨367, 6, [(2, 1), (3, 1), (61, 1)]⟩,
   ⟨379, 2, [(2, 1), (3, 3), (7, 1)]⟩,
   ⟨397, 5, [(2, 2), (3, 2), (11, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows2_ok : primeRows2.all (prattOK listed) = true := by decide +kernel

private def primeRows3 : List PrattRow :=
  [⟨431, 7, [(2, 1), (5, 1), (43, 1)]⟩,
   ⟨433, 5, [(2, 4), (3, 3)]⟩,
   ⟨457, 13, [(2, 3), (3, 1), (19, 1)]⟩,
   ⟨521, 3, [(2, 3), (5, 1), (13, 1)]⟩,
   ⟨577, 5, [(2, 6), (3, 2)]⟩,
   ⟨641, 3, [(2, 7), (5, 1)]⟩,
   ⟨673, 5, [(2, 5), (3, 1), (7, 1)]⟩,
   ⟨683, 5, [(2, 1), (11, 1), (31, 1)]⟩,
   ⟨967, 5, [(2, 1), (3, 1), (7, 1), (23, 1)]⟩,
   ⟨1091, 2, [(2, 1), (5, 1), (109, 1)]⟩,
   ⟨1217, 3, [(2, 6), (19, 1)]⟩,
   ⟨1283, 2, [(2, 1), (641, 1)]⟩,
   ⟨1451, 2, [(2, 1), (5, 2), (29, 1)]⟩,
   ⟨1459, 3, [(2, 1), (3, 6)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows3_ok : primeRows3.all (prattOK listed) = true := by decide +kernel

private def primeRows4 : List PrattRow :=
  [⟨1721, 3, [(2, 3), (5, 1), (43, 1)]⟩,
   ⟨1889, 3, [(2, 5), (59, 1)]⟩,
   ⟨1913, 3, [(2, 3), (239, 1)]⟩,
   ⟨2113, 5, [(2, 6), (3, 1), (11, 1)]⟩,
   ⟨2203, 5, [(2, 1), (3, 1), (367, 1)]⟩,
   ⟨2273, 3, [(2, 5), (71, 1)]⟩,
   ⟨2347, 3, [(2, 1), (3, 1), (17, 1), (23, 1)]⟩,
   ⟨3511, 7, [(2, 1), (3, 3), (5, 1), (13, 1)]⟩,
   ⟨3719, 7, [(2, 1), (11, 1), (13, 2)]⟩,
   ⟨4057, 5, [(2, 3), (3, 1), (13, 2)]⟩,
   ⟨4993, 5, [(2, 7), (3, 1), (13, 1)]⟩,
   ⟨5801, 3, [(2, 3), (5, 2), (29, 1)]⟩,
   ⟨6679, 7, [(2, 1), (3, 2), (7, 1), (53, 1)]⟩,
   ⟨8707, 5, [(2, 1), (3, 1), (1451, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows4_ok : primeRows4.all (prattOK listed) = true := by decide +kernel

private def primeRows5 : List PrattRow :=
  [⟨9391, 3, [(2, 1), (3, 1), (5, 1), (313, 1)]⟩,
   ⟨9973, 11, [(2, 2), (3, 2), (277, 1)]⟩,
   ⟨11329, 7, [(2, 6), (3, 1), (59, 1)]⟩,
   ⟨16453, 2, [(2, 2), (3, 2), (457, 1)]⟩,
   ⟨16943, 5, [(2, 1), (43, 1), (197, 1)]⟩,
   ⟨19973, 2, [(2, 2), (4993, 1)]⟩,
   ⟨26717, 2, [(2, 2), (6679, 1)]⟩,
   ⟨28751, 14, [(2, 1), (5, 4), (23, 1)]⟩,
   ⟨30841, 7, [(2, 3), (3, 1), (5, 1), (257, 1)]⟩,
   ⟨38737, 5, [(2, 4), (3, 2), (269, 1)]⟩,
   ⟨59393, 5, [(2, 11), (29, 1)]⟩,
   ⟨61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)]⟩,
   ⟨75041, 3, [(2, 5), (5, 1), (7, 1), (67, 1)]⟩,
   ⟨86201, 3, [(2, 3), (5, 2), (431, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows5_ok : primeRows5.all (prattOK listed) = true := by decide +kernel

private def primeRows6 : List PrattRow :=
  [⟨148961, 3, [(2, 5), (5, 1), (7, 2), (19, 1)]⟩,
   ⟨252169, 23, [(2, 3), (3, 1), (7, 1), (19, 1), (79, 1)]⟩,
   ⟨266837, 2, [(2, 2), (19, 1), (3511, 1)]⟩,
   ⟨271919, 7, [(2, 1), (79, 1), (1721, 1)]⟩,
   ⟨290657, 3, [(2, 5), (31, 1), (293, 1)]⟩,
   ⟨504337, 5, [(2, 4), (3, 1), (7, 1), (19, 1), (79, 1)]⟩,
   ⟨517207, 3, [(2, 1), (3, 1), (86201, 1)]⟩,
   ⟨858001, 17, [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)]⟩,
   ⟨1016581, 2, [(2, 2), (3, 1), (5, 1), (16943, 1)]⟩,
   ⟨1416167, 5, [(2, 1), (71, 1), (9973, 1)]⟩,
   ⟨1438057, 5, [(2, 3), (3, 2), (19973, 1)]⟩,
   ⟨2175353, 3, [(2, 3), (271919, 1)]⟩,
   ⟨4350707, 2, [(2, 1), (2175353, 1)]⟩,
   ⟨15790321, 19, [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows6_ok : primeRows6.all (prattOK listed) = true := by decide +kernel

private def primeRows7 : List PrattRow :=
  [⟨48795889, 17, [(2, 4), (3, 1), (1016581, 1)]⟩,
   ⟨97591777, 7, [(2, 5), (3, 1), (1016581, 1)]⟩,
   ⟨160214521, 7, [(2, 3), (3, 1), (5, 1), (359, 1), (3719, 1)]⟩,
   ⟨423161329, 11, [(2, 4), (3, 1), (41, 1), (53, 1), (4057, 1)]⟩,
   ⟨599053729, 11, [(2, 5), (3, 1), (7, 1), (13, 1), (47, 1), (1459, 1)]⟩,
   ⟨846322657, 5, [(2, 5), (3, 1), (41, 1), (53, 1), (4057, 1)]⟩,
   ⟨1198107457, 5, [(2, 6), (3, 1), (7, 1), (13, 1), (47, 1), (1459, 1)]⟩,
   ⟨1692645313, 11, [(2, 6), (3, 1), (41, 1), (53, 1), (4057, 1)]⟩,
   ⟨2931542417, 3, [(2, 4), (11, 1), (1913, 1), (8707, 1)]⟩,
   ⟨3855260977, 5, [(2, 4), (3, 1), (7, 1), (43, 1), (266837, 1)]⟩,
   ⟨8562191377, 5, [(2, 4), (3, 1), (41, 1), (4350707, 1)]⟩,
   ⟨11855874553, 5, [(2, 3), (3, 1), (41, 1), (1283, 1), (9391, 1)]⟩,
   ⟨37831175201, 3, [(2, 5), (5, 2), (7, 2), (13, 1), (61, 1), (1217, 1)]⟩,
   ⟨487824887233, 5, [(2, 6), (3, 5), (1091, 1), (28751, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows7_ok : primeRows7.all (prattOK listed) = true := by decide +kernel

private def primeRows8 : List PrattRow :=
  [⟨19602880710043505617, 11, [(2, 4), (3, 3), (7, 1), (73, 1), (2347, 1), (26717, 1), (1416167, 1)]⟩,
   ⟨291280009243618888211558641, 17, [(2, 4), (3, 1), (5, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)]⟩,
   ⟨20988936657440586486151264256610222593863921, 17, [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (97, 1), (109, 1), (241, 1), (257, 1), (433, 1), (577, 1), (673, 1), (38737, 1), (487824887233, 1)]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem primeRows8_ok : primeRows8.all (prattOK listed) = true := by decide +kernel

private def table : List PrattRow := primeRows0 ++ primeRows1 ++ primeRows2 ++ primeRows3 ++ primeRows4 ++ primeRows5 ++ primeRows6 ++ primeRows7 ++ primeRows8

private theorem checkedPrime {p : ℕ} (h : p ∈ listed) : p.Prime := by
  apply table_sound listed table _ _ p h
  · decide +kernel
  · simp only [table, List.all_append, primeRows0_ok, primeRows1_ok, primeRows2_ok, primeRows3_ok, primeRows4_ok, primeRows5_ok, primeRows6_ok, primeRows7_ok, primeRows8_ok, Bool.and_self]

private theorem liftSource {m p : ℕ} (ha : m % 8 = 4) (hd : p ∣ m / 4) :
    16 ^ p + 1 ∣ 2 ^ m + 1 := by
  have decomp : m = 4 * (m / 4) := by omega
  have odd : Odd (m / 4) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hd
  rw [hk] at odd
  have ok : Odd k := (Nat.odd_mul.mp odd).2
  have dvd := Odd.nat_add_dvd_pow_add_pow (16 ^ p) 1 (n := k) ok
  rw [one_pow] at dvd
  have hm : m = 4 * (p * k) := decomp.trans (congrArg (4 * ·) hk)
  rw [hm, pow_mul, pow_mul]
  exact dvd

private structure SourceRules (P : Finset ℕ) (m : ℕ) : Prop where
  seed : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 2 ^ m + 1 → q ∈ P
  next : ∀ q : ℕ, q.Prime → 3 < q → ∀ r ∈ P, q ∣ r + 1 → q ∈ P
  unique : ∀ q : ℕ, q.Prime → 3 < q → ∀ r ∈ P, ∀ s ∈ P, q ∣ r + 1 → q ∣ s + 1 → r = s
  separate : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 2 ^ m + 1 → ∀ r ∈ P, ¬ q ∣ r + 1
  sourceSq : ∀ q : ℕ, q.Prime → 3 < q → ¬ q * q ∣ 2 ^ m + 1
  succSq : ∀ q : ℕ, q.Prime → 3 < q → ∀ r ∈ P, ¬ q * q ∣ r + 1

private theorem sourceRulesOfBalance {m K' e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    SourceRules P m := by
  obtain ⟨s1, s2, s3, s4, s5, s6, _, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := e) (by norm_num)) E
  have n2 {q : ℕ} (hq : 3 < q) : q ≠ 2 := by omega
  have n3 {q : ℕ} (hq : 3 < q) : q ∉ ({3} : Finset ℕ) := by simpa using (show q ≠ 3 by omega)
  exact ⟨fun q hq h => s2 q hq (n2 h) (n3 h), fun q hq h => s1 q hq (n2 h) (n3 h),
    fun q hq h => s3 q hq (n2 h) (n3 h), fun q hq h => s4 q hq (n2 h) (n3 h),
    fun q hq h => s5 q hq (n2 h) (n3 h), fun q hq h => s6 q hq (n2 h) (n3 h)⟩

private theorem rejectFactor3 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 3 + 1 ∣ 2 ^ m + 1) : False := by
  have h241 := S.seed 241 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 241 ∣ 16 ^ 3 + 1).trans D)
  exact S.succSq 11 (checkedPrime (by decide)) (by decide) 241 h241 (by decide +kernel)

private theorem rejectFactor5 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 5 + 1 ∣ 2 ^ m + 1) : False := by
  have h61681 := S.seed 61681 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 61681 ∣ 16 ^ 5 + 1).trans D)
  have h30841 := S.next 30841 (checkedPrime (by decide)) (by decide) 61681 h61681 (by decide +kernel)
  have h2203 := S.next 2203 (checkedPrime (by decide)) (by decide) 30841 h30841 (by decide +kernel)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 2203 h2203 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 2203 h2203 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 29 h29 19 h19 (by decide +kernel) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 19) eqn

private theorem rejectFactor7 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 7 + 1 ∣ 2 ^ m + 1) : False := by
  have h15790321 := S.seed 15790321 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 15790321 ∣ 16 ^ 7 + 1).trans D)
  have h5801 := S.next 5801 (checkedPrime (by decide)) (by decide) 15790321 h15790321 (by decide +kernel)
  have h967 := S.next 967 (checkedPrime (by decide)) (by decide) 5801 h5801 (by decide +kernel)
  exact S.succSq 11 (checkedPrime (by decide)) (by decide) 967 h967 (by decide +kernel)

private theorem rejectFactor11 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 11 + 1 ∣ 2 ^ m + 1) : False := by
  have h2931542417 := S.seed 2931542417 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 2931542417 ∣ 16 ^ 11 + 1).trans D)
  have h367 := S.next 367 (checkedPrime (by decide)) (by decide) 2931542417 h2931542417 (by decide +kernel)
  have eqn := S.unique 23 (checkedPrime (by decide)) (by decide) 367 h367 2931542417 h2931542417 (by decide +kernel) (by decide +kernel)
  exact (by decide : (367 : ℕ) ≠ 2931542417) eqn

private theorem rejectFactor13 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 13 + 1 ∣ 2 ^ m + 1) : False := by
  have h858001 := S.seed 858001 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 858001 ∣ 16 ^ 13 + 1).trans D)
  have h67 := S.next 67 (checkedPrime (by decide)) (by decide) 858001 h858001 (by decide +kernel)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 13 + 1).trans D) 67 h67 (by decide +kernel)

private theorem rejectFactor17 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 17 + 1 ∣ 2 ^ m + 1) : False := by
  exact S.sourceSq 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 * 17 ∣ 16 ^ 17 + 1).trans D)

private theorem rejectFactor19 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 19 + 1 ∣ 2 ^ m + 1) : False := by
  have h148961 := S.seed 148961 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 148961 ∣ 16 ^ 19 + 1).trans D)
  have h37 := S.next 37 (checkedPrime (by decide)) (by decide) 148961 h148961 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 37 h37 (by decide +kernel)
  have h1217 := S.seed 1217 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1217 ∣ 16 ^ 19 + 1).trans D)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 1217 h1217 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 29 h29 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 29) eqn

private theorem rejectFactor23 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 23 + 1 ∣ 2 ^ m + 1) : False := by
  have h291280009243618888211558641 := S.seed 291280009243618888211558641 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 291280009243618888211558641 ∣ 16 ^ 23 + 1).trans D)
  have h97591777 := S.next 97591777 (checkedPrime (by decide)) (by decide) 291280009243618888211558641 h291280009243618888211558641 (by decide +kernel)
  have h48795889 := S.next 48795889 (checkedPrime (by decide)) (by decide) 97591777 h97591777 (by decide +kernel)
  have eqn := S.unique 11 (checkedPrime (by decide)) (by decide) 48795889 h48795889 291280009243618888211558641 h291280009243618888211558641 (by decide +kernel) (by decide +kernel)
  exact (by decide : (48795889 : ℕ) ≠ 291280009243618888211558641) eqn

private theorem rejectFactor29 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 29 + 1 ∣ 2 ^ m + 1) : False := by
  have h59393 := S.seed 59393 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 59393 ∣ 16 ^ 29 + 1).trans D)
  have h521 := S.next 521 (checkedPrime (by decide)) (by decide) 59393 h59393 (by decide +kernel)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 521 h521 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 59393 h59393 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 29 h29 19 h19 (by decide +kernel) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 19) eqn

private theorem rejectFactor31 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 31 + 1 ∣ 2 ^ m + 1) : False := by
  have h290657 := S.seed 290657 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 290657 ∣ 16 ^ 31 + 1).trans D)
  have h193 := S.next 193 (checkedPrime (by decide)) (by decide) 290657 h290657 (by decide +kernel)
  have h97 := S.next 97 (checkedPrime (by decide)) (by decide) 193 h193 (by decide +kernel)
  exact S.succSq 7 (checkedPrime (by decide)) (by decide) 97 h97 (by decide +kernel)

private theorem rejectFactor37 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 37 + 1 ∣ 2 ^ m + 1) : False := by
  have h20988936657440586486151264256610222593863921 := S.seed 20988936657440586486151264256610222593863921 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 20988936657440586486151264256610222593863921 ∣ 16 ^ 37 + 1).trans D)
  have h11855874553 := S.next 11855874553 (checkedPrime (by decide)) (by decide) 20988936657440586486151264256610222593863921 h20988936657440586486151264256610222593863921 (by decide +kernel)
  have h160214521 := S.next 160214521 (checkedPrime (by decide)) (by decide) 11855874553 h11855874553 (by decide +kernel)
  have h109 := S.next 109 (checkedPrime (by decide)) (by decide) 160214521 h160214521 (by decide +kernel)
  have h37 := S.next 37 (checkedPrime (by decide)) (by decide) 11855874553 h11855874553 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 37 h37 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 109 h109 19 h19 (by decide +kernel) (by decide +kernel)
  exact (by decide : (109 : ℕ) ≠ 19) eqn

private theorem rejectFactor41 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 41 + 1 ∣ 2 ^ m + 1) : False := by
  have h8562191377 := S.seed 8562191377 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 8562191377 ∣ 16 ^ 41 + 1).trans D)
  have h1438057 := S.next 1438057 (checkedPrime (by decide)) (by decide) 8562191377 h8562191377 (by decide +kernel)
  have h83 := S.next 83 (checkedPrime (by decide)) (by decide) 1438057 h1438057 (by decide +kernel)
  have h13 := S.next 13 (checkedPrime (by decide)) (by decide) 8562191377 h8562191377 (by decide +kernel)
  have eqn := S.unique 7 (checkedPrime (by decide)) (by decide) 83 h83 13 h13 (by decide +kernel) (by decide +kernel)
  exact (by decide : (83 : ℕ) ≠ 13) eqn

private theorem rejectFactor43 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 43 + 1 ∣ 2 ^ m + 1) : False := by
  have h3855260977 := S.seed 3855260977 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 3855260977 ∣ 16 ^ 43 + 1).trans D)
  have h517207 := S.next 517207 (checkedPrime (by decide)) (by decide) 3855260977 h3855260977 (by decide +kernel)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 43 + 1).trans D) 517207 h517207 (by decide +kernel)

private theorem rejectFactor47 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 47 + 1 ∣ 2 ^ m + 1) : False := by
  have h1198107457 := S.seed 1198107457 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1198107457 ∣ 16 ^ 47 + 1).trans D)
  have h599053729 := S.next 599053729 (checkedPrime (by decide)) (by decide) 1198107457 h1198107457 (by decide +kernel)
  have h16453 := S.next 16453 (checkedPrime (by decide)) (by decide) 599053729 h599053729 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 16453 h16453 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 599053729 h599053729 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 599053729) eqn

private theorem rejectFactor53 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 53 + 1 ∣ 2 ^ m + 1) : False := by
  have h1692645313 := S.seed 1692645313 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1692645313 ∣ 16 ^ 53 + 1).trans D)
  have h846322657 := S.next 846322657 (checkedPrime (by decide)) (by decide) 1692645313 h1692645313 (by decide +kernel)
  have h423161329 := S.next 423161329 (checkedPrime (by decide)) (by decide) 846322657 h846322657 (by decide +kernel)
  have h29 := S.next 29 (checkedPrime (by decide)) (by decide) 423161329 h423161329 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 29 h29 423161329 h423161329 (by decide +kernel) (by decide +kernel)
  exact (by decide : (29 : ℕ) ≠ 423161329) eqn

private theorem rejectFactor59 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 59 + 1 ∣ 2 ^ m + 1) : False := by
  have h11329 := S.seed 11329 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 11329 ∣ 16 ^ 59 + 1).trans D)
  have h1889 := S.seed 1889 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 1889 ∣ 16 ^ 59 + 1).trans D)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 11329 h11329 1889 h1889 (by decide +kernel) (by decide +kernel)
  exact (by decide : (11329 : ℕ) ≠ 1889) eqn

private theorem rejectFactor61 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 61 + 1 ∣ 2 ^ m + 1) : False := by
  have h37831175201 := S.seed 37831175201 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 37831175201 ∣ 16 ^ 61 + 1).trans D)
  have h67 := S.next 67 (checkedPrime (by decide)) (by decide) 37831175201 h37831175201 (by decide +kernel)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 61 + 1).trans D) 67 h67 (by decide +kernel)

private theorem rejectFactor67 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 67 + 1 ∣ 2 ^ m + 1) : False := by
  have h75041 := S.seed 75041 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 75041 ∣ 16 ^ 67 + 1).trans D)
  have h379 := S.next 379 (checkedPrime (by decide)) (by decide) 75041 h75041 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 379 h379 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 379 h379 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 379) eqn

private theorem rejectFactor71 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 71 + 1 ∣ 2 ^ m + 1) : False := by
  have h2273 := S.seed 2273 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 2273 ∣ 16 ^ 71 + 1).trans D)
  have h379 := S.next 379 (checkedPrime (by decide)) (by decide) 2273 h2273 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 379 h379 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 379 h379 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 379) eqn

private theorem rejectFactor73 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 73 + 1 ∣ 2 ^ m + 1) : False := by
  have h19602880710043505617 := S.seed 19602880710043505617 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 19602880710043505617 ∣ 16 ^ 73 + 1).trans D)
  exact S.separate 17 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 17 ∣ 16 ^ 73 + 1).trans D) 19602880710043505617 h19602880710043505617 (by decide +kernel)

private theorem rejectFactor79 {P : Finset ℕ} {m : ℕ} (S : SourceRules P m)
    (D : 16 ^ 79 + 1 ∣ 2 ^ m + 1) : False := by
  have h504337 := S.seed 504337 (checkedPrime (by decide)) (by decide) ((by decide +kernel : 504337 ∣ 16 ^ 79 + 1).trans D)
  have h252169 := S.next 252169 (checkedPrime (by decide)) (by decide) 504337 h504337 (by decide +kernel)
  have h151 := S.next 151 (checkedPrime (by decide)) (by decide) 252169 h252169 (by decide +kernel)
  have h19 := S.next 19 (checkedPrime (by decide)) (by decide) 151 h151 (by decide +kernel)
  have eqn := S.unique 5 (checkedPrime (by decide)) (by decide) 19 h19 252169 h252169 (by decide +kernel) (by decide +kernel)
  exact (by decide : (19 : ℕ) ≠ 252169) eqn

/-- Every listed odd prime is forbidden as a divisor of the odd part of the dyadic exponent. -/
def forbiddenMultipliers : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

theorem forbidden_of_balance {m K' e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (ha : m % 8 = 4) : ∀ q ∈ forbiddenMultipliers, ¬ q ∣ m / 4 := by
  have S := sourceRulesOfBalance hP E
  intro q hq hd
  have D := liftSource ha hd
  simp only [forbiddenMultipliers, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rejectFactor3 S D
  · exact rejectFactor5 S D
  · exact rejectFactor7 S D
  · exact rejectFactor11 S D
  · exact rejectFactor13 S D
  · exact rejectFactor17 S D
  · exact rejectFactor19 S D
  · exact rejectFactor23 S D
  · exact rejectFactor29 S D
  · exact rejectFactor31 S D
  · exact rejectFactor37 S D
  · exact rejectFactor41 S D
  · exact rejectFactor43 S D
  · exact rejectFactor47 S D
  · exact rejectFactor53 S D
  · exact rejectFactor59 S D
  · exact rejectFactor61 S D
  · exact rejectFactor67 S D
  · exact rejectFactor71 S D
  · exact rejectFactor73 S D
  · exact rejectFactor79 S D

/-- This sieve does not depend on the multiplicity of 3 or on the other prime divisors. -/
theorem unitary_exponent_sieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 8 = 4) :
    ∀ q ∈ forbiddenMultipliers, ¬ q ∣ padicValNat 2 n / 4 := by
  obtain ⟨d, sim⟩ := simple_of_unique_repeated h.2.ne' hs
  have pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d, h.2.ne'⟩
  obtain ⟨hp, bal⟩ := kernel_balance_one h pf (by norm_num) sim
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact forbidden_of_balance hp bal ha

private theorem smallFactorTable : (List.range 83).all (fun t =>
    t ≤ 1 || t % 2 == 0 || forbiddenMultipliers.any (fun p => t % p == 0)) = true := by
  decide +kernel

theorem dyadic_gap {m : ℕ} (ha : m % 8 = 4) (hf : ∀ p ∈ forbiddenMultipliers, ¬ p ∣ m / 4) :
    m = 4 ∨ 332 ≤ m := by
  by_contra! bad
  have lt : m / 4 < 83 := by omega
  have ne : ¬ m / 4 ≤ 1 := by omega
  have odd : m / 4 % 2 ≠ 0 := by omega
  have small := List.all_eq_true.mp smallFactorTable (m / 4) (List.mem_range.mpr lt)
  simp only [decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at small
  rcases small with (h | h) | h
  · exact ne h
  · exact odd h
  · obtain ⟨q, hq, divis⟩ := List.any_eq_true.mp h
    exact hf q hq (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp divis))

private theorem boundSeven {T : Finset ℕ} {b : ℕ} (lo : ∀ p ∈ T, 7 ≤ p) (hc : T.card ≤ b) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ (8 / 7 : ℚ) ^ b := by
  calc
    _ ≤ ∏ _p ∈ T, (8 / 7 : ℚ) := by
      apply Finset.prod_le_prod (fun p _ => by positivity)
      intro p hp
      have hl : (7 : ℚ) ≤ p := by exact_mod_cast lo p hp
      have f := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1) (by norm_num : (0 : ℚ) < 7) hl
      linarith
    _ = (8 / 7 : ℚ) ^ T.card := by simp only [Finset.prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hc

private theorem sevenOfPrime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    7 ≤ p := by
  by_contra! lt
  interval_cases p <;> contradiction

private theorem fourImpossible {P : Finset ℕ} {e : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (he : 2 ≤ e)
    (E : (2 ^ 4 + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (4 + 1) * 3 ^ e * ∏ p ∈ P, p) : False := by
  have odd3 : Odd (3 ^ e) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨u, hu⟩ := odd3
  have dk : 2 ∣ 1 + 3 ^ e := ⟨u + 1, by omega⟩
  have dP : 2 ^ P.card ∣ ∏ p ∈ P, (p + 1) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := P) (fun _ => 2) (fun p => p + 1) (fun p hp => by
      obtain ⟨k, hk⟩ := (hP p hp).1.odd_of_ne_two (hP p hp).2
      exact ⟨k + 1, by omega⟩)
  have cap : P.card ≤ 4 := by
    by_contra! high
    have dv : 2 ^ 5 ∣ ∏ p ∈ P, (p + 1) := (pow_dvd_pow (2 : ℕ) high).trans dP
    have d6 : 2 * 2 ^ 5 ∣ (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := Nat.mul_dvd_mul dk dv
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.not_two_pow_dvd hP
      (fun hd => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)) E
    rw [Nat.mul_assoc]
    exact d6.mul_left _
  have S := sourceRulesOfBalance hP E
  have h17 : 17 ∈ P := S.seed 17 (by norm_num) (by decide) (by decide)
  let R := P.erase 17
  have cardR : R.card ≤ 3 := by
    have eqr : R.card = P.card - 1 := Finset.card_erase_of_mem h17
    omega
  have lo (p : ℕ) (hp : p ∈ R) (h5 : p ≠ 5) : 7 ≤ p :=
    sevenOfPrime (hP p (Finset.mem_of_mem_erase hp)).1 (hP p (Finset.mem_of_mem_erase hp)).2
      (fun e => h3 (e ▸ Finset.mem_of_mem_erase hp)) h5
  have wr : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤ (6 / 5 : ℚ) * (8 / 7) ^ 2 := by
    by_cases h5 : 5 ∈ R
    · have cardSmall : (R.erase 5).card ≤ 2 := by
        rw [Finset.card_erase_of_mem h5]
        omega
      have sm := boundSeven (T := R.erase 5) (fun p hp => lo p (Finset.mem_of_mem_erase hp)
        (Finset.mem_erase.mp hp).1) cardSmall
      rw [← Finset.mul_prod_erase R (fun p => 1 + 1 / (p : ℚ)) h5]
      calc
        _ ≤ (1 + 1 / (5 : ℚ)) * (8 / 7) ^ 2 := mul_le_mul_of_nonneg_left sm (by norm_num)
        _ = _ := by norm_num
    · have sm := boundSeven (T := R) (fun p hp => lo p hp (fun e => h5 (e ▸ hp))) cardR
      linarith
  have total : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ (18 / 17 : ℚ) * (6 / 5) * (8 / 7) ^ 2 := by
    rw [← Finset.mul_prod_erase P (fun p => 1 + 1 / (p : ℚ)) h17]
    change (1 + 1 / (17 : ℚ)) * (∏ p ∈ R, (1 + 1 / (p : ℚ))) ≤ _
    linarith
  have pos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by exact_mod_cast (hP p hp).1.pos
  have prodPos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos pos
  have w : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have positive := pos p hp
    field_simp
  have eqn : (17 : ℚ) * (1 + 3 ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) = 32 * 3 ^ e * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have ratio : (∏ p ∈ P, (1 + 1 / (p : ℚ))) = 32 * 3 ^ e / (17 * (1 + 3 ^ e)) := by
    rw [w]
    apply (div_eq_div_iff prodPos.ne' (by positivity)).mpr
    linarith only [eqn]
  have nine : (9 : ℚ) ≤ 3 ^ e :=
    (show (3 : ℚ) ^ 2 ≤ 3 ^ e from pow_le_pow_right₀ (by norm_num) he)
  have lower : (32 * 9 / (17 * 10) : ℚ) ≤ 32 * 3 ^ e / (17 * (1 + 3 ^ e)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [nine]
  rw [ratio] at total
  linarith only [lower, total]

/-- The exponent is at least 332 for every unitary perfect number in this residue class
whose only repeated odd prime is 3, with no restriction on its multiplicity. -/
theorem unitary_exponent_lower {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 8 = 4) : 332 ≤ padicValNat 2 n := by
  have gap := dyadic_gap ha (unitary_exponent_sieve h hs ha)
  rcases gap with four | high
  · exfalso
    obtain ⟨d, sim⟩ := simple_of_unique_repeated h.2.ne' hs
    have pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d, h.2.ne'⟩
    have hmult : 2 ≤ n.factorization 3 :=
      ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization h.2.ne').mp ((hs 3).mpr rfl).2.2
    obtain ⟨hp, bal⟩ := kernel_balance_one h pf (by norm_num) sim
    rw [Nat.factorization_def n Nat.prime_two, four] at bal
    exact fourImpossible hp (fun hq => (Finset.mem_filter.mp hq).2 (Finset.mem_singleton_self 3)) hmult bal
  · exact high


private theorem totient_prod {L : List ℕ} (nd : L.Nodup) (pr : ∀ p ∈ L, p.Prime) :
    L.prod.totient = (L.map (fun p => p-1)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨new,nd⟩ := List.nodup_cons.mp nd
    have prime := pr p (List.mem_cons_self ..)
    have ps (r : ℕ) (hr : r ∈ L) : r.Prime := pr r (List.mem_cons_of_mem _ hr)
    have cop : p.Coprime L.prod := by
      apply prime.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨r,hr,dv⟩ := (Prime.dvd_prod_iff prime.prime).mp hd
      have eqn : p = r := (Nat.prime_dvd_prime_iff_eq prime (ps r hr)).mp dv
      exact new (eqn ▸ hr)
    simp only [List.prod_cons,List.map_cons,Nat.totient_mul cop,Nat.totient_prime prime,ih nd ps]

/-- The odd multipliers surviving the source-prime tests in each complete period. -/
def exponentPeriod : ℕ := forbiddenMultipliers.prod

open scoped Classical in
theorem exact_survivors (a : ℕ) :
    ((Finset.Ico a (a + 2 * exponentPeriod)).filter
      (fun t => Odd t ∧ ∀ p ∈ forbiddenMultipliers, ¬ p ∣ t)).card =
        400440702414394285778534400000 := by
  classical
  have prime : ∀ p ∈ forbiddenMultipliers, Nat.Prime p := by decide +kernel
  have surviving (t : ℕ) : exponentPeriod.Coprime t ↔ ∀ p ∈ forbiddenMultipliers, ¬ p ∣ t := by
    constructor
    · intro cop p hp hd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, prime p hp, List.dvd_prod hp, hd⟩) cop
    · intro no
      by_contra share
      obtain ⟨p,hp,hd,ht⟩ := Nat.Prime.not_coprime_iff_dvd.mp share
      obtain ⟨q,hq,pq⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (prime q hq)).mp pq
      exact no p hq ht
  have oddP : Odd exponentPeriod := Nat.odd_iff.mpr (by decide +kernel)
  have eqn : ((Finset.Ico a (a + 2 * exponentPeriod)).filter
      (fun t => Odd t ∧ ∀ p ∈ forbiddenMultipliers, ¬ p ∣ t)) =
      (Finset.Ico a (a + 2 * exponentPeriod)).filter (fun t => (2 * exponentPeriod).Coprime t) := by
    ext t
    simp only [Finset.mem_filter, Nat.coprime_mul_iff_left, Nat.coprime_two_left, surviving]
  rw [eqn, Nat.filter_coprime_Ico_eq_totient, Nat.totient_two_mul_of_odd oddP]
  exact (totient_prod (L := forbiddenMultipliers) (by decide) prime).trans (by decide +kernel)

theorem survivor_fraction : 400440702414394285778534400000 * 10000 < 2490 * exponentPeriod := by
  decide +kernel

end OMA.Erdos1052SaturatedSeven

namespace OMA.Erdos1052Windows

/-- Counts integers in the half-open interval (a,b] which are coprime to m. -/
def count (m a b : ℕ) : ℕ := ((Finset.Ioc a b).filter (fun t => m.Coprime t)).card

theorem split_prime {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) (a b : ℕ) :
    count m a b = count (p*m) a b + count m (a/p) (b/p) := by
  classical
  let T := (Finset.Ioc a b).filter (fun t => m.Coprime t)
  have dst : ((Finset.Ioc (a/p) (b/p)).filter (fun t => m.Coprime t)).card =
      (T.filter (fun t => p ∣ t)).card := by
    apply Finset.card_bij (fun u _ => u * p)
    · intro u hu
      obtain ⟨hi, co⟩ := Finset.mem_filter.mp hu
      obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
        Nat.coprime_mul_iff_right.mpr ⟨co, hc⟩⟩, dvd_mul_left p u⟩
      · exact (Nat.div_lt_iff_lt_mul hp.pos).mp h1
      · exact (Nat.le_div_iff_mul_le hp.pos).mp h2
    · intro u _ v _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro t ht
      obtain ⟨ht, hd⟩ := Finset.mem_filter.mp ht
      obtain ⟨hi, co⟩ := Finset.mem_filter.mp ht
      obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
      obtain ⟨u, rfl⟩ := hd
      rw [Nat.mul_comm p u] at *
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
        (Nat.coprime_mul_iff_right.mp co).1⟩, rfl⟩
      · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr h1
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr h2
  have free : T.filter (fun t => ¬p ∣ t) = (Finset.Ioc a b).filter (fun t => (p*m).Coprime t) := by
    ext t
    simp only [T, Finset.mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
    tauto
  have s := Finset.card_filter_add_card_filter_not (s := T) (fun t : ℕ => p ∣ t)
  rw [free, ←dst] at s
  simpa only [count, T, add_comm] using s.symm

private theorem division_error (a b p : ℕ) (hp : 0 < p) :
    |((b : ℚ) - a) / p - ((b / p : ℕ) - (a / p : ℕ) : ℚ)| ≤ 1 - 1 / (p : ℚ) := by
  have decomp (x : ℕ) : (x : ℚ) = (x % p : ℕ) + (p : ℚ) * (x/p : ℕ) := by
    exact_mod_cast (Nat.mod_add_div x p).symm
  have rp (x : ℕ) : ((x % p : ℕ) : ℚ) < p := by exact_mod_cast Nat.mod_lt x hp
  have pos : 0 < (p : ℚ) := by exact_mod_cast hp
  have hA := decomp a
  have hB := decomp b
  have h := rp a
  have h' := rp b
  have eqn : ((b : ℚ) - a) / p - ((b / p : ℕ) - (a / p : ℕ) : ℚ) =
        (((b%p : ℕ) : ℚ) - (a%p : ℕ)) / p := by
    field_simp
    linarith
  have shift : 1 - 1 / (p : ℚ) = ((p : ℚ) - 1) / p := by
    field_simp
  have rem (x : ℕ) : ((x % p : ℕ) : ℚ) + 1 ≤ p := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt x hp)
  rw [eqn, shift, abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos, abs_le]
  constructor <;> linarith [rem a, rem b, show (0 : ℚ) ≤ (b%p : ℕ) by positivity,
    show (0 : ℚ) ≤ (a%p : ℕ) by positivity]



structure Estimate (m : ℕ) (density err : ℚ) : Prop where
  nonneg : 0 ≤ density
  atMostOne : density ≤ 1
  bound : ∀ a b : ℕ, a ≤ b →
    |(count m a b : ℚ) - ((b : ℚ) - a) * density| ≤ err

theorem estimate_one : Estimate 1 1 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro a b h
  simp [count, Nat.cast_sub h]

theorem estimate_mul {m p : ℕ} {d E : ℚ} (hp : p.Prime) (hc : m.Coprime p)
    (H : Estimate m d E) : Estimate (p*m) ((1-1/(p:ℚ))*d) (2*E+(1-1/(p:ℚ))*d) := by
  have hpq : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  have hfrac : 0 ≤ (1 : ℚ) / p := by positivity
  have hsmall : (1 : ℚ) / p ≤ 1 := (div_le_one (by positivity)).mpr hpq
  refine ⟨mul_nonneg (by linarith) H.nonneg,
    (mul_le_mul_of_nonneg_right (by linarith : 1-1/(p:ℚ) ≤ 1) H.nonneg).trans (by simpa using H.atMostOne), ?_⟩
  intro a b hab
  obtain ⟨l1,u1⟩ := abs_le.mp (H.bound a b hab)
  obtain ⟨l2,u2⟩ := abs_le.mp (H.bound (a/p) (b/p) (Nat.div_le_div_right hab))
  have dev := division_error a b p hp.pos
  have err : |(((b : ℚ)-a)/p - ((b/p:ℕ) - (a/p:ℕ):ℚ)) * d| ≤ (1-1/(p:ℚ))*d := by
    rw [abs_mul, abs_of_nonneg H.nonneg]
    exact mul_le_mul_of_nonneg_right dev H.nonneg
  obtain ⟨l3,u3⟩ := abs_le.mp err
  have hsplit : (count m a b : ℚ) = count (p*m) a b + count m (a/p) (b/p) := by
    exact_mod_cast split_prime hp hc a b
  apply abs_le.mpr
  constructor <;> simp only [div_eq_mul_inv,one_mul] at * <;> linarith

def density (ps : List ℕ) : ℚ := (ps.map (fun (p : ℕ) => 1-1/(p:ℚ))).prod

/-- Insert the primes in order from the end of the list. -/
def discrepancy : List ℕ → ℚ
  | [] => 0
  | p :: ps => 2 * discrepancy ps + (1 - 1/(p:ℚ))*density ps

theorem estimate_list (ps : List ℕ) (nd : ps.Nodup) (prime : ∀ p ∈ ps, Nat.Prime p) :
    Estimate ps.prod (density ps) (discrepancy ps) := by
  induction ps with
  | nil => simpa [density, discrepancy] using estimate_one
  | cons p ps ih =>
    obtain ⟨new,nd⟩ := List.nodup_cons.mp nd
    have hp := prime p List.mem_cons_self
    have psprime (r : ℕ) (hr : r ∈ ps) : r.Prime := prime r (List.mem_cons_of_mem _ hr)
    have cop : p.Coprime ps.prod := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨r,hr,dv⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (psprime r hr)).mp dv
      exact new hr
    have step := estimate_mul hp cop.symm (ih nd psprime)
    simpa only [density, discrepancy, List.prod_cons, List.map_cons] using step

theorem discrepancy_cap (ps : List ℕ) (nd : ps.Nodup) (prime : ∀ p ∈ ps, Nat.Prime p) :
    discrepancy ps ≤ 2^ps.length - 1 := by
  induction ps with
  | nil => norm_num [discrepancy]
  | cons p ps ih =>
    have h := ih (List.nodup_cons.mp nd).2 (fun q h => prime q (List.mem_cons_of_mem p h))
    have rho := (estimate_list (p :: ps) nd prime).atMostOne
    change (1 - 1 / (p : ℚ)) * density ps ≤ 1 at rho
    rw [discrepancy, List.length_cons, pow_succ]
    linarith

/-- The odd multipliers occurring as v₂(n)/4 for an integer with the specified repeated odd prime. -/
def Occurs (t : ℕ) : Prop := Odd t ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧ padicValNat 2 n = 4*t

theorem occurs_coprime {t : ℕ} (ht : Occurs t) (wheel : List ℕ)
    (primes : ∀ p ∈ wheel, Nat.Prime p)
    (inclusion : ∀ p ∈ wheel, p ≠ 2 → p ∈ OMA.Erdos1052SaturatedSeven.forbiddenMultipliers) :
    wheel.prod.Coprime t := by
  obtain ⟨odd,n,un,repeat3,eqn⟩ := ht
  have ht2 := Nat.odd_iff.mp odd
  have ha : padicValNat 2 n % 8 = 4 := by omega
  have hdiv : padicValNat 2 n / 4 = t := by omega
  have excluded := OMA.Erdos1052SaturatedSeven.unitary_exponent_sieve un repeat3 ha
  rw [hdiv] at excluded
  by_contra hn
  obtain ⟨p, hp, hpW, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨q,hq,hd⟩ := (Prime.dvd_prod_iff hp.prime).mp hpW
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp hd
  by_cases h2 : p = 2
  · subst p
    obtain ⟨u, hu⟩ := hpt
    omega
  · exact excluded p (inclusion p hq h2) hpt

open scoped Classical in
private theorem count_bound (a N k : ℕ) (wheel : List ℕ) (nd : wheel.Nodup)
    (pr : ∀ p ∈ wheel, Nat.Prime p)
    (inc : ∀ p ∈ wheel, p ≠ 2 → p ∈ OMA.Erdos1052SaturatedSeven.forbiddenMultipliers)
    (limit : (N : ℚ) * density wheel + discrepancy wheel < k + 1) :
    ((Finset.Ioc a (a+N)).filter Occurs).card ≤ k := by
  classical
  suffices cap : count wheel.prod a (a + N) ≤ k by
    apply le_trans _ cap
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hi,possible⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hi,occurs_coprime possible wheel pr inc⟩
  have h := (abs_le.mp ((estimate_list wheel nd pr).bound a (a+N) (by omega))).2
  push_cast at h
  have lt : (count wheel.prod a (a+N) : ℚ) < k+1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

open scoped Classical in
/-- At most 408 of any 1000 consecutive odd multipliers can occur. -/
theorem thousand_odd (a : ℕ) :
    ((Finset.Ioc a (a + 2000)).filter Occurs).card ≤ 408 := by
  apply count_bound _ _ _ [13, 11, 7, 5, 3, 2] (by decide) (by decide) (by decide)
  norm_num [density, discrepancy]

open scoped Classical in
/-- At most 289879 of any 1000000 consecutive odd multipliers can occur. -/
theorem million_odd (a : ℕ) :
    ((Finset.Ioc a (a + 2000000)).filter Occurs).card ≤ 289879 := by
  apply count_bound _ _ _ [43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2] (by decide) (by decide) (by decide)
  norm_num [density, discrepancy]

open scoped Classical in
/-- At most 25971773 of any 100000000 consecutive odd multipliers can occur. -/
theorem hundred_million_odd (a : ℕ) :
    ((Finset.Ioc a (a + 200000000)).filter Occurs).card ≤ 25971773 := by
  apply count_bound _ _ _ [71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2] (by decide) (by decide) (by decide)
  norm_num [density, discrepancy]

end OMA.Erdos1052Windows
