import research.Erdos1052Sieve
import research.Erdos1052UnitaryBridge

/-!
# Exact first failures and the two-prime case in Erdős problem 1052

For the necessary test gcd(m, 2^(2^r m)+1)=1, the first odd failures at levels
20, 24 and 33 are 2126512141, 38788923409 and 69578470195215. All three pass
the weaker Fermat-number test. The next failure at level 33 is 119606249259067.
It is the first with at most two distinct prime factors. Each search is checked by the
Lean kernel using modular squaring and an exhaustive interval certificate.

The two-prime question is motivated by Rexarrior's reduction #48339 in
lefttosolve2/open-math-agents, which bounds the number of distinct odd primes in
the exponent by two on this branch. The proofs below classify the gcd for any
two-prime support using Frobenius and the lifting-the-exponent lemma. For any
natural base x and odd m, gcd(m,x^m+1) is a unitary divisor of m.

The bridge transfers the explicit exclusions to the genuine unitary-divisor
sum in the reviewed problem declaration. Research by @wtho704.
-/

namespace Erdos1052Sieve

open Finset

/- Kernel-checked certificates for the first witnesses -/

/-- Repeated squaring computes 2^(2^r) modulo q without materializing the power. -/
def levelResidue (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | r+1 => let z := levelResidue q r; (z*z)%q

theorem levelResidue_correct (q r : ℕ) : levelResidue q r ≡ 2^(2^r) [MOD q] := by
  induction r with
  | zero => simpa [levelResidue] using Nat.mod_modEq 2 q
  | succ r ih =>
    simp only [levelResidue,pow_succ 2 r,pow_mul,pow_two]
    exact (Nat.mod_modEq _ q).trans (ih.mul ih)

/-- Test a run of odd powers, increasing the odd exponent by two each time. -/
def clearRun (q step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => ((y+1)%q != 0) && clearRun q step n ((y*step)%q)

theorem clearRun_sound {q step n y : ℕ} (h : clearRun q step n y = true)
    {j : ℕ} (hj : j<n) : ¬q ∣ y*step^j+1 := by
  induction n generalizing y j with
  | zero => omega
  | succ n ih =>
    simp only [clearRun,Bool.and_eq_true] at h
    obtain ⟨now,tail⟩ := h
    cases j with
    | zero => simpa [Nat.dvd_iff_mod_eq_zero] using now
    | succ j =>
      have hh := ih tail (by omega : j<n)
      intro hd
      apply hh
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.trans _ (Nat.modEq_zero_iff_dvd.mpr hd)
      convert! ((Nat.mod_modEq (y*step) q).mul_right (step^j)).add_right 1 using 1; ring

def clearIndex (r B k : ℕ) : Bool :=
  let q := candidate (2^r) k
  let x := levelResidue q r
  clearRun q ((x*x)%q) ((B/q+1)/2) x

theorem clearIndex_sound {r B k t : ℕ} (h : clearIndex r B k = true) (ht : Odd t)
    (hm : candidate (2^r) k*t ≤ B) :
    ¬candidate (2^r) k ∣ 2^(2^r*t)+1 := by
  let q := candidate (2^r) k
  let x := levelResidue q r
  have hq : 0<q := Nat.succ_pos _
  obtain ⟨j,rfl⟩ := ht
  have lim : 2*j+1 ≤ B/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa [q,Nat.mul_comm] using hm)
  have no := clearRun_sound h (by omega : j < (B/q+1)/2)
  have hx : x ≡ 2^(2^r) [MOD q] := levelResidue_correct q r
  have hs : (x*x)%q ≡ (2^(2^r))^2 [MOD q] := by
    rw [pow_two]
    exact (Nat.mod_modEq _ q).trans (hx.mul hx)
  have same : x*((x*x)%q)^j+1 ≡ 2^(2^r*(2*j+1))+1 [MOD q] := by
    convert! (hx.mul (hs.pow j)).add_right 1 using 1
    rw [pow_mul, pow_succ, pow_mul]; ring
  intro hd
  exact no (Nat.modEq_zero_iff_dvd.mp (same.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

/-- Balanced traversal keeps the kernel's recursion depth logarithmic in
the number of prime indices covered. -/
def clearTree (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => p a
  | h+1, a => clearTree p h a && clearTree p h (a+2^h)

theorem clearTree_sound {p : ℕ → Bool} {h a k : ℕ} (ok : clearTree p h a = true)
    (lo : a≤k) (hi : k<a+2^h) : p k = true := by
  induction h generalizing a with
  | zero =>
    simp only [pow_zero] at hi
    have eqn : a=k := by omega
    simpa [eqn,clearTree] using ok
  | succ h ih =>
    simp only [clearTree,Bool.and_eq_true] at ok
    obtain ⟨l,r⟩ := ok
    rw [pow_succ] at hi
    by_cases e : k<a+2^h
    · exact ih l lo e
    · exact ih r (by omega) (by omega)

/-- Frobenius reduces a witness modulo a prime divisor q of m=q*t to the cofactor t. -/
theorem bounded_witness {r B m : ℕ} (hm : Odd m) (small : m≤B) (bad : ¬m.Coprime (2^(2^r*m)+1)) :
    ∃ k t, 1≤k ∧ k≤B/(2*2^r) ∧ m=candidate (2^r) k*t ∧ Odd t ∧
      candidate (2^r) k ∣ 2^(2^r*t)+1 := by
  obtain ⟨q,hp,hqm,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨k,hk,form⟩ := Erdos1052Mersenne.seed_root_form (dvd_mul_right (2^r) m)
    (Nat.mul_pos (by positivity) hm.pos) hp hqs
  have he : q=candidate (2^r) k := by simpa [candidate,pow_succ,Nat.mul_comm] using form
  have bound := (Nat.le_of_dvd hm.pos hqm).trans small
  have dk : k ≤ B/(2*2^r) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [he] at bound; dsimp [candidate] at bound; rw [Nat.mul_comm]; omega)
  obtain ⟨t,et⟩ := hqm
  have ht : Odd t := hm.of_dvd_nat (et ▸ dvd_mul_left t q)
  refine ⟨k,t,hk,dk,by simpa only [←he] using et,ht,?_⟩
  rw [←he]
  let : Fact q.Prime := ⟨hp⟩
  have frob : ((2^(2^r*t) : ℕ):ZMod q)^q = ((2^(2^r*t) : ℕ):ZMod q) :=
    map_natCast (frobenius (ZMod q) q) _
  have rd : 2^r*m = (2^r*t)*q := by rw [et]; ring
  rw [rd,pow_mul,← ZMod.natCast_eq_zero_iff] at hqs
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at frob hqs ⊢
  rwa [frob] at hqs

/-- Composite q may safely be included in the finite certificate, so
the kernel needs no primality oracle to exhaust this interval. -/
theorem clean_prefix {r B h : ℕ} (sz : B/(2*2^r) < 1+2^h)
    (ok : clearTree (clearIndex r B) h 1 = true) {m : ℕ} (hm : Odd m) (small : m≤B) :
    m.Coprime (2^(2^r*m)+1) := by
  by_contra bad
  obtain ⟨k,t,hk,dk,eqn,ht,hq⟩ := bounded_witness hm small bad
  have good := clearTree_sound ok hk (lt_of_le_of_lt dk sz)
  exact clearIndex_sound good ht (eqn ▸ small) hq

/-- A divisor q need not be prime to certify an actual failure. -/
theorem certified_factor {r q t : ℕ} (hq : Odd q)
    (certificate : (levelResidue q r ^ t+1)%q = 0) : q ∣ 2^(2^r*(q*t))+1 := by
  have hres : q ∣ 2^(2^r*t)+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [pow_mul]
    exact (((levelResidue_correct q r).pow t).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero certificate))
  have div : 2^(2^r*t)+1 ∣ 2^(2^r*(q*t))+1 := by
    rw [show 2^r*(q*t)=(2^r*t)*q by ring,pow_mul 2 (2^r*t) q]
    simpa using hq.nat_add_dvd_pow_add_pow (2^(2^r*t)) 1
  exact hres.trans div

theorem failure_at {r q t : ℕ} (hq : Odd q) (ht : Odd t) (hbig : 1<q)
    (certificate : (levelResidue q r ^ t+1)%q = 0) : excluded r (q*t) :=
  ⟨hq.mul ht,Nat.not_coprime_of_dvd_of_dvd hbig (dvd_mul_right q t)
    (certified_factor hq certificate)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem first_failure_20 :
    excluded 20 2126512141 ∧ ∀ m < 2126512141, Odd m → m.Coprime (2^(2^20*m)+1) := by
  constructor
  · exact failure_at (q := 163577857) (t := 13) (by decide) (by decide) (by decide) (by decide +kernel)
  · intro m hm oddm
    exact clean_prefix (r := 20) (B := 2126512140) (h := 10) (by decide)
      (by decide +kernel) oddm (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem first_failure_24 :
    excluded 24 38788923409 ∧ ∀ m < 38788923409, Odd m → m.Coprime (2^(2^24*m)+1) := by
  constructor
  · exact failure_at (q := 2281701377) (t := 17) (by decide) (by decide) (by decide) (by decide +kernel)
  · intro m hm oddm
    exact clean_prefix (r := 24) (B := 38788923408) (h := 11) (by decide)
      (by decide +kernel) oddm (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem first_failure_33 :
    excluded 33 69578470195215 ∧ ∀ m < 69578470195215, Odd m → m.Coprime (2^(2^33*m)+1) := by
  constructor
  · exact failure_at (q := 4638564679681) (t := 15) (by decide) (by decide) (by decide) (by decide +kernel)
  · intro m hm oddm
    exact clean_prefix (r := 33) (B := 69578470195214) (h := 12) (by decide)
      (by decide +kernel) oddm (by omega)

/- Exact gcds and consequences for unitary-perfect numbers -/

/-- The first examples fail because their odd cofactor t is large enough to change the
exponent. Computing the much smaller Fermat residue certifies that the base test passes. -/
theorem base_test {r m : ℕ} (h : Nat.gcd (levelResidue m r+1) m = 1) :
    m.Coprime (2^(2^r)+1) := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,←((levelResidue_correct m r).add_right 1).gcd_eq]
  exact h

theorem first_pass_fermat :
    Nat.Coprime 2126512141 (2^(2^20)+1) ∧ Nat.Coprime 38788923409 (2^(2^24)+1) ∧
      Nat.Coprime 69578470195215 (2^(2^33)+1) :=
  ⟨base_test (by decide +kernel),base_test (by decide +kernel),base_test (by decide +kernel)⟩

/-- The full seed gcd at multiplier m. Keep this expression opaque to
elaboration so numeric certificates never generate the full seed. -/
@[irreducible] def seedGcd (r m : ℕ) : ℕ := Nat.gcd m (2^(2^r*m)+1)

/-- If the cofactor is smaller than the first possible seed prime, the
certified witness is the entire gcd, even if the witness has repeated factors. -/
theorem certified_gcd {r q t : ℕ} (hq : Odd q) (ht : 0<t) (small : t≤2^(r+1))
    (certificate : (levelResidue q r ^ t+1)%q = 0) :
    seedGcd r (q*t) = q := by
  unfold seedGcd
  let S := 2^(2^r*(q*t))+1
  have qpos := hq.pos
  have copr : t.Coprime S := by
    by_contra bad
    obtain ⟨p,hp,pt,pS⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    obtain ⟨k,hk,form⟩ := Erdos1052Mersenne.seed_root_form (dvd_mul_right (2^r) (q*t))
      (Nat.mul_pos (by positivity) (Nat.mul_pos qpos ht)) hp pS
    have big := Nat.mul_le_mul_left (2^(r+1)) hk
    have up := Nat.le_of_dvd ht pt
    omega
  obtain ⟨s,hs⟩ := certified_factor hq certificate
  have hd : s ∣ S := by
    dsimp [S]
    rw [hs]
    exact dvd_mul_left s q
  have cop := copr.coprime_dvd_right hd
  rw [hs,Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]

set_option maxRecDepth 4096 in
theorem first_gcd_values :
    seedGcd 20 2126512141 = 163577857 ∧
    seedGcd 24 38788923409 = 2281701377 ∧
    seedGcd 33 69578470195215 = 4638564679681 := by
  refine ⟨?_,?_,?_⟩
  · rw [show 2126512141 = 163577857*13 by decide]
    exact certified_gcd (r := 20) (q := 163577857) (t := 13) (by decide) (by decide)
      (by decide) (by decide +kernel)
  · rw [show 38788923409 = 2281701377*17 by decide]
    exact certified_gcd (r := 24) (q := 2281701377) (t := 17) (by decide) (by decide)
      (by decide) (by decide +kernel)
  · rw [show 69578470195215 = 4638564679681*15 by decide]
    exact certified_gcd (r := 33) (q := 4638564679681) (t := 15) (by decide) (by decide)
      (by decide) (by decide +kernel)

/-- Every odd multiple of a failure is forbidden for the actual unitary-perfect
problem under the reviewed branch hypotheses. -/
theorem unitary_forbidden_multiples {r b n : ℕ} (hr : 0<r) (hb : excluded r b)
    (hn : Erdos1052.IsUnitaryPerfect n) (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 11) {t : ℕ} (ht : Odd t) :
    padicValNat 2 n ≠ 2^r*(b*t) := by
  intro ha
  have ex := excluded_odd_multiple hb ht
  exact ex.2 (Erdos1052Mersenne.unitary_full_seed_test hn kernel he ha hr ex.1)

theorem unitary_residual_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 11)
    {t : ℕ} (ht : Odd t) :
    padicValNat 2 n ≠ 2^20*(2126512141*t) ∧
    padicValNat 2 n ≠ 2^24*(38788923409*t) ∧
    padicValNat 2 n ≠ 2^33*(69578470195215*t) :=
  ⟨unitary_forbidden_multiples (by decide) first_failure_20.1 hn kernel he ht,
   unitary_forbidden_multiples (by decide) first_failure_24.1 hn kernel he ht,
   unitary_forbidden_multiples (by decide) first_failure_33.1 hn kernel he ht⟩

/- The least two-prime failure at level 33 -/

/-- A proper factor of the seed below the square of its least possible
prime factor is necessarily prime. -/
theorem small_seed_factor_prime {r q t : ℕ} (hq : Odd q) (big : 1<q) (ht : 0<t)
    (small : q<(2^(r+1)+1)^2) (ok : (levelResidue q r ^ t+1)%q = 0) : q.Prime := by
  have root := certified_factor hq ok
  obtain ⟨k,hk,eqn⟩ := Erdos1052Mersenne.seed_root_form (dvd_mul_right (2^r) (q*t))
    (Nat.mul_pos (by positivity) (Nat.mul_pos hq.pos ht)) (Nat.minFac_prime big.ne')
    ((Nat.minFac_dvd q).trans root)
  have order := Nat.mul_le_mul_left (2^(r+1)) hk
  have lb : 2^(r+1)+1 ≤ q.minFac := by omega
  by_contra np
  exact small.not_ge ((Nat.pow_le_pow_left lb 2).trans (Nat.minFac_sq_le_self hq.pos np))

/-- At the first high level, the first failure has three distinct prime
factors and the second has exactly two. -/
theorem first_two_factorizations :
    (69578470195215 : ℕ).primeFactors = {3,5,4638564679681} ∧
    (119606249259067 : ℕ).primeFactors = {59,2027224563713} := by
  have p := small_seed_factor_prime (r := 33) (q := 4638564679681) (t := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have u := small_seed_factor_prime (r := 33) (q := 2027224563713) (t := 59)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have h5 : Nat.Prime 5 := by decide
  have h59 : Nat.Prime 59 := by decide
  constructor
  · rw [show 69578470195215=(3*5)*4638564679681 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors,h5.primeFactors,p.primeFactors]
    decide
  · rw [show 119606249259067=59*2027224563713 by decide,Nat.primeFactors_mul (by decide) (by decide),
      h59.primeFactors,u.primeFactors]
    decide

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
theorem unique_before_second_33 {m : ℕ} (hm : m<119606249259067) (bad : excluded 33 m) :
    m=69578470195215 := by
  let B := 119606249259066
  let p (k : ℕ) := if k=270 then true else clearIndex 33 B k
  have tree : clearTree p 13 1 = true := by decide +kernel
  have size : B/(2*2^33) < 1+2^13 := by decide
  have bound : m≤B := by dsimp [B]; omega
  obtain ⟨k,t,hk,up,eqn,ht,hd⟩ := bounded_witness bad.1 bound bad.2
  by_cases ek : k=270
  · subst k
    have q : candidate (2^33) 270 = 4638564679681 := by decide
    rw [q] at eqn hd
    have tlim : t<26 := by omega
    have residues : ∀ i : Fin 26, Odd (i:ℕ) →
        (levelResidue 4638564679681 33 ^ (i:ℕ)+1)%4638564679681 = 0 → (i:ℕ)=15 :=
      by decide +kernel
    have md := (((levelResidue_correct 4638564679681 33).pow t).add_right 1).trans
      (show (2^(2^33))^t+1 ≡ 0 [MOD 4638564679681] from
        Nat.modEq_zero_iff_dvd.mpr (by simpa only [←pow_mul] using hd))
    have et := residues ⟨t,tlim⟩ ht (Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp md))
    change t=15 at et
    omega
  · have ok := clearTree_sound tree hk (lt_of_le_of_lt up size)
    have good : clearIndex 33 B k = true := by simpa only [p,if_neg ek] using ok
    exact False.elim (clearIndex_sound good ht (eqn ▸ bound) hd)

/-- Exact first failure among odd exponents with at most two distinct prime
divisors, the branch singled out by Rexarrior's reduction #48339. -/
theorem first_rank_two_33 :
    excluded 33 119606249259067 ∧ (119606249259067 : ℕ).primeFactors.card = 2 ∧
    ∀ m<119606249259067, Odd m → m.primeFactors.card≤2 → m.Coprime (2^(2^33*m)+1) := by
  refine ⟨failure_at (r := 33) (q := 2027224563713) (t := 59)
    (by decide) (by decide) (by decide) (by decide +kernel),?_,?_⟩
  · rw [first_two_factorizations.2]; decide
  · intro m hm oddm rank
    by_contra no
    have eqn := unique_before_second_33 hm ⟨oddm,no⟩
    rw [eqn,first_two_factorizations.1] at rank
    exact (by decide : ¬({3,5,4638564679681} : Finset ℕ).card≤2) rank

theorem rank_two_seed_values :
    seedGcd 33 119606249259067 = 2027224563713 ∧
    Nat.Coprime 119606249259067 (2^(2^33)+1) := by
  constructor
  · rw [show 119606249259067=2027224563713*59 by decide]
    exact certified_gcd (r := 33) (q := 2027224563713) (t := 59) (by decide) (by decide)
      (by decide) (by decide +kernel)
  · exact base_test (by decide +kernel)

/- Local prime powers and two-prime supports -/

/-- Frobenius removes every copy of a witness prime from the exponent in a test modulo p. -/
theorem strip_prime_power (p x e : ℕ) (hp : p.Prime) : x^(p^e) ≡ x [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have fp : (x : ZMod p)^p=(x : ZMod p) := map_natCast (frobenius (ZMod p) p) x
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,pow_mul,ih,fp]

/-- Frobenius and lifting the exponent determine the whole p-primary part
of the gcd. The input base x and the cofactor t are arbitrary naturals. -/
theorem primary_seed_gcd (x t e : ℕ) {p : ℕ} (hp : p.Prime) (oddp : Odd p) :
    Nat.gcd (p^e) (x^(p^e*t)+1) = if p ∣ x^t+1 then p^e else 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let y := x^t
  rw [Nat.mul_comm (p^e) t,pow_mul]
  change Nat.gcd (p^e) (y^(p^e)+1) = if p ∣ y+1 then p^e else 1
  by_cases hit : p ∣ y+1
  · rw [if_pos hit]
    apply Nat.gcd_eq_left
    have ny : ¬p ∣ y := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hit)
    have v := padicValNat.pow_add_pow (x := y) (y := 1) oddp hit ny (oddp.pow (n := e))
    simp only [one_pow,padicValNat.prime_pow] at v
    apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mpr
    change e ≤ padicValNat p (y^(p^e)+1)
    rw [v]
    omega
  · rw [if_neg hit]
    have no : ¬p ∣ y^(p^e)+1 := by
      intro h
      exact hit (Nat.modEq_zero_iff_dvd.mp
        (((strip_prime_power p y e hp).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    exact ((hp.coprime_iff_not_dvd.mpr no).pow_left e).gcd_eq_one

/-- In the case of two distinct odd primes, the full gcd is the product of
two independent all-or-nothing prime powers, each tested at the other prime power. -/
theorem two_prime_seed_gcd (x a b : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (different : p≠q) :
    Nat.gcd (p^a*q^b) (x^(p^a*q^b)+1) =
      (if p ∣ x^(q^b)+1 then p^a else 1) * (if q ∣ x^(p^a)+1 then q^b else 1) := by
  have co : (p^a).Coprime (q^b) := ((Nat.coprime_primes hp hq).mpr different).pow a b
  rw [Nat.gcd_comm,Nat.Coprime.gcd_mul _ co]
  rw [Nat.gcd_comm _ (p^a),Nat.gcd_comm _ (q^b),primary_seed_gcd x (q^b) a hp op]
  rw [Nat.mul_comm (p^a) (q^b),primary_seed_gcd x (p^a) b hq oq]

/-- For any odd m the full seed gcd takes either all or none of each
prime power in m. Consequently it is a unitary divisor of m. -/
theorem gcd_is_unitary (x m : ℕ) (hm : Odd m) :
    let g := Nat.gcd m (x^m+1)
    g.Coprime (m/g) := by
  let g := Nat.gcd m (x^m+1)
  change g.Coprime (m/g)
  by_contra bad
  obtain ⟨p,hp,pg,prest⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have gm : g ∣ m := Nat.gcd_dvd_left _ _
  have pseed := pg.trans (Nat.gcd_dvd_right m (x^m+1))
  have oddp := hm.of_dvd_nat (pg.trans gm)
  let e := padicValNat p m
  have dvd : p^e ∣ m := pow_padicValNat_dvd
  obtain ⟨t,et⟩ := dvd
  have hit : p ∣ x^t+1 := by
    have h : p ∣ (x^t)^(p^e)+1 := by simpa only [et,Nat.mul_comm (p^e) t,pow_mul] using pseed
    exact Nat.modEq_zero_iff_dvd.mp
      (((strip_prime_power p (x^t) e hp).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have primary : p^e ∣ x^m+1 := by
    rw [et,←Nat.gcd_eq_left_iff_dvd,primary_seed_gcd x t e hp oddp,if_pos hit]
  have full : p^e ∣ g := Nat.dvd_gcd ⟨t,et⟩ primary
  have excess : p^(e+1) ∣ m := by
    rw [pow_succ,←Nat.mul_div_cancel' gm]
    exact Nat.mul_dvd_mul full prest
  have up := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hm.pos.ne').mp excess
  dsimp [e] at up
  omega

theorem odd_exponent_order {p x n : ℕ} (hp : p.Prime) (hn : Odd n) :
    p ∣ x^n+1 ↔ orderOf (-(x : ZMod p)) ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [←ZMod.natCast_eq_zero_iff,orderOf_dvd_iff_pow_eq_one,hn.neg_pow]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  constructor
  · intro h
    rw [eq_neg_of_add_eq_zero_left h,neg_neg]
  · intro h
    rw [neg_eq_iff_eq_neg.mp h,neg_add_cancel]

/-- A power of q can create a new root modulo p only if q divides p-1. -/
theorem no_new_root {p q x b : ℕ} (hp : p.Prime) (hq : q.Prime) (oq : Odd q)
    (independent : ¬q ∣ p-1) : p ∣ x^(q^b)+1 ↔ p ∣ x+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have oddn := oq.pow (n := b)
  constructor
  · intro hit
    have d := (odd_exponent_order hp oddn).mp hit
    have nz : (x : ZMod p) ≠ 0 := by
      intro eqn
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
      simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,eqn,zero_pow (pow_ne_zero b hq.ne_zero),zero_add] at z
      exact one_ne_zero z
    have phi := ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr nz)
    have co := (hq.coprime_iff_not_dvd.mpr independent).pow_left b
    have one : orderOf (-(x : ZMod p)) ∣ 1 := co.gcd_eq_one ▸ Nat.dvd_gcd d phi
    simpa only [pow_one] using (odd_exponent_order hp (show Odd 1 by decide)).mpr one
  · intro hit
    exact hit.trans (by simpa only [one_pow] using oddn.nat_add_dvd_pow_add_pow x 1)

/-- On a two-prime support p<q passing the base Fermat test, the larger
prime is the only possible obstruction. The exponent b has no effect on
whether the obstruction occurs, and a failure captures the entire q^b. -/
theorem rank_two_classification (x a b : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pq : p<q) (base : ¬p ∣ x+1) :
    Nat.gcd (p^a*q^b) (x^(p^a*q^b)+1) =
      if orderOf (-(x : ZMod q)) ∣ p^a then q^b else 1 := by
  have indep : ¬q ∣ p-1 := by
    intro h
    have small := Nat.le_of_dvd (by have := hp.two_le; omega : 0<p-1) h
    omega
  have no : ¬p ∣ x^(q^b)+1 := fun h => base ((no_new_root hp hq oq indep).mp h)
  rw [two_prime_seed_gcd x a b hp hq op oq pq.ne,if_neg no,one_mul]
  simp only [odd_exponent_order hq (op.pow (n := a))]

/-- If both primes pass the base test and p does not divide q-1, every
multiplier with this support passes the full test, regardless of its exponents. -/
theorem independent_support_passes (x a b : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (pq : p<q) (pa : ¬p ∣ x+1) (qa : ¬q ∣ x+1)
    (independent : ¬p ∣ q-1) :
    Nat.Coprime (p^a*q^b) (x^(p^a*q^b)+1) := by
  rw [Nat.coprime_iff_gcd_eq_one,rank_two_classification x a b hp hq op oq pq pa]
  apply if_neg
  intro h
  exact qa ((no_new_root hq hp op independent).mp ((odd_exponent_order hq (op.pow (n := a))).mpr h))

end Erdos1052Sieve
