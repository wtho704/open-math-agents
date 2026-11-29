import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-!
# The exponent and suppliers of the repeated prime 257

Small residue exclusions use prime divisors of the two power sums. The
factorization identity then counts the total supply of 257 from simple primes.
The supplier bound counts possible residues of those primes' successors.
-/

namespace OMA.Repeat257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

private abbrev Balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p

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

set_option maxRecDepth 12000 in
private theorem prime_218615809 : Nat.Prime 218615809 := by
  refine prime_from_factors 218615809 7 [(2, 12), (3, 1), (17791, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num
  · change (7 : ZMod 218615809) ^ 218615808 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

set_option maxRecDepth 12000 in
private theorem prime_346637541139803649 : Nat.Prime 346637541139803649 := by
  refine prime_from_factors 346637541139803649 17 [(2, 9), (3, 2), (7, 1), (107, 1), (257, 1), (3221, 1), (121327, 1)] (by decide +kernel) ?_ ?_ ?_
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (17 : ZMod 346637541139803649) ^ 346637541139803648 = 1
    reduce_mod_char
  · intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Prod.fst, Nat.reduceSub, Nat.reduceDiv] <;>
      reduce_mod_char <;> decide +kernel

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem kernel_prime (e p : ℕ) (hp : p.Prime) (hd : p ∣ 257 ^ e) :
    p ∈ ({257} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp prime257).mp (hp.dvd_of_dvd_pow hd))

private theorem dvd_one_add_pow {p b n : ℕ}
    (h : (1 : ZMod p) + (b : ZMod p) ^ n = 0) : p ∣ 1 + b ^ n := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h

/-- Four forbidden exponent residues when 5 and 19 are already simple primes. -/
theorem excluded_residues {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) :
    e % 6144 ≠ 3072 ∧ e % 4096 ≠ 2048 ∧ e % 8192 ≠ 4096 ∧ a % 4112 ≠ 2056 := by
  obtain ⟨-, two, unique, -, -, -, repeated, -⟩ := facts hP (kernel_prime e) E
  have clash {p r q : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr257 : r ≠ 257)
      (hp : p ∈ P) (hq : q ∈ P) (hdp : r ∣ p+1) (hdq : r ∣ q+1)
      (hne : p ≠ q) : False :=
    hne (unique r hr hr2 (by simpa only [Finset.mem_singleton] using hr257) p hp q hq hdp hdq)
  have fromRepeated {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp257 : p ≠ 257)
      (hd : p ∣ 1 + 257 ^ m) (hm : e % (2*m) = m) : p ∈ P :=
    repeated p hp hp2 (by simpa only [Finset.mem_singleton] using hp257)
      (hd.trans (one_add_pow_dvd_of_odd_mul (z := 257) hm))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have h := fromRepeated (p := 218615809) (m := 3072) prime_218615809
      (by decide) (by decide) (by apply dvd_one_add_pow; reduce_mod_char) hm
    exact clash (r := 5) (by norm_num) (by decide) (by decide) h h19
      (by decide) (by decide) (by decide)
  · intro hm
    have h := fromRepeated (p := 114689) (m := 2048) (by norm_num)
      (by decide) (by decide) (by apply dvd_one_add_pow; reduce_mod_char) hm
    exact clash (r := 3) (by norm_num) (by decide) (by decide) h h5
      (by decide) (by decide) (by decide)
  · intro hm
    have h := fromRepeated (p := 319489) (m := 4096) (by norm_num)
      (by decide) (by decide) (by apply dvd_one_add_pow; reduce_mod_char) hm
    exact clash (r := 5) (by norm_num) (by decide) (by decide) h h19
      (by decide) (by decide) (by decide)
  · intro hm
    have hd : 346637541139803649 ∣ 1 + 2 ^ 2056 := by
      apply dvd_one_add_pow
      reduce_mod_char
    have hDvd := hd.trans (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2056) hm)
    have h := two 346637541139803649 prime_346637541139803649 (by decide) (by decide)
      (by simpa only [add_comm] using hDvd)
    exact clash (r := 5) (by norm_num) (by decide) (by decide) h h19
      (by decide) (by decide) (by decide)

/-- Positive multiples of 1024 below 5120 reduce to the single value 1024. -/
theorem repeated_exponent_dichotomy {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (he : 0 < e) (hm : e % 1024 = 0) :
    e = 1024 ∨ 5120 ≤ e := by
  obtain ⟨h3, h11, h12, -⟩ := excluded_residues hP E h5 h19
  by_contra! h
  let u := e / 1024
  have heq : e = 1024 * u := by dsimp [u]; omega
  have hlo : 1 ≤ u := by omega
  have hhi : u ≤ 4 := by omega
  interval_cases u <;> omega

/-- The power sum from the even prime contributes exactly one copy of 257. -/
theorem two_power_sum_factorization {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (hm : a % 16 = 8) :
    (2 ^ a + 1).factorization 257 = 1 := by
  have hExcluded := (excluded_residues hP E h5 h19).2.2.2
  let u := a / 8
  have ha : a = 8 * u := by dsimp [u]; omega
  have hu : u % 2 = 1 := by omega
  have hOdd : Odd u := ⟨u / 2, by omega⟩
  have hNondiv : ¬257 ∣ u := by
    rintro ⟨v, hv⟩
    have hvOdd : v % 2 = 1 := by omega
    exact hExcluded (by omega)
  let _ : Fact (Nat.Prime 257) := ⟨prime257⟩
  have hVal := padicValNat.pow_add_pow (p := 257) (x := 256) (y := 1)
    (by decide : Odd 257) (by decide) (by decide) hOdd
  rw [padicValNat.eq_zero_of_not_dvd hNondiv, add_zero, one_pow] at hVal
  rw [Nat.factorization_def _ prime257, ha, pow_mul]
  simpa only [show (2 : ℕ) ^ 8 = 256 by decide, show 256 + 1 = 257 by decide,
      padicValNat_self] using hVal

/-- Every copy of 257 beyond the first must come from the successor of a simple prime. -/
theorem supplier_ledger {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hNo257 : 257 ∉ P) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (hm : a % 16 = 8) :
    1 + ∑ p ∈ P, (p + 1).factorization 257 = e := by
  have hleft : (2 ^ a + 1) ≠ 0 := by positivity
  have hRepeat : (1 + 257 ^ e) ≠ 0 := by positivity
  have hProdSucc : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have hProd : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hPow : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hPow257 : (257 : ℕ) ^ e ≠ 0 := by positivity
  have hValRepeat : (1 + 257 ^ e).factorization 257 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    by_cases he : e = 0
    · subst e
      exact (by decide : ¬ 257 ∣ 1 + 257 ^ 0) hd
    · exact (by decide : ¬ 257 ∣ 1) ((Nat.dvd_add_iff_left (dvd_pow_self 257 he)).mpr hd)
  have hValRest : (∏ p ∈ P, p).factorization 257 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hP p hp).1.ne_zero), Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hp257 := (Nat.prime_dvd_prime_iff_eq prime257 (hP p hp).1).mp hd
    exact hNo257 (hp257.symm ▸ hp)
  have hVal := congrArg (fun n : ℕ => n.factorization 257) E
  rw [Nat.factorization_mul (mul_ne_zero hleft hRepeat) hProdSucc,
    Nat.factorization_mul hleft hRepeat,
    Nat.factorization_mul (mul_ne_zero hPow hPow257) hProd,
    Nat.factorization_mul hPow hPow257, Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p),
    Nat.prime_two.factorization_pow, prime257.factorization_pow] at hVal
  simpa only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    show ¬(2 : ℕ) = 257 by decide, if_false, if_true, hValRepeat, hValRest, add_zero, zero_add,
    two_power_sum_factorization hP E h5 h19 hm] using hVal

private theorem both_dvd {p j : ℕ} (hp : p.Prime) (hOdd : p ≠ 2)
    (hd : 257 ^ j ∣ p + 1) : 2 * 257 ^ j ∣ p + 1 := by
  have hTwo : 2 ∣ p + 1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two hOdd).add_odd (by decide))
  exact ((by decide : Nat.Coprime 2 257).pow_right j).mul_dvd_of_dvd_of_dvd hTwo hd

private theorem small_prime_conditions {a e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h13 : 13 ∉ P)
    (hp : p ∈ P) (hLarge : 223 < p) :
    ∀ q ∈ ({3, 5, 7, 13} : Finset ℕ), ¬ q ∣ p ∧ ¬ q ∣ p + 1 := by
  obtain ⟨source, -, unique, -, -, -, -, -⟩ := facts hP (kernel_prime e) E
  intro q hq
  have hqInfo : ∀ q ∈ ({3, 5, 7, 13} : Finset ℕ), q.Prime ∧ q ≤ 13 := by decide
  have ⟨hqPrime, hqSmall⟩ := hqInfo q hq
  refine ⟨fun h => (show q ≠ p by omega)
    ((Nat.prime_dvd_prime_iff_eq hqPrime (hP p hp).1).mp h), ?_⟩
  intro h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (show p ≠ 5 by omega)
      (unique 3 hqPrime (by decide) (by decide) p hp 5 h5 h (by decide))
  · exact (show p ≠ 19 by omega)
      (unique 5 hqPrime (by decide) (by decide) p hp 19 h19 h (by decide))
  · exact (show p ≠ 223 by omega)
      (unique 7 hqPrime (by decide) (by decide) p hp 223 h223 h (by decide))
  · exact h13 (source 13 hqPrime (by decide) (by decide) p hp h)

private theorem succ_mod_constraints {p q : ℕ} (hp : ¬ q ∣ p) (hs : ¬ q ∣ p + 1) :
    (p + 1) % q ≠ 0 ∧ (p + 1) % q ≠ 1 := by
  refine ⟨fun h => hs (Nat.dvd_of_mod_eq_zero h), ?_⟩
  intro h
  have hDiv := Nat.mod_add_div (p + 1) q
  rw [h] at hDiv
  exact hp ⟨(p+1)/q, by omega⟩

private def residues : Finset ℕ :=
  (Finset.range 1365).filter fun k =>
    ((514 * k) % 3 ≠ 0 ∧ (514 * k) % 3 ≠ 1) ∧
    ((514 * k) % 5 ≠ 0 ∧ (514 * k) % 5 ≠ 1) ∧
    ((514 * k) % 7 ≠ 0 ∧ (514 * k) % 7 ≠ 1) ∧
    ((514 * k) % 13 ≠ 0 ∧ (514 * k) % 13 ≠ 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem residues_card : residues.card = 165 := by decide +kernel

private theorem residue_of_successor {p k : ℕ} (hIndex : p+1 = 514*k)
    (h : ∀ q ∈ ({3, 5, 7, 13} : Finset ℕ), ¬ q ∣ p ∧ ¬ q ∣ p + 1) :
    k % 1365 ∈ residues := by
  have hDvd : ∀ q ∈ ({3, 5, 7, 13} : Finset ℕ), q ∣ 1365 := by decide
  have hResidue {q : ℕ} (hq : q ∈ ({3, 5, 7, 13} : Finset ℕ)) :
      (514 * (k % 1365)) % q ≠ 0 ∧ (514 * (k % 1365)) % q ≠ 1 := by
    have hRem : (514 * (k % 1365)) % q = (514 * k) % q := by
      calc
        _ = (514 % q * ((k % 1365) % q)) % q := Nat.mul_mod 514 (k % 1365) q
        _ = (514 % q * (k % q)) % q := by rw [Nat.mod_mod_of_dvd _ (hDvd q hq)]
        _ = _ := (Nat.mul_mod 514 k q).symm
    rw [hRem, ← hIndex]
    exact succ_mod_constraints (h q hq).1 (h q hq).2
  unfold residues
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
    hResidue (q := 3) (by decide), hResidue (q := 5) (by decide),
    hResidue (q := 7) (by decide), hResidue (q := 13) (by decide)⟩

private theorem factorial_valuation_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, (k+1).factorization 257) = m.factorial.factorization 257 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), Finsupp.add_apply]
    exact add_comm _ _

set_option maxHeartbeats 3000000 in
/--
The supplier count comes from periods modulo 1365. Copies of 257 beyond
one per supplier are bounded by the valuation of a factorial.
-/
theorem supplier_above {a e B periods extraCap : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hNo257 : 257 ∉ P) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h13 : 13 ∉ P)
    (hm : a % 16 = 8) (hPeriods : B < 514 * (1365 * periods))
    (hExtra : B < 131584 * extraCap) (hBudget : periods * 165 + extraCap < e) :
    ∃ p ∈ P, B ≤ p ∧ 257 ∣ p+1 := by
  by_contra hNone
  have below {p} (hp : p ∈ P) (hd : 257 ∣ p+1) : p < B :=
    lt_of_not_ge fun h => hNone ⟨p,hp,h,hd⟩
  let first := P.filter fun p => 257 ∣ p + 1
  have div1 (p : ℕ) (hp : p ∈ first) : 514 ∣ p+1 := by
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hp
    exact both_dvd (j := 1) (hP p hm).1 (hP p hm).2 (by simpa only [pow_one] using hd)
  have hIndex (p : ℕ) (hp : p ∈ first) : p+1 = 514 * ((p+1)/514) :=
    (Nat.mul_div_cancel' (div1 p hp)).symm
  have hFirst : first.card ≤ periods * 165 := by
    let encode (p : ℕ) := ((p+1)/514/1365, (p+1)/514 % 1365)
    calc
      first.card ≤ ((Finset.range periods) ×ˢ residues).card := by
        apply Finset.card_le_card_of_injOn encode
        · intro p hp
          have hpm := (Finset.mem_filter.mp (show p ∈ first from hp)).1
          have hpd := (Finset.mem_filter.mp (show p ∈ first from hp)).2
          have hpSmall := below hpm hpd
          have hpSize := Nat.le_of_dvd (Nat.succ_pos p) (div1 p hp)
          have hpIndex := (Nat.mul_div_cancel' (div1 p hp)).symm
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · change (p+1)/514/1365 < periods
            apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
            omega
          · exact residue_of_successor hpIndex
              (small_prime_conditions hP E h5 h19 h223 h13 hpm (by omega))
        · intro p hp q hq hh
          have hpIndex := (Nat.mul_div_cancel' (div1 p hp)).symm
          have hqIndex := (Nat.mul_div_cancel' (div1 q hq)).symm
          have h1 := congrArg Prod.fst hh
          have h2 := congrArg Prod.snd hh
          dsimp [encode] at h1 h2
          omega
      _ = periods * 165 := by rw [Finset.card_product, Finset.card_range, residues_card]
  let index (p : ℕ) := (p+1)/514 - 1
  have index_succ (p : ℕ) (hp : p ∈ first) : index p + 1 = (p+1)/514 := by
    have hEq := hIndex p hp
    dsimp [index]
    omega
  have hInj : (first : Set ℕ).InjOn index := by
    intro p hp q hq h
    have h1 := index_succ p hp
    have h2 := index_succ q hq
    have h3 := hIndex p hp
    have h4 := hIndex q hq
    omega
  have hSub : first.image index ⊆ Finset.range (B/514) := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hpP,hd⟩ := Finset.mem_filter.mp hp
    have hSmall := below hpP hd
    have hEq := hIndex p hp
    have hk1 := index_succ p hp
    exact Finset.mem_range.mpr (by omega)
  have hExtraSum : (∑ p ∈ first, ((p+1)/514).factorization 257) < extraCap := by
    calc
      _ = ∑ p ∈ first, (index p + 1).factorization 257 :=
        Finset.sum_congr rfl fun p hp => by rw [index_succ p hp]
      _ = ∑ k ∈ first.image index, (k+1).factorization 257 := by rw [Finset.sum_image hInj]
      _ ≤ ∑ k ∈ Finset.range (B/514), (k+1).factorization 257 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => Nat.zero_le _
      _ = (B/514).factorial.factorization 257 := factorial_valuation_sum _
      _ ≤ (B/514)/256 := Nat.factorization_factorial_le_div_pred prime257 _
      _ < extraCap := by omega
  have hCost (p : ℕ) (hp : p ∈ first) :
      (p+1).factorization 257 = 1 + ((p+1)/514).factorization 257 := by
    have hOne : (514 : ℕ).factorization 257 = 1 := by decide +kernel
    have hEq := hIndex p hp
    have hk0 : (p+1)/514 ≠ 0 := by omega
    calc
      _ = (514 * ((p+1)/514)).factorization 257 :=
        congrArg (fun m : ℕ => m.factorization 257) hEq
      _ = _ := by rw [Nat.factorization_mul (by decide) hk0, Finsupp.add_apply, hOne]
  have hFiltered : (∑ p ∈ P, (p+1).factorization 257) = ∑ p ∈ first, (p+1).factorization 257 := by
    unfold first
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : 257 ∣ p+1
    · simp only [h, if_true]
    · simp only [h, if_false, Nat.factorization_eq_zero_of_not_dvd h]
  have hCount : (∑ p ∈ P, (p+1).factorization 257) =
      first.card + ∑ p ∈ first, ((p+1)/514).factorization 257 := by
    calc
      _ = ∑ p ∈ first, (p+1).factorization 257 := hFiltered
      _ = ∑ p ∈ first, (1 + ((p+1)/514).factorization 257) := Finset.sum_congr rfl hCost
      _ = _ := by simp [Finset.sum_add_distrib]
  have hLedger := supplier_ledger hP hNo257 E h5 h19 hm
  omega

/-- The supplier thresholds for three ranges of the repeated exponent. -/
theorem large_suppliers {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hNo257 : 257 ∉ P) (E : Balance a e P)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h223 : 223 ∈ P) (h13 : 13 ∉ P)
    (hm : a % 16 = 8) (he : 0 < e) (he1024 : e % 1024 = 0) :
    (∃ p ∈ P, 4194304 ≤ p ∧ 257 ∣ p+1) ∧
    (e ≠ 1024 → ∃ p ∈ P, 20971520 ≤ p ∧ 257 ∣ p+1) ∧
    (524288 ≤ e → ∃ p ∈ P, 2147483648 ≤ p ∧ 257 ∣ p+1) := by
  have hMin := repeated_exponent_dichotomy hP E h5 h19 he he1024
  refine ⟨?_, ?_, ?_⟩
  · exact supplier_above (periods := 6) (extraCap := 32) hP hNo257 E h5 h19 h223 h13 hm
      (by decide) (by decide) (by omega)
  · intro hne
    exact supplier_above (periods := 30) (extraCap := 160) hP hNo257 E h5 h19 h223 h13 hm
      (by decide) (by decide) (by omega)
  · intro hHigh
    exact supplier_above (periods := 3066) (extraCap := 16321)
      hP hNo257 E h5 h19 h223 h13 hm (by decide) (by decide) (by omega)

/-- The exponent gap and large suppliers in the 13-absent repeated-257 case. -/
theorem unitary_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h13 : ¬ 13 ∣ n)
    (hm : padicValNat 2 n % 16 = 8) (he : n.factorization 257 % 1024 = 0) :
    (n.factorization 257 = 1024 ∨ 5120 ≤ n.factorization 257) ∧
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 4194304 ≤ p ∧ 257 ∣ p+1) ∧
    (n.factorization 257 ≠ 1024 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 20971520 ≤ p ∧ 257 ∣ p+1) ∧
    (524288 ≤ n.factorization 257 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2147483648 ≤ p ∧ 257 ∣ p+1) := by
  have hn0 := hn.2.ne'
  have hSq := ((hRepeated 257).mpr rfl).2.2
  have he0 : 0 < n.factorization 257 :=
    prime257.factorization_pos_of_dvd hn0 ((dvd_pow_self 257 two_ne_zero).trans hSq)
  have hMem := Nat.mem_primeFactors.mpr ⟨prime257, (dvd_pow_self 257 two_ne_zero).trans hSq, hn0⟩
  have hSimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p = 1 := by
    intro p hp hp2 hp257
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hPos := hPrime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hBad
    exact hp257 ((hRepeated p).mp ⟨hPrime, hp2,
      (hPrime.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn hMem (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257} : Finset ℕ))
  have mem_of_dvd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 257)
      (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn0⟩⟩,
      fun h => hz (Finset.mem_singleton.mp h)⟩
  have from_P {p} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have hp5 := mem_of_dvd (by norm_num) (by decide) (by decide) h5
  have hp19 := mem_of_dvd (by norm_num) (by decide) (by decide) h19
  have hp223 := mem_of_dvd (by norm_num) (by decide) (by decide) h223
  have hp13 : 13 ∉ P := fun hp => h13 (from_P hp)
  have hp257 : 257 ∉ P := by simp [P]
  have lift {B : ℕ} (h : ∃ p ∈ P, B ≤ p ∧ 257 ∣ p+1) :
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ B ≤ p ∧ 257 ∣ p+1 := by
    obtain ⟨p, hp, hBound, hSup⟩ := h
    exact ⟨p, (hP p hp).1, from_P hp, hBound, hSup⟩
  obtain ⟨small, large, high⟩ := large_suppliers hP hp257 E hp5 hp19 hp223 hp13 hm he0 he
  exact ⟨repeated_exponent_dichotomy hP E hp5 hp19 he0 he, lift small,
    (fun hne => lift (large hne)), fun h => lift (high h)⟩

/-- The successors of 31 and 223 already require ten factors of two. -/
theorem two_exponent_ne_eight {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (h31 : 31 ∈ P) (h223 : 223 ∈ P) : a ≠ 8 := by
  intro h8
  have hPair : ({31, 223} : Finset ℕ) ⊆ P :=
    Finset.insert_subset_iff.mpr ⟨h31, Finset.singleton_subset_iff.mpr h223⟩
  have hProduct := Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hPair
  rw [Finset.prod_pair (by decide : (31 : ℕ) ≠ 223)] at hProduct
  have hSupply := (show (2 : ℕ)^10 ∣ (31 + 1) * (223 + 1) by decide).trans hProduct
  have hVal : (2 : ℕ)^10 ∣ 2^(a+1) * 257^e * ∏ p ∈ P, p := by
    rw [← E]
    exact hSupply.mul_left _
  rw [h8, mul_assoc] at hVal
  change (2 : ℕ)^9 * 2 ∣ 2^9 * (257^e * ∏ p ∈ P, p) at hVal
  have hEven := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)^9) hVal
  rcases Nat.prime_two.dvd_mul.mp hEven with hRepeat | hProd
  · exact (by decide : ¬ (2 : ℕ) ∣ 257) (Nat.prime_two.dvd_of_dvd_pow hRepeat)
  · obtain ⟨p, hp, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp hProd
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm

end OMA.Repeat257
