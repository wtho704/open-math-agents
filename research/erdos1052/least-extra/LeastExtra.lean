import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-!
# The least extra simple prime in the repeated-257 families

The large-prime product only needs to account for additional chains that can
attach to a prime with no supplier in the prescribed support. The resulting
bound forces a small additional prime. The least additional prime has all
its simple children in the prescribed support, so a finite divisor check
certifies its possible values.
-/

namespace OMA.Tail257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg fiber_bound zleaf_bound)

private abbrev B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private abbrev ratio (u : ℕ) : ℚ := (u : ℚ) / ((u : ℚ) - 2)

private theorem B_one {p : ℕ} (h : 2 ≤ p) : (1 : ℚ) ≤ B p := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast h
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)).mpr
  linarith

private theorem fixed_power_bound {b t : ℕ} (L S : Finset ℕ)
    (hL : ∀ p ∈ L, 2 ≤ p)
    (hS : ∀ p ∈ S, 2 ≤ p)
    (hform : ∀ p ∈ L, ∃ r : ℕ, 1 ≤ r ∧ p + 1 = 2 ^ r * b)
    (hsmall : ∀ p ∈ L, ∀ r : ℕ, 1 ≤ r → r ≤ t → p + 1 = 2 ^ r * b → p ∈ S)
    (hu : 3 ≤ 2 ^ t * b) :
    ∏ p ∈ L, B p ≤ (∏ p ∈ S, B p) * ratio (2 ^ t * b) := by
  let L0 := L.filter fun p => p ∈ S
  let L1 := L.filter fun p => p ∉ S
  have h0 : ∏ p ∈ L0, B p ≤ ∏ p ∈ S, B p :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => B_nonneg (by have := hL p (Finset.mem_filter.mp hp).1; omega))
      (fun p hp _ => B_one (hS p hp))
  have h1 : ∏ p ∈ L1, B p ≤ ratio (2 ^ t * b) := by
    apply fiber_bound hu
    intro p hp
    obtain ⟨hpL, hpS⟩ := Finset.mem_filter.mp hp
    obtain ⟨r, hr, heq⟩ := hform p hpL
    have hrt : t < r := by
      by_contra! h
      exact hpS (hsmall p hpL r hr h heq)
    refine ⟨r - t, by omega, ?_⟩
    calc
      p + 1 = 2 ^ r * b := heq
      _ = (2 ^ (r - t) * 2 ^ t) * b := by rw [← pow_add, Nat.sub_add_cancel hrt.le]
      _ = 2 ^ (r - t) * (2 ^ t * b) := mul_assoc ..
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p ∈ S) B]
  exact mul_le_mul h0 h1
    (Finset.prod_nonneg (fun p hp => B_nonneg (by have := hL p (Finset.mem_filter.mp hp).1; omega)))
    (Finset.prod_nonneg (fun p hp => B_nonneg (by have := hS p hp; omega)))

private theorem square_small {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hr' : r ≤ 14)
    (heq : p + 1 = 2 ^ r * 257 ^ 2) : p ∈ ({528391, 2113567} : Finset ℕ) := by
  obtain rfl : p = 2 ^ r * 257 ^ 2 - 1 := by omega
  interval_cases r <;> first | decide | norm_num at hp

private theorem cube_small {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hr' : r ≤ 14)
    (heq : p + 1 = 2 ^ r * 257 ^ 3) : False := by
  obtain rfl : p = 2 ^ r * 257 ^ 3 - 1 := by omega
  interval_cases r <;> norm_num at hp

/-- Bound the leaves with at least two factors of 257 after including any
small exceptional leaves present in the finite set W. -/
theorem high_power_tail_with_exceptions (L W : Finset ℕ) (hP : ∀ p ∈ L, p.Prime)
    (hForm : ∀ p ∈ L, ∃ r s : ℕ, 1 ≤ r ∧ 2 ≤ s ∧ p + 1 = 2 ^ r * 257 ^ s)
    (hW : W ⊆ ({528391, 2113567} : Finset ℕ))
    (hCover : ∀ p ∈ L, p ∈ ({528391, 2113567} : Finset ℕ) → p ∈ W) :
    ∏ p ∈ L, B p ≤ (∏ p ∈ W, B p) * (1000000003 / 1000000000 : ℚ) := by
  choose! r s hs using hForm
  let A := L.filter (fun p => s p = 2)
  let rest := L.filter (fun p => s p ≠ 2)
  let C := rest.filter (fun p => s p = 3)
  let D := rest.filter (fun p => s p ≠ 3)
  have hW' : ∀ p ∈ W, 2 ≤ p := by
    intro p hp
    have hp' := hW hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl <;> decide
  have hA : ∏ p ∈ A, B p ≤ (∏ p ∈ W, B p) * ratio (2 ^ 14 * 257 ^ 2) := by
    apply fixed_power_bound
    · exact fun p hp => (hP p (Finset.mem_filter.mp hp).1).two_le
    · exact hW'
    · intro p hp
      obtain ⟨hpL, hp2⟩ := Finset.mem_filter.mp hp
      exact ⟨r p, (hs p hpL).1, by simpa only [hp2] using (hs p hpL).2.2⟩
    · intro p hp k hk ht heq
      have hpL := (Finset.mem_filter.mp hp).1
      exact hCover p hpL (square_small (hP p hpL) hk ht heq)
    · decide
  have hC : ∏ p ∈ C, B p ≤ ratio (2 ^ 14 * 257 ^ 3) := by
    have h := fixed_power_bound (b := 257 ^ 3) (t := 14) C ∅
      (fun p hp => (hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).two_le)
      (by simp) ?_ ?_ (by decide)
    · simpa only [Finset.prod_empty, one_mul] using h
    · intro p hp
      obtain ⟨hpR, hp3⟩ := Finset.mem_filter.mp hp
      have h := hs p (Finset.mem_filter.mp hpR).1
      exact ⟨r p, h.1, by simpa only [hp3] using h.2.2⟩
    · intro p hp k hk ht heq
      exact (cube_small (hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) hk ht heq).elim
  have hD : ∏ p ∈ D, B p ≤ (257 : ℚ)^4 / ((257 : ℚ)^4 - 3) := by
    apply zleaf_bound (z := 257) (by decide) 4 (by decide)
    intro p hp
    obtain ⟨hpR, hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpL, hp2⟩ := Finset.mem_filter.mp hpR
    have h := hs p hpL
    exact ⟨r p, s p, h.1, by omega, h.2.2⟩
  have hsplit : ∏ p ∈ L, B p = (∏ p ∈ A, B p) * ((∏ p ∈ C, B p) * ∏ p ∈ D, B p) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => s p = 2) B]
    change (∏ p ∈ A, B p) * (∏ p ∈ rest, B p) = _
    rw [← Finset.prod_filter_mul_prod_filter_not rest (fun p => s p = 3) B]
  have hNonneg (T : Finset ℕ) (hT : T ⊆ L) : 0 ≤ ∏ p ∈ T, B p :=
    Finset.prod_nonneg (fun p hp => B_nonneg (hP p (hT hp)).one_lt.le)
  rw [hsplit]
  refine (mul_le_mul hA (mul_le_mul hC hD (hNonneg D ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) (by norm_num)) (mul_nonneg
      (hNonneg C ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      (hNonneg D ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))) ?_).trans ?_
  · exact mul_nonneg (Finset.prod_nonneg fun p hp => B_nonneg (by have := hW' p hp; omega))
      (by norm_num)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun p hp =>
      B_nonneg (by have := hW' p hp; omega))
    norm_num

/-- Without information on the two exceptional leaves, the bound is still
at most $1.00000474$. -/
theorem high_power_tail (L : Finset ℕ) (hP : ∀ p ∈ L, p.Prime)
    (hForm : ∀ p ∈ L, ∃ r s : ℕ, 1 ≤ r ∧ 2 ≤ s ∧ p + 1 = 2 ^ r * 257 ^ s) :
    ∏ p ∈ L, B p ≤ (100000474 / 100000000 : ℚ) := by
  refine (high_power_tail_with_exceptions L {528391, 2113567} hP hForm
    Subset.rfl (fun _ _ h => h)).trans ?_
  norm_num [Finset.prod_insert]

/-- Beyond $2^{22}$ the exponent-two exceptions lie below the cutoff. -/
theorem high_power_far_tail (L : Finset ℕ)
    (hP : ∀ p ∈ L, p.Prime ∧ 2 ^ 22 ≤ p)
    (hForm : ∀ p ∈ L, ∃ r s : ℕ, 1 ≤ r ∧ 2 ≤ s ∧ p + 1 = 2 ^ r * 257 ^ s) :
    ∏ p ∈ L, B p ≤ (1000000003 / 1000000000 : ℚ) := by
  have h := high_power_tail_with_exceptions L ∅ (fun p hp => (hP p hp).1) hForm
    (Finset.empty_subset _) (by
      intro p hp hmem
      have hp' := (hP p hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> omega)
  simpa only [Finset.prod_empty, one_mul] using h

private theorem no_mersenne_between {p r : ℕ} (hp : p.Prime)
    (hp' : 2 ^ 19 ≤ p) (hr : r ≤ 30) (hf : p + 1 = 2 ^ r) : False := by
  have hlow : 20 ≤ r := by
    by_contra! h
    have hh : 2 ^ r ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    omega
  obtain rfl : p = 2 ^ r - 1 := by omega
  interval_cases r <;> norm_num at hp

/-- A Mersenne leaf at least $2^{19}$ has exponent at least 31. -/
theorem mersenne_tail (L : Finset ℕ) (hP : ∀ p ∈ L, p.Prime ∧ 2 ^ 19 ≤ p)
    (hForm : ∀ p ∈ L, ∃ r : ℕ, 1 ≤ r ∧ p + 1 = 2 ^ r) :
    ∏ p ∈ L, B p ≤ (2 ^ 30 / (2 ^ 30 - 2) : ℚ) := by
  have h := fixed_power_bound (b := 1) (t := 30) L ∅
    (fun p hp => (hP p hp).1.two_le) (by simp)
    (fun p hp => by simpa only [mul_one] using hForm p hp)
    (fun p hp r _ hr hf => (no_mersenne_between (hP p hp).1 (hP p hp).2 hr (by simpa using hf)).elim)
    (by decide)
  norm_num [ratio] at h ⊢
  exact h

private theorem no_unit_257_between {p r : ℕ} (hp : p.Prime)
    (hp' : 2 ^ 21 ≤ p) (hr : r ≤ 15) (hf : p + 1 = 2 ^ r * 257) : False := by
  have hlow : 13 ≤ r := by
    by_contra! h
    have hh : 2 ^ r ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    have := Nat.mul_le_mul_right 257 hh
    omega
  obtain rfl : p = 2 ^ r * 257 - 1 := by omega
  interval_cases r <;> norm_num at hp

/-- The least possible prime in the one-257 fiber at or above $2^{21}$
has dyadic exponent at least 16. -/
theorem one_power_tail (L : Finset ℕ) (hP : ∀ p ∈ L, p.Prime ∧ 2 ^ 21 ≤ p)
    (hForm : ∀ p ∈ L, ∃ r : ℕ, 1 ≤ r ∧ p + 1 = 2 ^ r * 257) :
    ∏ p ∈ L, B p ≤ (8421376 / 8421374 : ℚ) := by
  have h := fixed_power_bound (b := 257) (t := 15) L ∅
    (fun p hp => (hP p hp).1.two_le) (by simp) hForm
    (fun p hp r _ hr hf => (no_unit_257_between (hP p hp).1 (hP p hp).2 hr hf).elim)
    (by decide)
  norm_num [ratio] at h ⊢
  exact h

private theorem no_one_power_middle_exponents {p r : ℕ} (hprime : p.Prime)
    (hsize : 2 ^ 25 ≤ p) (hr : r ≤ 21) (hform : p + 1 = 2 ^ r * 257) : False := by
  have hlow : 17 ≤ r := by
    by_contra! h
    have hrle : 2 ^ r ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    have := Nat.mul_le_mul_right 257 hrle
    omega
  obtain rfl : p = 2 ^ r * 257 - 1 := by omega
  interval_cases r <;> norm_num at hprime

/-- The one-257 leaves at or above $2^{25}$ have dyadic exponent at least 22. -/
theorem one_power_far_tail (L : Finset ℕ) (hP : ∀ p ∈ L, p.Prime ∧ 2 ^ 25 ≤ p)
    (hForm : ∀ p ∈ L, ∃ r : ℕ, 1 ≤ r ∧ p + 1 = 2 ^ r * 257) :
    ∏ p ∈ L, B p ≤ (538968064 / 538968062 : ℚ) := by
  have h := fixed_power_bound (b := 257) (t := 21) L ∅
    (fun p hp => (hP p hp).1.two_le) (by simp) hForm
    (fun p hp r _ hr hf => (no_one_power_middle_exponents (hP p hp).1 (hP p hp).2 hr hf).elim)
    (by decide)
  norm_num [ratio] at h ⊢
  exact h

end OMA.Tail257

namespace OMA.Cutoff257

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child two_mul_le path_bound one_add_le_B B_anti B_step B_nonneg
    two_pow_mul_pow_of_odd_primes_eq)

abbrev weight (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
abbrev chainCap (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def unsupplied (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun c => ∀ p ∈ S, ¬ c ∣ p + 1)

abbrev Balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p

private theorem one_le_cap {q : ℕ} (hq : 2 ≤ q) : 1 ≤ chainCap q :=
  (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (q : ℚ))).trans (one_add_le_B hq)

private theorem prime_leaf_form {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 257) :
    ∃ r s : ℕ, 1 ≤ r ∧ p + 1 = 2 ^ r * 257 ^ s := by
  obtain ⟨r, s, hf⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p+1) (z := 257) (by omega) h
  refine ⟨r, s, ?_, hf⟩
  by_contra! hnot
  obtain rfl : r = 0 := by omega
  have ho : Odd ((257 : ℕ) ^ s) := Odd.pow (by decide)
  simp only [pow_zero, one_mul] at hf
  rw [← hf] at ho
  exact (Nat.not_odd_iff_even.mpr (hp.odd_of_ne_two hp2).add_one) ho

/-- Each chain in the complement either contributes to the pure-leaf bound
or is charged to a different unsupplied prime in S. -/
theorem complement_product_bound {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P) (hS : S ⊆ P)
    (cutoff : ℕ) (hcutoff : ∀ p ∈ P \ S, cutoff ≤ p)
    (Q : ℕ → ℕ) (hQ : ∀ c ∈ unsupplied S, 2 ≤ Q c)
    (hattach : ∀ p ∈ P \ S, ∀ c ∈ unsupplied S, c ∣ p + 1 → Q c ≤ p)
    (C : ℚ)
    (hPure : ∀ L : Finset ℕ, (∀ p ∈ L, p.Prime ∧ cutoff ≤ p ∧
      ∃ r s : ℕ, 1 ≤ r ∧ p+1 = 2 ^ r * 257 ^ s) → ∏ p ∈ L, chainCap p ≤ C) :
    ∏ p ∈ P, weight p ≤ (∏ p ∈ S, weight p) *
      ((∏ c ∈ unsupplied S, chainCap (Q c)) * C) := by
  have hz : Nat.Prime 257 := by norm_num
  have hKernel (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) :
      c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨supplies, -, unique, -, -, -, -, -⟩ := facts hP hKernel E
  obtain ⟨g, hg⟩ := exists_child ({257} : Finset ℕ)
  let T := P \ S
  let leaves := T.filter (fun p => g p ∉ T)
  let pure := leaves.filter (fun p => g p = 1)
  let attached := leaves.filter (fun p => g p ≠ 1)
  have tSub : T ⊆ P := fun _ hp => (Finset.mem_sdiff.mp hp).1
  have gNontrivial (p : ℕ) (hp : g p ∈ P) : g p ≠ 1 :=
    (hP (g p) hp).1.ne_one
  have gInP (p : ℕ) (hp : p ∈ P) (hne : g p ≠ 1) : g p ∈ P := by
    obtain ⟨hprime, htwo, hnot⟩ := (hg p).2.2.1 hne
    exact supplies _ hprime htwo hnot p hp (hg p).1
  have gUnique {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (hne : g p ≠ 1)
      (heq : g p = g q) : p = q := by
    obtain ⟨hprime, htwo, hnot⟩ := (hg p).2.2.1 hne
    exact unique _ hprime htwo hnot p hp q hq (hg p).1 (heq ▸ (hg q).1)
  have double_le (p : ℕ) (hp : p ∈ P) (hne : g p ≠ 1) : 2 * g p ≤ p + 1 := by
    obtain ⟨hprime, htwo, _⟩ := (hg p).2.2.1 hne
    exact two_mul_le hprime htwo (hP p hp).1 (hP p hp).2 (hg p).1
  have hpath : ∏ p ∈ T, weight p ≤ ∏ p ∈ leaves, chainCap p := by
    apply path_bound g chainCap T.card T rfl
    · exact fun p hp => (hP p (tSub hp)).1.pos
    · intro p hp hc
      have hc' := (hP (g p) (tSub hc)).1.two_le
      have hd := double_le p (tSub hp) (gNontrivial p (tSub hc))
      omega
    · exact fun p hp q hq hc heq =>
        gUnique (tSub hp) (tSub hq) (gNontrivial p (tSub hc)) heq
    · exact fun p hp => one_add_le_B (hP p (tSub hp)).1.two_le
    · exact fun p hp hc => B_step ((hP (g p) (tSub hc)).1.two_le)
        (double_le p (tSub hp) (gNontrivial p (tSub hc)))
  have hPureProduct : ∏ p ∈ pure, chainCap p ≤ C := by
    apply hPure
    intro p hp
    obtain ⟨hpleaf, hgp⟩ := Finset.mem_filter.mp hp
    have hpT := (Finset.mem_filter.mp hpleaf).1
    obtain ⟨hprime, htwo⟩ := hP p (tSub hpT)
    exact ⟨hprime, hcutoff p hpT, prime_leaf_form hprime htwo
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg p).2.1 hgp c hc hc2 hd))⟩
  have hAttached (p : ℕ) (hp : p ∈ attached) : p ∈ T ∧ g p ∈ unsupplied S := by
    obtain ⟨hpleaf, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpT, hgT⟩ := Finset.mem_filter.mp hpleaf
    have hgP := gInP p (tSub hpT) hne
    have hgS : g p ∈ S := by
      by_contra h
      exact hgT (Finset.mem_sdiff.mpr ⟨hgP, h⟩)
    refine ⟨hpT, Finset.mem_filter.mpr ⟨hgS, ?_⟩⟩
    intro q hq hd
    obtain ⟨hprime, htwo, hnot⟩ := (hg p).2.2.1 hne
    exact (Finset.mem_sdiff.mp hpT).2
      ((unique _ hprime htwo hnot p (tSub hpT) q (hS hq) (hg p).1 hd).symm ▸ hq)
  have hInj : Set.InjOn g (attached : Set ℕ) := by
    intro p hp q hq heq
    exact gUnique (tSub (hAttached p hp).1) (tSub (hAttached q hq).1)
      (Finset.mem_filter.mp hp).2 heq
  have hImage : attached.image g ⊆ unsupplied S := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    exact (hAttached p hp).2
  have hAttachProduct : ∏ p ∈ attached, chainCap p ≤ ∏ c ∈ unsupplied S, chainCap (Q c) := by
    calc
      _ ≤ ∏ p ∈ attached, chainCap (Q (g p)) := by
        apply Finset.prod_le_prod
        · intro p hp
          have := (hP p (tSub (hAttached p hp).1)).1.two_le
          exact B_nonneg (by omega)
        · intro p hp
          obtain ⟨ht, hc⟩ := hAttached p hp
          exact B_anti (hQ _ hc) (hattach p ht _ hc (hg p).1)
      _ = ∏ c ∈ attached.image g, chainCap (Q c) := (Finset.prod_image (f := fun c => chainCap (Q c)) hInj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hImage
        (fun c hc => (one_le_cap (hQ c (hImage hc))).trans' (by norm_num))
        (fun c hc _ => one_le_cap (hQ c hc))
  have hAttachNN : 0 ≤ ∏ p ∈ attached, chainCap p :=
    Finset.prod_nonneg (fun p hp => B_nonneg (by have := (hP p (tSub (hAttached p hp).1)).1.two_le; omega))
  have hCapNN : 0 ≤ ∏ c ∈ unsupplied S, chainCap (Q c) :=
    Finset.prod_nonneg (fun c hc => B_nonneg (by have := hQ c hc; omega))
  have hLeafSplit : ∏ p ∈ leaves, chainCap p =
      (∏ p ∈ pure, chainCap p) * ∏ p ∈ attached, chainCap p :=
    (Finset.prod_filter_mul_prod_filter_not leaves (fun p => g p = 1) chainCap).symm
  calc
    _ = (∏ p ∈ T, weight p) * ∏ p ∈ S, weight p := (Finset.prod_sdiff (f := weight) hS).symm
    _ ≤ (C * ∏ c ∈ unsupplied S, chainCap (Q c)) * ∏ p ∈ S, weight p := by
      rw [hLeafSplit] at hpath
      exact mul_le_mul_of_nonneg_right (hpath.trans (mul_le_mul hPureProduct hAttachProduct hAttachNN
        (by
          have h0 : (0 : ℚ) ≤ ∏ p ∈ pure, chainCap p :=
            Finset.prod_nonneg fun p hp => B_nonneg (by
              have h := (hP p (tSub (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)).1.two_le
              omega)
          exact h0.trans hPureProduct))) (Finset.prod_nonneg (fun _ _ => by positivity))
    _ = _ := by ring


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg one_add_le_B)

private abbrev cap (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def mersenneCandidates (M : ℕ) : Finset ℕ :=
  ({131071, 524287} : Finset ℕ).filter (M ≤ ·)

private def onePowerCandidates (M : ℕ) : Finset ℕ :=
  ({263167, 16842751} : Finset ℕ).filter (M ≤ ·)

private def highPowerCandidates (M : ℕ) : Finset ℕ :=
  ({528391, 2113567} : Finset ℕ).filter (M ≤ ·)

def pureCap (M : ℕ) : ℚ :=
  ((∏ p ∈ mersenneCandidates M, cap p) * (2 ^ 30 / (2 ^ 30 - 2))) *
    (((∏ p ∈ onePowerCandidates M, cap p) * (538968064 / 538968062)) *
      ((∏ p ∈ highPowerCandidates M, cap p) * (1000000003 / 1000000000)))

private theorem cap_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ cap p :=
  (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / (p : ℚ))).trans (one_add_le_B hp)

private theorem split_cap (L S : Finset ℕ) (limit : ℕ) (C : ℚ)
    (hL : ∀ p ∈ L, 2 ≤ p) (hS : ∀ p ∈ S, 2 ≤ p)
    (hsmall : ∀ p ∈ L, p < limit → p ∈ S)
    (hlarge : ∏ p ∈ L.filter (fun p => ¬ p < limit), cap p ≤ C) :
    ∏ p ∈ L, cap p ≤ (∏ p ∈ S, cap p) * C := by
  have hsub : (L.filter (fun p => p < limit)) ⊆ S := fun p hp =>
    hsmall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := cap) hsub
    (fun p hp => (cap_one (hL p (Finset.mem_filter.mp hp).1)).trans' (by norm_num))
    (fun p hp _ => cap_one (hS p hp))
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p < limit) cap]
  exact mul_le_mul h hlarge
    (Finset.prod_nonneg fun p hp => B_nonneg
      (by have := hL p (Finset.mem_filter.mp hp).1; omega))
    (Finset.prod_nonneg fun p hp => B_nonneg (by have := hS p hp; omega))

private theorem mersenne_range {p r : ℕ} (hP : p.Prime) (hl : 16448 ≤ p)
    (hu : p < 2 ^ 19) (heq : p+1 = 2^r) :
    p ∈ ({131071, 524287} : Finset ℕ) := by
  have hlo : 15 ≤ r := by
    by_contra! h
    have hpow : 2 ^ r ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    omega
  have hhi : r ≤ 19 := by
    by_contra! h
    have hpow : 2 ^ 20 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    omega
  obtain rfl : p = 2 ^ r - 1 := by omega
  interval_cases r <;> first | decide | norm_num at hP

private theorem one_range {p r : ℕ} (hP : p.Prime) (hl : 16448 ≤ p)
    (hu : p < 2 ^ 25) (heq : p+1 = 2^r*257) :
    p ∈ ({263167, 16842751} : Finset ℕ) := by
  have hlo : 7 ≤ r := by
    by_contra! h
    have hpow : 2 ^ r ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    have h := Nat.mul_le_mul_right 257 hpow
    omega
  have hhi : r ≤ 16 := by
    by_contra! h
    have hpow : 2 ^ 17 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega)
    have h := Nat.mul_le_mul_right 257 hpow
    omega
  obtain rfl : p = 2 ^ r * 257 - 1 := by omega
  interval_cases r <;> first | decide | norm_num at hP

/-- The total weight of pure prime leaves at or above an arbitrary cutoff
of at least 16448. -/
theorem pure_cap_bound (M : ℕ) (hM : 16448 ≤ M) (L : Finset ℕ)
    (h : ∀ p ∈ L, p.Prime ∧ M ≤ p ∧ ∃ r s : ℕ, 1 ≤ r ∧ p+1 = 2 ^ r * 257 ^ s) :
    ∏ p ∈ L, cap p ≤ pureCap M := by
  choose! r s hform using (fun p hp => (h p hp).2.2)
  let L0 := L.filter (fun p => s p = 0)
  let L' := L.filter (fun p => s p ≠ 0)
  let L1 := L'.filter (fun p => s p = 1)
  let L2 := L'.filter (fun p => s p ≠ 1)
  have support (T : Finset ℕ) (hT : T ⊆ L) : 0 ≤ ∏ p ∈ T, cap p :=
    Finset.prod_nonneg (fun p hp => B_nonneg (h p (hT hp)).1.one_lt.le)
  have hL0 : ∀ p ∈ L0, ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2^k := by
    intro p hp
    obtain ⟨hpL, hv⟩ := Finset.mem_filter.mp hp
    exact ⟨r p, (hform p hpL).1, by simpa only [hv,pow_zero,mul_one] using (hform p hpL).2⟩
  have hL1 : ∀ p ∈ L1, ∃ k : ℕ, 1 ≤ k ∧ p + 1 = 2^k*257 := by
    intro p hp
    obtain ⟨hpR, hv⟩ := Finset.mem_filter.mp hp
    have hpL := (Finset.mem_filter.mp hpR).1
    exact ⟨r p, (hform p hpL).1, by simpa only [hv,pow_one] using (hform p hpL).2⟩
  have h0 : ∏ p ∈ L0, cap p ≤
      (∏ p ∈ mersenneCandidates M, cap p) * (2 ^ 30 / (2 ^ 30 - 2)) := by
    apply split_cap L0 (mersenneCandidates M) (2^19)
    · exact fun p hp => (h p (Finset.mem_filter.mp hp).1).1.two_le
    · exact fun p hp => (by decide : 2 ≤ 16448).trans
        (hM.trans (Finset.mem_filter.mp hp).2)
    · intro p hp hl
      obtain ⟨k, _, hf⟩ := hL0 p hp
      have hpL := h p (Finset.mem_filter.mp hp).1
      exact Finset.mem_filter.mpr ⟨mersenne_range hpL.1 (hM.trans hpL.2.1) hl hf, hpL.2.1⟩
    · exact OMA.Tail257.mersenne_tail _
        (fun p hp =>
          ⟨(h p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
            Nat.le_of_not_gt (Finset.mem_filter.mp hp).2⟩)
        (fun p hp => hL0 p (Finset.mem_filter.mp hp).1)
  have h1 : ∏ p ∈ L1, cap p ≤
      (∏ p ∈ onePowerCandidates M, cap p) * (538968064 / 538968062) := by
    have hSub : L1 ⊆ L := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    apply split_cap L1 (onePowerCandidates M) (2^25)
    · exact fun p hp => (h p (hSub hp)).1.two_le
    · exact fun p hp => (by decide : 2 ≤ 16448).trans
        (hM.trans (Finset.mem_filter.mp hp).2)
    · intro p hp hl
      obtain ⟨k, _, hf⟩ := hL1 p hp
      have hpL := h p (hSub hp)
      exact Finset.mem_filter.mpr ⟨one_range hpL.1 (hM.trans hpL.2.1) hl hf, hpL.2.1⟩
    · exact OMA.Tail257.one_power_far_tail _
        (fun p hp => ⟨(h p (hSub (Finset.mem_filter.mp hp).1)).1,
          Nat.le_of_not_gt (Finset.mem_filter.mp hp).2⟩)
        (fun p hp => hL1 p (Finset.mem_filter.mp hp).1)
  have h2 : ∏ p ∈ L2, cap p ≤
      (∏ p ∈ highPowerCandidates M, cap p) * (1000000003 / 1000000000 : ℚ) := by
    have hSub : L2 ⊆ L := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    apply OMA.Tail257.high_power_tail_with_exceptions L2 (highPowerCandidates M)
    · exact fun p hp => (h p (hSub hp)).1
    · intro p hp
      obtain ⟨hpR, hs1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpL, hs0⟩ := Finset.mem_filter.mp hpR
      exact ⟨r p,s p,(hform p hpL).1,by omega,(hform p hpL).2⟩
    · exact Finset.filter_subset _ _
    · exact fun p hp hmem => Finset.mem_filter.mpr ⟨hmem, (h p (hSub hp)).2.1⟩
  have hNN0 := support L0 (Finset.filter_subset _ _)
  have hNN1 := support L1 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hNN2 := support L2 ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => s p = 0) cap]
  change (∏ p ∈ L0, cap p) * (∏ p ∈ L', cap p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not L' (fun p => s p = 1) cap]
  exact mul_le_mul h0 (mul_le_mul h1 h2 hNN2 (hNN1.trans h1))
    (mul_nonneg hNN1 hNN2) (hNN0.trans h0)


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (lower_kill table_close kk_le)

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem envelope_dvd {n d : ℕ} (hn : 0 < n) (hlt : n ≤ 2 ^ d)
    (W : Finset ℕ)
    (h : ∀ c, c.Prime → c ∣ n → c ≠ 2 → c ≠ 257 → c ∈ W ∧ ¬ c * c ∣ n) :
    n ∣ (2 ^ d * 257 ^ d) * ∏ c ∈ W, c := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro c j hc hj
  by_cases hj0 : j = 0
  · simp [hj0]
  have hjd : j ≤ d := by
    have hle := (Nat.pow_le_pow_left hc.two_le j).trans ((Nat.le_of_dvd hn hj).trans hlt)
    by_contra! hbad
    exact (not_lt_of_ge hle) (Nat.pow_lt_pow_right (by decide : (1 : ℕ) < 2) hbad)
  by_cases hc2 : c = 2
  · subst c
    exact (Nat.pow_dvd_pow 2 hjd).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  by_cases hcz : c = 257
  · subst c
    exact (Nat.pow_dvd_pow 257 hjd).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hw := h c hc ((dvd_pow_self c hj0).trans hj) hc2 hcz
  have hj1 : j = 1 := by
    by_contra hne
    exact hw.2 (by simpa only [pow_two] using (Nat.pow_dvd_pow c (by omega : 2 ≤ j)).trans hj)
  rw [hj1, pow_one]
  exact (Finset.dvd_prod_of_mem (fun c => c) hw.1).trans (dvd_mul_left _ _)

private def primePowerProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, j) :: rest => p ^ j * primePowerProduct rest

private def supportFactors (d : ℕ) (W : List ℕ) : List (ℕ × ℕ) :=
  (2, d) :: (257, d) :: W.map (fun c => (c, 1))

private theorem supportFactors_product (d : ℕ) {W : List ℕ} (hW : W.Nodup) :
    (2 ^ d * 257 ^ d) * ∏ c ∈ W.toFinset, c = primePowerProduct (supportFactors d W) := by
  have hprod (xs : List ℕ) : primePowerProduct (xs.map (fun c => (c, 1))) = xs.prod := by
    induction xs <;> simp_all [primePowerProduct]
  rw [List.prod_toFinset (fun c : ℕ => c) hW]
  change _ = 2 ^ d * (257 ^ d * primePowerProduct (W.map (fun c => (c, 1))))
  simp only [List.map_id_fun', id_eq, hprod, mul_assoc]

private def checkList {α : Type*} (xs : List α) (P : α → Prop)
    [∀ x, Decidable (P x)] : Bool :=
  xs.all fun x => decide (P x)

private theorem checkList_sound {α : Type*} {xs : List α} {P : α → Prop}
    [∀ x, Decidable (P x)] (h : checkList xs P = true) {x : α} (hx : x ∈ xs) : P x :=
  of_decide_eq_true (List.all_eq_true.mp h x hx)

-- Explore the divisors of a factored number. Prune products exceeding the cutoff.
private def checkDivisors (f : ℕ → Bool) (limit base : ℕ) : List (ℕ × ℕ) → Bool
  | [] => if base ≤ limit then f base else true
  | (p, j) :: rest => if base ≤ limit then
      (List.range (j + 1)).all (fun i => checkDivisors f limit (base * p ^ i) rest)
    else true

private theorem checkDivisors_sound (f : ℕ → Bool) {limit base n : ℕ}
    {factors : List (ℕ × ℕ)} (hprime : ∀ g ∈ factors, g.1.Prime)
    (hn : 0 < n) (hsize : base * n ≤ limit) (hdiv : n ∣ primePowerProduct factors)
    (hcheck : checkDivisors f limit base factors = true) : f (base * n) = true := by
  induction factors generalizing base n with
  | nil =>
    have hn1 : n = 1 := Nat.dvd_one.mp hdiv
    subst n
    have hbase : base ≤ limit := by simpa only [mul_one] using hsize
    simpa only [checkDivisors, if_pos hbase, mul_one] using hcheck
  | cons g rest ih =>
    have hbase := (Nat.le_mul_of_pos_right base hn).trans hsize
    obtain ⟨p, j⟩ := g
    have hp := hprime (p, j) (by simp)
    obtain ⟨x, y, hx, hy, rfl⟩ := dvd_mul.mp
      (show n ∣ p ^ j * primePowerProduct rest from hdiv)
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
    have hypos : 0 < y := by
      by_contra! h
      have : y = 0 := by omega
      simp [this] at hn
    rw [← mul_assoc] at hsize ⊢
    simp only [checkDivisors, if_pos hbase, List.all_eq_true] at hcheck
    exact ih (fun g hg => hprime g (List.mem_cons_of_mem _ hg)) hypos hsize hy
      (hcheck i (List.mem_range.mpr (by omega)))

private theorem divisor_check (f : ℕ → Bool) {n M d : ℕ} {W : List ℕ}
    (hn : 0 < n) (hsize : n ≤ M) (hdepth : M ≤ 2 ^ d) (hW : W.Nodup)
    (hpr : ∀ c ∈ W, c.Prime)
    (hfac : ∀ c, c.Prime → c ∣ n → c ≠ 2 → c ≠ 257 → c ∈ W ∧ ¬ c*c ∣ n)
    (hcheck : checkDivisors f M 1 (supportFactors d W) = true) : f n = true := by
  have hd := envelope_dvd hn (hsize.trans hdepth) W.toFinset
    (fun c hc hd h2 hz => ⟨List.mem_toFinset.mpr (hfac c hc hd h2 hz).1, (hfac c hc hd h2 hz).2⟩)
  rw [supportFactors_product d hW] at hd
  have hpr' : ∀ g ∈ supportFactors d W, g.1.Prime := by
    intro g hg
    simp only [supportFactors, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨p, hp, rfl⟩
    · exact Nat.prime_two
    · exact prime257
    · exact hpr p hp
  have hh := checkDivisors_sound f hpr' hn (by simpa only [one_mul] using hsize) hd hcheck
  simpa only [one_mul] using hh

private def composite (p : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 67, 71, 73, 83, 107, 167, 173, 193, 241, 317, 461, 569, 691, 727, 947, 1051, 1511, 4253, 6949] : List ℕ).any (fun q => decide (1 < q ∧ q < p ∧ q ∣ p))

private theorem composite_sound {p : ℕ} (h : composite p = true) (hp : p.Prime) : False := by
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
  obtain ⟨hq1, hqp, hqd⟩ : 1 < q ∧ q < p ∧ q ∣ p := of_decide_eq_true hq
  rcases (Nat.dvd_prime hp).mp hqd with he | he <;> omega

private def checkAttachment (d M N c : ℕ) (W : List ℕ) : Bool :=
  checkDivisors
    (fun n => if M ≤ n-1 ∧ n-1 < N ∧ c ∣ n then composite (n-1) else true)
    N 1 (supportFactors d W)

private def checkMenu (d M low : ℕ) (S : Finset ℕ) (W D : List ℕ) : Bool :=
  checkDivisors
    (fun n => if n-1 ∈ D ∨ ¬ (low < n-1 ∧ n-1 ∉ S) then true else composite (n-1))
    M 1 (supportFactors d W)

private theorem normalized_balance {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P) :
    (1 + 1 / (2 : ℚ)^a) * (((1 + 257^e : ℕ) : ℚ) / ((257^e : ℕ) : ℚ)) *
      ∏ p ∈ P, weight p = 2 := by
  have hQ : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (hP p hp).1.pos
  have hE : ((2 : ℚ)^a + 1) * (1 + (257 : ℚ)^e) * ∏ p ∈ P, ((p : ℚ) + 1) =
      2^(a+1) * 257^e * ∏ p ∈ P, (p : ℚ) := by
    have eq := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at eq
    exact eq
  have hprod : (∏ p ∈ P, weight p) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hh : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    unfold weight
    field_simp
  rw [hprod]
  push_cast
  field_simp
  rw [pow_succ] at hE
  linarith

private theorem outside_gt_of_weight {a e low : ℕ} {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P) (hS : S ⊆ P)
    (hFloor : (2 : ℚ) ≤ (∏ p ∈ S, weight p) * weight low) :
    ∀ p ∈ P \ S, low < p := by
  intro p hp
  obtain ⟨hpP,hpS⟩ := Finset.mem_sdiff.mp hp
  have hpPrime := (hP p hpP).1
  by_contra! hpLo
  apply lower_kill hP prime257 E (S := insert p S) (Finset.insert_subset_iff.mpr ⟨hpP,hS⟩)
  rw [Finset.prod_insert hpS, mul_comm]
  have hpos : (0 : ℚ) < p := by exact_mod_cast hpPrime.pos
  have hle' : (p : ℚ) ≤ low := by exact_mod_cast hpLo
  have hWle : weight low ≤ weight p :=
    add_le_add (le_refl _) (one_div_le_one_div_of_le hpos hle')
  exact hFloor.trans (mul_le_mul_of_nonneg_left hWle (Finset.prod_nonneg fun _ _ => by positivity))

private theorem menu_from_balance {a e M low d : ℕ} {P S : Finset ℕ} {W D : List ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P) (hS : S ⊆ P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hminM : 16448 ≤ M) (hmaxM : M ≤ 2^d)
    (hOutside : ∀ p ∈ P \ S, low < p)
    (hW : W.toFinset = unsupplied S) (hNoDup : W.Nodup) (Q : ℕ → ℕ)
    (hChecks : checkList W (fun c =>
      2 ≤ Q c ∧ Q c < c*M ∧ Q c ≤ 2^d ∧ checkAttachment d M (Q c) c W = true) = true)
    (hMenu : checkMenu d M low S W D = true)
    (hNumeric : (1 + 1/(2 : ℚ)^24) *
      (((1 + 257^32 : ℕ) : ℚ) / ((257^32 : ℕ) : ℚ)) *
      ((∏ p ∈ S, weight p) * ((∏ c ∈ W.toFinset, chainCap (Q c)) * pureCap M)) < 2) :
    ∃ p ∈ P \ S, p ∈ D ∧ ∀ q ∈ P \ S, p ≤ q := by
  have hKernel (c : ℕ) (hc : c.Prime) (hd : c ∣ 257 ^ e) :
      c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc prime257).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨supplies, -, unique, -, -, square, -, -⟩ := facts hP hKernel E
  have hWmem {c : ℕ} (hc : c ∈ unsupplied S) : c ∈ W :=
    List.mem_toFinset.mp (hW.symm ▸ hc)
  have hSup {c : ℕ} (hc : c ∈ unsupplied S) :=
    checkList_sound hChecks (hWmem hc)
  have hWprime : ∀ c ∈ W, c.Prime := by
    intro c hc
    have hmem : c ∈ unsupplied S := hW ▸ List.mem_toFinset.mpr hc
    exact (hP c (hS (Finset.mem_filter.mp hmem).1)).1
  have hFree {p c : ℕ} (hp : p ∈ P \ S) (hc : c.Prime) (hcd : c ∣ p+1)
      (hc2 : c ≠ 2) (hcz : c ≠ 257) (hcS : c ∈ S) : c ∈ W ∧ ¬ c*c ∣ p+1 := by
    obtain ⟨hpP, hpS⟩ := Finset.mem_sdiff.mp hp
    have hn : c ∉ ({257} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hcz
    refine ⟨hWmem (Finset.mem_filter.mpr ⟨hcS, ?_⟩), square c hc hc2 hn p hpP⟩
    intro q hq hdiv
    exact hpS ((unique c hc hc2 hn p hpP q (hS hq) hcd hdiv).symm ▸ hq)

  have hasSmall : ∃ p ∈ P \ S, p < M := by
    by_contra! hCut
    have hAttach : ∀ p ∈ P \ S, ∀ c ∈ unsupplied S, c ∣ p+1 → Q c ≤ p := by
      intro p hp c hc hcdiv
      by_contra! hlt
      obtain ⟨hlo, hmul, hdepth, hcheck⟩ := hSup hc
      have hsize : p + 1 ≤ Q c := by omega
      have hF : ∀ q, q.Prime → q ∣ p+1 → q ≠ 2 → q ≠ 257 → q ∈ W ∧ ¬q*q ∣ p+1 := by
        intro q hq hqd hq2 hqz
        have hqS : q ∈ S := by
          by_contra hno
          have hqP := supplies q hq hq2 (by simpa only [Finset.mem_singleton] using hqz)
            p (Finset.mem_sdiff.mp hp).1 hqd
          have hcS := (Finset.mem_filter.mp hc).1
          have hne : c ≠ q := fun eq => hno (eq ▸ hcS)
          have hcPrime := (hP c (hS hcS)).1
          have hcop := (Nat.coprime_primes hcPrime hq).mpr hne
          have hprod := Nat.le_of_dvd (Nat.succ_pos p) (hcop.mul_dvd_of_dvd_of_dvd hcdiv hqd)
          have hM := Nat.mul_le_mul_left c (hCut q (Finset.mem_sdiff.mpr ⟨hqP,hno⟩))
          omega
        exact hFree hp hq hqd hq2 hqz hqS
      have hh := divisor_check _ (by omega : 0 < p+1) hsize hdepth hNoDup hWprime hF hcheck
      have hb : M ≤ p ∧ p < Q c ∧ c ∣ p+1 := ⟨hCut p hp, hlt, hcdiv⟩
      simp only [Nat.add_sub_cancel, if_pos hb] at hh
      exact composite_sound hh (hP p (Finset.mem_sdiff.mp hp).1).1
    have hTail (L : Finset ℕ) (h : ∀ p ∈ L, p.Prime ∧ M ≤ p ∧
        ∃ r s : ℕ, 1 ≤ r ∧ p+1 = 2^r * 257^s) : ∏ p ∈ L, chainCap p ≤ pureCap M := pure_cap_bound M hminM L h
    have hBound := complement_product_bound hP E hS M hCut Q
      (fun c hc => (hSup hc).1) hAttach (pureCap M) hTail
    have hMain := (le_of_eq (normalized_balance hP E).symm).trans
      (mul_le_mul_of_nonneg_left hBound (by positivity))
    rw [hW] at hNumeric
    have hNode : 0 ≤ ∏ c ∈ unsupplied S, chainCap (Q c) :=
      Finset.prod_nonneg (fun c hc => B_nonneg (by have hh := (hSup hc).1; omega))
    have hPurePos : (0 : ℚ) ≤ pureCap M :=
      (by norm_num : (0 : ℚ) ≤ 1).trans (by
        simpa using pure_cap_bound M hminM ∅ (by simp))
    exact table_close ha hMain (by positivity) (kk_le (by decide) (le_refl 257) he)
      (Finset.prod_nonneg fun _ _ => by positivity)
      (mul_nonneg hNode hPurePos) le_rfl hNumeric

  let T := P \ S
  obtain ⟨x,hx,hMx⟩ := hasSmall
  have hT : T.Nonempty := ⟨x,hx⟩
  let p := T.min' hT
  have hp : p ∈ T := T.min'_mem hT
  have hle : ∀ q ∈ T, p ≤ q := fun q hq => T.min'_le q hq
  have hpM : p < M := (hle x hx).trans_lt hMx
  obtain ⟨hpP, hpS⟩ := Finset.mem_sdiff.mp hp
  have hpPrime := (hP p hpP).1
  have hLow : low < p := hOutside p hp
  have hF : ∀ q, q.Prime → q ∣ p+1 → q ≠ 2 → q ≠ 257 → q ∈ W ∧ ¬q*q ∣ p+1 := by
    intro q hq hqd hq2 hqz
    have hqS : q ∈ S := by
      by_contra hno
      have hqP := supplies q hq hq2 (by simpa only [Finset.mem_singleton] using hqz)
        p hpP hqd
      have hqp := two_mul_le hq hq2 hpPrime (hP p hpP).2 hqd
      have hmin := hle q (Finset.mem_sdiff.mpr ⟨hqP, hno⟩)
      have := hq.two_le
      omega
    exact hFree hp hq hqd hq2 hqz hqS
  have hh := divisor_check _ (by omega : 0 < p+1) (by omega : p+1 ≤ M)
    hmaxM hNoDup hWprime hF hMenu
  have hD : p ∈ D := by
    by_contra hnot
    have hb : ¬ (p ∈ D ∨ ¬ (low < p ∧ p ∉ S)) := not_or.mpr ⟨hnot, not_not_intro ⟨hLow, hpS⟩⟩
    simp only [Nat.add_sub_cancel, if_neg hb] at hh
    exact composite_sound hh hpPrime
  exact ⟨p, hp, hD, hle⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem base_3967 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P) :
    ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ∈ ([7933, 8191, 16447] : List ℕ) ∧
      ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ≤ q := by
  apply menu_from_balance (d := 18) (M := 16448) (low := 5056)
    (W := [223, 607, 3967]) hP E hS ha he (hOutside := (outside_gt_of_weight hP E hS (by decide +kernel)))
    (Q := fun c => if c = 223 then 200000 else if c = 607 then 19423 else 81920) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem base_4111 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P) :
    ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([8191, 8221, 16447, 19423] : List ℕ) ∧
      ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 19424) (low := 4840)
    (W := [31, 223, 607, 4111]) hP E hS ha he (hOutside := (outside_gt_of_weight hP E hS (by decide +kernel)))
    (Q := fun c => if c = 31 then 37633 else if c = 223 then 1000000 else if c = 607 then 37633 else 32887) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem base_991 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P) :
    ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([7927, 8191, 8221, 16447] : List ℕ) ∧
      ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 18) (M := 16448) (low := 3528)
    (W := [19, 991, 1783, 4111]) hP E hS ha he (hOutside := (outside_gt_of_weight hP E hS (by decide +kernel)))
    (Q := fun c => if c = 19 then 19531 else if c = 991 then 37657 else if c = 1783 then 180000 else 32887) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_3967_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {16447, 3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P)
    (hStrict : ∀ p ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 607, 3967}, 16447 < p) :
    ∃ p ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 607, 3967}, p ∈ ([19423] : List ℕ) ∧
      ∀ q ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 607, 3967}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 32898) (low := 16447)
    (W := [223, 607, 3967, 16447]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 223 then 1000000 else if c = 607 then 1000000 else if c = 3967 then 126943 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_3967_19423_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P)
    (hStrict : ∀ p ∈ P \ {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 3967}, 19423 < p) :
    ∃ p ∈ P \ {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 3967}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 3967}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 19425) (low := 19423)
    (W := [223, 3967, 16447, 19423]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 223 then 1000000 else if c = 3967 then 126943 else if c = 16447 then 1000000 else 155383) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_19423 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {19423, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {19423, 3, 5, 7, 19, 31, 223, 607, 4111}, 19423 < p) :
    ∃ p ∈ P \ {19423, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {19423, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 19425) (low := 19423)
    (W := [31, 223, 4111, 19423]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 31 then 63487 else if c = 223 then 1000000 else if c = 4111 then 32887 else 155383) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 16447 < p) :
    ∃ p ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([19531, 32887] : List ℕ) ∧
      ∀ q ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 32898) (low := 16447)
    (W := [19, 991, 1783, 4111, 16447]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 19 then 37657 else if c = 991 then 37657 else if c = 1783 then 228223 else if c = 4111 then 156217 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_19531_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {19531, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {19531, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 19531 < p) :
    ∃ p ∈ P \ {19531, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {19531, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 19533) (low := 19531)
    (W := [991, 1783, 4111, 16447, 19531]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 991 then 1000000 else if c = 1783 then 228223 else if c = 4111 then 32887 else if c = 16447 then 1000000 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_32887_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {32887, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {32887, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 32887 < p) :
    ∃ p ∈ P \ {32887, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {32887, 16447, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 32889) (low := 32887)
    (W := [19, 991, 1783, 16447, 32887]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 19 then 37657 else if c = 991 then 37657 else if c = 1783 then 228223 else if c = 16447 then 1000000 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {16447, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 607, 4111}, 16447 < p) :
    ∃ p ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([19423, 32887] : List ℕ) ∧
      ∀ q ∈ P \ {16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 32888) (low := 16447)
    (W := [31, 223, 607, 4111, 16447]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 31 then 37633 else if c = 223 then 1000000 else if c = 607 then 37633 else if c = 4111 then 1000000 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_19423_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, 19423 < p) :
    ∃ p ∈ P \ {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([32887] : List ℕ) ∧
      ∀ q ∈ P \ {19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 32888) (low := 19423)
    (W := [31, 223, 4111, 16447, 19423]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 31 then 63487 else if c = 223 then 1000000 else if c = 4111 then 1000000 else if c = 16447 then 1000000 else 155383) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_32887_19423_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, 32887 < p) :
    ∃ p ∈ P \ {32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([63487] : List ℕ) ∧
      ∀ q ∈ P \ {32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 63488) (low := 32887)
    (W := [31, 223, 16447, 19423, 32887]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 31 then 253951 else if c = 223 then 1000000 else if c = 16447 then 1000000 else if c = 19423 then 155383 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_63487_32887_19423_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {63487, 32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {63487, 32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, 63487 < p) :
    ∃ p ∈ P \ {63487, 32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {63487, 32887, 19423, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 31) (M := 63489) (low := 63487)
    (W := [223, 16447, 19423, 32887, 63487]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 223 then 8662657 else if c = 16447 then 1044203582 else if c = 19423 then 155383 else if c = 32887 then 2087962742 else 1812172927) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_32887_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, 32887 < p) :
    ∃ p ∈ P \ {32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([37633] : List ℕ) ∧
      ∀ q ∈ P \ {32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 37634) (low := 32887)
    (W := [31, 223, 607, 16447, 32887]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 31 then 63487 else if c = 223 then 1000000 else if c = 607 then 602143 else if c = 16447 then 1000000 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_4111_37633_32887_16447 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {37633, 32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {37633, 32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, 37633 < p) :
    ∃ p ∈ P \ {37633, 32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {37633, 32887, 16447, 3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 37635) (low := 37633)
    (W := [223, 16447, 32887, 37633]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 223 then 1000000 else if c = 16447 then 1000000 else if c = 32887 then 1000000 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_8221 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 8221 < p) :
    ∃ p ∈ P \ {8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([16447, 19531] : List ℕ) ∧
      ∀ q ∈ P \ {8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 19) (M := 19532) (low := 8221)
    (W := [19, 991, 1783, 8221]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 19 then 37657 else if c = 991 then 37657 else if c = 1783 then 228223 else 263071) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_16447_8221 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 16447 < p) :
    ∃ p ∈ P \ {16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([19531, 37657] : List ℕ) ∧
      ∀ q ∈ P \ {16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 37658) (low := 16447)
    (W := [19, 991, 1783, 8221, 16447]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 19 then 312397 else if c = 991 then 1000000 else if c = 1783 then 228223 else if c = 8221 then 263071 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_19531_16447_8221 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {19531, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P) :
    ∃ p ∈ P \ {19531, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {19531, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 28) (M := 20095) (low := 20093)
    (W := [991, 1783, 8221, 16447, 19531]) hP E hS ha he (hOutside := (outside_gt_of_weight hP E hS (by decide +kernel)))
    (Q := fun c => if c = 991 then 2029567 else if c = 1783 then 228223 else if c = 8221 then 263071 else if c = 16447 then 234600007 else 2499967) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_37657_16447_8221 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {37657, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {37657, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 37657 < p) :
    ∃ p ∈ P \ {37657, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {37657, 16447, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 37659) (low := 37657)
    (W := [1783, 8221, 16447, 37657]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 1783 then 228223 else if c = 8221 then 263071 else if c = 16447 then 1000000 else 1000000) <;> decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem extension_991_19531_8221 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {19531, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P)
    (hStrict : ∀ p ∈ P \ {19531, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, 19531 < p) :
    ∃ p ∈ P \ {19531, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([] : List ℕ) ∧
      ∀ q ∈ P \ {19531, 8221, 3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  apply menu_from_balance (d := 20) (M := 19533) (low := 19531)
    (W := [991, 1783, 8221, 19531]) hP E hS ha he (hOutside := hStrict)
    (Q := fun c => if c = 991 then 1000000 else if c = 1783 then 228223 else if c = 8221 then 263071 else 1000000) <;> decide +kernel


private theorem extend_support {P S : Finset ℕ} {p : ℕ} (hS : S ⊆ P) (hp : p ∈ P \ S)
    (hmin : ∀ q ∈ P \ S, p ≤ q) :
    insert p S ⊆ P ∧ (∀ q ∈ P \ insert p S, p < q) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hp).1,hS⟩, ?_⟩
  intro q hq
  obtain ⟨hqP,hqnot⟩ := Finset.mem_sdiff.mp hq
  have hqS : q ∉ S := fun hm => hqnot (Finset.mem_insert_of_mem hm)
  have hne : p ≠ q := fun heq => hqnot (heq ▸ Finset.mem_insert_self p S)
  exact lt_of_le_of_ne (hmin q (Finset.mem_sdiff.mpr ⟨hqP,hqS⟩)) hne

/-- The least additional simple prime in the 3967 family. -/
theorem least_extra_3967 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {3, 5, 7, 19, 31, 223, 607, 3967} ⊆ P) :
    ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ∈ ([7933, 8191] : List ℕ) ∧
      ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 3967}, p ≤ q := by
  obtain ⟨p,hp,hm,hmin⟩ := base_3967 hP E ha he hS
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨7933, hp, by decide, hmin⟩
  · exact ⟨8191, hp, by decide, hmin⟩
  · have hSupport1 := extend_support hS hp hmin
    obtain ⟨p1,hp1,hm1,hmin1⟩ := extension_3967_16447 hP E ha he hSupport1.1 hSupport1.2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm1
    rcases hm1 with rfl
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_3967_19423_16447 hP E ha he hSupport2.1 hSupport2.2
      simp at hm2

/-- The least additional simple prime in the 4111 family. -/
theorem least_extra_4111 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {3, 5, 7, 19, 31, 223, 607, 4111} ⊆ P) :
    ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ∈ ([8191, 8221] : List ℕ) ∧
      ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 607, 4111}, p ≤ q := by
  obtain ⟨p,hp,hm,hmin⟩ := base_4111 hP E ha he hS
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨8191, hp, by decide, hmin⟩
  · exact ⟨8221, hp, by decide, hmin⟩
  · have hSupport1 := extend_support hS hp hmin
    obtain ⟨p1,hp1,hm1,hmin1⟩ := extension_4111_16447 hP E ha he hSupport1.1 hSupport1.2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm1
    rcases hm1 with rfl | rfl
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_4111_19423_16447 hP E ha he hSupport2.1 hSupport2.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm2
      rcases hm2 with rfl
      · have hSupport3 := extend_support hSupport2.1 hp2 hmin2
        obtain ⟨p3,hp3,hm3,hmin3⟩ := extension_4111_32887_19423_16447 hP E ha he hSupport3.1 hSupport3.2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm3
        rcases hm3 with rfl
        · have hSupport4 := extend_support hSupport3.1 hp3 hmin3
          obtain ⟨p4,hp4,hm4,hmin4⟩ := extension_4111_63487_32887_19423_16447 hP E ha he hSupport4.1 hSupport4.2
          simp at hm4
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_4111_32887_16447 hP E ha he hSupport2.1 hSupport2.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm2
      rcases hm2 with rfl
      · have hSupport3 := extend_support hSupport2.1 hp2 hmin2
        obtain ⟨p3,hp3,hm3,hmin3⟩ := extension_4111_37633_32887_16447 hP E ha he hSupport3.1 hSupport3.2
        simp at hm3
  · have hSupport1 := extend_support hS hp hmin
    obtain ⟨p1,hp1,hm1,hmin1⟩ := extension_4111_19423 hP E ha he hSupport1.1 hSupport1.2
    simp at hm1

/-- The least additional simple prime in the 991 family. -/
theorem least_extra_991 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : Balance a e P)
    (ha : 24 ≤ a) (he : 32 ≤ e) (hS : {3, 5, 7, 19, 31, 223, 991, 1783, 4111} ⊆ P) :
    ∃ p ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ∈ ([7927, 8191] : List ℕ) ∧
      ∀ q ∈ P \ {3, 5, 7, 19, 31, 223, 991, 1783, 4111}, p ≤ q := by
  obtain ⟨p,hp,hm,hmin⟩ := base_991 hP E ha he hS
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨7927, hp, by decide, hmin⟩
  · exact ⟨8191, hp, by decide, hmin⟩
  · have hSupport1 := extend_support hS hp hmin
    obtain ⟨p1,hp1,hm1,hmin1⟩ := extension_991_8221 hP E ha he hSupport1.1 hSupport1.2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm1
    rcases hm1 with rfl | rfl
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_991_16447_8221 hP E ha he hSupport2.1 hSupport2.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm2
      rcases hm2 with rfl | rfl
      · have hSupport3 := extend_support hSupport2.1 hp2 hmin2
        obtain ⟨p3,hp3,hm3,hmin3⟩ := extension_991_19531_16447_8221 hP E ha he hSupport3.1
        simp at hm3
      · have hSupport3 := extend_support hSupport2.1 hp2 hmin2
        obtain ⟨p3,hp3,hm3,hmin3⟩ := extension_991_37657_16447_8221 hP E ha he hSupport3.1 hSupport3.2
        simp at hm3
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_991_19531_8221 hP E ha he hSupport2.1 hSupport2.2
      simp at hm2
  · have hSupport1 := extend_support hS hp hmin
    obtain ⟨p1,hp1,hm1,hmin1⟩ := extension_991_16447 hP E ha he hSupport1.1 hSupport1.2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm1
    rcases hm1 with rfl | rfl
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_991_19531_16447 hP E ha he hSupport2.1 hSupport2.2
      simp at hm2
    · have hSupport2 := extend_support hSupport1.1 hp1 hmin1
      obtain ⟨p2,hp2,hm2,hmin2⟩ := extension_991_32887_16447 hP E ha he hSupport2.1 hSupport2.2
      simp at hm2

end OMA.Cutoff257
