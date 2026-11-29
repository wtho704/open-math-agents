import OMAStatements.S_oeis_a127823

/-!
Postnikov and Sagan, "What power of two divides a weighted Catalan number?",
Theorem 2.1 applied to the weights in Conjecture 1.4 (arXiv:math/0601339).
We use their
divided-difference class and pair reflected terms of the first-return
recurrence to normalize the weighted counts.
-/

open Finset Nat
open scoped BigOperators

namespace OMA.WeightedCatalan

private def weight (h : ℕ) : ℤ := (2 * (h : ℤ) + 1)^2

private def walk (s : ℕ) : ℕ → ℕ → ℤ
  | 0, h => if h = 0 then 1 else 0
  | m + 1, h => weight (s + h) * walk s m (h + 1) +
      if h = 0 then 0 else walk s m (h - 1)

private lemma walk_succ (s m h : ℕ) :
    walk s (m + 1) (h + 1) =
      weight (s + h + 1) * walk s m (h + 2) + walk s m h := by
  simp [walk, Nat.add_assoc]

private lemma walk_succ_zero (s m : ℕ) :
    walk s (m + 1) 0 = weight s * walk s m 1 := by
  simp [walk]

private lemma walk_cast (m h : ℕ) :
    walk 0 m h = (OMA.S_oeis_a127823.w m h : ℤ) := by
  induction m generalizing h with
  | zero => by_cases hh : h = 0 <;> simp [walk, OMA.S_oeis_a127823.w, hh]
  | succ m ih =>
    by_cases hh : h = 0 <;>
      simp [walk, OMA.S_oeis_a127823.w, weight, hh, ih]

private lemma walk_parity (s m h : ℕ) (hm : m % 2 ≠ h % 2) :
    walk s m h = 0 := by
  induction m generalizing h with
  | zero =>
    have hh : h ≠ 0 := by omega
    simp [walk, hh]
  | succ m ih =>
    cases h with
    | zero =>
      rw [walk_succ_zero, ih 1 (by omega), mul_zero]
    | succ h =>
      rw [walk_succ, ih (h + 2) (by omega), ih h (by omega), mul_zero, zero_add]

/-- The initial segment above height zero ends one step before the first
visit to zero. The two recurrences prove the decomposition by induction. -/
private lemma first_return (s m h : ℕ) :
    walk s m (h + 1) =
      ∑ j ∈ range m, walk (s + 1) j h * walk s (m - (j + 1)) 0 := by
  induction m generalizing s h with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk_succ, Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.add_sub_cancel]
    have hindex (j : ℕ) : m + 1 - (j + 1 + 1) = m - (j + 1) := by omega
    simp_rw [hindex]
    cases h with
    | zero =>
      simp only [Nat.add_zero, Nat.zero_add, walk, if_true, one_mul]
      rw [ih s 1, Finset.mul_sum]
      simp only [add_zero, mul_assoc]
    | succ h =>
      simp only [walk, Nat.succ_ne_zero, if_false, zero_mul, add_zero]
      rw [ih s (h + 2), ih s h, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul, mul_assoc]
      rw [show s + (h + 1) + 1 = (s + 1) + (h + 1) by omega, Nat.add_sub_cancel]

private def counted (s n : ℕ) : ℤ := walk s (2 * n) 0

private lemma counted_zero (s : ℕ) : counted s 0 = 1 := by simp [counted, walk]

private lemma counted_succ (s n : ℕ) :
    counted s (n + 1) = weight s *
      ∑ j : Fin (n + 1), counted (s + 1) j * counted s j.rev := by
  unfold counted
  rw [show 2 * (n + 1) = (2*n+1)+1 by omega, walk_succ_zero, first_return s _ 0]
  congr 1
  classical
  have hz (j : ℕ) (_ : j ∈ range (2 * n + 1)) (hj : ¬ Even j) :
      walk (s + 1) j 0 * walk s (2 * n + 1 - (j + 1)) 0 = 0 := by
    rw [walk_parity _ _ _ (by rw [Nat.even_iff] at hj; omega), zero_mul]
  calc
    _ = ∑ j ∈ (range (2*n+1)).filter Even,
          walk (s + 1) j 0 * walk s (2*n+1-(j+1)) 0 := by
      symm
      exact sum_subset (filter_subset _ _) (fun j hj he =>
        hz j hj fun h => he (mem_filter.2 ⟨hj,h⟩))
    _ = _ := by
      symm
      refine Finset.sum_bij (fun j _ => 2 * (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j _
        exact mem_filter.2 ⟨mem_range.2 (by have := j.isLt; omega),
          ⟨j, by omega⟩⟩
      · intro i _ j _ hij
        apply Fin.ext
        omega
      · intro j hj
        obtain ⟨hj, hj'⟩ := mem_filter.1 hj
        have hj₀ := mem_range.1 hj
        have hj₂ : j % 2 = 0 := Nat.even_iff.1 hj'
        exact ⟨⟨j / 2, by omega⟩, mem_univ _, by change 2 * (j / 2) = j; omega⟩
      · intro j _
        have hrev : (j.rev : ℕ) = n - j := by simp [Fin.val_rev]
        rw [hrev]
        congr 2
        omega

private abbrev digits (n : ℕ) := (Nat.digits 2 n).sum

private def exponent (n : ℕ) : ℕ := digits (n + 1) - 1

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma digits_pos {n : ℕ} (hn : n ≠ 0) : 0 < digits n := by
  have hnon := (Nat.digits_ne_nil_iff_ne_zero (b := 2)).2 hn
  refine List.sum_pos_iff_exists_pos_nat.mpr ⟨_, List.getLast_mem hnon, ?_⟩
  exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)

private lemma digits_double (n : ℕ) : digits (2 * n) = digits n := by
  by_cases h : n = 0
  · simp [h]
  · change (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum
    rw [Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero h)]
    simp

private lemma factorial_digits (n : ℕ) :
    padicValNat 2 n.factorial + digits n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  norm_num at h
  have hd : digits n ≤ n := Nat.digit_sum_le 2 n
  change padicValNat 2 n.factorial = n - digits n at h
  omega

private lemma digits_add_le (m n : ℕ) : digits (m + n) ≤ digits m + digits n := by
  have hd := Nat.factorial_mul_factorial_dvd_factorial_add m n
  have hval : padicValNat 2 (m.factorial * n.factorial) ≤
      padicValNat 2 (m + n).factorial := by
    apply (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1
    exact dvd_trans pow_padicValNat_dvd hd
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hval
  have hm := factorial_digits m
  have hn := factorial_digits n
  have hmn := factorial_digits (m + n)
  omega

private lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  intro hz
  have h := succ_mul_catalan_eq_centralBinom n
  rw [hz, mul_zero] at h
  exact Nat.centralBinom_ne_zero n h.symm

private lemma catalan_valuation (n : ℕ) : padicValNat 2 (catalan n) = exponent n := by
  have hfac := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← two_mul, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom] at hfac
  have hmul : catalan n * n.factorial * (n + 1).factorial = (2 * n).factorial := by
    rw [Nat.factorial_succ]
    calc
      _ = (n + 1) * catalan n * n.factorial * n.factorial := by ring
      _ = _ := hfac
  have hcat := catalan_ne_zero n
  have hval := congrArg (padicValNat 2) hmul
  rw [padicValNat.mul (mul_ne_zero hcat (factorial_ne_zero _)) (factorial_ne_zero _),
    padicValNat.mul hcat (factorial_ne_zero _)] at hval
  have h₁ := factorial_digits n
  have h₂ := factorial_digits (n + 1)
  have h₃ := factorial_digits (2*n)
  rw [digits_double] at h₃
  unfold exponent
  omega

private abbrev Sequence := ℕ → ℤ

private def advance : Module.End ℤ Sequence where
  toFun f h := f (h + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def delta : Module.End ℤ Sequence := advance - 1

private lemma delta_apply (f : Sequence) (h : ℕ) : delta f h = f (h + 1) - f h := rfl

private def stable (f : Sequence) : Prop :=
  ∀ k h : ℕ, (2 : ℤ)^(k+2) ∣ ((delta^(k+1)) f) h

private lemma stable_const (a : ℤ) : stable (fun _ => a) := by
  intro k h
  have hz : delta (fun _ => a) = 0 := by funext j; exact sub_self a
  rw [pow_succ delta, Module.End.mul_apply, hz, map_zero]
  exact dvd_zero _

private lemma stable_add {f g : Sequence} (hf : stable f) (hg : stable g) :
    stable (f + g) := by
  intro k h
  rw [map_add]
  exact dvd_add (hf k h) (hg k h)

private lemma stable_scale (a : ℤ) {f : Sequence} (hf : stable f) :
    stable (a • f) := by
  intro k h
  rw [map_smul]
  exact dvd_mul_of_dvd_right (hf k h) a

private lemma stable_sum {ι : Type} (s : Finset ι) (f : ι → Sequence)
    (hf : ∀ i ∈ s, stable (f i)) : stable (∑ i ∈ s, f i) := by
  intro k h
  rw [map_sum, Finset.sum_apply]
  exact Finset.dvd_sum fun i hi => hf i hi k h

private lemma stable_advance {f : Sequence} (hf : stable f) : stable (advance f) := by
  intro k h
  have hcomm : Commute delta advance := by
    apply LinearMap.ext
    intro g
    rfl
  have hpow := (hcomm.pow_left (k+1)).eq
  have he := congrArg (fun M : Module.End ℤ Sequence => M f h) hpow
  change ((delta^(k+1)) (advance f)) h = ((delta^(k+1)) f) (h+1) at he
  rw [he]
  exact hf k (h+1)

private def halfDelta (f : Sequence) : Sequence := fun h => delta f h / 2

private lemma delta_eq_scale {f : Sequence} (hf : stable f) :
    delta f = (2 : ℤ) • halfDelta f := by
  funext h
  have hd : (4 : ℤ) ∣ delta f h := by simpa using hf 0 h
  change delta f h = 2 * (delta f h / 2)
  omega

private lemma halfDelta_even {f : Sequence} (hf : stable f) (h : ℕ) :
    (2 : ℤ) ∣ halfDelta f h := by
  have hd : (4 : ℤ) ∣ delta f h := by simpa using hf 0 h
  change (2 : ℤ) ∣ delta f h / 2
  omega

private lemma stable_halfDelta {f : Sequence} (hf : stable f) : stable (halfDelta f) := by
  intro k h
  have hd := hf (k + 1) h
  rw [pow_succ delta, Module.End.mul_apply, delta_eq_scale hf, map_smul] at hd
  change (2 : ℤ)^(k+1+2) ∣ 2 * ((delta^(k+1)) (halfDelta f)) h at hd
  rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ, mul_comm ((2 : ℤ)^(k+2)) 2] at hd
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 hd

private lemma delta_product {f g : Sequence} (hf : stable f) (hg : stable g) :
    delta (f * g) = (2 : ℤ) • (halfDelta f * advance g + f * halfDelta g) := by
  funext h
  have hf' := congrFun (delta_eq_scale hf) h
  have hg' := congrFun (delta_eq_scale hg) h
  change f (h+1) - f h = 2 * halfDelta f h at hf'
  change g (h+1) - g h = 2 * halfDelta g h at hg'
  change f (h+1) * g (h+1) - f h * g h =
    2 * (halfDelta f h * g (h+1) + f h * halfDelta g h)
  linear_combination (g (h+1)) * hf' + (f h) * hg'

private lemma stable_mul {f g : Sequence} (hf : stable f) (hg : stable g) :
    stable (f * g) := by
  intro k
  induction k generalizing f g with
  | zero =>
    intro h
    simp only [Nat.zero_add, pow_one, delta_product hf hg]
    change (2 : ℤ)^2 ∣ 2 * (halfDelta f h * g (h+1) + f h * halfDelta g h)
    have ha := dvd_mul_of_dvd_left (halfDelta_even hf h) (g (h+1))
    have hb := dvd_mul_of_dvd_right (halfDelta_even hg h) (f h)
    have hc := dvd_add ha hb
    norm_num at *
    omega
  | succ k ih =>
    intro h
    rw [pow_succ delta, Module.End.mul_apply, delta_product hf hg, map_smul, map_add]
    change (2 : ℤ)^(k+1+2) ∣
      2 * (((delta^(k+1)) (halfDelta f * advance g)) h +
        ((delta^(k+1)) (f * halfDelta g)) h)
    rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ, mul_comm ((2 : ℤ)^(k+2)) 2]
    apply mul_dvd_mul_left
    exact dvd_add (ih (stable_halfDelta hf) (stable_advance hg) h)
      (ih hf (stable_halfDelta hg) h)

private lemma stable_weight : stable weight := by
  have h₁ : delta weight = fun h : ℕ => 8 * ((h : ℤ) + 1) := by
    funext h
    simp only [delta_apply, weight, Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : delta (delta weight) = fun _ => 8 := by
    funext h
    rw [h₁, delta_apply]
    push_cast
    ring
  have h₃ : (delta^3) weight = 0 := by
    rw [pow_succ delta 2, pow_succ delta 1, pow_one,
      Module.End.mul_apply, Module.End.mul_apply, h₂]
    funext h
    exact sub_self (8 : ℤ)
  intro k h
  rcases k with _ | _ | k
  · simp only [Nat.zero_add, pow_one, h₁]
    exact ⟨2 * ((h : ℤ) + 1), by ring⟩
  · change (2 : ℤ)^3 ∣ (delta^2) weight h
    rw [pow_two, Module.End.mul_apply, h₂]
    norm_num
  · change (2 : ℤ)^(k+4) ∣ (delta^(k+3)) weight h
    rw [pow_add delta k 3, Module.End.mul_apply, h₃, map_zero]
    exact dvd_zero _

private lemma weight_mod_two (h : ℕ) : Int.ModEq 2 (weight h) 1 := by
  change weight h % 2 = 1 % 2
  rw [show weight h = 2 * (2*(h : ℤ)^2+2*h) + 1 by unfold weight; ring]
  omega

private def average (f g : Sequence) : Sequence :=
  f * g + halfDelta f * g + f * halfDelta g

private lemma stable_average {f g : Sequence} (hf : stable f) (hg : stable g) :
    stable (average f g) :=
  stable_add (stable_add (stable_mul hf hg) (stable_mul (stable_halfDelta hf) hg))
    (stable_mul hf (stable_halfDelta hg))

private lemma two_mul_average {f g : Sequence} (hf : stable f) (hg : stable g) (h : ℕ) :
    2 * average f g h = f (h + 1) * g h + g (h + 1) * f h := by
  have hf' := congrFun (delta_eq_scale hf) h
  have hg' := congrFun (delta_eq_scale hg) h
  change f (h+1) - f h = 2 * halfDelta f h at hf'
  change g (h+1) - g h = 2 * halfDelta g h at hg'
  change 2 * (f h * g h + halfDelta f h * g h + f h * halfDelta g h) = _
  linear_combination -(g h) * hf' - (f h) * hg'

private lemma average_mod_two {f g : Sequence} {a b : ℤ} (hf : stable f) (hg : stable g)
    (hfa : ∀ h, Int.ModEq 2 (f h) a) (hgb : ∀ h, Int.ModEq 2 (g h) b) (h : ℕ) :
    Int.ModEq 2 (average f g h) (a*b) := by
  have h₁ := Int.modEq_zero_iff_dvd.2 (halfDelta_even hf h)
  have h₂ := Int.modEq_zero_iff_dvd.2 (halfDelta_even hg h)
  have he := (((hfa h).mul (hgb h)).add (h₁.mul (hgb h))).add ((hfa h).mul h₂)
  simpa [average, Pi.add_apply, Pi.mul_apply] using he

private def pairTerm {m : ℕ} (x : Fin m → ℤ) (i : Fin m) : ℤ :=
  if i < i.rev then x i + x i.rev else if i = i.rev then x i else 0

private lemma sum_pairTerm {m : ℕ} (x : Fin m → ℤ) :
    (∑ i, pairTerm x i) = ∑ i, x i := by
  have herr :
      (∑ i : Fin m, if i < i.rev then x i.rev else 0) =
        ∑ i : Fin m, if i.rev < i then x i else 0 := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    simp
  calc
    _ = (∑ i : Fin m, if i ≤ i.rev then x i else 0) +
          (∑ i : Fin m, if i < i.rev then x i.rev else 0) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy i i.rev with h | h | h
        · simp [pairTerm, h, le_of_lt h]
        · simp only [pairTerm, h.symm, lt_irrefl, le_refl, if_true, if_false, add_zero]
        · simp [pairTerm, not_lt_of_ge h.le, not_le_of_gt h, h.ne.symm]
    _ = _ := by
      rw [herr, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ≤ i.rev <;> simp [h, not_lt_of_ge, lt_of_not_ge]

private lemma exponent_pair (n : ℕ) (i : Fin (n+1)) :
    exponent (n+1) ≤ exponent i + exponent i.rev + 1 := by
  have hi := i.isLt
  have hrev : (i.rev : ℕ) = n - i := by simp [Fin.val_rev]
  have hsum : (i : ℕ) + 1 + ((i.rev : ℕ) + 1) = n + 1 + 1 := by omega
  have h := digits_add_le ((i : ℕ) + 1) ((i.rev : ℕ) + 1)
  rw [hsum] at h
  have hp := digits_pos (Nat.succ_ne_zero (i : ℕ))
  have hq := digits_pos (Nat.succ_ne_zero (i.rev : ℕ))
  unfold exponent
  omega

private lemma exponent_center (n : ℕ) (i : Fin (n+1)) (hi : i.rev = i) :
    exponent (n+1) = exponent i := by
  have hb := i.isLt
  have hrev : (i.rev : ℕ) = n - i := by simp [Fin.val_rev]
  rw [hi] at hrev
  have heq : n + 1 + 1 = 2 * ((i : ℕ) + 1) := by omega
  unfold exponent
  rw [heq, digits_double]

/-- Normalize both recurrences by the same power of two. The normalized
weighted count is stable as a function of starting height and has the
same parity as the normalized ordinary Catalan number. -/
private lemma normalize_counts (n : ℕ) :
    ∃ (f : Sequence) (z : ℤ), stable f ∧
      (∀ h, Int.ModEq 2 (f h) z) ∧
      (∀ h, counted h n = (2:ℤ)^(exponent n) * f h) ∧
      (catalan n : ℤ) = (2:ℤ)^(exponent n) * z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hex : exponent 0 = 0 := by decide
      exact ⟨fun _ => 1, 1, stable_const 1, fun _ => Int.ModEq.refl _,
        fun h => by simp [counted_zero, hex], by simp [hex]⟩
    | succ n =>
      have ih' (i : Fin (n+1)) := ih i i.isLt
      choose f z hf hz hw hc using ih'
      let T (h : ℕ) (i : Fin (n+1)) : ℤ := counted (h+1) i * counted h i.rev
      let C (i : Fin (n+1)) : ℤ := (catalan i : ℤ) * catalan i.rev
      have localPair (i : Fin (n+1)) :
          ∃ (g : Sequence) (w : ℤ), stable g ∧
            (∀ h, Int.ModEq 2 (g h) w) ∧
            (∀ h, pairTerm (T h) i = (2:ℤ)^(exponent (n+1)) * g h) ∧
            pairTerm C i = (2:ℤ)^(exponent (n+1)) * w := by
        by_cases hlt : i < i.rev
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (exponent_pair n i)
          have hp : (2:ℤ)^(exponent (n+1)) * 2^d =
              2^(exponent i) * 2^(exponent i.rev) * 2 := by
            rw [← pow_add, ← hd, pow_succ, pow_add]
          refine ⟨(2:ℤ)^d • average (f i) (f i.rev), (2:ℤ)^d * (z i * z i.rev),
            stable_scale _ (stable_average (hf i) (hf i.rev)), ?_, ?_, ?_⟩
          · intro h
            exact (average_mod_two (hf i) (hf i.rev) (hz i) (hz i.rev) h).mul_left _
          · intro h
            simp only [pairTerm, hlt, if_true, T, Fin.rev_rev, hw, Pi.smul_apply, smul_eq_mul]
            calc
              _ = ((2:ℤ)^(exponent i) * 2^(exponent i.rev)) *
                    (2 * average (f i) (f i.rev) h) := by
                rw [two_mul_average (hf i) (hf i.rev)]
                ring
              _ = _ := by rw [← mul_assoc, ← hp, mul_assoc]
          · simp only [pairTerm, hlt, if_true, C, Fin.rev_rev, hc]
            linear_combination -(z i * z i.rev) * hp
        · by_cases he : i.rev = i
          · have hn := exponent_center n i he
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
              (show exponent (n+1) ≤ exponent i + exponent i by omega)
            have hp : (2:ℤ)^(exponent (n+1)) * 2^d =
                2^(exponent i) * 2^(exponent i) := by rw [← pow_add, ← hd, pow_add]
            refine ⟨(2:ℤ)^d • (advance (f i) * f i), (2:ℤ)^d * (z i * z i),
              stable_scale _ (stable_mul (stable_advance (hf i)) (hf i)), ?_, ?_, ?_⟩
            · intro h
              exact ((hz i (h+1)).mul (hz i h)).mul_left _
            · intro h
              simp only [pairTerm, he, lt_irrefl, if_false, if_true, T, hw, Pi.smul_apply, smul_eq_mul,
                Pi.mul_apply]
              change _ = (2:ℤ)^(exponent (n+1)) * (2^d * (f i (h+1) * f i h))
              linear_combination -(f i (h+1) * f i h) * hp
            · simp only [pairTerm, he, lt_irrefl, if_false, if_true, C, hc]
              linear_combination -(z i * z i) * hp
          · exact ⟨fun _ => 0, 0, stable_const 0, fun _ => Int.ModEq.refl _,
              fun _ => by simp [pairTerm, hlt, Ne.symm he], by simp [pairTerm, hlt, Ne.symm he]⟩
      choose g w hg hgw hsumW hsumC using localPair
      refine ⟨weight * ∑ i, g i, ∑ i, w i, stable_mul stable_weight
        (stable_sum univ g (fun i _ => hg i)), ?_, ?_, ?_⟩
      · intro h
        have hs := Int.ModEq.sum (s := univ) (fun i _ => hgw i h)
        simpa only [Pi.mul_apply, Finset.sum_apply, one_mul] using (weight_mod_two h).mul hs
      · intro h
        rw [counted_succ]
        change weight h * (∑ i, T h i) = _
        rw [← sum_pairTerm (T h)]
        simp_rw [hsumW, ← Finset.mul_sum, Pi.mul_apply, Finset.sum_apply]
        ring
      · have hcat : (catalan (n+1) : ℤ) = ∑ i, C i := by
          rw [catalan_succ, Nat.cast_sum]
          refine sum_congr rfl fun i _ => ?_
          simp [C, Fin.val_rev]
        rw [hcat, ← sum_pairTerm C]
        simp_rw [hsumC, Finset.mul_sum]

private lemma padicValInt_pow_mul (e : ℕ) {z : ℤ} (hz : z ≠ 0) :
    padicValInt 2 ((2:ℤ)^e * z) = e + padicValInt 2 z := by
  simp only [padicValInt, Int.natAbs_mul, Int.natAbs_pow]
  change padicValNat 2 ((2:ℕ)^e * z.natAbs) = _
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) (Int.natAbs_ne_zero.2 hz),
    padicValNat.prime_pow]

private lemma weighted_valuation (n : ℕ) :
    padicValNat 2 (OMA.S_oeis_a127823.a n) = padicValNat 2 (catalan n) := by
  obtain ⟨f, z, _, hz, hw, hc⟩ := normalize_counts n
  have hc₀ : (catalan n : ℤ) ≠ 0 := by
    exact_mod_cast catalan_ne_zero n
  have hz₀ : z ≠ 0 := by
    intro he
    exact hc₀ (by simp [hc, he])
  have hn := congrArg (padicValInt 2) hc
  rw [padicValInt.of_nat, catalan_valuation, padicValInt_pow_mul _ hz₀] at hn
  have hzval : padicValInt 2 z = 0 := by omega
  have hzodd : ¬ (2:ℤ) ∣ z := by
    have hz' := padicValInt.eq_zero_iff.1 hzval
    simpa [hz₀] using hz'
  have hfodd : ¬ (2:ℤ) ∣ f 0 :=
    fun hf => hzodd (Int.modEq_zero_iff_dvd.1 ((hz 0).symm.trans (Int.modEq_zero_iff_dvd.2 hf)))
  have hf₀ : f 0 ≠ 0 := by
    intro h
    exact hfodd (h ▸ dvd_zero _)
  have hh := hw 0
  unfold counted at hh
  rw [walk_cast] at hh
  change (OMA.S_oeis_a127823.a n : ℤ) = _ at hh
  have he := congrArg (padicValInt 2) hh
  rw [padicValInt.of_nat, padicValInt_pow_mul _ hf₀, padicValInt.eq_zero_of_not_dvd hfodd,
    add_zero] at he
  exact he.trans (catalan_valuation n).symm

end OMA.WeightedCatalan

open OMA.WeightedCatalan in
theorem OMA.solution : type_of% @OMA.S_oeis_a127823.main :=
  weighted_valuation
