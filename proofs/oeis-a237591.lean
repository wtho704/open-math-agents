import OMAStatements.S_oeis_a237591
import Mathlib

/-! The area identity follows by summing Höft's divisor weights
(https://oeis.org/A280851/a280851.pdf). The diagonal remainder after a segment
is the count of partitions of the next length. -/

namespace OMA.Staircase

open OMA.S_oeis_a237591 Finset Filter
open scoped Topology

private def count (n k : ℕ) : ℕ := (parts n k).card
private def total (a k : ℕ) : ℕ := (List.range' a k).sum

private theorem twice_total (a k : ℕ) : 2 * total a k + k = 2 * a * k + k * k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
      have ht : total a (k + 1) = total a k + (a + k) := by
        simp [total, List.range'_concat]
      rw [ht]
      nlinarith only [ih]

private theorem start_le_total (a k : ℕ) (hk : 0 < k) : a ≤ total a k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [total, List.range'_succ]

private theorem le_count_iff (n k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    a ≤ count n k ↔ total a k ≤ n := by
  let b := (2 * n + k - k * k) / (2 * k)
  have hb (a : ℕ) (ha : 0 < a) : a ≤ b ↔ total a k ≤ n := by
    dsimp [b]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
    have hp : 0 < a * (2 * k) := Nat.mul_pos ha (by omega)
    have ht := twice_total a k
    have hmul : a * (2 * k) = 2 * a * k := by ring
    omega
  have hf : (Icc 1 n).filter (fun a => total a k ≤ n) = Icc 1 b := by
    ext x
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hx, _⟩, hbnd⟩
      exact ⟨hx, (hb x hx).mpr hbnd⟩
    · rintro ⟨hx, hbnd⟩
      have htotal := (hb x hx).mp hbnd
      exact ⟨⟨hx, (start_le_total x k hk).trans htotal⟩, htotal⟩
  have hinj : Function.Injective (fun a : ℕ => List.range' a k) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro x y h
    simpa [List.range'_succ] using congrArg List.head? h
  have hc : count n k = b := by
    unfold count parts
    change (((Icc 1 n).filter (fun a => total a k ≤ n)).image _).card = b
    rw [card_image_of_injective _ hinj, hf]
    simp
  rw [hc, hb a ha]

private theorem count_first (n : ℕ) : count n 1 = n := by
  have h (a : ℕ) (ha : 0 < a) : a ≤ count n 1 ↔ a ≤ n := by
    simpa [total, List.range'_succ] using le_count_iff n 1 a (by omega) ha
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact (Nat.not_le_of_gt hl) ((h n (by omega)).mpr le_rfl)
  · exact (Nat.not_le_of_gt hg) ((h (count n 1) (by omega)).mp le_rfl)

private theorem count_decreasing (n k : ℕ) (hk : 0 < k) : count n (k + 1) ≤ count n k := by
  by_contra! h
  let a := count n (k + 1)
  have ha : 0 < a := by dsimp [a]; omega
  have hn : total a (k + 1) ≤ n := (le_count_iff n (k + 1) a (by omega) ha).mp le_rfl
  have hs : total a (k + 1) = total a k + (a + k) := by simp [total, List.range'_concat]
  have hh := (le_count_iff n k a hk ha).mpr (by omega)
  exact (not_lt_of_ge hh) h

private theorem le_cutoff (n k : ℕ) (hk : 0 < k) : k ≤ r n ↔ k * (k + 1) ≤ 2 * n := by
  unfold r
  have h₁ : k ≤ ((8 * n + 1).sqrt - 1) / 2 ↔ 2 * k + 1 ≤ (8 * n + 1).sqrt := by omega
  rw [h₁, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith only [h]

private theorem count_pos_iff (n k : ℕ) (hk : 0 < k) : 0 < count n k ↔ k ≤ r n := by
  have h := twice_total 1 k
  rw [show 0 < count n k ↔ 1 ≤ count n k by omega, le_count_iff n k 1 hk (by omega),
    le_cutoff n k hk]
  constructor <;> intro hh <;> nlinarith only [h, hh]

private theorem count_zero_after_cutoff {n k : ℕ} (h : r n < k) : count n k = 0 := by
  have := count_pos_iff n k (by omega)
  omega

private def reflect (t : ℤ) (p : Point) : Point := (t - p.2, t - p.1)

private theorem reflect_step (t : ℤ) (p : Point) (up : Bool) (d : ℕ) :
    reflect t (step p up d) = step (reflect t p) (!up) d := by
  cases up <;> simp [reflect, step] <;> ring

private theorem cross_reflect (t : ℤ) (p : Point) (up : Bool) (ds : List ℕ) :
    crossSum (reflect t p) (walk (reflect t p) (!up) ds) =
      t * (ds.sum : ℤ) - crossSum p (walk p up ds) := by
  induction ds generalizing p up with
  | nil => simp [crossSum, walk]
  | cons d ds ih =>
      have hstep := reflect_step t p up d
      have htail := ih (step p up d) (!up)
      cases up <;>
        simp only [walk, crossSum, Bool.not_false, Bool.not_true, List.sum_cons, Nat.cast_add]
          at hstep htail ⊢ <;>
        rw [← hstep, htail] <;> simp [reflect, step] <;> ring

private theorem sum_lengths (n k l : ℕ) (hk : 0 < k) :
    (lengths n k l).sum + count n (k + l) = count n k := by
  induction l generalizing k with
  | zero => simp [lengths]
  | succ l ih =>
      simp only [lengths, List.sum_cons, f]
      change (count n k - count n (k + 1)) + (lengths n (k + 1) l).sum +
        count n (k + (l + 1)) = count n k
      rw [add_assoc, show k + (l + 1) = (k + 1) + l by omega, ih (k + 1) (by omega)]
      exact Nat.sub_add_cancel (count_decreasing n k hk)

/-- Reflecting the remainder of the path changes the sign of its area and leaves
the square of the current distance from the diagonal. -/
private theorem walked_area (n k l : ℕ) (hk : 0 < k) (hz : count n (k + l) = 0) :
    crossSum (count n k, 0) (walk (count n k, 0) true (lengths n k l)) =
      ∑ i ∈ range l, (-1 : ℤ) ^ i * (count n (k + i) : ℤ) ^ 2 := by
  induction l generalizing k with
  | zero => simp [lengths, walk, crossSum]
  | succ l ih =>
      have hzero : count n ((k + 1) + l) = 0 := by rwa [show (k + 1) + l = k + (l + 1) by omega]
      have hsum := sum_lengths n (k + 1) l (by omega)
      rw [hzero, add_zero] at hsum
      have hsub : (f n k : ℤ) = (count n k : ℤ) - count n (k + 1) := by
        exact Int.ofNat_sub (count_decreasing n k hk)
      have hflip := cross_reflect (count n k) ((count n k : ℤ), (f n k : ℤ)) false
        (lengths n (k + 1) l)
      have hpt : reflect (count n k) ((count n k : ℤ), (f n k : ℤ)) = ((count n (k + 1) : ℤ), 0) := by
        simp [reflect, hsub]
      rw [hpt, hsum] at hflip
      simp only [Bool.not_false] at hflip
      rw [ih (k + 1) (by omega) hzero] at hflip
      rw [sum_range_succ']
      have hshift : (∑ i ∈ range l, (-1 : ℤ) ^ (i + 1) * (count n (k + (i + 1)) : ℤ) ^ 2) =
          -(∑ i ∈ range l, (-1 : ℤ) ^ i * (count n ((k + 1) + i) : ℤ) ^ 2) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        rw [show k + (i + 1) = (k + 1) + i by omega, pow_succ]
        ring
      rw [hshift]
      simp only [lengths, walk, crossSum, step, Bool.not_true, if_true, add_zero, zero_add, zero_mul,
        sub_zero, pow_zero, one_mul]
      rw [hsub]
      rw [hsub] at hflip
      nlinarith only [hflip]

private theorem cross_append_origin (p : Point) (ps : List Point) :
    crossSum p (ps ++ [(0,0)]) = crossSum p ps := by
  induction ps generalizing p with
  | nil => simp [crossSum]
  | cons q ps ih => simp [crossSum, ih]

private theorem polygon_area (n : ℕ) : crossSum (0,0) (polygon n) =
    ∑ i ∈ range (r n), (-1 : ℤ) ^ i * (count n (i + 1) : ℤ) ^ 2 := by
  simp only [polygon, List.cons_append, crossSum, zero_mul, sub_self, zero_add, cross_append_origin]
  have h := walked_area n 1 (r n) (by omega) (count_zero_after_cutoff (by omega))
  rw [count_first n] at h
  exact h.trans (sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i])

private noncomputable def quotient (n k : ℕ) : ℝ := (n : ℝ) / k - ((k : ℝ) - 1) / 2

/-- The possible starts are exactly the positive integers up to this quotient. -/
private theorem count_bounds (n k : ℕ) (hk : 0 < k)
    (ht : ((k : ℝ) - 1) * (k : ℝ) ≤ 2 * (n : ℝ)) :
    (count n k : ℝ) ≤ quotient n k ∧ quotient n k < (count n k : ℝ) + 1 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have castTotal (a : ℕ) : 2 * (total a k : ℝ) + k = 2 * (a : ℝ) * k + (k : ℝ) * k := by
    exact_mod_cast twice_total a k
  constructor
  · simp only [quotient, le_sub_iff_add_le, le_div_iff₀ hkr]
    by_cases hc : count n k = 0
    · simp only [hc, Nat.cast_zero, zero_add]
      linarith only [ht]
    · have h := (le_count_iff n k (count n k) hk (by omega)).mp le_rfl
      have hr : (total (count n k) k : ℝ) ≤ n := by exact_mod_cast h
      nlinarith only [hr, castTotal (count n k)]
  · simp only [quotient, sub_lt_iff_lt_add, div_lt_iff₀ hkr]
    have h : n < total (count n k + 1) k := by
      have := le_count_iff n k (count n k + 1) hk (by omega)
      omega
    have hr : (n : ℝ) < total (count n k + 1) k := by exact_mod_cast h
    have he := castTotal (count n k + 1)
    push_cast at he
    nlinarith only [hr, he]

private theorem quotient_diff (n k : ℕ) (hk : 0 < k) :
    quotient n k - quotient n (k + 1) = (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / 2 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [quotient, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem segment_bounds (n k : ℕ) (hk : 0 < k) (hn : k * (k + 1) ≤ 2 * n) :
    (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / 2 < (f n k : ℝ) ∧
      (f n k : ℝ) < (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) + 3 / 2 := by
  have hnr : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ := count_bounds n k hk (by nlinarith only [hnr, hkr])
  have h₂ := count_bounds n (k + 1) (by omega) (by push_cast; linarith only [hnr])
  have hf : (f n k : ℝ) = (count n k : ℝ) - count n (k + 1) :=
    Nat.cast_sub (count_decreasing n k hk)
  have hd := quotient_diff n k hk
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hf, hd]

private theorem short_segment (n k : ℕ) (hk : 0 < k) (hcut : k ≤ r n) (hn : n ≤ k * (k + 1)) :
    f n k = 1 ∨ f n k = 2 := by
  have hp := (le_cutoff n k hk).mp hcut
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hnr : (n : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hn
  have hpr : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast hp
  have hb₁ : (1 : ℝ) / 2 ≤ (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [le_div_iff₀ hd]
    linarith
  have hb₂ : (n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 := (div_le_one hd).mpr hnr
  obtain ⟨hl, hu⟩ := segment_bounds n k hk hp
  have hf₁ : 0 < f n k := by exact_mod_cast (show (0 : ℝ) < f n k by linarith)
  have hf₂ : f n k < 3 := by exact_mod_cast (show (f n k : ℝ) < 3 by linarith)
  omega

private theorem scaled_segment_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) / n) atTop (𝓝 (1 / ((k : ℝ) * ((k : ℝ) + 1)))) := by
  let c : ℝ := 1 / ((k : ℝ) * ((k : ℝ) + 1))
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => c - (1/2 : ℝ) / n) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (hn.const_div_atTop (1/2))
  have hup : Tendsto (fun n : ℕ => c + (3/2 : ℝ) / n) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hn.const_div_atTop (3/2))
  have he : ∀ᶠ n : ℕ in atTop, k * (k + 1) ≤ n := eventually_ge_atTop _
  refine hlo.squeeze' hup ?_ ?_
  · filter_upwards [he] with n hh
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := Nat.mul_pos hk (show 0 < k + 1 by omega); omega)
    rw [le_div_iff₀ hpos]
    have hh' := (segment_bounds n k hk (by omega)).1.le
    dsimp [c]
    rwa [sub_mul, div_mul_cancel₀ _ hpos.ne', one_div_mul_eq_div]
  · filter_upwards [he] with n hh
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := Nat.mul_pos hk (show 0 < k + 1 by omega); omega)
    rw [div_le_iff₀ hpos]
    have hh' := (segment_bounds n k hk (by omega)).2.le
    dsimp [c]
    rwa [add_mul, div_mul_cancel₀ _ hpos.ne', one_div_mul_eq_div]

private theorem segment_ratio (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (f n (k + 1) : ℝ) / f n k) atTop (𝓝 ((k : ℝ) / (k + 2))) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≠ 0 := by positivity
  have h := (scaled_segment_limit (k + 1) (by omega)).div (scaled_segment_limit k hk) hc
  have he : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have ht : (1 : ℝ) / ((↑(k + 1) : ℝ) * ((↑(k + 1) : ℝ) + 1)) /
      ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) = (k : ℝ) / (k + 2) := by
    push_cast
    field_simp
    ring
  rw [ht] at h
  refine h.congr' ?_
  filter_upwards [he] with n hn
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact div_div_div_cancel_right₀ hnr _ _

private theorem total_strictMono (k : ℕ) (hk : 0 < k) : StrictMono (fun a => total a k) := by
  intro a b hab
  change total a k < total b k
  have hlt : 2 * a * k < 2 * b * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
  have ha := twice_total a k
  have hb := twice_total b k
  omega

private theorem count_mono {n m k : ℕ} (hk : 0 < k) (h : n ≤ m) : count n k ≤ count m k := by
  by_contra! hh
  have ha : 0 < count n k := by omega
  exact (not_le_of_gt hh) ((le_count_iff m k (count n k) hk ha).mpr
    (((le_count_iff n k (count n k) hk ha).mp le_rfl).trans h))

private theorem start_of_total {a k m : ℕ} (ha : 0 < a) (hk : 0 < k) (h : total a k = m) :
    count m k = a := by
  apply le_antisymm _ ((le_count_iff m k a hk ha).mpr h.le)
  by_contra! hgt
  have hnext := (le_count_iff m k (a + 1) hk (by omega)).mp hgt
  exact (not_lt_of_ge hnext) (h ▸ total_strictMono k hk (show a < a + 1 by omega))

private def arrives (m k : ℕ) : Prop := 0 < count m k ∧ total (count m k) k = m

private instance (m k : ℕ) : Decidable (arrives m k) := by
  unfold arrives
  infer_instance

private theorem square_increment (n k : ℕ) (hk : 0 < k) :
    (count (n + 1) k : ℤ) ^ 2 - (count n k : ℤ) ^ 2 =
      if arrives (n + 1) k then 2 * (count (n + 1) k : ℤ) - 1 else 0 := by
  have hmono := count_mono (n := n) (m := n + 1) hk (by omega)
  by_cases h : arrives (n + 1) k
  · rw [if_pos h]
    obtain ⟨hp, htotal⟩ := h
    have hlt : count n k < count (n + 1) k := by
      by_contra! hn
      have := (le_count_iff n k (count (n + 1) k) hk hp).mp hn
      omega
    have hge : count (n + 1) k - 1 ≤ count n k := by
      by_cases ha : count (n + 1) k - 1 = 0
      · simp [ha]
      · have hlt' := total_strictMono k hk (show count (n + 1) k - 1 < count (n + 1) k by omega)
        change total (count (n + 1) k - 1) k < total (count (n + 1) k) k at hlt'
        exact (le_count_iff n k _ hk (by omega)).mpr (by omega)
    have heq : (count (n + 1) k : ℤ) = (count n k : ℤ) + 1 := by omega
    rw [heq]
    ring
  · rw [if_neg h]
    have heq : count (n + 1) k = count n k := by
      apply le_antisymm _ hmono
      by_contra! hlt
      have hp : 0 < count (n + 1) k := by omega
      have hnew := (le_count_iff (n + 1) k (count (n + 1) k) hk hp).mp le_rfl
      have hold : n < total (count (n + 1) k) k := by
        by_contra! hle
        exact (not_le_of_gt hlt) ((le_count_iff n k _ hk hp).mpr hle)
      exact h ⟨hp, by omega⟩
    simp [heq]

private theorem r_le (n : ℕ) : r n ≤ n := by
  by_contra! h
  have hp : 0 < r n := by omega
  have hcut := (le_cutoff n (r n) hp).mp le_rfl
  have hmul : r n * 2 ≤ r n * (r n + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem twice_total_factors (a k : ℕ) (ha : 0 < a) :
    k * (2 * a + k - 1) = 2 * total a k := by
  have heq : 2 * a + k - 1 + 1 = 2 * a + k := by omega
  have h := congrArg (k * ·) heq
  simp only [Nat.mul_add, Nat.mul_one] at h
  nlinarith only [twice_total a k, h]

private theorem factor_arrives {m k l : ℕ} (hk : 0 < k) (hlt : k < l)
    (hpar : k % 2 ≠ l % 2) (hp : k * l = 2 * m) :
    arrives m k ∧ 2 * count m k + k = l + 1 := by
  let a := (l + 1 - k) / 2
  have heq : 2 * a + k = l + 1 := by dsimp [a]; omega
  have ha : 0 < a := by omega
  have htotal : total a k = m := by
    have h := twice_total_factors a k ha
    rw [heq, Nat.add_sub_cancel] at h
    omega
  simp only [arrives, start_of_total ha hk htotal]
  exact ⟨⟨ha, htotal⟩, heq⟩

/-- Divisors are paired by the usual complementary divisor involution. -/
private theorem divisor_split {m d : ℕ} (h : d ∈ m.divisors) :
    0 < d ∧ 0 < m / d ∧ d * (m / d) = m := by
  have hm := Nat.mem_divisors.mp h
  have he := Nat.div_mul_cancel hm.1
  refine ⟨Nat.pos_of_mem_divisors h, ?_, by simpa [Nat.mul_comm] using he⟩
  by_contra! hz
  have hz' : m / d = 0 := Nat.le_antisymm hz (Nat.zero_le _)
  simp only [hz', zero_mul] at he
  exact hm.2 he.symm

private theorem partner_mem {m d : ℕ} (h : d ∈ m.divisors) : m / d ∈ m.divisors := by
  have hs := (divisor_split h).2.2
  exact Nat.mem_divisors.mpr ⟨⟨d, by simpa [Nat.mul_comm] using hs.symm⟩,
    (Nat.mem_divisors.mp h).2⟩

private theorem partner_inv {m d : ℕ} (h : d ∈ m.divisors) : m / (m / d) = d :=
  Nat.div_eq_of_eq_mul_left (divisor_split h).2.1 (divisor_split h).2.2.symm

private theorem double_dvd {m d : ℕ} (h : d ∈ m.divisors) : 2 * d ∣ m ↔ 2 ∣ m / d := by
  have ⟨hd, _, hsplit⟩ := divisor_split h
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, Nat.div_eq_of_eq_mul_right hd ?_⟩
    rw [ha]
    ring
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    calc
      m = d * (m / d) := hsplit.symm
      _ = 2 * d * a := by rw [ha]; ring

private def oddDivisors (m : ℕ) : Finset ℕ := m.divisors.filter (fun d => d % 2 = 1)

/-- For an odd divisor d, its signed contribution to the area increment is 2(m/d)-d. -/
private theorem divisor_weights (m : ℕ) :
    (∑ d ∈ oddDivisors m, ((2 : ℤ) * (m / d : ℕ) - d)) = ∑ d ∈ m.divisors, (d : ℤ) := by
  classical
  have hswap : (∑ d ∈ oddDivisors m, (↑(m / d) : ℤ)) =
      ∑ d ∈ m.divisors.filter (fun d => ¬ 2 * d ∣ m), (d : ℤ) := by
    refine sum_nbij' (fun d => m / d) (fun d => m / d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      obtain ⟨hd, ho⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨partner_mem hd, ?_⟩
      rw [double_dvd (partner_mem hd), partner_inv hd, Nat.dvd_iff_mod_eq_zero, ho]
      decide
    · intro d hd
      obtain ⟨hd, hn⟩ := mem_filter.mp hd
      rw [double_dvd hd, Nat.dvd_iff_mod_eq_zero] at hn
      exact mem_filter.mpr ⟨partner_mem hd, by omega⟩
    · intro d hd
      exact partner_inv (mem_filter.mp hd).1
    · intro d hd
      exact partner_inv (mem_filter.mp hd).1
  have hdouble : (∑ a ∈ m.divisors.filter (fun d => 2 * d ∣ m), (2 : ℤ) * a) =
      ∑ d ∈ m.divisors.filter (fun d => ¬ d % 2 = 1), (d : ℤ) := by
    refine sum_nbij' (fun a => 2 * a) (fun d => d / 2) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hd, hdiv⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, (Nat.mem_divisors.mp hd).2⟩, by omega⟩
    · intro d hd
      obtain ⟨hd, he⟩ := mem_filter.mp hd
      obtain ⟨hdiv, hm⟩ := Nat.mem_divisors.mp hd
      have heq : 2 * (d / 2) = d := by omega
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans ⟨2, by omega⟩ hdiv, hm⟩, by rwa [heq]⟩
    · intro a _
      omega
    · intro d hd
      have he := (mem_filter.mp hd).2
      omega
    · intro a _
      push_cast
      rfl
  have hsplit := sum_filter_add_sum_filter_not m.divisors (fun d => 2 * d ∣ m) (fun d => (d : ℤ))
  have hpar := sum_filter_add_sum_filter_not m.divisors (fun d => d % 2 = 1) (fun d => (d : ℤ))
  rw [sum_sub_distrib, ← mul_sum, hswap]
  rw [← mul_sum] at hdouble
  change (∑ d ∈ oddDivisors m, (d : ℤ)) + _ = _ at hpar
  linarith only [hsplit, hpar, hdouble]

private def lengthFor (m d : ℕ) : ℕ := min d (2 * (m / d))
private def oddFor (m k : ℕ) : ℕ := if k % 2 = 1 then k else 2 * count m k + k - 1
private def weight (m k : ℕ) : ℤ := (-1) ^ (k - 1) * (2 * (count m k : ℤ) - 1)

/-- The odd divisor and twice its partner give the two factors of 2m. The
smaller factor is the partition length. -/
private theorem length_for_odd {m d : ℕ} (hd : d ∈ oddDivisors m) :
    0 < lengthFor m d ∧ arrives m (lengthFor m d) ∧ oddFor m (lengthFor m d) = d ∧
      weight m (lengthFor m d) = (2 : ℤ) * (m / d : ℕ) - d := by
  obtain ⟨hd, ho⟩ := mem_filter.mp hd
  obtain ⟨hp, hq, hsplit⟩ := divisor_split hd
  let e := 2 * (m / d)
  have he : 0 < e := by dsimp [e]; omega
  have heven : e % 2 = 0 := by simp [e]
  have heCast : (e : ℤ) = (2 : ℤ) * (m / d : ℕ) := Nat.cast_mul 2 _
  have hprod : d * e = 2 * m := by
    dsimp [e]
    rw [Nat.mul_left_comm, hsplit]
  by_cases h : d < e
  · rw [show lengthFor m d = d from min_eq_left h.le]
    obtain ⟨ha, hv⟩ := factor_arrives hp h (by omega) hprod
    refine ⟨hp, ha, by simp [oddFor, ho], ?_⟩
    have hs : Even (d - 1) := Nat.even_iff.mpr (by omega)
    have hvr : 2 * (count m d : ℤ) + (d : ℤ) = (e : ℤ) + 1 := by exact_mod_cast hv
    simp only [weight, hs.neg_one_pow, one_mul]
    rw [heCast] at hvr
    linarith only [hvr]
  · have hlt : e < d := by omega
    rw [show lengthFor m d = e from min_eq_right hlt.le]
    obtain ⟨ha, hv⟩ := factor_arrives he hlt (by omega) (by rwa [Nat.mul_comm e])
    refine ⟨he, ha, by simp [oddFor, heven, hv], ?_⟩
    have hs : Odd (e - 1) := Nat.odd_iff.mpr (by omega)
    have hvr : 2 * (count m e : ℤ) + (e : ℤ) = (d : ℤ) + 1 := by exact_mod_cast hv
    simp only [weight, hs.neg_one_pow, neg_one_mul]
    rw [heCast] at hvr
    linarith only [hvr]

private theorem odd_for_length {m k : ℕ} (hm : m ≠ 0) (hk : 0 < k) (ha : arrives m k) :
    oddFor m k ∈ oddDivisors m ∧ lengthFor m (oddFor m k) = k := by
  obtain ⟨ha, htotal⟩ := ha
  let l := 2 * count m k + k - 1
  have hl : k < l := by dsimp [l]; omega
  have hpar : k % 2 ≠ l % 2 := by dsimp [l]; omega
  have hprod : k * l = 2 * m := (twice_total_factors _ k ha).trans (by rw [htotal])
  by_cases ho : k % 2 = 1
  · have he : 2 * (l / 2) = l := by omega
    have hdiv : m = k * (l / 2) := by
      have h := congrArg (k * ·) he
      rw [Nat.mul_left_comm k 2, hprod] at h
      omega
    have hq : m / k = l / 2 := Nat.div_eq_of_eq_mul_right hk hdiv
    simp only [oddFor, if_pos ho]
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨l / 2, hdiv⟩, hm⟩, ho⟩,
      by rw [lengthFor, hq, he, min_eq_left hl.le]⟩
  · have he : 2 * (k / 2) = k := by omega
    have hdiv : m = l * (k / 2) := by
      have h := congrArg (l * ·) he
      rw [Nat.mul_left_comm l 2, Nat.mul_comm l k, hprod] at h
      omega
    have hq : m / l = k / 2 := Nat.div_eq_of_eq_mul_right (by omega) hdiv
    change (if k % 2 = 1 then k else l) ∈ oddDivisors m ∧
      lengthFor m (if k % 2 = 1 then k else l) = k
    simp only [if_neg ho]
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨k / 2, hdiv⟩, hm⟩, by omega⟩,
      by rw [lengthFor, hq, he, min_eq_right hl.le]⟩

private theorem arriving_weight (m N : ℕ) (hm : m ≠ 0) (hN : m ≤ N) :
    (∑ k ∈ (Icc 1 N).filter (arrives m), weight m k) = ∑ d ∈ m.divisors, (d : ℤ) := by
  rw [← divisor_weights]
  symm
  refine sum_nbij' (lengthFor m) (oddFor m) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hp, ha, _, _⟩ := length_for_odd hd
    have hle := (count_pos_iff m (lengthFor m d) hp).mp ha.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hle.trans ((r_le m).trans hN)⟩, ha⟩
  · intro k hk
    obtain ⟨hk, ha⟩ := mem_filter.mp hk
    exact (odd_for_length hm (mem_Icc.mp hk).1 ha).1
  · intro d hd
    exact (length_for_odd hd).2.2.1
  · intro k hk
    obtain ⟨hk, ha⟩ := mem_filter.mp hk
    exact (odd_for_length hm (mem_Icc.mp hk).1 ha).2
  · intro d hd
    exact (length_for_odd hd).2.2.2.symm

private def squareSum (N n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 N, (-1 : ℤ) ^ (k - 1) * (count n k : ℤ) ^ 2

private theorem squareSum_step (N n : ℕ) (hN : n + 1 ≤ N) :
    squareSum N (n + 1) - squareSum N n = ∑ d ∈ (n + 1).divisors, (d : ℤ) := by
  rw [← arriving_weight (n + 1) N (by omega) hN, sum_filter]
  unfold squareSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  rw [← mul_sub, square_increment n k (mem_Icc.mp hk).1]
  by_cases ha : arrives (n + 1) k <;> simp [ha, weight]

private theorem squareSum_eq {N n : ℕ} (hn : n ≤ N) :
    squareSum N n = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, (d : ℤ) := by
  induction n with
  | zero =>
      simp only [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_empty, squareSum]
      apply sum_eq_zero
      intro k hk
      have hp := (mem_Icc.mp hk).1
      have hz : r 0 = 0 := by decide
      have h := count_zero_after_cutoff (n := 0) (k := k) (by omega)
      simp [h]
  | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]
      have h := squareSum_step N n hn
      rw [ih (by omega)] at h
      linarith only [h]

private theorem squareSum_cutoff (n : ℕ) : squareSum n n =
    ∑ i ∈ range (r n), (-1 : ℤ) ^ i * (count n (i + 1) : ℤ) ^ 2 := by
  have hsubset : Icc 1 (r n) ⊆ Icc 1 n := by
    intro k hk
    have hh := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨hh.1, hh.2.trans (r_le n)⟩
  have hs : squareSum (r n) n = squareSum n n := by
    unfold squareSum
    apply sum_subset hsubset
    intro k hk hn
    have hp := mem_Icc.mp hk
    have hlt : r n < k := by
      by_contra! h
      exact hn (mem_Icc.mpr ⟨hp.1, h⟩)
    simp [count_zero_after_cutoff hlt]
  rw [← hs, squareSum, show Icc 1 (r n) = Ico 1 (r n + 1) by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem area (n : ℕ) : |crossSum (0, 0) (polygon n)| =
    ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, (d : ℤ) := by
  rw [polygon_area, ← squareSum_cutoff, squareSum_eq le_rfl, abs_of_nonneg]
  exact sum_nonneg (fun m _ => sum_nonneg (fun d _ => Int.natCast_nonneg d))

end OMA.Staircase

theorem OMA.solution : type_of% @OMA.S_oeis_a237591.main :=
  ⟨OMA.Staircase.area, OMA.Staircase.short_segment, OMA.Staircase.segment_ratio⟩
