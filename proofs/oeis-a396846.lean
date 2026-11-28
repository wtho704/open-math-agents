import OMAStatements.S_oeis_a396846
import Mathlib

open Finset

private def weight (n : ℕ) : ℤ := 4 * (n : ℤ) ^ 2 - 1

private def Recurrence (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
      ((a (n - 1) : ℚ) +
        ∑ k ∈ Icc 2 (n - 1),
          (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ))

private theorem weight_cast {n : ℕ} (hn : 1 ≤ n) :
    ((4 * n ^ 2 - 1 : ℕ) : ℚ) = (weight n : ℚ) := by
  have hpos : 0 < n := by omega
  have h : 0 < 4 * n ^ 2 := by positivity
  unfold weight
  push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * n ^ 2)]
  rfl

private theorem weight_pos {n : ℕ} (hn : 1 ≤ n) : 0 < weight n := by
  have h : (1 : ℤ) ≤ n := by exact_mod_cast hn
  unfold weight
  nlinarith

/-- If the earlier terms are divisible by their weights, the defining
recurrence has integer summands at the next index. -/
private theorem clear_denominators (a b : ℕ → ℤ) (hr : Recurrence a) {n : ℕ} (hn : 2 ≤ n)
    (hb : ∀ k ∈ Icc 2 (n - 1), a k = weight k * b k) :
    a n = weight n * (a (n - 1) + 4 * ∑ k ∈ Icc 2 (n - 1), (k : ℤ) * a (n - k) * b k) := by
  apply Rat.intCast_injective
  push_cast
  rw [hr n hn, weight_cast (by omega : 1 ≤ n)]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 1 ≤ k := by have := (mem_Icc.mp hk).1; omega
  have hw : (weight k : ℚ) ≠ 0 := by exact_mod_cast (weight_pos hk').ne'
  rw [hb k hk, weight_cast hk']
  push_cast
  field_simp

private theorem integral_recurrence (a : ℕ → ℤ) (hr : Recurrence a) :
    ∃ b : ℕ → ℤ, (∀ n, 2 ≤ n → a n = weight n * b n) ∧
      ∀ n, 2 ≤ n → b n = a (n - 1) + 4 * ∑ k ∈ Icc 2 (n - 1), (k : ℤ) * a (n - k) * b k := by
  let b := fun n : ℕ => a n / weight n
  have hFactor (n : ℕ) (hn : 2 ≤ n) : a n = weight n * b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h := clear_denominators a b hr hn (fun k hk =>
        ih k (by have := (mem_Icc.mp hk).2; omega) (mem_Icc.mp hk).1)
      have hb : b n = a (n - 1) + 4 * ∑ k ∈ Icc 2 (n - 1), (k : ℤ) * a (n - k) * b k := by
        change a n / weight n = _
        rw [h, Int.mul_ediv_cancel_left _ (weight_pos (by omega : 1 ≤ n)).ne']
      simpa only [hb] using h
  refine ⟨b, hFactor, fun n hn => ?_⟩
  exact mul_left_cancel₀ (weight_pos (by omega : 1 ≤ n)).ne'
    ((hFactor n hn).symm.trans (clear_denominators a b hr hn
      (fun k hk => hFactor k (mem_Icc.mp hk).1)))

private theorem sum_index_identity {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℤ) * (∑ k ∈ Icc 2 (n - 1), (k : ℤ)) = 2 * ((n : ℤ) * ((n : ℤ) - 1) - 2) := by
  have hset : Icc 2 (n - 1) = range n \ range 2 := by
    ext k
    simp only [mem_Icc, mem_sdiff, mem_range]
    omega
  have hsum := Finset.sum_sdiff (f := fun k : ℕ => (k : ℤ)) (range_mono hn)
  rw [← hset] at hsum
  have hsmall : (∑ k ∈ range 2, (k : ℤ)) = 1 := by decide
  rw [hsmall] at hsum
  have htotal := congrArg (fun x : ℕ => (x : ℤ)) (Finset.sum_range_id_mul_two n)
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at htotal
  linear_combination 4 * hsum + 2 * htotal

private def expectedResidue (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then 5 else 7

private theorem cycle_identity (n : ℕ) (hn : 2 ≤ n) :
    (4 * (n : ZMod 8) ^ 2 - 1) *
      ((expectedResidue (n - 1) : ZMod 8) + 2 * ((n : ZMod 8) * (n - 1) - 2)) =
      (expectedResidue n : ZMod 8) := by
  let r : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have hres : (n : ZMod 8) = (r.val : ZMod 8) := (ZMod.natCast_mod n 8).symm
  have hprev : expectedResidue (n - 1) = expectedResidue (r.val + 7) := by
    unfold expectedResidue
    have h : (n - 1) % 4 = (r.val + 7) % 4 := by dsimp [r]; omega
    rw [h]
  have hcurr : expectedResidue n = expectedResidue r.val := by
    unfold expectedResidue
    have h : n % 4 = r.val % 4 := by dsimp [r]; omega
    rw [h]
  have finite_cycle (r : Fin 8) :
      (4 * (r.val : ZMod 8) ^ 2 - 1) *
        ((expectedResidue (r.val + 7) : ZMod 8) + 2 * ((r.val : ZMod 8) * (r.val - 1) - 2)) =
        (expectedResidue r.val : ZMod 8) := by
    fin_cases r <;> decide
  rw [hprev, hcurr, hres]
  exact finite_cycle r

private theorem weight_odd (n : ℕ) : Odd (weight n) :=
  ⟨2 * (n : ℤ) ^ 2 - 1, by unfold weight; ring⟩

private theorem odd_cast_two {z : ℤ} (h : Odd z) : (z : ZMod 2) = 1 :=
  (ZMod.intCast_eq_intCast_iff' z 1 2).mpr (by simpa using Int.odd_iff.mp h)

theorem OMA.solution : type_of% @OMA.S_oeis_a396846.main := by
  intro a h1 hr n hn
  obtain ⟨b, hfactor, hbrec⟩ := integral_recurrence a hr
  have hb_odd {j : ℕ} (hj : 2 ≤ j) (ha : Odd (a (j - 1))) : Odd (b j) := by
    have ha' := Int.odd_iff.mp ha
    apply Int.odd_iff.mpr
    rw [hbrec j hj]
    omega
  have ha_odd (i : ℕ) (hi : 0 < i) : Odd (a i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hz : i = 0
      · subst i
        simpa only [h1] using (show Odd (1 : ℤ) by decide)
      have hi' : 2 ≤ i + 1 := by omega
      rw [hfactor (i + 1) hi']
      apply (weight_odd _).mul
      apply hb_odd hi'
      simpa only [Nat.add_sub_cancel] using ih (by omega)
  have correction (j : ℕ) (hj : 2 ≤ j) :
      ((4 * ∑ k ∈ Icc 2 (j - 1), (k : ℤ) * a (j - k) * b k : ℤ) : ZMod 8) =
        2 * ((j : ZMod 8) * ((j : ZMod 8) - 1) - 2) := by
    let T : ℤ := ∑ k ∈ Icc 2 (j - 1), (k : ℤ) * a (j - k) * b k
    let K : ℤ := ∑ k ∈ Icc 2 (j - 1), (k : ℤ)
    have hT : (T : ZMod 2) = (K : ZMod 2) := by
      dsimp [T, K]
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := mem_Icc.mp hk
      have ha := ha_odd (j - k) (by omega)
      have hb := hb_odd hk'.1 (ha_odd (k - 1) (by omega))
      simp only [odd_cast_two ha, odd_cast_two hb, mul_one]
    have hTK : T ≡ K [ZMOD 2] := (ZMod.intCast_eq_intCast_iff T K 2).mp hT
    have hFour : 4 * T ≡ 4 * K [ZMOD 8] := by
      unfold Int.ModEq at hTK ⊢
      omega
    calc
      _ = ((4 * K : ℤ) : ZMod 8) := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hFour
      _ = _ := by
        dsimp [K]
        rw [sum_index_identity hj]
        push_cast
        rfl
  have hcycle (j : ℕ) (hj : 1 ≤ j) : ((a j : ℤ) : ZMod 8) = (expectedResidue j : ZMod 8) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 0
      · subst j
        simp [h1, expectedResidue]
      have hj' : 2 ≤ j + 1 := by omega
      calc
        _ = ((weight (j + 1) : ℤ) : ZMod 8) *
            (((a j : ℤ) : ZMod 8) +
              ((4 * ∑ k ∈ Icc 2 (j + 1 - 1), (k : ℤ) * a (j + 1 - k) * b k : ℤ) : ZMod 8)) := by
          rw [hfactor (j + 1) hj', hbrec (j + 1) hj', Int.cast_mul, Int.cast_add, Nat.add_sub_cancel]
        _ = _ := by
          rw [correction (j + 1) hj', ih (by omega)]
          have hw : ((weight (j + 1) : ℤ) : ZMod 8) = 4 * ((j + 1 : ℕ) : ZMod 8) ^ 2 - 1 := by
            simp only [weight, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
              Int.cast_natCast, Int.cast_one]
          rw [hw]
          simpa only [Nat.add_sub_cancel] using cycle_identity (j + 1) hj'
  exact (ZMod.intCast_eq_intCast_iff (a n) (expectedResidue n) 8).mp (hcycle n hn)
