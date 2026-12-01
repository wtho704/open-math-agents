import FormalConjectures.OEIS.«231830»

/-!
# A sharper modular orbit bound for OEIS A231830

The square root of the state minus one evolves by the cubic `x ↦ x³+x`.
A conic parametrization bounds the number of colliding inputs from below.
Since a cubic has at most three inputs per value, the squared nonzero image
has at most a third as many elements as the field.
-/

namespace OMA.A231830CubicOrbit

open Finset

private def cubic {K : Type*} [Field K] (x : K) : K := x ^ 3 + x

private theorem quadratic_roots_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (b c : K) :
    (univ.filter (fun x : K => x ^ 2 + b * x + c = 0)).card ≤ 2 := by
  let S := univ.filter (fun x : K => x ^ 2 + b * x + c = 0)
  change S.card ≤ 2
  by_cases hs : S.Nonempty
  · obtain ⟨r, hr⟩ := hs
    have hr0 := (mem_filter.mp hr).2
    apply (card_le_card (s := S) (t := {r, -r - b}) ?_).trans card_le_two
    intro x hx
    have hx0 := (mem_filter.mp hx).2
    have hfac : (x - r) * (x + r + b) = 0 := by
      linear_combination hx0 - hr0
    rcases mul_eq_zero.mp hfac with h | h
    · simp [sub_eq_zero.mp h]
    · simp [show x = -r - b by linear_combination h]
  · simp [not_nonempty_iff_eq_empty.mp hs]

private theorem cubic_fiber_le_three {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (z : K) :
    (univ.filter (fun x : K => cubic x = z)).card ≤ 3 := by
  let S := univ.filter (fun x : K => cubic x = z)
  change S.card ≤ 3
  by_cases hs : S.Nonempty
  · obtain ⟨r, hr⟩ := hs
    have hr0 : r ^ 3 + r = z := (mem_filter.mp hr).2
    let Q := univ.filter (fun y : K => y ^ 2 + r * y + (r ^ 2 + 1) = 0)
    have hsub : S ⊆ insert r Q := by
      intro y hy
      have hy0 : y ^ 3 + y = z := (mem_filter.mp hy).2
      have hfac : (y - r) * (y ^ 2 + r * y + (r ^ 2 + 1)) = 0 := by
        linear_combination hy0 - hr0
      rcases mul_eq_zero.mp hfac with h | h
      · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hQ : Q.card ≤ 2 := quadratic_roots_le_two r (r ^ 2 + 1)
    exact (card_le_card hsub).trans ((card_insert_le r Q).trans (by omega))
  · simp [not_nonempty_iff_eq_empty.mp hs]

private theorem conic_card_lower {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {i : K} (hi : i ^ 2 = -1) :
    Fintype.card K ≤ (univ.filter (fun z : K × K =>
      z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = -1)).card + 1 := by
  let Q := fun t : K => t ^ 2 + t + 1
  let bad := univ.filter (fun t : K => Q t = 0)
  let A := (univ \ bad).erase (-2 : K)
  let u := fun t : K => -(i * (2 + t)) / Q t
  let point := fun t : K => (i + u t, t * u t)
  let C := univ.filter (fun z : K × K => z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = -1)
  have hi0 : i ≠ 0 := by
    intro h
    simp [h] at hi
  have hbad : bad.card ≤ 2 := by
    simpa [bad, Q] using quadratic_roots_le_two (1 : K) 1
  have hA : Fintype.card K ≤ A.card + 3 := by
    have hsub : bad ⊆ (univ : Finset K) := subset_univ _
    have hdiff := card_sdiff_of_subset hsub
    have herase : (univ \ bad).card ≤ A.card + 1 := by
      by_cases h : (-2 : K) ∈ univ \ bad
      · have h' := card_erase_of_mem h
        change A.card = _ at h'
        have := card_pos.mpr ⟨_, h⟩
        omega
      · simp [A, erase_eq_of_notMem h]
    have hle := card_le_card hsub
    rw [Finset.card_univ] at hdiff hle
    omega
  have hparams (t : K) (ht : t ∈ A) : Q t ≠ 0 ∧ u t ≠ 0 := by
    obtain ⟨hne, ht'⟩ := mem_erase.mp ht
    have hQ : Q t ≠ 0 := fun h => (mem_sdiff.mp ht').2
      (mem_filter.mpr ⟨mem_univ _, h⟩)
    refine ⟨hQ, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hi0 ?_)) hQ⟩
    intro h
    apply hne
    linear_combination h
  have hinj : Set.InjOn point A := by
    intro t ht s _ he
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    change i + u t = i + u s at hfst
    change t * u t = s * u s at hsnd
    have hEq : u t = u s := add_left_cancel hfst
    rw [← hEq] at hsnd
    exact mul_right_cancel₀ (hparams t ht).2 hsnd
  have hC (t : K) (ht : t ∈ A) : point t ∈ C := by
    have hz : u t * Q t = -(i * (2 + t)) :=
      (div_mul_cancel₀ _ (hparams t ht).1)
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (i + u t) ^ 2 + (i + u t) * (t * u t) + (t * u t) ^ 2 = -1
    dsimp only [Q] at hz
    linear_combination hi + u t * hz
  let B := A.image point
  have hBi (y : K) : (i, y) ∉ B := by
    intro h
    obtain ⟨t, ht, hp⟩ := mem_image.mp h
    have h' : i + u t = i := congrArg Prod.fst hp
    exact (hparams t ht).2 (add_left_cancel (h'.trans (add_zero i).symm))
  have h0 : (i, (0 : K)) ∈ C := by simp [C, hi]
  have hI : (i, -i) ∈ C := by
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    change i ^ 2 + i * (-i) + (-i) ^ 2 = -1
    linear_combination hi
  have hne : (i, (0 : K)) ≠ (i, -i) := by
    intro h
    exact hi0 (neg_eq_zero.mp (congrArg Prod.snd h).symm)
  have hLarge : A.card + 2 ≤ C.card := by
    have hsub : insert (i, (0 : K)) (insert (i, -i) B) ⊆ C := by
      rw [insert_subset_iff, insert_subset_iff]
      exact ⟨h0, hI, fun _ hc => by obtain ⟨t, ht, rfl⟩ := mem_image.mp hc; exact hC t ht⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne, hBi]), card_insert_of_notMem (hBi (-i)),
      show B.card = A.card from card_image_of_injOn hinj] at hcard
    omega
  change Fintype.card K ≤ C.card + 1
  omega

private theorem diagonal_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h3 : (3 : K) ≠ 0) :
    (univ.filter (fun z : K × K =>
      (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = -1) ∧ z.1 = z.2)).card ≤ 2 := by
  let C := univ.filter (fun z : K × K =>
      (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = -1) ∧ z.1 = z.2)
  let R := univ.filter (fun z : K => z ^ 2 + (0 : K) * z + 1 / 3 = 0)
  apply (card_le_card_of_injOn Prod.fst (s := C) (t := R) ?_ ?_).trans
    (quadratic_roots_le_two 0 (1 / 3))
  · intro z hz
    obtain ⟨he, heq⟩ := (mem_filter.mp hz).2
    have h : 3 * z.1 ^ 2 = -1 := by rw [← heq] at he; linear_combination he
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [zero_mul, add_zero]
    field_simp
    linear_combination h
  · intro a ha b hb heq
    have ha' := (mem_filter.mp ha).2.2
    have hb' := (mem_filter.mp hb).2.2
    exact Prod.ext heq (ha'.symm.trans (heq.trans hb'))

private theorem collision_card_lower {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {i : K} (hi : i ^ 2 = -1) (h3 : (3 : K) ≠ 0) :
    Fintype.card K ≤ (univ.filter (fun z : K × K =>
      cubic z.1 = cubic z.2 ∧ z.1 ≠ z.2)).card + 3 := by
  let C := univ.filter (fun z : K × K => z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 = -1)
  let D := univ.filter (fun z : K × K => cubic z.1 = cubic z.2 ∧ z.1 ≠ z.2)
  have he : C.filter (fun z => z.1 ≠ z.2) = D := by
    ext z
    have hfac : cubic z.1 - cubic z.2 =
        (z.1 - z.2) * (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 + 1) := by
      unfold cubic
      ring
    simp only [C, D, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨sub_eq_zero.mp ?_, hn⟩
      rw [hfac, h]
      simp
    · rintro ⟨h, hn⟩
      have h0 : (z.1 - z.2) * (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 + 1) = 0 :=
        hfac.symm.trans (sub_eq_zero.mpr h)
      refine ⟨?_, hn⟩
      linear_combination (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hn)
  have hd : (C.filter (fun z => ¬ z.1 ≠ z.2)).card ≤ 2 := by
    simpa [C, filter_filter] using diagonal_le_two (K := K) h3
  have hsplit := card_filter_add_card_filter_not (s := C) (fun z => z.1 ≠ z.2)
  rw [he] at hsplit
  have hC : Fintype.card K ≤ C.card + 1 := conic_card_lower hi
  change Fintype.card K ≤ D.card + 3
  omega

private theorem cubic_image_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {i : K} (hi : i ^ 2 = -1) (h3 : (3 : K) ≠ 0) :
    3 * ((univ : Finset K).image cubic).card ≤ 2 * Fintype.card K + 3 := by
  let S := (univ : Finset K).image cubic
  let fiber := fun y : K => univ.filter (fun x : K => cubic x = y)
  let D := univ.filter (fun z : K × K => cubic z.1 = cubic z.2 ∧ z.1 ≠ z.2)
  have hdisj : (↑S : Set K).PairwiseDisjoint (fun y => (fiber y).offDiag) := by
    intro y _ z _ hyz
    apply disjoint_left.mpr
    intro w hw hw'
    have hy := (mem_filter.mp (mem_offDiag.mp hw).1).2
    have hz := (mem_filter.mp (mem_offDiag.mp hw').1).2
    exact hyz (hy.symm.trans hz)
  have hsplit : S.biUnion (fun y => (fiber y).offDiag) = D := by
    ext w
    simp only [D, S, fiber, mem_biUnion, mem_image, mem_univ, true_and,
      mem_offDiag, mem_filter]
    constructor
    · rintro ⟨y, _, h₁, h₂, h₃⟩
      exact ⟨h₁.trans h₂.symm, h₃⟩
    · rintro ⟨h, hn⟩
      exact ⟨cubic w.1, ⟨w.1, rfl⟩, rfl, h.symm, hn⟩
  have h₁ : (∑ y ∈ S, (fiber y).card) = Fintype.card K := by
    simpa only [Finset.card_univ] using
      (card_eq_sum_card_image (cubic : K → K) (univ : Finset K)).symm
  have h₂ : (∑ y ∈ S, (fiber y).offDiag.card) = D.card := by
    rw [← card_biUnion hdisj, hsplit]
  have h₃ : D.card + 3 * S.card ≤ 3 * Fintype.card K := by
    rw [← h₂, show 3 * S.card = ∑ _y ∈ S, (3 : ℕ) by simp [Nat.mul_comm],
      ← sum_add_distrib, ← h₁, Finset.mul_sum]
    apply sum_le_sum
    intro y hy
    obtain ⟨z, _, hz⟩ := mem_image.mp hy
    have hp : 0 < (fiber y).card := card_pos.mpr
      ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    have hle : (fiber y).card ≤ 3 := cubic_fiber_le_three y
    rw [offDiag_card]
    interval_cases h : (fiber y).card <;> decide
  have hD : Fintype.card K ≤ D.card + 3 := collision_card_lower hi h3
  change 3 * S.card ≤ 2 * Fintype.card K + 3
  omega

private def nonzeroSquaredImage {K : Type*} [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  (((univ : Finset K).image cubic).erase 0).image (fun x => x ^ 2)

private theorem squared_image_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) :
    2 * (nonzeroSquaredImage (K := K)).card + 1 = ((univ : Finset K).image cubic).card := by
  let S := (univ : Finset K).image cubic
  let U := S.erase 0
  let P := nonzeroSquaredImage (K := K)
  have h0 : (0 : K) ∈ S := mem_image.mpr ⟨0, mem_univ _, by simp [cubic]⟩
  have hneg (u : K) (hu : u ∈ U) : -u ∈ U := by
    obtain ⟨hne, huS⟩ := mem_erase.mp hu
    obtain ⟨a, _, ha⟩ := mem_image.mp huS
    apply mem_erase.mpr
    refine ⟨neg_ne_zero.mpr hne, mem_image.mpr ⟨-a, mem_univ _, ?_⟩⟩
    rw [← ha]
    unfold cubic
    ring
  have hfiber (y : K) (hy : y ∈ P) : (U.filter (fun z => z ^ 2 = y)).card = 2 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    have hu0 := (mem_erase.mp hu).1
    have hne : u ≠ -u := by
      intro h
      have hu2 : 2 * u = 0 := by linear_combination h
      exact hu0 ((mul_eq_zero.mp hu2).resolve_left h2)
    have heq : U.filter (fun z => z ^ 2 = u ^ 2) = {u, -u} := by
      ext z
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        have hprod : (z - u) * (z + u) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hprod with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (by linear_combination h)
      · rintro (rfl | rfl)
        · exact ⟨hu, rfl⟩
        · exact ⟨hneg _ hu, by ring⟩
    rw [heq, card_pair hne]
  have hU : U.card = 2 * P.card := by
    calc
      _ = ∑ y ∈ P, (U.filter (fun z => z ^ 2 = y)).card :=
        card_eq_sum_card_image (fun z : K => z ^ 2) U
      _ = 2 * P.card := by
        rw [sum_congr rfl hfiber]
        simp [Nat.mul_comm]
  have hErase : U.card = S.card - 1 := card_erase_of_mem h0
  have hS : 0 < S.card := card_pos.mpr ⟨_, h0⟩
  change 2 * P.card + 1 = S.card
  omega

private theorem three_mul_card_squared_image_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {i : K} (hi : i ^ 2 = -1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    3 * (nonzeroSquaredImage (K := K)).card ≤ Fintype.card K := by
  have h := cubic_image_bound hi h3
  rw [← squared_image_card h2] at h
  omega

private theorem a_pos (n : ℕ) : 0 < OeisA231830.a n := by
  cases n with
  | zero => exact Nat.one_pos
  | succ n =>
    cases n with
    | zero => decide
    | succ n => exact Nat.zero_lt_succ _

private theorem recurrence_cast {K : Type*} [Field K] (n : ℕ) :
    (OeisA231830.a (n + 1) : K) = ((cubic^[n + 1]) (1 : K)) ^ 2 + 1 := by
  induction n with
  | zero => norm_num [OeisA231830.a_1, Function.iterate_succ_apply', cubic]
  | succ n ih =>
    have hpos : 1 ≤ OeisA231830.a (n + 1) := a_pos (n + 1)
    rw [show OeisA231830.a (n + 1 + 1) =
      (OeisA231830.a (n + 1) - 1) * OeisA231830.a (n + 1) ^ 2 + 1 from rfl]
    push_cast [Nat.cast_sub hpos]
    rw [Function.iterate_succ_apply', ih]
    unfold cubic
    ring

private theorem state_card_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {n : ℕ}
    (hhit : (OeisA231830.a (n + 1) : K) = 0) : 3 * (n + 1) ≤ Fintype.card K := by
  let u := fun k : ℕ => (cubic^[k + 1]) (1 : K)
  let state := fun k : ℕ => (u k) ^ 2
  let T := fun x : K => x * (x + 1) ^ 2
  have htarget : state n = -1 := by
    rw [recurrence_cast] at hhit
    exact eq_neg_of_add_eq_zero_left hhit
  have hstep (k : ℕ) : state (k + 1) = T (state k) := by
    change ((cubic^[k + 1 + 1]) (1 : K)) ^ 2 = _
    rw [Function.iterate_succ_apply']
    unfold T state u cubic
    ring
  have hshift (i j : ℕ) : state (i + j) = (T^[j]) (state i) := by
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, hstep, ih, Function.iterate_succ_apply']
  have hzero (j : ℕ) : (T^[j]) 0 = 0 := Function.iterate_fixed (by simp [T]) j
  have hnonzero {j : ℕ} (hj : j ≤ n) : state j ≠ 0 := by
    intro h
    have h' := hshift j (n - j)
    rw [Nat.add_sub_of_le hj, h, hzero, htarget] at h'
    exact neg_ne_zero.mpr one_ne_zero h'
  have hearly {j : ℕ} (hj : j < n) : state j ≠ -1 := by
    intro h
    apply hnonzero (show j + 1 ≤ n by omega)
    rw [hstep, h]
    simp [T]
  have hlt {j k : ℕ} (hjk : j < k) (hk : k ≤ n) : state j ≠ state k := by
    intro h
    have he := hshift j (n - k)
    rw [h, ← hshift k (n - k), Nat.add_sub_of_le hk, htarget] at he
    exact hearly (by omega) he
  have hinj : Set.InjOn state (range (n + 1)) := by
    intro j hj k hk he
    change j ∈ range (n + 1) at hj
    change k ∈ range (n + 1) at hk
    rw [mem_range] at hj hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hr
    · exact hlt hl (by omega) he
    · exact hlt hr (by omega) he.symm
  have hmaps : Set.MapsTo state (range (n + 1)) (nonzeroSquaredImage (K := K)) := by
    intro j hj
    change j ∈ range (n + 1) at hj
    have hnon : u j ≠ 0 := by
      intro h
      apply hnonzero (Nat.le_of_lt_succ (mem_range.mp hj))
      simp [state, h]
    refine mem_image.mpr ⟨u j, mem_erase.mpr ⟨hnon, ?_⟩, rfl⟩
    exact mem_image.mpr ⟨(cubic^[j]) (1 : K), mem_univ _, (Function.iterate_succ_apply' ..).symm⟩
  have hcard := card_le_card_of_injOn state hmaps hinj
  rw [card_range] at hcard
  exact (Nat.mul_le_mul_left 3 hcard).trans
    (three_mul_card_squared_image_le htarget h2 h3)

/-- Every prime at least five dividing a term bounds its index by one third
of the prime. The bound is uniform over the full sequence. -/
theorem prime_hit_index_bound {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ∣ OeisA231830.a n) : 3 * n ≤ p := by
  cases n with
  | zero => omega
  | succ n =>
    let : Fact p.Prime := ⟨hp⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
      exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hd)
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
      exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) hd)
    have h := state_card_bound h2 h3
      ((ZMod.natCast_eq_zero_iff (OeisA231830.a (n + 1)) p).mpr hd)
    simpa only [ZMod.card] using h

/-- A modular state for the term of A231830 with index `n+1`, minus one. -/
def modularState (m : ℕ) : ℕ → ℕ
  | 0 => 4 % m
  | n + 1 => (modularState m n * (modularState m n + 1) ^ 2) % m

private theorem index_modEq (m n : ℕ) :
    OeisA231830.a (n + 1) - 1 ≡ modularState m n [MOD m] := by
  induction n with
  | zero => exact (Nat.mod_modEq 4 m).symm
  | succ n ih =>
    have hpos : 1 ≤ OeisA231830.a (n + 1) := a_pos _
    have hc : OeisA231830.a (n + 1) ≡ modularState m n + 1 [MOD m] := by
      simpa only [Nat.sub_add_cancel hpos] using ih.add_right 1
    change (OeisA231830.a (n + 1) - 1) * OeisA231830.a (n + 1) ^ 2 + 1 - 1 ≡
      (_ * (_ + 1) ^ 2) % m [MOD m]
    rw [Nat.add_sub_cancel]
    exact (ih.mul (hc.pow 2)).trans (Nat.mod_modEq _ _).symm

/-- The reduced modular recurrence agrees exactly with the original sequence. -/
theorem recurrence_mod (m n : ℕ) :
    (OeisA231830.a (n + 1)) % m = (modularState m n + 1) % m := by
  simpa only [Nat.ModEq, Nat.sub_add_cancel (a_pos (n + 1))] using (index_modEq m n).add_right 1

private theorem small_prime_not_dvd (n : ℕ) :
    ¬ 2 ∣ OeisA231830.a n ∧ ¬ 3 ∣ OeisA231830.a n := by
  cases n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k =>
    constructor
    · intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ 2).mpr hd
      rw [recurrence_cast, Function.iterate_succ_apply'] at hz
      have h : ∀ z : ZMod 2, cubic z = 0 := by decide
      simp [h] at hz
    · intro hd
      have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr hd
      rw [recurrence_cast] at hz
      have ha : ∀ z : ZMod 3, z ≠ 0 → cubic z ≠ 0 := by decide
      have hb : ∀ z : ZMod 3, z ≠ 0 → z ^ 2 = 1 := by decide
      have hiter (j : ℕ) : (cubic^[j]) (1 : ZMod 3) ≠ 0 := by
        induction j with
        | zero => simp
        | succ j ih => rw [Function.iterate_succ_apply']; exact ha _ ih
      rw [hb _ (hiter _)] at hz
      exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hz

/-- The squarefreeness conjecture is equivalent to testing each prime
through index `⌊p/3⌋` in the modular recurrence. -/
theorem squarefree_iff_short_orbit_tests :
    (∀ n, Squarefree (OeisA231830.a n)) ↔
      ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ, 3 * (n + 1) ≤ p →
        (modularState (p ^ 2) n + 1) % p ^ 2 ≠ 0 := by
  constructor
  · intro hs p hp _ n _ hz
    have h := (recurrence_mod (p ^ 2) n).trans hz
    exact (Nat.squarefree_iff_prime_squarefree.mp (hs (n + 1)) p hp)
      (by simpa only [pow_two] using Nat.dvd_of_mod_eq_zero h)
  · intro ht n
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hd' : p ∣ OeisA231830.a n := (dvd_mul_right p p).trans hd
    have hp5 : 5 ≤ p := by
      by_contra! h
      have hP := hp.two_le
      interval_cases p
      · exact (small_prime_not_dvd n).1 hd'
      · exact (small_prime_not_dvd n).2 hd'
      · norm_num at hp
    cases n with
    | zero => exact hp.not_dvd_one hd'
    | succ n =>
      have hn := prime_hit_index_bound hp hp5 hd'
      apply ht p hp hp5 n hn
      rw [← recurrence_mod]
      exact Nat.mod_eq_zero_of_dvd (by simpa only [pow_two] using hd)

/-- A prime dividing a positive-index term is 1 modulo 4. -/
theorem prime_congruence {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ∣ OeisA231830.a (n + 1)) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  rw [recurrence_cast] at h
  have hSq : ((cubic^[n + 1]) (1 : ZMod p)) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h
  have hodd := hp.odd_of_ne_two (by omega)
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one hSq
  obtain ⟨t, ht⟩ := hodd
  omega

private def checkStates (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, x => decide ((x + 1) % m ≠ 0) &&
      checkStates m fuel ((x * (x + 1) ^ 2) % m)

private theorem checkStates_sound {m fuel start n : ℕ}
    (h : checkStates m fuel (modularState m start) = true) (hn : n < fuel) :
    (modularState m (start + n) + 1) % m ≠ 0 := by
  induction fuel generalizing start n with
  | zero => omega
  | succ fuel ih =>
    simp only [checkStates, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => simpa only [Nat.add_zero] using h.1
    | succ n =>
      have he : start + (n + 1) = start + 1 + n := by omega
      rw [he]
      exact ih h.2 (by omega)

private def smallDivisorTest (p : ℕ) : Bool :=
  (List.range' 2 43).any (fun q => decide (q ∣ p))

private def bandCheck (p : ℕ) : Bool :=
  if p % 4 = 1 then
    smallDivisorTest p ||
      checkStates (p ^ 2) (p / 3) (modularState (p ^ 2) 0)
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem band_certificate (block : Fin 20) :
    ∀ offset : Fin 50, bandCheck (1001 + block.val * 50 + offset.val) = true := by
  fin_cases block <;> decide +kernel

private theorem no_smallDivisor_of_prime {p : ℕ} (hp : p.Prime) (h : 1000 < p) :
    smallDivisorTest p = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨q, hq, hd⟩ := List.any_eq_true.mp ht
  have hq' := List.mem_range'_1.mp hq
  have hqd : q ∣ p := decide_eq_true_eq.mp hd
  rcases (Nat.dvd_prime hp).mp hqd with he | he <;> omega

/-- New finite coverage above the original cutoff of one thousand. -/
theorem no_square_divisor_in_band {p n : ℕ} (hp : p.Prime)
    (hlo : 1000 < p) (hhi : p ≤ 2000) : ¬ p ^ 2 ∣ OeisA231830.a n := by
  intro hd
  have hpd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  cases n with
  | zero => exact hp.not_dvd_one hpd
  | succ n =>
    have hmod := prime_congruence hp (by omega) hpd
    obtain ⟨b, j, he⟩ :
        ∃ b : Fin 20, ∃ j : Fin 50, p = 1001 + b.val * 50 + j.val := by
      refine ⟨⟨(p - 1001) / 50, by omega⟩, ⟨(p - 1001) % 50, by omega⟩, ?_⟩
      change p = 1001 + ((p - 1001) / 50) * 50 + ((p - 1001) % 50)
      omega
    have hc := band_certificate b j
    rw [← he] at hc
    unfold bandCheck at hc
    rw [if_pos hmod, no_smallDivisor_of_prime hp hlo, Bool.false_or] at hc
    have hcut := prime_hit_index_bound hp (by omega) hpd
    have hn : n < p / 3 := by omega
    have hcheck := checkStates_sound hc hn
    rw [Nat.zero_add, ← recurrence_mod] at hcheck
    exact hcheck (Nat.mod_eq_zero_of_dvd hd)

end OMA.A231830CubicOrbit

