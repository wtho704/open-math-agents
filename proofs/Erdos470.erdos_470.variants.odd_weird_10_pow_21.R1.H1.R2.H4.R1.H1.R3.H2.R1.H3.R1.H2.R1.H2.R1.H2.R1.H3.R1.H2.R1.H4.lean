import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff706027cbcaec8ab28a3e32f6866d4ce365e914/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H3.lean
/- The interval merging, subset sums and prime-power lifting below are from
   adammcarter's proof for 1151 and 1187. The present seed is 40787955.
   The prime gaps force each unfixed exponent to be one. The
   excess is divisible by six. Its smallest positive possibility
   is represented by 1 and 5. All larger ones lie in an interval
   of subset sums of proper divisors. -/
namespace FivePrimes


private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega




private def larger : List ℕ :=
  [13595985, 8157591, 4531995, 3137535, 2719197, 1510665, 1045845, 906399, 668655, 627507,
   503555, 348615, 321165, 302133, 222885, 209169, 133731, 116205, 107055, 100711,
   74295, 69723, 64233, 51435, 44577, 38735, 35685, 24765, 24705, 23241,
   21411, 17145, 14859, 11895, 10287, 8255, 8235, 7747, 7137, 5715,
   5265, 4953, 4941, 3965, 3429, 2745, 2379, 1905, 1755, 1651,
   1647, 1143, 1053, 915, 793, 635, 585, 549, 405, 381,
   351, 305, 195, 183, 135, 127, 117, 81, 65, 61,
   45, 39]

private def small : List ℕ := [27, 15, 13, 9, 5, 3, 1]

private def fits : ℕ → ℕ → List ℕ → Bool
  | m, s, [] => decide (27 < m ∧ s = 73)
  | m, s, x::xs =>
    decide (x < m ∧ 24+x ≤ (s-x)+1) && fits x (s-x) xs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma grow (m : ℕ) (l : List ℕ) (hf : fits m (l ++ small).sum l = true) :
    (∀ x ∈ l ++ small, x < m) ∧ (l ++ small).Nodup ∧
    ∀ t, 12 ≤ t → t ≤ (l ++ small).sum - 12 →
      ∃ T ⊆ (l ++ small).toFinset, ∑ d ∈ T, d = t := by
  induction l generalizing m with
  | nil =>
    have hm : 27 < m := (of_decide_eq_true hf).1
    have hnd : small.Nodup := by decide
    refine ⟨?_, hnd, ?_⟩
    · intro x hx
      have hs : ∀ x ∈ small, x ≤ 27 := by decide
      exact (hs x hx).trans_lt hm
    · have hw : (subsetSumIvs small).any (fun iv =>
          decide (iv.1 ≤ 12) && decide (small.sum - 12 ≤ iv.2)) = true := by decide +kernel
      obtain ⟨iv, hiv, he⟩ := List.any_eq_true.mp hw
      rw [Bool.and_eq_true] at he
      intro t hl hu
      exact validIvs_subsetSumIvs small hnd iv hiv t
        (le_trans (of_decide_eq_true he.1) hl) (le_trans hu (of_decide_eq_true he.2))
  | cons x xs ih =>
    simp only [List.cons_append, List.sum_cons, fits, Nat.add_sub_cancel_left, Bool.and_eq_true,
      decide_eq_true_eq] at hf
    obtain ⟨⟨hxm,hstep⟩,hf⟩ := hf
    obtain ⟨ht, hnd, hc⟩ := ih _ hf
    have hnon : x ∉ xs ++ small := fun h => (lt_irrefl _) (ht x h)
    refine ⟨?_, List.nodup_cons.mpr ⟨hnon, hnd⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hxm
      · exact (ht y hy).trans hxm
    · intro t hl hu
      simp only [List.cons_append, List.sum_cons] at hu
      rw [List.cons_append, List.toFinset_cons]
      by_cases h : t ≤ (xs ++ small).sum - 12
      · obtain ⟨T,hT,he⟩ := hc t hl h
        exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x _), he⟩
      · obtain ⟨T,hT,he⟩ := hc (t-x) (by omega) (by omega)
        have hn : x ∉ T := fun hx => hnon (List.mem_toFinset.mp (hT hx))
        refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
        rw [Finset.sum_insert hn, he]
        omega

private def seed := larger ++ small

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma seed_certificate :
    seed.all (fun d => decide (40787955 % d = 0)) = true ∧
    seed.sum = 39873549 ∧ fits 40787955 seed.sum larger = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma initial :
    ∃ A : Finset ℕ, (∀ d ∈ A, d ∣ 40787955 ∧ d < 40787955) ∧
      ∑ d ∈ A, d = 39873549 ∧
      ∀ t, 12 ≤ t → t ≤ 39873549 - 12 → ∃ T ⊆ A, ∑ d ∈ T, d = t := by
  obtain ⟨hd, hs, hc⟩ := seed_certificate
  obtain ⟨hlt, hnd, hcov⟩ := grow 40787955 larger hc
  refine ⟨seed.toFinset, ?_, ?_, ?_⟩
  · intro d hm
    have hd' := List.mem_toFinset.mp hm
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.all_eq_true.mp hd d hd')), hlt d hd'⟩
  · rw [List.sum_toFinset _ (show seed.Nodup from hnd)]
    simpa using hs
  · rw [← hs]
    exact hcov

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma extend {m p S : ℕ} {A : Finset ℕ}
    (hA : ∀ d ∈ A, d ∣ m ∧ d < m) (hS : ∑ d ∈ A, d = S)
    (hc : ∀ t, 12 ≤ t → t ≤ S - 12 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hp : p.Prime) (hnd : ¬p ∣ m) (hstep : 2 * 12 + p * 12 ≤ S + 1) :
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ m*p ∧ d < m*p) ∧
      ∑ d ∈ B, d = S * (p+1) ∧
      ∀ t, 12 ≤ t → t ≤ S * (p+1) - 12 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  subst S
  obtain ⟨B, hd, hs, ht⟩ := cover_mul_prime_pow_sym (by decide : 0 < 12) hp.two_le
    (fun d hd h => hnd (dvd_trans h (hA d hd).1)) hstep hc 1
  rw [show sigmaPE p 1 = p + 1 by simp [sigmaPE, add_comm]] at hs ht
  refine ⟨B, ?_, hs, ht⟩
  intro d h
  obtain ⟨x, hx, j, hj, rfl⟩ := hd d h
  obtain ⟨hxd, hxl⟩ := hA x hx
  have hjd : p^j ∣ p := by simpa using Nat.pow_dvd_pow p hj
  exact ⟨mul_dvd_mul hxd hjd, lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hxl (pow_pos hp.pos j))
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp.pos hjd))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma seed_sum : ∑ d ∈ (40787955 : ℕ).divisors, d = 80661504 := by
  rw [show 40787955 = 3^4 * 5 * 13 * 61 * 127 by decide]
  rw [sum_divisors_mul_coprime (by decide : Nat.Coprime (3^4 * 5 * 13 * 61) (127)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^4 * 5 * 13) (61)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^4 * 5) (13)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^4) (5)),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      (by norm_num : Nat.Prime 5).sum_divisors,
      (by norm_num : Nat.Prime 13).sum_divisors,
      (by norm_num : Nat.Prime 61).sum_divisors,
      (by norm_num : Nat.Prime 127).sum_divisors]
  norm_num [Finset.sum_range_succ]

private lemma large_free {p : ℕ} (hp : p.Prime) (h : 195 ≤ p) : ¬p ∣ 40787955 := by
  rw [show 40787955 = 3^4 * 5 * 13 * 61 * 127 by decide]
  simp only [hp.dvd_mul]
  rintro ((((hd|hd)|hd)|hd)|hd)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 13) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 61) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 127) hd
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma upper (p q r w z : ℕ) (hp : 195 ≤ p) (hq : 195 ≤ q) (hr : 195 ≤ r)
    (hw : 195 ≤ w) (hz : 195 ≤ z) :
    80661504*(p+1)*(q+1)*(r+1)*(w+1)*(z+1) - 2*(40787955*p*q*r*w*z) ≤
      39873549*(p+1)*(q+1)*(r+1)*(w+1)*(z+1) - 12 := by
  have step (x : ℕ) (hx : 195 ≤ x) : 10 * (x+1) ≤ 11*x := by omega
  have key : 80661504*(p+1)*(q+1)*(r+1)*(w+1)*(z+1) + 12 ≤
      39873549*(p+1)*(q+1)*(r+1)*(w+1)*(z+1) + 2*(40787955*p*q*r*w*z) := by
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (step p hp) (step q hq)) (step r hr)) (step w hw)) (step z hz),
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr) hw) hz]
  have diff : ∀ x y u : ℕ, x + 12 ≤ y + u → x - u ≤ y - 12 := by
    clear * -
    intro x y u hx
    omega
  exact diff _ _ _ key

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma close (p q r w z n : ℕ) (hp : 195 ≤ p) (hq : 195 ≤ q) (hr : 195 ≤ r)
    (hw : 195 ≤ w) (hz : 195 ≤ z)
    (hpq : p < q) (hqr : q < r) (hrw : r < w) (hwz : w < z)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pw : w.Prime) (pz : z.Prime)
    (hn : n < 10^21) (hweird : n.Weird) (heq : 40787955*p*q*r*w*z = n) : False := by
  have hnp := large_free pp hp
  have hnq : ¬q ∣ 40787955 * p := by
    rw [pq.dvd_mul]
    exact not_or.mpr ⟨large_free pq hq, fun h => hpq.not_ge (Nat.le_of_dvd pp.pos h)⟩
  have hnr : ¬r ∣ 40787955 * p * q := by
    rw [pr.dvd_mul, pr.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨large_free pr hr, fun h =>
      (hpq.trans hqr).not_ge (Nat.le_of_dvd pp.pos h)⟩, fun h => hqr.not_ge (Nat.le_of_dvd pq.pos h)⟩
  have hnw : ¬w ∣ 40787955 * p * q * r := by
    rw [pw.dvd_mul, pw.dvd_mul, pw.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨large_free pw hw, fun h =>
      ((hpq.trans hqr).trans hrw).not_ge (Nat.le_of_dvd pp.pos h)⟩,
      fun h => (hqr.trans hrw).not_ge (Nat.le_of_dvd pq.pos h)⟩,
      fun h => hrw.not_ge (Nat.le_of_dvd pr.pos h)⟩
  have hnz : ¬z ∣ 40787955*p*q*r*w := by
    rw [pz.dvd_mul, pz.dvd_mul, pz.dvd_mul, pz.dvd_mul]
    simp only [large_free pz hz, Nat.prime_dvd_prime_iff_eq pz pp, Nat.prime_dvd_prime_iff_eq pz pq,
      Nat.prime_dvd_prime_iff_eq pz pr, Nat.prime_dvd_prime_iff_eq pz pw, false_or]
    omega
  have H : ∑ d ∈ (40787955*p*q*r*w*z).divisors, d = 80661504*(p+1)*(q+1)*(r+1)*(w+1)*(z+1) := by
    rw [sum_divisors_mul_coprime (pz.coprime_iff_not_dvd.mpr hnz).symm,
        sum_divisors_mul_coprime (pw.coprime_iff_not_dvd.mpr hnw).symm,
        sum_divisors_mul_coprime (pr.coprime_iff_not_dvd.mpr hnr).symm,
        sum_divisors_mul_coprime (pq.coprime_iff_not_dvd.mpr hnq).symm,
        sum_divisors_mul_coprime (pp.coprime_iff_not_dvd.mpr hnp).symm,
        seed_sum, pp.sum_divisors, pq.sum_divisors, pr.sum_divisors, pw.sum_divisors, pz.sum_divisors]
  have bound : 40787955*p*q*r*w*z < 10^21 := heq.trans_lt hn
  have ha : 2 * (40787955*p*q*r*w*z) < ∑ d ∈ (40787955*p*q*r*w*z).divisors, d := by
    rw [heq, ← Nat.insert_self_properDivisors hweird.pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    have hm : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have low : 12 ≤ 80661504*(p+1)*(q+1)*(r+1)*(w+1)*(z+1) - 2*(40787955*p*q*r*w*z) := by
    have hpos := ha
    rw [H] at hpos
    by_contra! hlt
    have small (m t : ℕ) (hm : 3 ∣ m) (hs : 6 ∣ t) (ha' : 2*m < t)
        (ht : t-2*m < 12) : t-2*m = 6 := by
      clear * - hm hs ha' ht
      obtain ⟨u,hu⟩ := hm
      obtain ⟨v,hv⟩ := hs
      omega
    have he := small _ _ (by simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _)
      (by simp only [mul_assoc]; exact dvd_mul_of_dvd_left (by decide) _) hpos hlt
    have hdv : 40787955 ∣ 40787955*p*q*r*w*z := ⟨p*q*r*w*z, by ring⟩
    subst n
    apply hweird.2
    apply pseudoperfect_of_complement hweird.pos ha (T := {1,5})
    · intro d hd
      have h : d ∣ 40787955 ∧ d < 40787955 :=
        (by decide : ∀ d ∈ ({1,5} : Finset ℕ), d ∣ 40787955 ∧ d < 40787955) d hd
      exact Nat.mem_properDivisors.mpr ⟨h.1.trans hdv,h.2.trans_le (Nat.le_of_dvd hweird.pos hdv)⟩
    · rw [H, he]
      decide
  have hbig : z ≤ 17000 := by
    nlinarith only [bound,
      Nat.mul_le_mul_right z (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr) hw)]
  have step (x y : ℕ) (hx : x ≤ z) (hy : 39873549 ≤ y) : 2 * 12 + x * 12 ≤ y + 1 := by
    clear * - hx hy hbig
    omega
  obtain ⟨A, hA, hS, hcov⟩ := initial
  obtain ⟨B, hB, hT, hc⟩ := extend hA hS hcov pp hnp (step p _ (by omega) le_rfl)
  have h1 : 39873549 ≤ 39873549*(p+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
  obtain ⟨C, hC, hU, hc'⟩ := extend hB hT hc pq hnq (step q _ (by omega) h1)
  have h2 := le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
  obtain ⟨E,hE,hV,he⟩ := extend hC hU hc' pr hnr (step r _ (by omega) h2)
  have h3 := le_trans h2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
  obtain ⟨F,hF,hW,hf⟩ := extend hE hV he pw hnw (step w _ hwz.le h3)
  have h4 := le_trans h3 (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  obtain ⟨G,hG,_,hg⟩ := extend hF hW hf pz hnz (step z _ le_rfl h4)
  obtain ⟨T,hsub,hs⟩ := hg _ low (upper p q r w z hp hq hr hw hz)
  subst n
  apply hweird.2
  apply pseudoperfect_of_complement hweird.pos ha (T := T)
  · intro d hd'
    exact Nat.mem_properDivisors.mpr (hG d (hsub hd'))
  · rw [H, hs]

end FivePrimes


set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro xs ys ⟨hx, hy, hlen⟩ _ n hn hw _
  obtain ⟨⟨p1, e1⟩, xs1, ⟨_, rfl, _, h1⟩, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨p2, e2⟩, xs2, ⟨_, rfl, _, h2⟩, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨p3, e3⟩, xs3, ⟨_, rfl, _, h3⟩, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨p4, e4⟩, xs4, ⟨_, rfl, h4, _⟩, hx4, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain ⟨⟨p5, e5⟩, xs5, ⟨_, rfl, _, h5⟩, hx5, rfl⟩ := List.forall₂_cons_left_iff.mp hx4
  obtain rfl := List.forall₂_nil_left_iff.mp hx5
  have he1 : e1 = 4 := (h1 rfl).symm
  subst e1
  have he2 : e2 = 1 := (h2 rfl).symm
  subst e2
  have he3 : e3 = 1 := (h3 rfl).symm
  subst e3
  have he5 : e5 = 1 := (h5 rfl).symm
  subst e5
  rcases ys with _ | ⟨⟨p, a⟩, _ | ⟨⟨q, b⟩, _ | ⟨⟨r, c⟩, _ | ⟨⟨w, d⟩, _ | ⟨⟨z, f⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨hp, _, pp, _, ha, hpq, _, pq, _, hb, hqr, _, pr, _, hc, hrw, _, pw, _, hdw, hwz, _, pz, _, hf, _⟩ := hy
  change 195 ≤ p at hp
  change p + 2 ≤ q at hpq
  change q + 2 ≤ r at hqr
  change r + 2 ≤ w at hrw
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  change 1 ≤ c at hc
  change 1 ≤ d at hdw
  change w + 2 ≤ z at hwz
  change 1 ≤ f at hf
  change 1 ≤ e4 at h4
  apply FivePrimes.close p q r w z n hp (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) pp pq pr pw pz hn hw
  have e4eq : e4 = 1 := by
    have he : n = 668655 * 61^e4 * p^a * q^b * r^c * w^d * z^f := by
      simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      ring
    clear * - hp hpq hqr hrw hwz pp pr pw h4 ha hb hc hdw hf hn he
    by_contra h
    have hr : 211 ≤ r := by
      have h₀ : 199 ≤ r := by omega
      by_contra! h₁
      have heq : 199 < r := by
        rcases h₀.eq_or_lt with eq|lt
        · have hpp : p = 195 := by omega
          subst p
          norm_num at pp
        · exact lt
      interval_cases r <;> norm_num at pr
    have hw : 223 ≤ w := by
      have h₀ : 213 ≤ w := by omega
      by_contra! h₁
      interval_cases w <;> norm_num at pw
    have lift (x y e : ℕ) (hxy : x ≤ y) (hy : 1 ≤ y) (he : 1 ≤ e) : x ≤ y^e :=
      hxy.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < y) he)
    have hl : 668655 * 61^2 * 195 * 197 * 211 * 223 * 225 ≤ n := by
      rw [he]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 61) (by omega : 2 ≤ e4)))
        (lift _ _ _ hp (by omega) ha)) (lift _ _ _ (by omega) (by omega) hb)) (lift _ _ _ hr (by omega) hc))
        (lift _ _ _ hw (by omega) hdw)) (lift _ _ _ (by omega) (by omega) hf)
    exact (not_lt_of_ge ((by decide : 10^21 ≤ 668655 * 61^2 * 195 * 197 * 211 * 223 * 225).trans hl)) hn
  subst e4
  have eq : n = 40787955 * p^a * q^b * r^c * w^d * z^f := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have base (x a : ℕ) (hx : 195 ≤ x) (ha : 1 ≤ a) : 195 ≤ x^a := by
    exact hx.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < x) ha)
  have l0 := base p a (by omega) ha
  have l1 := base q b (by omega) hb
  have l2 := base r c (by omega) hc
  have l3 := base w d (by omega) hdw
  have l4 := base z f (by omega) hf
  have once (x e y1 y2 y3 y4 : ℕ) (hx : 195 ≤ x) (he : 1 ≤ e)
      (b1 : 195 ≤ y1) (b2 : 195 ≤ y2) (b3 : 195 ≤ y3) (b4 : 195 ≤ y4)
      (h : 40787955 * (x^e*y1*y2*y3*y4) = n) : e = 1 := by
    by_contra hne
    have bx : 195^2 ≤ x^e :=
      (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have le := Nat.mul_le_mul_left 40787955 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bx b1) b2) b3) b4)
    exact (not_lt_of_ge ((show 10^21 ≤ 40787955 * (195^2*195*195*195*195 ) by decide).trans le)) (h.trans_lt hn)
  have t0 := once p a _ _ _ _ (by omega) ha l1 l2 l3 l4 (by rw [eq]; ring)
  have t1 := once q b _ _ _ _ (by omega) hb l0 l2 l3 l4 (by rw [eq]; ring)
  have t2 := once r c _ _ _ _ (by omega) hc l0 l1 l3 l4 (by rw [eq]; ring)
  have t3 := once w d _ _ _ _ (by omega) hdw l0 l1 l2 l4 (by rw [eq]; ring)
  have t4 := once z f _ _ _ _ (by omega) hf l0 l1 l2 l3 (by rw [eq]; ring)
  rw [eq, t0, t1, t2, t3, t4]
  simp only [pow_one]
