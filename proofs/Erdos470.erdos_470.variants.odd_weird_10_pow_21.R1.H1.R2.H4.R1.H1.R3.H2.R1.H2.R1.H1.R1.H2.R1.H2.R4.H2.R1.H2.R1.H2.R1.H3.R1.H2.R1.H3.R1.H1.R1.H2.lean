import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff706027cbcaec8ab28a3e32f6866d4ce365e914/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H3.lean
/- The interval merging, subset sums and prime-power lifting below are from
   adammcarter's proof for 1151 and 1187. Here the fixed seed is 280912014435.
   We combine interval extension with an exact factorization for the
   exceptional excess 30, using Lucas primality for 12254859923191. -/
namespace TwoLargePrimes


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



private def fast {n : ℕ} : ℕ → ZMod n → ℕ → ZMod n
  | 0, a, e => a ^ e
  | k+1, a, e => a ^ (e % 2) * fast k (a*a) (e/2)

private lemma fast_eq {n : ℕ} (k : ℕ) (a : ZMod n) (e : ℕ) : fast k a e = a ^ e := by
  induction k generalizing a e with
  | zero => rfl
  | succ k ih =>
    rw [fast, ih, ← sq, ← pow_mul, ← pow_add, Nat.mod_add_div]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma largePrime : Nat.Prime 12254859923191 := by
  apply lucas_primality _ 6
  · rw [← fast_eq 45]
    decide +kernel
  · intro q hq hd
    rw [show 12254859923191 - 1 = 2 * 3 * 5 * 71 * 8839 * 650917 by decide] at hd
    simp only [hq.dvd_mul] at hd
    have hh : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 71 ∨ q = 8839 ∨ q = 650917 := by
      simpa only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 8839),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 650917), or_assoc] using hd
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [← fast_eq 45] <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma exceptional (p q : ℕ) (_hp : 2475 ≤ p) (hpq : p < q) (hmax : q ≤ 2000000) :
    561801461760 * (p+1) * (q+1) ≠ 2 * (280912014435 * p * q) + 30 := by
  intro eq
  let u := 752237*p - 18726715392
  let v := 752237*q - 18726715392
  have h₁ : 18726715392 < 752237*p := by
    by_contra! hle
    nlinarith only [Nat.mul_le_mul_right q hle, eq]
  have h₂ : 18726715392 < 752237*q := by clear * - hpq h₁; omega
  have hu : 0 < u := Nat.sub_pos_of_lt h₁
  have hv : 0 < v := Nat.sub_pos_of_lt h₂
  have hu' : u < 12254859923191 := by clear * - hpq hmax; dsimp [u]; omega
  have hv' : v < 12254859923191 := by clear * - hmax; dsimp [v]; omega
  have h : 30*(u*v) = 30*350703956301175293331 := by
    dsimp [u, v]
    have h₃ := h₁.le
    have h₄ := h₂.le
    zify [h₃,h₄] at eq ⊢
    linear_combination -752237 * eq
  have huv : u*v = 350703956301175293331 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 30) h
  have ht : 12254859923191 ∣ u * v := huv.symm ▸ (by decide : 12254859923191 ∣ 350703956301175293331)
  rcases largePrime.dvd_mul.mp ht with hh|hh
  · exact hu'.not_ge (Nat.le_of_dvd hu hh)
  · exact hv'.not_ge (Nat.le_of_dvd hv hh)

private def larger : List ℕ :=
  [93637338145, 56182402887, 21608616495, 18727467629, 14784842865, 12213565845, 9061677885, 7202872165, 6532837545, 4928280955,
   4321723299, 4071188615, 3020559295, 2956968573, 2442713169, 2177612515, 1812335577, 1440574433, 1306567509, 1137295605,
   985656191, 939505065, 814237723, 697052145, 642819255, 604111859, 502525965, 476930415, 435522503, 393985995,
   379098535, 343833555, 313168355, 284036415, 232350715, 227459121, 214273085, 210736695, 187901013, 167508655,
   158976805, 139410429, 131328665, 128563851, 114611185, 113591595, 100505193, 95386083, 94678805, 78797199,
   75819707, 70245565, 68766711, 62633671, 56807283, 49447635, 46470143, 42854617, 42147339, 37863865,
   36686955, 33501731, 31795361, 30306615, 26448735, 26265733, 22922237, 22718319, 21848955, 20736105,
   18935761, 16482545, 16210515, 14949285, 14049113, 12228985, 11091405, 10102205, 9889527, 9162465,
   8816245, 8737815, 7572773, 7337391, 7282985, 6912035, 6061323, 5978505, 5403505, 5289747,
   4983095, 4938765, 4369791, 4147221, 3697135, 3664245, 3296509, 3242103, 3054155, 2989857,
   2912605, 2641665, 2445797, 2218281, 2020441, 1992835, 1832493, 1763249, 1747563, 1646255,
   1595085, 1456597, 1382407, 1221415, 1195701, 1149945, 1080701, 996619, 987753, 880555,
   853185, 739427, 732849, 704805, 610831, 582521, 531695, 528333, 482235, 459885,
   398567, 383315, 379905, 329251, 319017, 284395, 281865, 259935, 244283, 234935,
   229989, 203205, 192855, 176111, 170637, 160745, 159315, 153295, 140961, 139035,
   126635, 114855, 106339, 96447, 93955, 91977, 86645, 85215, 76663, 75981,
   67735, 64285, 56879, 56373, 53105, 51987, 46987, 46345, 40641, 38571,
   38285, 37095, 32149, 31863, 30659, 28405, 27807, 25327, 22971, 19995,
   18791, 17329, 17043, 14835, 13547, 12857, 12365, 12255, 10695, 10621,
   9269, 8835, 8385, 7657, 7419, 6665, 6555, 6045, 5681, 4945,
   4485, 4085, 3999, 3705, 3565, 2967, 2945, 2795, 2473, 2451,
   2185, 2139, 2015, 1767, 1677, 1495, 1333, 1311, 1235, 1209,
   989, 897, 817, 741, 713, 645, 589, 559, 465, 437,
   403, 345, 299, 285, 247, 215, 195, 155, 129, 115,
   95, 93, 69, 65, 57, 43, 39]

private def small : List ℕ := [31, 23, 19, 15, 13, 5, 3, 1]

private def fits : ℕ → ℕ → List ℕ → Bool
  | m, s, [] => decide (31 < m ∧ s = 110)
  | m, s, x::xs =>
    decide (x < m ∧ 62+x ≤ (s-x)+1) && fits x (s-x) xs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma grow (m : ℕ) (l : List ℕ) (hf : fits m (l ++ small).sum l = true) :
    (∀ x ∈ l ++ small, x < m) ∧ (l ++ small).Nodup ∧
    ∀ t, 31 ≤ t → t ≤ (l ++ small).sum - 31 →
      ∃ T ⊆ (l ++ small).toFinset, ∑ d ∈ T, d = t := by
  induction l generalizing m with
  | nil =>
    have hm : 31 < m := (of_decide_eq_true hf).1
    have hnd : small.Nodup := by decide
    refine ⟨?_, hnd, ?_⟩
    · intro x hx
      have hs : ∀ x ∈ small, x ≤ 31 := by decide
      exact (hs x hx).trans_lt hm
    · have hw : (subsetSumIvs small).any (fun iv =>
          decide (iv.1 ≤ 31) && decide (small.sum - 31 ≤ iv.2)) = true := by decide +kernel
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
      by_cases h : t ≤ (xs ++ small).sum - 31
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
    seed.all (fun d => decide (280912014435 % d = 0)) = true ∧
    seed.sum = 280889447325 ∧ fits 280912014435 seed.sum larger = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma initial :
    ∃ A : Finset ℕ, (∀ d ∈ A, d ∣ 280912014435 ∧ d < 280912014435) ∧
      ∑ d ∈ A, d = 280889447325 ∧
      ∀ t, 31 ≤ t → t ≤ 280889447325 - 31 → ∃ T ⊆ A, ∑ d ∈ T, d = t := by
  obtain ⟨hd, hs, hc⟩ := seed_certificate
  obtain ⟨hlt, hnd, hcov⟩ := grow 280912014435 larger hc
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
    (hc : ∀ t, 31 ≤ t → t ≤ S - 31 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hp : p.Prime) (hnd : ¬p ∣ m) (hstep : 2 * 31 + p * 31 ≤ S + 1) :
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ m*p ∧ d < m*p) ∧
      ∑ d ∈ B, d = S * (p+1) ∧
      ∀ t, 31 ≤ t → t ≤ S * (p+1) - 31 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  subst S
  obtain ⟨B, hd, hs, ht⟩ := cover_mul_prime_pow_sym (by decide : 0 < 31) hp.two_le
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
private lemma seed_sum : ∑ d ∈ (280912014435 : ℕ).divisors, d = 561801461760 := by
  rw [show 280912014435 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 by decide]
  rw [sum_divisors_mul_coprime (by decide : Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 43) (2473)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (43)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 * 5 * 13 * 19 * 23) (31)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 * 5 * 13 * 19) (23)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 * 5 * 13) (19)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3 * 5) (13)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3) (5)),
      (by norm_num : Nat.Prime 3).sum_divisors,
      (by norm_num : Nat.Prime 5).sum_divisors,
      (by norm_num : Nat.Prime 13).sum_divisors,
      (by norm_num : Nat.Prime 19).sum_divisors,
      (by norm_num : Nat.Prime 23).sum_divisors,
      (by norm_num : Nat.Prime 31).sum_divisors,
      (by norm_num : Nat.Prime 43).sum_divisors,
      (by norm_num : Nat.Prime 2473).sum_divisors]
  norm_num

private lemma large_free {p : ℕ} (hp : p.Prime) (h : 2475 ≤ p) : ¬p ∣ 280912014435 := by
  rw [show 280912014435 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 by decide]
  simp only [hp.dvd_mul]
  rintro (((((((hd|hd)|hd)|hd)|hd)|hd)|hd)|hd)
  · have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 13) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 23) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 31) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 43) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 2473) hd
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma lower (p q : ℕ) (hp : 2475 ≤ p) (hpq : p < q) (hmax : q ≤ 2000000)
    (hop : Odd p) (hoq : Odd q)
    (h : 2 * (280912014435 * p * q) < 561801461760 * (p+1) * (q+1)) :
    31 ≤ 561801461760 * (p+1) * (q+1) - 2 * (280912014435 * p * q) := by
  have hn := exceptional p q hp hpq hmax
  obtain ⟨k,hk⟩ := hop.mul hoq
  have ht : 2 * (280912014435 * p * q) = 60 * (18727467629*k + 9363733814) + 30 := by
    rw [Nat.mul_assoc 280912014435, hk]
    ring
  have hs : 561801461760 * (p+1) * (q+1) = 60 * (9363357696 * (p+1) * (q+1)) := by ring
  have gap : ∀ a b : ℕ, 60*b + 30 < 60*a → 60*a ≠ 60*b + 30 + 30 → 31 ≤ 60*a - (60*b + 30) := by
    clear * -
    intro a b h₁ h₂
    omega
  rw [ht,hs] at h hn ⊢
  exact gap _ _ h hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma upper (p q : ℕ) (hp : 2475 ≤ p) (hq : 2475 ≤ q) :
    561801461760 * (p+1) * (q+1) - 2 * (280912014435 * p * q) ≤
      280889447325 * (p+1) * (q+1) - 31 := by
  have h : p + q + 2 ≤ p*q := by
    nlinarith only [hp, hq, Nat.mul_le_mul_right q hp, Nat.mul_le_mul_left p hq]
  have key : 561801461760 * (p+1) * (q+1) + 31 ≤ 280889447325 * (p+1) * (q+1) + 2 * (280912014435 * p * q) := by
    nlinarith only [h]
  have diff : ∀ x y z : ℕ, x + 31 ≤ y + z → x - z ≤ y - 31 := by
    clear * -
    intro x y z hx
    omega
  exact diff _ _ _ key

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma close (p q : ℕ) (hp : 2475 ≤ p) (hq : 2475 ≤ q) (hpq : p < q)
    (pp : p.Prime) (pq : q.Prime) (op : Odd p) (oq : Odd q)
    (hn : 280912014435 * p * q < 10^21) (hw : (280912014435 * p * q).Weird) : False := by
  have hnp := large_free pp hp
  have hnq : ¬q ∣ 280912014435 * p := by
    rw [pq.dvd_mul]
    exact not_or.mpr ⟨large_free pq hq, fun h => hpq.not_ge (Nat.le_of_dvd pp.pos h)⟩
  have H : ∑ d ∈ (280912014435 * p * q).divisors, d = 561801461760 * (p+1) * (q+1) := by
    rw [sum_divisors_mul_coprime (pq.coprime_iff_not_dvd.mpr hnq).symm,
        sum_divisors_mul_coprime (pp.coprime_iff_not_dvd.mpr hnp).symm,
        seed_sum, pp.sum_divisors, pq.sum_divisors]
  have hpos : 0 < 280912014435 * p * q := by positivity
  have ha : 2 * (280912014435 * p * q) < ∑ d ∈ (280912014435*p*q).divisors, d := by
    rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    have h : 280912014435*p*q < ∑ d ∈ (280912014435*p*q).properDivisors, d := hw.1
    omega
  have hqbig : q ≤ 2000000 := by
    nlinarith only [hn, Nat.mul_le_mul_right q hp]
  obtain ⟨A, hA, hS, hcov⟩ := initial
  obtain ⟨B,hB,hT,hcov'⟩ := extend hA hS hcov pp hnp (by clear * - hpq hqbig; omega)
  have step : 2 * 31 + q * 31 ≤ 280889447325 * (p+1) + 1 := by clear * - hqbig; omega
  obtain ⟨C,hC,_,hc⟩ := extend hB hT hcov' pq hnq step
  apply hw.2
  have ha' := ha
  rw [H] at ha'
  obtain ⟨D,hD,hSum⟩ := hc _ (lower p q hp hpq hqbig op oq ha') (upper p q hp hq)
  apply pseudoperfect_of_complement hpos ha (T := D)
  · intro d hd
    exact Nat.mem_properDivisors.mpr (hC d (hD hd))
  · rw [H, hSum]

end TwoLargePrimes
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma smallExponent {p q a b : ℕ}
    (hp : 2475 ≤ p) (hq : 2475 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hn : 280912014435 * p^a * q^b < 10 ^ 21) : a = 1 := by
  by_contra he
  have h1 : 2475^2 ≤ p^a := (Nat.pow_le_pow_left hp _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 2475 ≤ q^b := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ b from hb))
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 h1) h2
  omega


private lemma lastExponent {p q e a b : ℕ} (hp : 2475 ≤ p) (hq : 2475 ≤ q)
    (he : 1 ≤ e) (ha : 0 < a) (hb : 0 < b)
    (hn : 113591595 * 2473^e * p^a * q^b < 10^21) : e = 1 := by
  by_contra h
  have h1 : 2473^2 ≤ 2473^e := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2475 ≤ p^a := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ a from ha))
  have h3 : 2475 ≤ q^b := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ b from hb))
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 113591595 h1) h2) h3
  omega

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro xs ys ⟨hx, hy, hlen⟩ _ n hn hw _
  obtain ⟨⟨p1, e1⟩, xs1, ⟨_, rfl, _, h1⟩, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨p2, e2⟩, xs2, ⟨_, rfl, _, h2⟩, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨p3, e3⟩, xs3, ⟨_, rfl, _, h3⟩, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨p4, e4⟩, xs4, ⟨_, rfl, _, h4⟩, hx4, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain ⟨⟨p5, e5⟩, xs5, ⟨_, rfl, _, h5⟩, hx5, rfl⟩ := List.forall₂_cons_left_iff.mp hx4
  obtain ⟨⟨p6, e6⟩, xs6, ⟨_, rfl, _, h6⟩, hx6, rfl⟩ := List.forall₂_cons_left_iff.mp hx5
  obtain ⟨⟨p7, e7⟩, xs7, ⟨_, rfl, _, h7⟩, hx7, rfl⟩ := List.forall₂_cons_left_iff.mp hx6
  obtain ⟨⟨p8, e8⟩, xs8, ⟨_, rfl, h8, _⟩, hx8, rfl⟩ := List.forall₂_cons_left_iff.mp hx7
  obtain rfl := List.forall₂_nil_left_iff.mp hx8
  have he1 : e1 = 1 := (h1 rfl).symm
  subst e1
  have he2 : e2 = 1 := (h2 rfl).symm
  subst e2
  have he3 : e3 = 1 := (h3 rfl).symm
  subst e3
  have he4 : e4 = 1 := (h4 rfl).symm
  subst e4
  have he5 : e5 = 1 := (h5 rfl).symm
  subst e5
  have he6 : e6 = 1 := (h6 rfl).symm
  subst e6
  have he7 : e7 = 1 := (h7 rfl).symm
  subst e7
  rcases ys with _ | ⟨⟨p, a⟩, _ | ⟨⟨q, b⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨hp, _, pp, op, ha, hl, _, pq, oq, hb, _⟩ := hy
  change 2475 ≤ p at hp
  change p + 2 ≤ q at hl
  change 0 < a at ha
  change 0 < b at hb
  have hq : 2475 ≤ q := by omega
  change 1 ≤ e8 at h8
  have eq : n = 113591595 * 2473^e8 * p^a * q^b := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [eq] at hn hw
  have e := lastExponent hp hq h8 ha hb hn
  rw [e, pow_one, show 113591595 * 2473 = 280912014435 by decide] at hn hw
  have ea := smallExponent hp hq ha hb hn
  have eb := smallExponent hq hp hb ha (by rwa [mul_right_comm] at hn)
  rw [ea, eb, pow_one, pow_one] at hn hw
  exact TwoLargePrimes.close p q hp hq (by omega) pp pq op oq hn hw
