import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff706027cbcaec8ab28a3e32f6866d4ce365e914/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H3.lean
/- The interval merging, subset sums and prime-power lifting below are from
   adammcarter's proof for 1151 and 1187. Here we have a fixed seed
   3^7 * 7 * 17^2 * 19 * 23. The size bound forces both new exponents
   to equal one. Its abundance is 6 modulo 12 and the case of abundance
   exactly 6 is excluded by a Lucas certificate and a factorization. -/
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

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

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
private lemma largePrime : Nat.Prime 3934238042309 := by
  apply lucas_primality _ 2
  · rw [← fast_eq 43]
    decide +kernel
  · intro q hq hd
    rw [show 3934238042309 - 1 = (2*2) * ((7*7)*(7*7)) * 131 * 1297 * 2411 by decide] at hd
    simp only [hq.dvd_mul, or_self] at hd
    have hh : q = 2 ∨ q = 7 ∨ q = 131 ∨ q = 1297 ∨ q = 2411 := by
      simpa only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1297),
        Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2411), or_assoc] using hd
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> rw [← fast_eq 43] <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Abundance six would factor a number with a prime factor too large
    for either of the two complementary factors. -/
private lemma notSix (p q : ℕ) (hp : 34513 ≤ p) (hq : 34513 ≤ q) :
    3866726400 * (p+1) * (q+1) ≠ 2 * (1933419537 * p * q) + 6 := by
  intro eq
  let u := 18779*p - 644454400
  let v := 18779*q - 644454400
  have hu : 105569 < u := by clear * - hp; dsimp [u]; omega
  have hv : 105569 < v := by clear * - hq; dsimp [v]; omega
  have h : 6*(u*v) = 6*415333575888518821 := by
    dsimp [u,v]
    have h₁ : 644454400 ≤ 18779*p := by clear * - hp; omega
    have h₂ : 644454400 ≤ 18779*q := by clear * - hq; omega
    zify [h₁, h₂] at eq ⊢
    linear_combination -18779 * eq
  clear eq hp hq
  have huv : u*v = 415333575888518821 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) h
  have ht : 3934238042309 ∣ u * v := huv.symm ▸ (by decide : 3934238042309 ∣ 415333575888518821)
  rcases largePrime.dvd_mul.mp ht with h₁|h₂
  · have hh := Nat.le_of_dvd (by omega : 0 < u) h₁
    have := Nat.mul_le_mul_right v hh
    omega
  · have hh := Nat.le_of_dvd (by omega : 0 < v) h₂
    have := Nat.mul_le_mul_left u hh
    omega

private def larger : List ℕ :=
  [644473179, 276202791, 214824393, 113730561, 101758923, 92067597, 84061719, 71608131, 37910187, 33919641,
   30689199, 28020573, 23869377, 16247223, 14536989, 12636729, 12008817, 11306547, 10229733, 9340191,
   7956459, 6690033, 5985819, 5415741, 4944807, 4845663, 4424301, 4212243, 4002939, 3768849,
   3409911, 3113397, 2652153, 2230011, 1995273, 1805247, 1648269, 1615221, 1474767, 1404081,
   1334313, 1256283, 1136637, 1037799, 955719, 884051, 855117, 743337, 706401, 665091,
   632043, 601749, 549423, 538407, 491589, 468027, 444771, 418761, 378879, 352107,
   345933, 318573, 290871, 285039, 260253, 247779, 235467, 221697, 210681, 200583,
   183141, 179469, 163863, 156009, 148257, 139587, 126293, 117369, 115311, 106191,
   96957, 95013, 86751, 82593, 78489, 73899, 70227, 66861, 61047, 59823,
   54621, 52003, 50301, 49419, 46529, 41553, 39123, 38437, 37179, 35397,
   32319, 31671, 28917, 27531, 26163, 24633, 23409, 22287, 20349, 19941,
   18207, 16767, 16473, 15309, 13851, 13041, 12393, 11799, 10773, 10557,
   9639, 9177, 8721, 8211, 7803, 7429, 6783, 6647, 6069, 5589,
   5491, 5103, 4617, 4347, 4131, 3933, 3591, 3519, 3213, 3059,
   2907, 2737, 2601, 2261, 2187, 2023, 1863, 1701, 1539, 1449,
   1377, 1311, 1197, 1173, 1071, 969, 867, 729, 621, 567,
   513, 483, 459, 437, 399, 391, 357, 323, 289, 243,
   207, 189, 171, 161, 153, 133, 119, 81, 69, 63,
   57, 51, 27, 23, 21]

private def small : List ℕ := [19, 17, 9, 7, 3, 1]

/-- The interval [16, 40] is covered using six divisors. Each subsequent
  divisor extends it because the interval and its translate overlap or touch. -/
private def fits : ℕ → ℕ → List ℕ → Bool
  | m, s, [] => decide (19 < m ∧ s = 56)
  | m, s, x::xs =>
    decide (x < m ∧ 32+x ≤ (s-x)+1) && fits x (s-x) xs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma grow (m : ℕ) (l : List ℕ) (hf : fits m (l ++ small).sum l = true) :
    (∀ x ∈ l ++ small, x < m) ∧ (l ++ small).Nodup ∧
    ∀ t, 16 ≤ t → t ≤ (l ++ small).sum - 16 →
      ∃ T ⊆ (l ++ small).toFinset, ∑ d ∈ T, d = t := by
  induction l generalizing m with
  | nil =>
    have hm : 19 < m := (of_decide_eq_true hf).1
    have hnd : small.Nodup := by decide
    refine ⟨?_, hnd, ?_⟩
    · intro x hx
      have hs : ∀ x ∈ small, x ≤ 19 := by decide
      exact (hs x hx).trans_lt hm
    · have hw : (subsetSumIvs small).any (fun iv =>
          decide (iv.1 ≤ 16) && decide (small.sum - 16 ≤ iv.2)) = true := by decide +kernel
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
      by_cases h : t ≤ (xs ++ small).sum - 16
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
    seed.all (fun d => decide (1933419537 % d = 0)) = true ∧
    seed.sum = 1933306863 ∧ fits 1933419537 seed.sum larger = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma initial :
    ∃ A : Finset ℕ, (∀ d ∈ A, d ∣ 1933419537 ∧ d < 1933419537) ∧
      ∑ d ∈ A, d = 1933306863 ∧
      ∀ t, 16 ≤ t → t ≤ 1933306863 - 16 → ∃ T ⊆ A, ∑ d ∈ T, d = t := by
  obtain ⟨hd, hs, hc⟩ := seed_certificate
  obtain ⟨hlt, hnd, hcov⟩ := grow 1933419537 larger hc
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
    (hc : ∀ t, 16 ≤ t → t ≤ S - 16 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hp : p.Prime) (hnd : ¬p ∣ m) (hstep : 2 * 16 + p * 16 ≤ S + 1) :
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ m*p ∧ d < m*p) ∧
      ∑ d ∈ B, d = S * (p+1) ∧
      ∀ t, 16 ≤ t → t ≤ S * (p+1) - 16 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  subst S
  obtain ⟨B, hd, hs, ht⟩ := cover_mul_prime_pow_sym (by decide : 0 < 16) hp.two_le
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
private lemma seed_sum : ∑ d ∈ (1933419537 : ℕ).divisors, d = 3866726400 := by
  rw [show 1933419537 = 3^7 * 7 * 17^2 * 19 * 23 by decide]
  rw [sum_divisors_mul_coprime (by decide : Nat.Coprime (3^7 * 7 * 17^2 * 19) 23),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^7 * 7 * 17^2) 19),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^7 * 7) (17^2)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^7) 7),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 17),
      (by norm_num : Nat.Prime 7).sum_divisors,
      (by norm_num : Nat.Prime 19).sum_divisors,
      (by norm_num : Nat.Prime 23).sum_divisors]
  norm_num [Finset.sum_range_succ]

private lemma large_free {p : ℕ} (hp : p.Prime) (h : 34513 ≤ p) : ¬p ∣ 1933419537 := by
  rw [show 1933419537 = 3^7 * 7 * 17^2 * 19 * 23 by decide]
  simp only [hp.dvd_mul]
  rintro ((((hd|hd)|hd)|hd)|hd)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 17) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 23) hd
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma lower (p q : ℕ) (hp : 34513 ≤ p) (hq : 34513 ≤ q)
    (hop : Odd p) (hoq : Odd q)
    (h : 2 * (1933419537 * p * q) < 3866726400 * (p+1) * (q+1)) :
    16 ≤ 3866726400 * (p+1) * (q+1) - 2 * (1933419537 * p * q) := by
  have hn := notSix p q hp hq
  obtain ⟨k,hk⟩ := hop.mul hoq
  have ht : 2 * (1933419537 * p * q) = 12 * (644473179*k + 322236589) + 6 := by
    rw [Nat.mul_assoc 1933419537, hk]
    ring
  have hs : 3866726400 * (p+1) * (q+1) = 12 * (322227200 * (p+1) * (q+1)) := by ring
  have gap : ∀ a b : ℕ, 12*b + 6 < 12*a → 12*a ≠ 12*b + 6 + 6 → 16 ≤ 12*a - (12*b + 6) := by
    clear * -
    intro a b h₁ h₂
    omega
  rw [ht,hs] at h hn ⊢
  exact gap _ _ h hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma upper (p q : ℕ) (hp : 34513 ≤ p) (hq : 34513 ≤ q) :
    3866726400 * (p+1) * (q+1) - 2 * (1933419537 * p * q) ≤
      1933306863 * (p+1) * (q+1) - 16 := by
  have h : p + q + 2 ≤ p*q := by
    nlinarith only [hp, hq, Nat.mul_le_mul_right q hp, Nat.mul_le_mul_left p hq]
  have key : 3866726400 * (p+1) * (q+1) + 16 ≤ 1933306863 * (p+1) * (q+1) + 2 * (1933419537 * p * q) := by
    nlinarith only [h]
  have diff : ∀ x y z : ℕ, x + 16 ≤ y + z → x - z ≤ y - 16 := by
    clear * -
    intro x y z hx
    omega
  exact diff _ _ _ key

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma close (p q : ℕ) (hp : 34513 ≤ p) (hq : 34513 ≤ q) (hpq : p < q)
    (pp : p.Prime) (pq : q.Prime) (op : Odd p) (oq : Odd q)
    (hn : 1933419537 * p * q < 10^21) (hw : (1933419537 * p * q).Weird) : False := by
  have hnp := large_free pp hp
  have hnq : ¬q ∣ 1933419537 * p := by
    rw [pq.dvd_mul]
    exact not_or.mpr ⟨large_free pq hq, fun h => hpq.not_ge (Nat.le_of_dvd pp.pos h)⟩
  have H : ∑ d ∈ (1933419537 * p * q).divisors, d = 3866726400 * (p+1) * (q+1) := by
    rw [sum_divisors_mul_coprime (pq.coprime_iff_not_dvd.mpr hnq).symm,
        sum_divisors_mul_coprime (pp.coprime_iff_not_dvd.mpr hnp).symm,
        seed_sum, pp.sum_divisors, pq.sum_divisors]
  have hpos : 0 < 1933419537 * p * q := by positivity
  have ha : 2 * (1933419537 * p * q) < ∑ d ∈ (1933419537*p*q).divisors, d := by
    rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    have h : 1933419537*p*q < ∑ d ∈ (1933419537*p*q).properDivisors, d := hw.1
    omega
  have hqbig : q ≤ 50000000 := by
    nlinarith only [hn, Nat.mul_le_mul_right q hp]
  obtain ⟨A, hA, hS, hcov⟩ := initial
  obtain ⟨B,hB,hT,hcov'⟩ := extend hA hS hcov pp hnp (by clear * - hpq hqbig; omega)
  have step : 2 * 16 + q * 16 ≤ 1933306863 * (p+1) + 1 := by clear * - hqbig; omega
  obtain ⟨C,hC,_,hc⟩ := extend hB hT hcov' pq hnq step
  apply hw.2
  have ha' := ha
  rw [H] at ha'
  obtain ⟨D,hD,hSum⟩ := hc _ (lower p q hp hq op oq ha') (upper p q hp hq)
  apply pseudoperfect_of_complement hpos ha (T := D)
  · intro d hd
    exact Nat.mem_properDivisors.mpr (hC d (hD hd))
  · rw [H, hSum]

end TwoLargePrimes
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma smallExponent {p q a b : ℕ}
    (hp : 34513 ≤ p) (hq : 34513 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hn : 1933419537 * p^a * q^b < 10 ^ 21) : a = 1 := by
  by_contra he
  have h1 : 34513^2 ≤ p^a := (Nat.pow_le_pow_left hp _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 34513 ≤ q^b := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ b from hb))
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 1933419537 h1) h2
  omega

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro xs ys ⟨hx, hy, hlen⟩ _ n hn hw _
  obtain ⟨⟨p₁, e₁⟩, xs₁, ⟨_, rfl, _, h₁⟩, hx₁, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨p₂, e₂⟩, xs₂, ⟨_, rfl, _, h₂⟩, hx₂, rfl⟩ := List.forall₂_cons_left_iff.mp hx₁
  obtain ⟨⟨p₃, e₃⟩, xs₃, ⟨_, rfl, _, h₃⟩, hx₃, rfl⟩ := List.forall₂_cons_left_iff.mp hx₂
  obtain ⟨⟨p₄, e₄⟩, xs₄, ⟨_, rfl, _, h₄⟩, hx₄, rfl⟩ := List.forall₂_cons_left_iff.mp hx₃
  obtain ⟨⟨p₅, e₅⟩, xs₅, ⟨_, rfl, _, h₅⟩, hx₅, rfl⟩ := List.forall₂_cons_left_iff.mp hx₄
  obtain rfl := List.forall₂_nil_left_iff.mp hx₅
  have h1 : e₁ = 7 := (h₁ rfl).symm
  have h2 : e₂ = 1 := (h₂ rfl).symm
  have h3 : e₃ = 2 := (h₃ rfl).symm
  have h4 : e₄ = 1 := (h₄ rfl).symm
  have h5 : e₅ = 1 := (h₅ rfl).symm
  subst e₁ e₂ e₃ e₄ e₅
  rcases ys with _ | ⟨⟨p, a⟩, _ | ⟨⟨q, b⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨hp, _, pp, op, ha, hl, _, pq, oq, hb, _⟩ := hy
  change 34513 ≤ p at hp
  change p + 2 ≤ q at hl
  change 0 < a at ha
  change 0 < b at hb
  have hq : 34513 ≤ q := by omega
  have eq : n = 1933419537 * p^a * q^b := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [eq] at hn hw
  have ea := smallExponent hp hq ha hb hn
  have eb := smallExponent hq hp hb ha (by rwa [mul_right_comm] at hn)
  rw [ea, eb, pow_one, pow_one] at hn hw
  exact TwoLargePrimes.close p q hp hq (by omega) pp pq op oq hn hw
