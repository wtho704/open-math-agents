import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff706027cbcaec8ab28a3e32f6866d4ce365e914/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H3.lean
/- The interval merging, subset sums and prime-power lifting below are from
   adammcarter's proof for 1151 and 1187. The present seed is 3022492275.
   AM-GM on the products omitting one prime places the abundance in the
   interval reached by adjoining the free primes. -/
namespace FreePrimes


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
  [1007497425, 604498455, 335832475, 274772025, 201499485, 120899691, 91590675, 67166495, 54954405, 45111825,
   40299897, 30530225, 24979275, 18318135, 15037275, 13433299, 10990881, 9022365, 8326425, 6106045,
   5012425, 4995855, 4101075, 3663627, 3007455, 2775475, 1824075, 1804473, 1665285, 1367025,
   1221209, 1002485, 999171, 820215, 608025, 601491, 555095, 455675, 372825, 364815,
   333057, 273405, 202675, 200497, 165825, 164043, 124275, 121605, 111019, 91135,
   74565, 72963, 55275, 54681, 41425, 40535, 33165, 27225, 24855, 24321,
   18425, 18227, 15075, 14913, 11055, 9075, 8285, 8107, 6633, 5445,
   5025, 4971, 3685, 3025, 3015, 2475, 2211, 1815, 1675, 1657,
   1089, 1005, 825, 737, 605, 603, 495, 363, 335, 275,
   225, 201, 165, 121, 99, 75, 67, 55, 45]

private def small : List ℕ := [33, 25, 15, 11, 9, 5, 3, 1]

private def fits : ℕ → ℕ → List ℕ → Bool
  | m, s, [] => decide (33 < m ∧ s = 102)
  | m, s, x::xs =>
    decide (x < m ∧ 46+x ≤ (s-x)+1) && fits x (s-x) xs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma grow (m : ℕ) (l : List ℕ) (hf : fits m (l ++ small).sum l = true) :
    (∀ x ∈ l ++ small, x < m) ∧ (l ++ small).Nodup ∧
    ∀ t, 23 ≤ t → t ≤ (l ++ small).sum - 23 →
      ∃ T ⊆ (l ++ small).toFinset, ∑ d ∈ T, d = t := by
  induction l generalizing m with
  | nil =>
    have hm : 33 < m := (of_decide_eq_true hf).1
    have hnd : small.Nodup := by decide
    refine ⟨?_, hnd, ?_⟩
    · intro x hx
      have hs : ∀ x ∈ small, x ≤ 33 := by decide
      exact (hs x hx).trans_lt hm
    · have hw : (subsetSumIvs small).any (fun iv =>
          decide (iv.1 ≤ 23) && decide (small.sum - 23 ≤ iv.2)) = true := by decide +kernel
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
      by_cases h : t ≤ (xs ++ small).sum - 23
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
    seed.all (fun d => decide (3022492275 % d = 0)) = true ∧
    seed.sum = 3020473381 ∧ fits 3022492275 seed.sum larger = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma initial :
    ∃ A : Finset ℕ, (∀ d ∈ A, d ∣ 3022492275 ∧ d < 3022492275) ∧
      ∑ d ∈ A, d = 3020473381 ∧
      ∀ t, 23 ≤ t → t ≤ 3020473381 - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t := by
  obtain ⟨hd, hs, hc⟩ := seed_certificate
  obtain ⟨hlt, hnd, hcov⟩ := grow 3022492275 larger hc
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
    (hc : ∀ t, 23 ≤ t → t ≤ S - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hp : p.Prime) (hnd : ¬p ∣ m) (hstep : 2 * 23 + p * 23 ≤ S + 1) :
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ m*p ∧ d < m*p) ∧
      ∑ d ∈ B, d = S * (p+1) ∧
      ∀ t, 23 ≤ t → t ≤ S * (p+1) - 23 → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  subst S
  obtain ⟨B, hd, hs, ht⟩ := cover_mul_prime_pow_sym (by decide : 0 < 23) hp.two_le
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
private lemma seed_sum : ∑ d ∈ (3022492275 : ℕ).divisors, d = 6042965656 := by
  rw [show 3022492275 = 3^2 * 5^2 * 11^2 * 67 * 1657 by decide]
  rw [sum_divisors_mul_coprime (by decide : Nat.Coprime (3^2 * 5^2 * 11^2 * 67) (1657)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^2 * 5^2 * 11^2) (67)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^2 * 5^2) (11^2)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^2) (5^2)),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
      (by norm_num : Nat.Prime 67).sum_divisors,
      (by norm_num : Nat.Prime 1657).sum_divisors]
  norm_num [Finset.sum_range_succ]

private lemma large_free {p : ℕ} (hp : p.Prime) (h : 1659 ≤ p) : ¬p ∣ 3022492275 := by
  rw [show 3022492275 = 3^2 * 5^2 * 11^2 * 67 * 1657 by decide]
  simp only [hp.dvd_mul]
  rintro ((((hd|hd)|hd)|hd)|hd)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 67) hd
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 1657) hd
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H1.lean#L23-L30 (via LTS Wiki)
private lemma am_gm_3 (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  zify
  have h1 : 0 ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have h2 : 0 ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h3 : 0 ≤ (b : ℤ) * ((c : ℤ) - a) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have h4 : 0 ≤ (c : ℤ) * ((a : ℤ) - b) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  nlinarith


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma gain (p q r K : ℕ) (hprod : p*q*r ≤ K^3) :
    (K+3)*(p*q*r) + K ≤ K*((p+1)*(q+1)*(r+1)) := by
  have harm : 3*(p*q*r) ≤ K*(p*q+q*r+r*p) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      (3*(p*q*r))^3 = p*q*r*(27*(p*q)*(q*r)*(r*p)) := by ring
      _ ≤ K^3 * (p*q+q*r+r*p)^3 := Nat.mul_le_mul hprod (am_gm_3 _ _ _)
      _ = _ := by ring
  nlinarith only [harm, Nat.zero_le (K*(p+q+r))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma lower (p q r : ℕ)
    (hn : 3022492275 * p * q * r < 10^21) :
    23 + 2 * (3022492275*p*q*r) ≤ 6042965656 * (p+1) * (q+1) * (r+1) := by
  have hprod : p*q*r ≤ 6917^3 := by nlinarith only [hn]
  have h := Nat.mul_le_mul_left 6042965656 (gain p q r 6917 hprod)
  have h' := Nat.mul_le_mul_right (p*q*r) (by decide : 2 * 3022492275 * 6917 ≤ 6042965656 * (6917 + 3))
  nlinarith only [h, h']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma upper (p q r : ℕ) (hp : 1659 ≤ p) (hq : 1659 ≤ q) (hr : 1659 ≤ r) :
    6042965656 * (p+1) * (q+1) * (r+1) - 2 * (3022492275*p*q*r) ≤
      3020473381 * (p+1) * (q+1) * (r+1) - 23 := by
  have step (x : ℕ) (hx : 1659 ≤ x) : 10 * (x+1) ≤ 11*x := by omega
  have key : 6042965656 * (p+1) * (q+1) * (r+1) + 23 ≤
      3020473381 * (p+1) * (q+1) * (r+1) + 2 * (3022492275*p*q*r) := by
    nlinarith only [Nat.mul_le_mul (Nat.mul_le_mul (step p hp) (step q hq)) (step r hr),
      Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr]
  have diff : ∀ x y z : ℕ, x + 23 ≤ y + z → x - z ≤ y - 23 := by
    clear * -
    intro x y z hx
    omega
  exact diff _ _ _ key

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma close (p q r n : ℕ) (hp : 1659 ≤ p) (hq : 1659 ≤ q) (hr : 1659 ≤ r)
    (hpq : p < q) (hqr : q < r)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hn : n < 10^21) (hw : n.Weird) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hdvd : 3022492275*p*q*r ∣ n) : False := by
  have hnp := large_free pp hp
  have hnq : ¬q ∣ 3022492275 * p := by
    rw [pq.dvd_mul]
    exact not_or.mpr ⟨large_free pq hq, fun h => hpq.not_ge (Nat.le_of_dvd pp.pos h)⟩
  have hnr : ¬r ∣ 3022492275 * p * q := by
    rw [pr.dvd_mul, pr.dvd_mul]
    exact not_or.mpr ⟨not_or.mpr ⟨large_free pr hr, fun h =>
      (hpq.trans hqr).not_ge (Nat.le_of_dvd pp.pos h)⟩, fun h => hqr.not_ge (Nat.le_of_dvd pq.pos h)⟩
  have H : ∑ d ∈ (3022492275*p*q*r).divisors, d = 6042965656 * (p+1) * (q+1) * (r+1) := by
    rw [sum_divisors_mul_coprime (pr.coprime_iff_not_dvd.mpr hnr).symm,
        sum_divisors_mul_coprime (pq.coprime_iff_not_dvd.mpr hnq).symm,
        sum_divisors_mul_coprime (pp.coprime_iff_not_dvd.mpr hnp).symm,
        seed_sum, pp.sum_divisors, pq.sum_divisors, pr.sum_divisors]
  have le := Nat.le_of_dvd hw.pos hdvd
  have bound := lt_of_le_of_lt le hn
  have hl := lower p q r bound
  have ha : 2 * (3022492275*p*q*r) < ∑ d ∈ (3022492275*p*q*r).divisors, d := by
    rw [H]
    exact lt_of_lt_of_le (by omega) hl
  have heq : 3022492275*p*q*r = n := by
    by_contra he
    have h := hd _ (Nat.mem_properDivisors.mpr ⟨hdvd, lt_of_le_of_ne le he⟩)
    unfold Nat.Deficient at h
    have hpos : 0 < 3022492275*p*q*r := by positivity
    rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at ha
    omega
  have hbig : r ≤ 120211 := by
    nlinarith only [bound, Nat.mul_le_mul_right r (Nat.mul_le_mul hp hq)]
  obtain ⟨A, hA, hS, hcov⟩ := initial
  obtain ⟨B, hB, hT, hc⟩ := extend hA hS hcov pp hnp (by clear * - hpq hqr hbig; omega)
  have st : 2 * 23 + q * 23 ≤ 3020473381 * (p+1) + 1 := by clear * - hqr hbig; omega
  obtain ⟨C, hC, hU, hc'⟩ := extend hB hT hc pq hnq st
  have st' : 2 * 23 + r * 23 ≤ 3020473381 * (p+1) * (q+1) + 1 := by
    have h : 3020473381 ≤ 3020473381 * (p+1) * (q+1) := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos p))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos q))
    clear * - hbig h
    omega
  obtain ⟨E,hE,_,he⟩ := extend hC hU hc' pr hnr st'
  have low : 23 ≤ 6042965656 * (p+1) * (q+1) * (r+1) - 2 * (3022492275*p*q*r) :=
    Nat.le_sub_of_add_le hl
  obtain ⟨T,hsub,hs⟩ := he _ low (upper p q r hp hq hr)
  subst n
  apply hw.2
  apply pseudoperfect_of_complement hw.pos ha (T := T)
  · intro d hd'
    exact Nat.mem_properDivisors.mpr (hE d (hsub hd'))
  · rw [H, hs]

end FreePrimes

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1.H1 := by
  intro xs ys ⟨hx, hy, hlen⟩ _ n hn hw hd
  obtain ⟨⟨p1, e1⟩, xs1, ⟨_, rfl, _, h1⟩, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨p2, e2⟩, xs2, ⟨_, rfl, _, h2⟩, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨p3, e3⟩, xs3, ⟨_, rfl, _, h3⟩, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨p4, e4⟩, xs4, ⟨_, rfl, h4, _⟩, hx4, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain ⟨⟨p5, e5⟩, xs5, ⟨_, rfl, h5, _⟩, hx5, rfl⟩ := List.forall₂_cons_left_iff.mp hx4
  obtain rfl := List.forall₂_nil_left_iff.mp hx5
  have he1 : e1 = 2 := (h1 rfl).symm
  subst e1
  have he2 : e2 = 2 := (h2 rfl).symm
  subst e2
  have he3 : e3 = 2 := (h3 rfl).symm
  subst e3
  rcases ys with _ | ⟨⟨p, a⟩, _ | ⟨⟨q, b⟩, _ | ⟨⟨r, c⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨hp, _, pp, _, ha, hpq, _, pq, _, hb, hqr, _, pr, _, hc, _⟩ := hy
  change 1659 ≤ p at hp
  change p + 2 ≤ q at hpq
  change q + 2 ≤ r at hqr
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  change 1 ≤ c at hc
  apply FreePrimes.close p q r n hp (by omega) (by omega) (by omega) (by omega) pp pq pr hn hw hd
  change 1 ≤ e4 at h4
  change 1 ≤ e5 at h5
  have hseed : 3022492275 ∣ 3^2 * 5^2 * 11^2 * 67^e4 * 1657^e5 := by
    exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl (3^2)) (dvd_refl (5^2))) (dvd_refl (11^2))) (Nat.pow_dvd_pow 67 h4)) (Nat.pow_dvd_pow 1657 h5))
  have eq : n = 3^2 * 5^2 * 11^2 * 67^e4 * 1657^e5 * p^a * q^b * r^c := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [eq]
  simpa only [pow_one] using (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hseed (Nat.pow_dvd_pow p ha)) (Nat.pow_dvd_pow q hb)) (Nat.pow_dvd_pow r hc))
