import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R2

-- Reduction Erdos373.erdos_373.variants.suranyi.R2.H1.R1 of step Erdos373.erdos_373.variants.suranyi.R2.H1
-- Credit: @wtho704

/-!
# A binary restriction on Surányi's factorial equation

Put d = floor(log₂ b) + 1. Extracting the even terms of a falling
factorial shows that an interval of k factors with product b! must
contain a multiple of 2^(b-k-d+1). Comparing this with the size of
the product forces k ≤ d for b ≥ 44. In the other direction, the cost
of the k factors relative to k! rules out k too close to b.

For b from 9 through 43, check strict brackets using monotonicity.
From 44 through 511 check dyadic separation using integer arithmetic.
What remains is a square-root test and a sufficient separation estimate
for the higher roots. No asymptotic separation estimate is assumed in
the proof of the length bound.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R2_H1_R1

-- Removing all odd factors and halving all even factors leaves a shorter
-- consecutive product. The two endpoints determine its length exactly.
theorem split_even (n k : Nat) (hkn : k ≤ n) :
    let e := n/2 - (n-k)/2
    ∃ u : Nat, u % 2 = 1 ∧
      n.descFactorial k = 2^e * (n/2).descFactorial e * u := by
  induction k with
  | zero =>
    dsimp only
    rw [Nat.sub_zero, Nat.sub_self]
    exact ⟨1, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih (by omega)
    dsimp only
    rw [Nat.descFactorial_succ, he]
    rcases Nat.mod_two_eq_zero_or_one (n-k) with h|h
    · refine ⟨u, hu, ?_⟩
      rw [show n/2 - (n-(k+1))/2 = n/2 - (n-k)/2 + 1 by omega,
          Nat.descFactorial_succ, Nat.pow_succ]
      have hx : n-k = 2 * (n/2 - (n/2 - (n-k)/2)) := by omega
      conv => lhs; arg 1; rw [hx]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · refine ⟨(n-k)*u, ?_, ?_⟩
      · rw [Nat.mul_mod, hu, h]
      · rw [show (n-(k+1))/2 = (n-k)/2 by omega]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem strip_odd {u v : Nat} (hu : u % 2 = 1) (s : Nat)
    (h : 2^s ∣ v*u) : 2^s ∣ v := by
  induction s generalizing v with
  | zero => exact Nat.one_dvd v
  | succ s ih =>
    have ht : 2 ∣ v*u := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ s+1 by omega)) h
    have he := Nat.mod_eq_zero_of_dvd ht
    rw [Nat.mul_mod, hu, Nat.mul_one, Nat.mod_mod] at he
    obtain ⟨w, rfl⟩ := Nat.dvd_of_mod_eq_zero he
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at h
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (ih (Nat.dvd_of_mul_dvd_mul_left (by decide) h))

theorem factorial_two {b d : Nat} (h : b < 2^d) :
    2^(b-d) ∣ b.factorial := by
  induction d generalizing b with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [show b = 0 by omega]
    exact Nat.one_dvd _
  | succ d ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨u, _, hu⟩ := split_even b b (Nat.le_refl b)
    rw [Nat.sub_self, Nat.zero_div, Nat.sub_zero, Nat.descFactorial_self,
        Nat.descFactorial_self] at hu
    rw [hu]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right _ _)
    apply Nat.dvd_trans (Nat.pow_dvd_pow 2 (show b-(d+1) ≤ b/2+(b/2-d) by omega))
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (ih (by omega))

-- A product of k consecutive numbers divisible by 2^(k+s) has
-- an individual factor divisible by 2^(s+1).
theorem locate_two {n k s : Nat} (hkn : k ≤ n) (hk : 0 < k)
    (h : 2^(k+s) ∣ n.descFactorial k) :
    ∃ y : Nat, n-k < y ∧ y ≤ n ∧ 2^(s+1) ∣ y := by
  induction s generalizing n k with
  | zero =>
    obtain ⟨u, hu, he⟩ := split_even n k hkn
    have hx : (n-k)/2 < n/2 := by
      apply Nat.lt_of_not_ge
      intro hf
      rw [he, Nat.sub_eq_zero_of_le hf, Nat.descFactorial_zero, Nat.pow_zero,
          Nat.one_mul] at h
      have ht : 2 ∣ u := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ k+0 by omega)) h
      exact Nat.one_ne_zero (hu.symm.trans (Nat.mod_eq_zero_of_dvd ht))
    exact ⟨2*(n/2), by omega, by omega, Nat.dvd_mul_right 2 _⟩
  | succ s ih =>
    obtain ⟨u, hu, he⟩ := split_even n k hkn
    let e := n/2-(n-k)/2
    have hepos : 0 < e := by
      apply Nat.lt_of_not_ge
      intro hf
      change n.descFactorial k = 2^e * (n/2).descFactorial e * u at he
      rw [he, show e = 0 by omega, Nat.descFactorial_zero, Nat.pow_zero,
          Nat.one_mul] at h
      have ht : 2 ∣ u := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ k+(s+1) by omega)) h
      exact Nat.one_ne_zero (hu.symm.trans (Nat.mod_eq_zero_of_dvd ht))
    have hd : 2^(e+s) ∣ (n/2).descFactorial e := by
      rw [he] at h
      have ht := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show e+(e+s) ≤ k+(s+1) by omega))
        (strip_odd hu _ h)
      rw [Nat.pow_add 2 e] at ht
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) ht
    obtain ⟨y, hy, hy', hdiv⟩ := ih (show e ≤ n/2 by omega) hepos hd
    refine ⟨y*2, by omega, by omega, ?_⟩
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul hdiv (Nat.dvd_refl _)
theorem exp_bound {a b : Nat} (h : 2^a < 2^b) : a < b := by
  exact Nat.lt_of_not_ge fun h' =>
    (Nat.not_le_of_gt h) (Nat.pow_le_pow_right (by decide) h')

-- A quadratic upper bound for b in terms of its bit length is impossible
-- as soon as the bit length reaches ten.
theorem quadratic_lt (l : Nat) (hl : 9 ≤ l) :
    (2*(l+1)+1)*(2*(l+1)+1) + (l+1) < 2^l := by
  induction hl with
  | refl => decide
  | @step l hl ih =>
    rw [Nat.pow_succ]
    have hh := Nat.mul_le_mul hl hl
    grind only

theorem bit_gap {n k b d : Nat} (hk : 2 ≤ k) (hkb : k < b)
    (hbn : b ≤ n-k) (hd : b < 2^d) (hbig : (2*d+1)*(2*d+1)+d < b)
    (hpow : 2^k ≤ b^(b-k)) (hsize : (n+1-k)^k ≤ b^b)
    (hdiv : 2^(b-k-d) ≤ n) : k ≤ d := by
  have hshort : k ≤ d * (b-k) := by
    apply Nat.le_of_lt
    apply exp_bound
    rw [Nat.pow_mul]
    exact Nat.lt_of_le_of_lt hpow (Nat.pow_lt_pow_left hd (by omega))
  have hlong : (b-k-d)*k < k + d*b := by
    apply exp_bound
    rw [Nat.pow_mul, Nat.pow_add, Nat.pow_mul]
    have h₁ : 2^(b-k-d) ≤ 2*(n+1-k) := by omega
    refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h₁ k) ?_
    rw [Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt hsize (Nat.pow_lt_pow_left hd (by omega)))
      (Nat.pow_pos (by decide))
  let t := b-k
  have hsplit : b = t+k := by omega
  have hprod : k*t < d*t + (2*d+1)*k := by
    have aux := Nat.mul_le_mul_right k (show t ≤ (b-k-d)+d by omega)
    rw [Nat.add_mul] at aux
    rw [hsplit] at hlong
    simp only [Nat.add_sub_cancel, Nat.mul_add] at hlong
    change t*k ≤ (t-d)*k + d*k at aux
    grind only
  apply Nat.le_of_not_gt
  intro hk'
  have htd : t < (2*d+1)*(d+1) := by
    apply Nat.lt_of_not_ge
    intro ht
    have h₁ := Nat.mul_le_mul_left (k-d) ht
    have h₂ := Nat.mul_le_mul_left (2*d+1) (show k ≤ (k-d)*(d+1) by
      have := Nat.mul_le_mul_right d (show 1 ≤ k-d by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega)
    have he : k*t = d*t+(k-d)*t := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    rw [Nat.mul_comm (k-d), Nat.mul_assoc] at h₁
    rw [Nat.mul_comm (d+1)] at h₁
    omega
  have hkd : k ≤ d+(2*d+1)*d := by
    change k ≤ d*t at hshort
    have h₃ := Nat.mul_le_mul_left (2*d+1) hshort
    rw [← Nat.mul_assoc] at h₃
    exact Nat.le_of_mul_le_mul_right
      (by rw [Nat.add_mul]; omega) (show 0 < t by omega)
  rw [Nat.mul_add (2*d+1) d 1, Nat.mul_one] at htd
  rw [show 2*d+1 = d+(d+1) by omega, Nat.mul_add] at hbig
  grind only

-- Each factor from the upper interval is at least twice its
-- corresponding factor in k!, when read from the top down.
theorem twice (n k : Nat) (h : 2*k ≤ n) :
    2^k * k.factorial ≤ n.descFactorial k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_descFactorial_succ, Nat.factorial_succ, Nat.pow_succ]
      have eq : 2^k * 2 * ((k+1)*k.factorial) = 2*(k+1)*(2^k*k.factorial) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [eq]
      exact Nat.mul_le_mul h (ih n (by omega))

theorem length_cost {n k b : Nat} (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) : 2^k ≤ b^(b-k) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  have hb := Nat.descFactorial_mul_descFactorial (n := b) (m := b) (k := b-k) (Nat.sub_le _ _)
  rw [show b-(b-k) = k by omega, Nat.descFactorial_self, Nat.descFactorial_self,
      Nat.mul_comm] at hb
  exact Nat.le_trans (twice n k (by omega))
    (Nat.le_trans (Nat.le_of_eq (he.trans hb.symm))
      (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)))

theorem close {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b)
    (hbn : b ≤ n-k) (he : n.descFactorial k = b.factorial) :
    ∃ y, n-k < y ∧ y ≤ n ∧ 2^(b-k-b.log2) ∣ y := by
  by_cases h : b ≤ k+b.log2
  · rw [show b-k-b.log2 = 0 by omega]
    exact ⟨n, by omega, Nat.le_refl _, Nat.one_dvd _⟩
  have hv := factorial_two (b := b) Nat.lt_log2_self
  rw [← he, show b-(b.log2+1) = k+(b-k-b.log2-1) by omega] at hv
  have hx := locate_two (by omega : k ≤ n) (by omega) hv
  rw [show b-k-b.log2-1+1 = b-k-b.log2 by omega] at hx
  exact hx

theorem gap {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hb : 512 ≤ b) : k ≤ b.log2 + 1 := by
  have hne : b ≠ 0 := by omega
  have hl : 9 ≤ b.log2 := (Nat.le_log2 hne).mpr hb
  obtain ⟨y, hy, hyn, hd⟩ := close hk hkb hbn he
  apply bit_gap hk hkb hbn Nat.lt_log2_self
    (Nat.lt_of_lt_of_le (quadratic_lt b.log2 hl) (Nat.log2_self_le hne))
    (length_cost hkb hbn he)
  · have h := Nat.pow_sub_le_descFactorial n k
    rw [he, ← Nat.descFactorial_self] at h
    exact Nat.le_trans h (Nat.descFactorial_le_pow _ _)
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b-k-(b.log2+1) ≤ b-k-b.log2 by omega))
      (Nat.le_trans (Nat.le_of_dvd (by omega : 0 < y) hd) hyn)

-- Below 512, the exact factorial bound sharpens the two size estimates.
-- Between d and b-2d, k*(b-k-d) is at least d*(b-2d).
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem medium {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hb : 44 ≤ b) (hb' : b < 512) :
    k ≤ b.log2 + 1 := by
  have cert : (List.range' 44 468).all (fun b =>
      let d := b.log2 + 1
      decide (b.factorial ≤ (b+1)^(b-2*d+1) ∧ b.factorial ≤ 2^(d*(b-2*d)))) = true := by
    decide +kernel
  let d := b.log2+1
  have hm : b.factorial ≤ (b+1)^(b-2*d+1) ∧ b.factorial ≤ 2^(d*(b-2*d)) :=
    of_decide_eq_true (List.all_eq_true.mp cert b
      (List.mem_range'.mpr ⟨b-44, by omega, by omega⟩))
  have hlow := Nat.pow_sub_lt_descFactorial hk (by omega : k ≤ n)
  rw [he] at hlow
  have hk' : k ≤ b-2*d := by
    apply Nat.le_of_not_gt
    intro h
    have h₁ := Nat.pow_le_pow_right (by omega : 0 < b+1) (show b-2*d+1 ≤ k by omega)
    exact (Nat.not_le_of_gt hlow)
      (Nat.le_trans hm.1 (Nat.le_trans h₁ (Nat.pow_le_pow_left (by omega) _)))
  apply Nat.le_of_not_gt
  intro h
  have hprod : d*(b-2*d) ≤ (b-k-d)*k := by
    have h₁ : d ≤ k := by omega

    have h₃ := Nat.mul_le_mul_left (b-2*d-k) h₁
    have h₄ : b-k-d = (b-2*d-k)+d := by omega
    have h₅ : b-2*d = (b-2*d-k)+k := by omega
    conv => lhs; rw [h₅, Nat.mul_add, Nat.mul_comm d (b-2*d-k)]
    rw [h₄, Nat.add_mul (b-2*d-k)]
    exact Nat.add_le_add_right h₃ _
  obtain ⟨y, hlo, hy, hd⟩ := close hk hkb hbn he
  have hypos : 0 < y := by omega
  have hbase : 2^(b-k-d) ≤ n+1-k := by
    have hx := Nat.le_trans (Nat.le_of_dvd hypos hd) hy
    rw [show b-k-b.log2 = (b-k-d)+1 by omega, Nat.pow_succ] at hx
    omega
  have helem := Nat.pow_le_pow_right (by decide : 0 < 2) hprod
  rw [Nat.pow_mul 2 (b-k-d)] at helem
  exact (Nat.not_le_of_gt hlow) (Nat.le_trans hm.2 (Nat.le_trans helem (Nat.pow_le_pow_left hbase k)))


-- Row b-9, column k-2 gives the last top endpoint whose product is
-- below b! or below b+k. Two strict comparisons per entry certify the entire row.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k) (hb : 9 ≤ b) (hb' : b < 44)
    (he : n.descFactorial k = b.factorial) : False := by
  let rows : List (List Nat) := [
    [602, 72, 26, 15, 14, 15, 16],
    [1905, 154, 45, 22, 15, 16, 17, 18],
    [6318, 342, 80, 35, 21, 17, 18, 19, 20],
    [21886, 783, 149, 56, 30, 20, 19, 20, 21, 22],
    [78911, 1840, 282, 92, 45, 28, 20, 21, 22, 23, 24],
    [295260, 4435, 544, 156, 69, 39, 26, 22, 23, 24, 25, 26],
    [1143536, 10936, 1070, 267, 107, 56, 36, 26, 24, 25, 26, 27, 28],
    [4574144, 27556, 2140, 463, 168, 82, 49, 34, 26, 26, 27, 28, 29, 30],
    [18859677, 70853, 4344, 815, 268, 122, 69, 45, 33, 27, 28, 29, 30, 31, 32],
    [80014834, 185687, 8946, 1451, 433, 184, 98, 61, 42, 32, 29, 30, 31, 32, 33, 34],
    [348776577, 495487, 18677, 2614, 706, 278, 140, 83, 55, 40, 32, 31, 32, 33, 34, 35, 36],
    [1559776269, 1344957, 39495, 4757, 1162, 426, 202, 114, 73, 52, 39, 32, 33, 34, 35, 36, 37, 38],
    [7147792818, 3710633, 84546, 8745, 1928, 656, 294, 158, 98, 66, 49, 39, 34, 35, 36, 37, 38, 39, 40],
    [33526120082, 10397339, 183102, 16225, 3226, 1019, 431, 222, 131, 87, 62, 47, 38, 36, 37, 38, 39, 40, 41, 42],
    [160785623545, 29568649, 400982, 30375, 5440, 1594, 636, 313, 178, 114, 79, 59, 46, 38, 38, 39, 40, 41, 42, 43, 44],
    [787685471323, 85290742, 887517, 57353, 9237, 2508, 945, 444, 243, 150, 101, 73, 56, 45, 39, 40, 41, 42, 43, 44, 45, 46],
    [3938427356615, 249391642, 1984548, 109178, 15794, 3971, 1412, 633, 334, 200, 131, 92, 69, 54, 45, 41, 42, 43, 44, 45, 46, 47, 48],
    [20082117944246, 738821757, 4481309, 209472, 27183, 6324, 2120, 908, 462, 267, 170, 117, 86, 66, 53, 45, 43, 44, 45, 46, 47, 48, 49, 50],
    [104349745809074, 2216465269, 10215173, 404947, 47081, 10125, 3199, 1307, 640, 358, 222, 149, 107, 81, 64, 52, 44, 45, 46, 47, 48, 49, 50, 51, 52],
    [552166953567228, 6730493990, 23498234, 788550, 82042, 16296, 4850, 1892, 892, 484, 291, 191, 134, 99, 77, 62, 52, 46, 47, 48, 49, 50, 51, 52, 53, 54],
    [2973510046012911, 20678209930, 54529901, 1546351, 143801, 26362, 7387, 2748, 1248, 655, 384, 246, 168, 122, 93, 74, 61, 51, 48, 49, 50, 51, 52, 53, 54, 55, 56],
    [16286585271694956, 64252006060, 127618907, 3053038, 253482, 42853, 11300, 4009, 1751, 891, 508, 318, 213, 152, 113, 88, 71, 60, 51, 50, 51, 52, 53, 54, 55, 56, 57, 58],
    [90679869067935485, 201840008712, 301130984, 6067426, 449268, 69987, 17356, 5869, 2467, 1216, 675, 412, 271, 189, 139, 106, 85, 70, 59, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60],
    [512962802680363491, 640802084316, 716214217, 12134850, 800503, 114824, 26765, 8625, 3488, 1664, 900, 536, 345, 236, 171, 129, 101, 82, 68, 58, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
    [2946746955341073479, 2055394684174, 1716609146, 24419522, 1433667, 189217, 41435, 12718, 4946, 2285, 1202, 700, 441, 297, 211, 156, 121, 97, 80, 67, 58, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64],
    [17182339742875652406, 6658680875132, 4145158592, 49434817, 2580444, 313142, 64386, 18817, 7035, 3147, 1611, 916, 566, 374, 261, 191, 145, 115, 93, 78, 66, 58, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66],
    [101652092779175702171, 21780986680939, 10082266253, 100657592, 4667012, 520381, 100413, 27931, 10037, 4346, 2165, 1202, 727, 472, 324, 233, 175, 136, 109, 90, 76, 66, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68],
    [609912556675054213027, 71919233429602, 24696407770, 206113782, 8480523, 868259, 157154, 41590, 14361, 6018, 2917, 1582, 938, 597, 403, 286, 212, 163, 129, 105, 88, 75, 65, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70],
    [3709953246501409085691, 239650841187744, 60909385538, 424372640, 15480662, 1454378, 246801, 62118, 20604, 8355, 3940, 2087, 1212, 758, 504, 352, 257, 195, 153, 123, 102, 86, 74, 65, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72],
    [22869687743093501007951, 805700234291879, 151227271824, 878423801, 28384861, 2445460, 388883, 93055, 29642, 11628, 5333, 2759, 1570, 964, 631, 435, 313, 234, 181, 144, 118, 99, 84, 73, 65, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74],
    [142821154179615294686593, 2732299854169813, 377916861466, 1827750939, 52271408, 4127198, 614752, 139804, 42756, 16221, 7235, 3655, 2038, 1229, 791, 537, 382, 282, 216, 170, 138, 114, 96, 83, 73, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76],
    [903280290523322408635610, 9344334059477253, 950410590495, 3822337347, 96666098, 6990703, 974893, 210632, 61829, 22682, 9837, 4853, 2650, 1570, 994, 666, 467, 341, 258, 201, 161, 132, 110, 94, 82, 73, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78],
    [5783815921445270815783609, 32221293803785010, 2404956532133, 8033148309, 179502910, 11882792, 1550795, 318214, 89632, 31789, 13403, 6456, 3453, 2009, 1252, 826, 572, 413, 308, 238, 188, 153, 127, 107, 93, 81, 72, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80],
    [37483411234209726053065806, 112002075794671361, 6122369740078, 16964288246, 334667114, 20268015, 2474345, 482035, 130251, 44651, 18299, 8604, 4508, 2576, 1580, 1028, 702, 501, 370, 282, 221, 178, 146, 123, 105, 91, 81, 72, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82],
    [245795164849461258960674063, 392387855098338514, 15677855875390, 35993935509, 626408699, 34686768, 3959530, 732106, 189725, 62852, 25033, 11489, 5896, 3308, 1997, 1280, 864, 608, 445, 336, 261, 208, 169, 141, 119, 103, 90, 80, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84]]
  let z := fun b k : Nat => (rows.getD (b-9) []).getD (k-2) 0
  have cert : (List.range' 9 35).all (fun b =>
      (List.range' 2 (b-2)).all (fun k =>
        decide ((z b k < b+k ∨ (z b k).descFactorial k < b.factorial) ∧
          b.factorial < (z b k + 1).descFactorial k))) = true := by
    unfold z rows
    decide +kernel
  have row := List.all_eq_true.mp cert b
    (List.mem_range'.mpr ⟨b-9, by omega, by omega⟩)
  have pair := of_decide_eq_true (List.all_eq_true.mp row k
    (List.mem_range'.mpr ⟨k-2, by omega, by omega⟩))
  rcases Nat.lt_or_ge (z b k) n with h|h
  · exact (Nat.not_le_of_gt pair.2) (Nat.le_trans (Nat.descFactorial_le k h) (Nat.le_of_eq he))
  · have hl := pair.1.resolve_left (by omega)
    exact (Nat.not_le_of_gt hl) (Nat.le_trans (Nat.le_of_eq he.symm) (Nat.descFactorial_le k h))

-- Given a multiple y in the product, the k-th root of the product is
-- strictly between y+1-k and y+k-1. Bracket it between consecutive
-- multiples of M with a margin k-1 on each side.
theorem separated {b n k : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial)
    (hs : let M := 2^(b-k-b.log2)
          ∃ q : Nat, (q*M+k-1)^k ≤ b.factorial ∧ b.factorial ≤ ((q+1)*M+1-k)^k) :
    False := by
  obtain ⟨q, hq, hq'⟩ := hs
  obtain ⟨y, hy, hy', r, hr⟩ := close hk hkb hbn he
  rw [Nat.mul_comm] at hr
  rcases Nat.lt_or_ge q r with h|h
  · have hl := Nat.pow_sub_lt_descFactorial hk (by omega : k ≤ n)
    rw [he] at hl
    have hm := Nat.mul_le_mul_right (2^(b-k-b.log2)) (show q+1 ≤ r from h)
    exact (Nat.not_le_of_gt hl) (Nat.le_trans hq' (Nat.pow_le_pow_left (by omega) _))
  · have hu := Nat.descFactorial_lt_pow (by omega : n ≠ 0) hk
    rw [he] at hu
    have hm := Nat.mul_le_mul_right (2^(b-k-b.log2)) h
    exact (Nat.not_le_of_gt hu) (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) hq)

-- The integer Newton iteration just supplies a candidate quotient.
-- Only the inequalities checked at the end matter to the proof.
theorem block (s len : Nat)
    (cert : (List.range' s len).all (fun b =>
      (List.range' 2 b.log2).all (fun k =>
        let F := b.factorial
        let M := 2^(b-k-b.log2)
        let z := (List.range 24).foldl (fun x _ => ((k-1)*x+F/x^(k-1))/k)
          (2^((F.log2+k)/k))
        let q := z/M
        decide ((q*M+k-1)^k ≤ F ∧ F ≤ ((q+1)*M+1-k)^k))) = true)
    {b n k : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hgap : k ≤ b.log2+1)
    (hlo : s ≤ b) (hhi : b < s+len) : False := by
  have row := List.all_eq_true.mp cert b
    (List.mem_range'.mpr ⟨b-s, by omega, by omega⟩)
  have pair := of_decide_eq_true (List.all_eq_true.mp row k
    (List.mem_range'.mpr ⟨k-2, by omega, by omega⟩))
  exact separated hk hkb hbn he ⟨_, pair⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below128 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 128) : False := by
  exact block 44 84 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below192 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 192) : False := by
  by_cases h : b < 128
  · exact below128 hk hkb hbn he hg hl h
  exact block 128 64 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below256 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 256) : False := by
  by_cases h : b < 192
  · exact below192 hk hkb hbn he hg hl h
  exact block 192 64 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below320 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 320) : False := by
  by_cases h : b < 256
  · exact below256 hk hkb hbn he hg hl h
  exact block 256 64 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below368 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 368) : False := by
  by_cases h : b < 320
  · exact below320 hk hkb hbn he hg hl h
  exact block 320 48 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below416 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 416) : False := by
  by_cases h : b < 368
  · exact below368 hk hkb hbn he hg hl h
  exact block 368 48 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below464 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 464) : False := by
  by_cases h : b < 416
  · exact below416 hk hkb hbn he hg hl h
  exact block 416 48 (by decide +kernel) hk hkb hbn he hg (by omega) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem below512 {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b) (hbn : b ≤ n-k)
    (he : n.descFactorial k = b.factorial) (hg : k ≤ b.log2+1)
    (hl : 44 ≤ b) (hu : b < 512) : False := by
  by_cases h : b < 464
  · exact below464 hk hkb hbn he hg hl h
  exact block 464 48 (by decide +kernel) hk hkb hbn he hg (by omega) hu

/-- The gap-two case. Only the integer square root of b! needs testing.
One of the two consecutive factors must pass the power-of-two test. -/
def H1 : Prop :=
  ∀ b : Nat, 512 ≤ b →
    let r := b.factorial.sqrt
    let M := 2^(b-2-b.log2)
    (M ∣ r ∨ M ∣ r+1) → b.factorial - r*r ≠ r

/-- For the remaining logarithmically many lengths, separate the k-th
root of b! from multiples of M. This sufficient condition involves
ordinary powers alone and can be checked one b at a time. -/
def H2 : Prop :=
  ∀ b k : Nat, 512 ≤ b → 3 ≤ k → k ≤ b.log2+1 →
    let M := 2^(b-k-b.log2)
    ∃ q : Nat, (q*M+k-1)^k ≤ b.factorial ∧ b.factorial ≤ ((q+1)*M+1-k)^k

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H1 := by
  intro sq higher n k b hk hkb hbn he
  apply Nat.le_of_not_gt
  intro hb
  by_cases hs : b < 44
  · exact small hk hkb hbn hb hs he
  by_cases hm : b < 512
  · exact below512 hk hkb hbn he (medium hk hkb hbn he (by omega) hm) (by omega) hm
  have hbig : 512 ≤ b := by omega
  have hgap := gap hk hkb hbn he hbig
  by_cases ht : k = 2
  · subst k
    have hl := Nat.pow_sub_lt_descFactorial hk (by omega : 2 ≤ n)
    have hu := Nat.descFactorial_lt_pow (by omega : n ≠ 0) hk
    rw [he, show n+1-2 = n-1 by omega, Nat.pow_two] at hl
    rw [he, Nat.pow_two] at hu
    have h₁ := Nat.le_sqrt.mpr (Nat.le_of_lt hl)
    have h₂ := Nat.sqrt_lt.mpr hu
    have hr : b.factorial.sqrt = n-1 := by omega
    have test := sq b hbig
    dsimp only at test
    rw [hr] at test
    obtain ⟨y, hy, hy', hd⟩ := close hk hkb hbn he
    apply test
    · rcases (show y = n-1 ∨ y = n-1+1 by omega) with h|h
      · exact Or.inl (h ▸ hd)
      · exact Or.inr (h ▸ hd)
    · have heq : (n-1)*n = b.factorial := by
        rw [Nat.descFactorial_succ, Nat.descFactorial_one] at he
        exact he
      rw [← heq, ← Nat.mul_sub, show n-(n-1) = 1 by omega, Nat.mul_one]
  · exact separated hk hkb hbn he (higher b k hbig (by omega) hgap)

end OMA.R_Erdos373_erdos_373_variants_suranyi_R2_H1_R1
