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
For b from 512 through 4095, use a collection of moduli and bit masks
to certify that b! is not represented by the consecutive product.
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

theorem periodic (p x k : Nat) :
    (x % p).ascFactorial k % p = x.ascFactorial k % p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, Nat.mul_mod, ih,
      Nat.mul_mod (x+k), Nat.add_mod (x%p), Nat.mod_mod, ← Nat.add_mod]

theorem sieve_sound {b n k p : Nat} (hkn : k ≤ n) (hp : 0 < p)
    (hmissing : ∀ x < p, x.ascFactorial k % p ≠ b.factorial % p) :
    n.descFactorial k ≠ b.factorial := by
  intro h
  apply hmissing _ (Nat.mod_lt (n-k+1) hp)
  rw [periodic, ← Nat.add_descFactorial_eq_ascFactorial,
      Nat.sub_add_cancel hkn, h]


-- A pair (p,m) stores a modulus and a binary mask. Every possible
-- product modulo p must be marked. For each b in the interval there
-- must also be a mask where the bit for b! is zero.
theorem verify (k lo : Nat) (ts : List (Nat × Nat))
    (covers : (ts.all fun t =>
      decide (0 < t.1) && (List.range' 0 t.1).all fun x =>
        ((t.2 >>> (x.ascFactorial k % t.1)) % 2) == 1) = true)
    (test : (List.range' lo (4096-lo)).all (fun b => ts.any fun t =>
        ((t.2 >>> (b.factorial % t.1)) % 2) == 0) = true)
    {b : Nat} (hl : lo ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial k % p ≠ b.factorial % p := by
  have mem : b ∈ List.range' lo (4096-lo) :=
    List.mem_range'.mpr ⟨b-lo, by omega, by omega⟩
  obtain ⟨t, ht, hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp test b mem)
  obtain ⟨hp, hs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp covers t ht)
  refine ⟨t.1, of_decide_eq_true hp, ?_⟩
  intro x hx eq
  have bitOne := eq_of_beq (List.all_eq_true.mp hs x
    (List.mem_range'.mpr ⟨x, hx, by omega⟩))
  have bitZero := eq_of_beq hn
  rw [eq, bitZero] at bitOne
  contradiction

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude2 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 2 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4111, 0x6de0f788b75df14e72093afa2d8ee935a0f6290994cac3ff6c8d0a7cd96f88720633a81b88b1ed4c0972c95798f5143e4bac52465517cb7bfff21402b354d5f97b36b4b0d49fdaf93358a2e7da8da9e94578eb3889686b01cf84406dff4074239d7322ef94b76ebb81bda99c2e01bc116957e35fe3ba9c381874f7e98937a979b930b509b7340868f3f1e3511c029c0ab4bbe13fc5e335213f1144896b045d98a31de8fe8024feef063f94f4b7719470aeb43527520c5d7299b052036a79694990b02a6a995febd80010960baacedae516c1eba8730ab658b7e6a4397713f519cfd8f704b260d7a764801e566b37b5c87d29b44725d051b7d8c6b8228977087c2408a5548893c89938363eaeccab3c115404740876d10ce999da5b8f2d8ed360668e102b89b9cc52b5a01c89e7c7295df6eb92ccd315ad23e2e165eae675797e0fee3c1ff6b0530ca5c3845a27e8c3b6c30941416e8727d3d9a4b2bde77f1817bf759939f35702f0c66f2506246ca2fe385f42d9e945c5885967e7e51913be45c7551c5d82376758181965ee5c5d6864bd05e380bac9db9f5b099cf0bf15306366510217e7011842b2da64341b1e897d7d6f3c923ce81ba5de3c5acf35f29007c3880f81615198a85978b83b4a5734ccb62890456b1c186ec7fa52b5cc626e2bf78e99f9348e4b0e25a46668cf7491efd1dfd577c32acc8a8393e366ec36eed55aef),
    (4219, 0x4d087d8b7c71b0743958887eb5f1a555a89d6732fbdbbf93925ef340787522f68a69d4984728e3d87753526b303f23b1410d06145d0b960ff3778d41a1d301996dce4f0e12b1a3f182c0f84b228ab12730f1f61b4f630236b8ea6cd90e9c20c6e2ea454dbae2f736ffacb21a46f9b752d9f57744b7090dbb528320058eca3efcd7910af3615eec298107591cbff67d6a449ede25ba22a0c96a24c13b4f659401262171449abb517139f78d1ec99351c5277e721a4f20e1e636e55d765bc1f97ce074e56f1e1b1892ccfe68f4fa9c22601f2c5e8baf3e9efae47607e6536a6a23c871d63bcda8d35d2176a3c3fa610b6c6c04484166328dd4aab4e0a503ddcac7a3e4e3825c83de98761794f32d252003c1b788452891b6255bdbc15f7e085327e42b15103ba8faa9bc2902b1a1e54241ff4a83614e784199c33bfbf0071d42760ee158b02d8c11358c52eca4d9dceac199f8ad502033617cdd124baf492d7745c51fef7ee36152f9b7aca667191b38e521d59966575084ae2db107e81150096709729d796e8735fa240b3e15e0cbf6e814c7a25851ac5bc65bfd5dfa07dc92e2b7bd456659951ed638c9d9c666b284982d5e4e204201d7174452db428b6dd1305e4cfefd52b8199f2a311936b22d7394ddf392fcb95e23e46f51c7fc0808cf199f78635e4fab401f6f561e9cafdaf09aa83a88fdd5caf606cd7be0415f090956e49dbad77b849f0ffed6d2cc3585e47),
    (4261, 0x17ec9d39af45b6d3d7e68637f1600346dc4265c5613c872cc9b860d9e1f543e4addbdcaa880c219f3a2ffd35cd6c0896dd051463e656c54b4ef6bd3bee2b2332784d42481c7729e147ec9c950ba54b492ab4ab425a3d2926d0be78078bb189a848f0f6bced4871fcc7eabba19bd11082b4be24e111d807cd24d758bdd4621f12cc0a696450810a2696503348f8462bbd1aeb24b3e01b8887247d2d41088bd985dd57e33f8e12b73d6f0f1215918dd1e01e7d0b6494bc5a42d52d5492d2a5d0a93937e28794ee381242b21e4cc4d477dcbd6f72d2a36a67c628a0bb691036b3acbff45cf9843011553bdbb527c2af879b061d9334e13c86a3a6423b62c0068fec6167ebcb6da2f59cb937ef94df5a3d03816478ad733fa8aebc509c5319deeae79396e39cf3ecc6e3344ce13dc59aef4a314c514d2613f44207a2f7ff0874c0c9dad672c45d14fc837409246a340e993cf72350203ebda804cc4a42c57a72e8197bfb5c7dc441b6ea8d4fbe2d7b7178b255f7023eb9cf143b01b2fe40b8131725e5d029f1e41e3dd66f26792d1533f477717e6545a4f327b35de3c13c7ca05d3d274640e813fa6c06e1479cebe2077d5268f476f5a3ef958abb6c111df1d6fef4c0ba72f51a12919900adebe020562779e4cb8162b124817609f945d11a735adc98197087ff7a2f02117e43259451946297bacd1de43991663b19be79ce3b4e4f3abbdcc651c851eba8afe675a8f1340e05e2d7d94f),
    (4271, 0x32728e4702e9eec34c0d1788ffdf862c816786fe16b5297599796cb351350d48b1bc05e80ce93e2e0a85beebcaf5259489f260160eee6112a8b97a1fef6abaa7f13d9f56c47be4886bee5a167c719299b4108b3838b9dce3fef122b504fd07b9cfdff71ac61f29fcc5926b02d9bab7f170387aef4e4dba25c6bf7119fccbd27d0bae58fcbbf8116072c517a0da166033b8814e2dd126c68450f1f8b80951325f94db2e603583ce53880206310fa06fa95db8401c623171f1977be9335b38e0cbd2c414f76c10ee4a8321b80d51548403d0b1755bbcc447cbfcd8376b2da85614412f57c5c1b467f42fe13976a7a9ba9964b0b328b5a94bc04f0cbf65cf0200770ba7e69e44345f8ec758d915a4c06ced411b327022664c534455be700da473f7326cfcfb1a060256be18eeef4b7c11f7b2d9f09a7d99467294371341618ab663ef522b412cf24292abf3558abac530ac26a68dc3fc886cb99c7d76975ce158e0a5880da63cd87218aa50171ee10f5dfab6826b1bb515905117a7b41cbcd6ffd29c7ad24351f7132ead0e9f57a73c4b3971632dc31a15068f4a8b3710753db4a1c6b40094c2c7d21a1775f657522729be92a0450f788717f5aae7b1e4c39a4fee5af8e578c5169141c662c9eec03c4e9a9bcaf35ca2ae55302ab6bdb0cb7d2bb5083992ae797d3713d6b19d6641a6f064b21077c12d0888e78295bf9fa720c0c9b31031da4ff18255dd35cd99bbf1b3277d48c9fcda57),
    (4409, 0x5ad937bc444bbe875e222283636cf76344d3fda0c459984382544805970ce9e06bf197c33029a78724388fb2a4c0a161266414f5c8ca760b8495a87dacfacc003e34ab759ad815dcefa085fa6dc96835b8d9a8a8e3813b86a85c23a8f2dad3a901402c7bdf5c394bab162dbf9569ef36af9600c42c8c842d73b720ef7c566b832b83dedd1c107b46f1ad63d8b7820e2edef07530759a8fbdc13b73ad084c4d08c01a7d5b3de5aa7f6d1a3574a70ebef78d00a02572d6d3c5710e8558772071c54566c76b05a4ed97e8417dceea06d66bb54b1f000cd7cd6f856a48741b94c4ebca099921a140c9537c47093879650330fa63f581e5cc3a68048a9070866688c16ff2c8b1bbcdb1b051111eb85f74888f7b26d69ce3811767a7a1bcae98558427ebd87da3f19379801e76de91e786ddd5c995bc4fd4174bcb817dd9c472b54c0a88c4ef58a6d8a64f8dd2410261504de42adaa6ab27f01e97348bd98b12791ce78eae83772d97fcbb5f3cc8fed63d0055e16159e484e5d06109e33b0e8a6b5910f9bf2fb477387cced15e48ca904ea6b9b7a756f442512b9f7468bf43cdf6785fa2c5df3a914845ed5cbdb3acae412a624f516e67c39dc5be9fb3e1135aca2e1b98f210c174e424f350d0f540178d6fe2679f5ba7fd369dd82eae3ce713c91a337a259d2f01fc9aacab6a84f64150c81049763e4ca36ca35ee4622a0655a9c47377d03a7a5d057e47b53275776c3cf12f6dcf0033d931f8b7c37afc8435432ea7b0bcbcdd1038e7),
    (4649, 0x898330f92123e1ac87342e14fa400a5b4b7f3f687c66d14e08e6a448c66fe7987c610af716d518a0df230005a4ee344202ca9811e05ede12e5baa28a0b6ae3df36026c8d89311651097356c629825a1f78ad0dd25dfc7ad216a6b0906efaf6a42a74390b94f87235fa8cd97563d7dbcc9be730eeaa2818cf5631a8d64011cbf88e964582f540eb8ae9adf42bc96aadac8edc4d6d55a4f50bed65d475c0abd0689a5c47f4e2009ac5631abcc605155dc339f64cf6faf1aba6cc57eb1387ca74270b95095bd7dd8243595a12d78fee92ec2d47be16906518dab3a4229a23246c4d901b3ef1d5b414515769d21ede81e20654d0108b1dc96800313ec1462ada3bd4218f8679fd98c48959c41ca2d98f85bf3fb4b6940097ca1d0b384d61f12127c330645d77e5e377df03909d7d009728d46ff2bd5d9a255f2a71c62e3bfe13b89e749476cc9698a40825568adbecdbf38dc305d882f300ad3418bc265be943b4c1a66eeccc0f0e2973a27295ff73fe28fe0e1d78fe87e1b44bca8dcdd4c8407c1b5ba72781a06c8c5b32d25554643a18ffbc1c4f9c72d3077d11cba662145a99fd489ecd6d9a7eb250d8bf0d769c998e7cca5d1edf6f174a67ce33272dd61fa36149afcb36d66f2257f32b4508ccba7117dc1969c73e4707bfe30b84c55549699b4626c0b03c9cbb5b07c0426576762a7a45b0fc2fe3d70e0fe28ff9dff529c8b9d28e1e0666eeccb065b852fb4c87a30596a019e82374187639fb66fb6a2d548204a32d266dc525cf23b90ffb8e8c71ca9f548b3757a9fec5629d2017d721381f7dd8f4fdd7),
    (4507, 0x457e1c1cc71015a731a5ecd4c13ff3ef704c2c6273f6f77a01abc1d2d46d7ae4d177caca87307a0f0e30b9bdccda0e1166964296417c308171731ef253ff7e8e538f954c19ded41994b8cac51682435d72103ee6314352077cb3cdba853da597961be2293201d2c85a11a9b749f603b95a63c1a4bc8c89a7ebe373ae861ea366d9dec662dd9e5215709383aed369147c6de2af6b0c89733908c932750f3d1462705034dd9d85b4f8734ac47f20da24d4ef4bd968ff66d7704f2c2cb486bd449865823f6a7ae73107ef628a7b7d2eb959c5accfa908cf9aac1c6b1d02006b610e62e2fde782fb2d7b2d32ef1f499884c5e71e1f43e63d595822e9b14293a968f854ff4221206373979be2106006f9a990b4e634afee398f8f02b916d71705003eb1932ddc856b32560cd5dbf7f54112eb54d7a949538b73002e03ea3df3201a7906e832d304d853230054284d3c3615b7c7056c23c87c01de8a4570ab49f0044c3c6eb7f9598bbc105ecd5114783b3cc1bd2235c66588aa67d3737cdbdd617042723eea3eb8a3f376d7c15f7749283c9b3614d7b2e7896970e5398aa9015036152a352a77db3034fcc9046ad4ead5e4fd5fdaab98d63c5a5b862c8535e4c9b0fadb44415f05244c0eb8a0ea20ec6f7c5e5109304c4d066abb966714eed09f30c8f875dd53217df08b995804a270f377fc1b4abc576ba11ff07b0ef257c70495e4f0d37af57fcecd7937cd2cfa27d869fecc10ea0fe2ffcc4b8d5b5a85354a2ddf5404091533e56cca57b112cd9ca0ffd7c5c525d),
    (4099, 0x69f59133e74e420d9be3b7ba4718b6875eae64ad7b708dafe67c1c50a680ea1d0c0dde8299f4da2753b33d1c251b50083d35924e0ae533d07718174e9a9989ac305522be5345a5ce0eae11e628c9efbc6e0fd09e1544e51fc45afa5185c2dd76d87c9262eed2fb24ae1cc2a42999638098dba996ecbef537d974ac8410eeda9cd8d4911efbd95a2c826a105912cd449cdfc72ccd7b5798f15b6416911736d83c9228978bceb414bb80eb1baaf0de81f138410d9d730ef151f18b4ba6b0576abe794dccd4d1a2fce23e866b15f1b6ca687dfea4eb78e86646a3749a0cd7d089f9e8f51fd35eb8f8330149de24295b3150a3d25ce3b4424704c9f7b1a3066eca0d00719c101634991c9958cde4a03625e7e00ef72daeeb7910a95ac1a634e50edd081800aee7be24e900fe8c5f072fbf0445c32b1c706ff6bc3b2a33545452805204de8b3b50883b49b02c62d40a77c9c3775194d2b8a76f3f66db30e9eb7b11546fe83bcd303ca540631d3fcf1f03dd96965a8182c358e569d505840e96c5fc1155df01725a3f797d51a56394f2f9fa965a5910fc1c300d1ce7f56b0fcd308fa02755dc84a1a3cc92640c246b8ad359d444f1b046bf52e72fc9b48fbbd48cba137ed7fad75754ceac8f0a4027c71cacf1777c082c7c173a03fda36e08622bff9fbd123d634e69f295abdd84a2292c423fe0616e4feb6133959b1d9b4e5fdf19c7f)]
  refine verify 2 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude3 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 3 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4157, 0x1f9deef93f63877ee96f76bbf337e3fbeff7c7f58a7d8c219fdffaf36feefb4e17dc8cc5b9f4f9dbf956e87b59aeaa8db7d5e5dfcc76deff9d7de75cb0bbcf7abbb49d2be607f2ed6f9c4febdcd75ebcddff45762fb762d7edefbd8ba5f74ec15a7f9ff77fc9f71e6ed0b6de2f5fdfab77fca06dfd9bf1f90adf75a5938cdf58ae747af7bc767fef3e5efaae15fd6c58395f0f47ecaefabffd04e53fefbfbba1eae63bb25dbcf3f3878fd78715fee1fbfffb0fbffd6dedb4bfaeffded7fddffe3bb7bb4e7fa27d3eb77eff574df1f7d53cf7fbeff7fc3f565f6ca5e5f7bbfeff3352fbb39ffcfffe76ee68b03f7b559dbe3557ca77be4df7bf593b21fce7cfd154ffaeeffddd7fcaa2fcf9cfe13726bf7bec9f7b94faab1f6e6ab7bf03459ddb9fffcffe7377d2b33fdff77be9e94dbe9abf0ffbfdf7fbcf2afbe3ecbabfdfbb5f2f917f9cb77b771ffeeffadeffdd7f4b6dedafff7c37fff7e1dfea387afc7873f3cf6e937719d5e1777f7dff29c82fff57dd4df8bc3ea7068dafea1d57de9f3dff9b8f7bd78b9d46becc72696bbed427e3f66fed814ffbb57efebd1edb42dd9e3be4ffbbfe7f96a0dcbbe9746f7dedfad1bb7d1ba8bfeecf5ebacef5fc8e7dadd3f819f52e4b7757bcf7434eb9efae7fdedb8cfee9eafb6c555d66b785daa7f6e7cbe768cc4efa1cb7ddfdb3d7fefe610c6f946bf8fbfdf7f1fb33f75bbda5dfb871bf27ddee7f),
    (4127, 0x47874ddfe87717efcfcd0797695daef8fff7b52edfbe62df3a9f31bcafbfee6b0ebeb4eeffcfe2727adee2b89dd4f684577d265e7ffd6f7fe9d6df7ff887fcbd7e9d55dabbdd56fff9b77dfafebabbed35c71f1c2cf9dd7bedeed26ec3aa7dd3fb4bdfd8b72b2747c7f36fa2bf617cace22dd9fbfb7f9e47f43df97e9ddeafbf278be55a315fa79ffcff73cd5fe9a8ffe546af2bd74fc7dd57f3fbaff56df3ff7e6ed0e7ffc5ccdf53df6b6f5ff7dddfb373ecf37a9f4fcf7772fb83d2b61397f7bf9fecea73377f7b625aa7e94ffcbbebfd7f7c5a7fababdfcfef9a7df52fbedf288720bac5dfffae3fd3afd19fafb969b82d2ffffbf9539f7d8ff59bee71bbe76ff6e7dd8e77d9aff1bef9ca9fdffff4b41d969df5f98bf5cbfc75fffba35d04e114fb7df4afbe59f7f3fbd5d5fe5a3efebfd7dd3ff297e55a46defeecce5737f9fdefe9c86d4bc1df4eeef3f2f95ecf37cecdfbbbeffaf6d6fbcafb33a3ffe70b767effcfb6aff5dfcfeabbe3f2ebd4f562a7ff1597fab3ceff3ff9e5fa8c5aa7d1e4fdf57bb97e9fbc2fe279fedfdf9bb447353e86fd45f6cfe3e2e4d4ed1bfbd2dfcbbe55c3764b77b7debb9f3438f8e3acb7dd5d7f5fbeed9fff6abbdd5baab97ebd3fe11ffefb6b97fef6bffe7a64beea216f2bb91d477b5e4e47f3ff772d7d70d677fdf53d8cf95cfb467dfb74adefff1f75ba96e9e0b3f3f7e8ee17fbb2e1e3),
    (4099, 0x4e4e92f74edf6ddff3f38e5d3892f391df5fcbfa67e631917aebffb18da2bdc3ffcbbbfd5a7cbd6dbd95eecd6afc3bed7b0d09fdcf3743eded7f77795439aed6fdbff3bdfb54337ffc765124ef79dedb7733775effd7f4ef47cadb29dc8d5cea7e5aeadefea57afed3b7657cf7a77cfbef6ddcc3d7bab7bbedd61ebab73c6fddffc3e3bec1dba59f99022f8e96e8afadedbfe7fd5fd6ea7e533d6b5f333db567f7cfdf9fdbceeab6cff6fdde3afd151a5fdb7fd135f6be377dff9b7fb757df177fbffc50edf7a7fdbff78896f9effeb8d5cf747f7afc7cbf1f963f56ecfbbff6f8f57fa4486adfeeb92dfb21df30eed537fd9da7ffcf7fffd756bbbfdb4777edfb7eee2dbfddd6aebfffef3ffe5b9bfecab770cfb84dfb49d77fb561225feaf1f6ffddf376afc69f8fd3e3f5efe2ef3ab1d7ff79f6911effdbfe5efb70a3ffdfee8fbeaedfed9ffbeec7d6fac8bfedbfa58a8bf5c7bbf6ff36d5773dbf9fbf3efe6adbcccfad6bcca7e576bfabfe7fdb7b5f5176971f44099f9a5db837dc7c3ffbbf63ced5d786bb7dded5debc33bb6f7df3ee5ef3ea6edcb7f5ea57f7b575a7e573ab13b94db53e2f72febff7aeecceedb7b9ef7248a6e3ffecc2adfbdcffdbf6b759c2a9eeefeb7b7c2ecf3bf90b0deb7dc3f56b377a9bdb6bd3e5abfddd3ffc3bd45b18dffd75e898c67e65fd3fafb89cf491cba71cfcffbb6fb72ef497273),
    (4139, 0x7bd6dbdda62a3d9e7681ccbf7bae32fec6d8fbd61b2b5f5bf6b5bdb7bfef76e3ad55c7cb296de357e7f8cf78f5157ffbff3ec738d6ffe2775fafb3bf755fbfff67ffebe5a7deae865bda1f7fee47eb3aea81c3fe7efeb80ffbffddb5f3fecdff65bdf2fd6d09abb9faf2ee89acf4233ff9f607eb2ebdfd9f7e9b5cfbbfb3ebfffc39ea89713ab6ad7f4fb7df3e56d2f5f6f3fd3c4fefcb7dffa6b38af6eb9fac6f1dfc7848da6abbbabd1ef9abbe3dbfeffb5c3e4cf15c3ffdb696a8d9ff7473ff3bbf5febb4737d3e3dec7fa0daef2e2f7f7eefbfce7d3bdffddc75f9f8fbdbebbffd2abff5fb0ff95fd6fff7d49ddfdef3d4ecb8529be7b1aa3cc37d81fb17bbb02640ddde8df81bec33c558de7d94a1d372bcf7bfbb92befff6bfa9ff0dfaffd54bffdd7dbdf1f9fae3bbffbdcbe73fdf77efef474f75b05fe37bc7cbece2dd7fafddcffce2eff9b15696dbffc3a8f327c3adff7fdbc7dd59f78bd5ddd565b121e3fb8f635f9d76f51cd65ffbed3f7f23cbfcf6faf4b6a7cfbedf2feb56d5c8e91579c3fffd7cdfddf3ad97ef9bfbd74d7e06f9ffcc42f3591774f5f9dd590b6bf4fbda6ffb37fcfadbbffdff01d7f7e7fc381575cd7e277fef85bda61757be5a7d7ffe6fffdfaaefdcdf5faee47ff6b1ce37cffdffea8af1ef31fe7eac7b694d3e3aab5c76ef7fdedbdad6fdafad4d86bdf1b637f4c75defd33816e79bc5465bbdb6bdf),
    (4271, 0x1ffdd9bfd6bef64bfba74f8abdfdfb9f6e55bed77df171b5b7cf77cfb9e7ffe27753dd9ea45ff6ef5ff39dd95ef957fa5d560ef8a9fdef3577e765beeeb606dea679c9eff787a7dff738b4d3be5e4bbe29ee56edda7ec07f49f4d65cc34cb4bb7fd7cbd6ff03d5fffbd77d96df7dccd2cc6f2c9cbae7bf5d63f1fbdbdffbdfcc676f67ef9f39958c3fed3ffefbefefbf65b5ea1eb5e98777adfefd01ae3a7eeb4ebcfddfdeae99b7e4f6f935d34cf58affff7bf9e9fe7f7eac7bbfb4687724a1ddd639be7cba1cebb28adfc56deef4ffc6dfdff3f3ffdbd7ec9f94ff373f23fbfc9cb5b0ef7f994fdadfbbe357fbeddbffffd45dfbecea859e4ed6daf50e47ea9afee6cebfdfc6afa7af1818f5e5f563fbfd73677f5957e270af5b6b7279a15737dfba2bffffdbb7dfeac7ddfb5bf299fef70dad393fdfc4fcecff29f937ebdbffcfcffbfb63ff2f77b6a3fb514dd7385d3e7d9c6bbb8524ee162dfdde357efe7f979fdeffff51af32cbac9f6f27ed99757bfbbf3d72d77e5c7580bf7fb5eee197ad7857ada6fdf7f7df7ffcb7fc31a99cf9f7e6f6e633fbdffbdbdf8fc6bafde75d3934f6334b33befb69beebdfffabc0ff6bd3ebfedd2d32c33a6b2f92fe037e5bb76a77947dd27a7dcb2d1ceffbe5e1eff7939e657b606d777da6e7eeacf7bf951f706aba5fea9f7a9bb9cffaf76ffa2579bbcaee47ffe79df3eef3edad8e8fbeeb7daa76f9dfbfbd51f2e5dfd26f7d6bfd9bbff9),
    (4241, 0x6a983fce4fff39f7f3fff7feef79f7f1de3ffcbff1fbeee7f6cadcb6dfe38111fdfdfbef0c5ef6fb9cf713b7baf37ded7ee79e4e043fbd5cb3edff1ebcfdefa6ddeff51ffed7b0f7c8bf3beff96bffbea7b77c15ec4661bf9d3ea6b5f9f57b4f9df3677f33c4b5aef7bfae4b6ff7afe48fb753bff08f2aea8fbf51fdf625471f7cfdd6ae7ddf73b9f8d9dfee7fe570ba49ec9eeece4d5feedc71fb216de727cbf1c2bee413d7e6f3ed9d78ffea7d29dbe7bfde3bf5e67cfe4edf193f86ef7ee7ca3ffbf7bdeadf76dbcc0747a5fdfbb4a97d29c13d78b3012fffbfd6f5b66ae3eff5ffed7ebb05ecb12ef478efabb7eb1fb4b7dec97ffeffbaec384cfea5f67d9f67fef9fafb5a745fe8b96b7d7e7dff9be6f9be95fcc870dd77fdfffa4defb4b7e35fb757dc78bdd234de8375fadffebfdf1d59b6bdaff7ffd203347af20e52fa54b77efe978b80cf6dbbed5ef7bf7ff14f9dfbdd87f263edc9fcf99ebf71eff79f6e52f95ffc7ae6df3d9faf209df50e3f4f939eda137e38eddfeac9cddde4de49743a9ff9dfee6c7e773beef9d5aefcfbe38a91befe2bf7c55d53c43ff72bb7c49fd7bfdb49d7f7bdd6b48f33fb9b3ee7cb7abe7eb595f2e7f61988dea0fbb795f7ff5a7fdf73f44fbc37adffe2bfdeed97defcf5e3fedf34eaf7f081c9e79dfadefb3d77b723bce77dbde8c3df7efefe22071fedb4ed4dbf9ddf7e3ff4fff1ee3fbe7bddffbfff3fbe73ffc9cff06559),
    (4517, 0x15b2337deef57f7337ddf33dbd5f3d71fee7ddce9fdf317f3adbaffedf79ebb9b37ff3f59be6df5173bfbdf661df677621df85b56f58630e5dba739ebbfd6e77379298a42ac96fdf8ef660eff8f73deed81e633ccfbdefed963e7c9ff78375f5efa7dee38b1fcdfbbf7ba7ec8f8362ebfa7b776ffbefbafe69ae75d485bfbbbf9ef6e7f29d9bfcf57ef80abbcb867e63e743b77befe35bfd57b8e6ed6fc7ddfac3dfd5e8daf267f987effed4ebebed3d7a5fbfbfdafe7c797df8031ffd45fbe52ca1d1ed7fbfeb7ce8ebd57ed5bdf22fbbfe3476dd0de3e7a6dec9dba3f5f8fc9de3ba77bfd69fb3e5b6d4d66e2ecbd699fe4f7fcfeb76df7fbe27b9d7bad4f77df7f9be67d5fb96fdc5bced56e7fb93dff61faabfffdbbb41cfdefce0b776ffff557e1bfef277f9daadcf68efda77eaf99f67fbefbbcad77ae7791f7fbedbb5fcffbc9fe65af4dd1d9acadb69f37e5aff7b9771ee4fc7ebf176e4ded979f1ec2edb8b1ff77d13ef6adfaaf5c5cfb5ff7fade2e14d29f7e8affe3007efa78f9fd6ff7f7e97af2df5f5cadffdf867f993d6c5eafef0d7eef8fdadd9c77aaff6b1fdf7bb70b9f19f9874f75407dfabcff66e53f9dbde7f777f684aeb9d659fd77df7fdbbb797f5d1b07c4df977bf77ecfe3471def97debebb07bfe4f9f1a6dfdef7ccf319e06ddef3bc7fdc19bdc7efda4d50946527b3b9daff75e73976e9c3186bdab687ee11bb9bee19bef7f73a2bed9f66bf3ffb36775e7bedffd76d73fa33efe5ceef9dfe3af3eaf6f33eefb33bfabddefb3136b),
    (4481, 0x17d3e1ad3c6dbe7e4bc3b77dec9b5ff7f35670e2dd7744f4fc70cf373b5ed7fb912b3fde9eebdec87ee7f9bcabbfc7a60d8dfda66fb7effc79e357aefdf1bfae7fefc3efb7bf7edf635e88cecb9966f53b8fb73a696deebdd492bb7ffefbfbdbef6db3ff9ebf75ff7c53ff6fffc9dc54f767bc17d0c99de7fc2ec3fbbf9d8ab2ee3fdb9bf6ee46be96dad4ff3ab6efb3258d16fe1dff5de7dfb91ffef73eb92f17ef97bfdaf7f7d6ecff57df5fdbed39bfeb8bfffff86ef7cef5f7cebbd569b477e2bebdc07f7fa595ffa9e9e1bdfff6fce772dcc3e88273fb745ffb8bc677ff82d68af6dae75cebb7e7197f548e9eb7fcf63ecdceeb09adef60ebef5edfdceee537e3ddb5dd227ee179dd2b37ef7d9b7bfeefb5717c92cbff4d24fa3ab7ddff7b66fbdfb352ee7a1df912eeb6ef1fb29ddcefedebdf5c1bded6435dcecdf1bcffb5e5c4abfa639fb75ceb9d6dbd45ad07ffb98f477fe8bb7f39045f0ced3b9cfdbffef61e5e57fea697fbf80ef5f51fb8b65aaf75cfbebdcfbdd87fffff475ff672df6febefabfcddafbfbd6ff7a7dfa3d275f3bdffe277ef9eebfee1fda2c69337ddb573fcad6da5f589ddbf676ff1dd3546e7f77f0dd0ff9ee64c2fa0f79bbca8ee4fffdbff28fbfebbf5e7ff36dbdf6f7f7dfffb7524aef5deda5973b7c772bd9a674dcc45eb1bedfbf7b7df0fdff9d7f63efdd7ab1e78ffdfb7d996fec6c1978ff754f67f9df84def5de5eff352277fadeb73b3cc38fcbc8bbaed1c39ab3fbfeb64defbb70f49f9f6d8f2d61f2fb),
    (4567, 0x7fdbfbeed93fffa90f555a3bd6ea79fd53dbdef77496893e3f4b3ac3dbf99c20dd7d6efabddbbd7c637efaff7cf9cb9edf794f7bbbb38cba1f9a399fbda7ff873e8f7bbcfc7e8dfffdb7db0f2f6a80ffe5bff87bd72494a2f34fea6e7cbfffaff9dbe34df32debede7ffeeb91bd47e8fac7bf7b6f5ae8f3cbb8f3bbfafffd5dfeecff9cf264c67bfe0c3f5ff993fbee7bd6d6e8d952b57c0dc3ffbe3393250fe533edabf6febef647affdff6fb7d57f9668177fcbf17e5abe7736faf27ffdf84eeebee7a7dafdeef75bf9fba4ff9fdfea3db39f6dc7dffbee7c233ec6f8e9cf971efe579f1ce69fbd78b1ed375f33fdbfe1efe75694ff37c57e9db9adbfb402ef9e7c563f699995fbf79cf95c2d9b7fe79f7e772faba1f77bbfc9df1fe997f8fb93fddeef85d5f4ee7ef9e7fed9b43a9f39efdfa99996fc6a3e79f7402dfdb59db97ea3ecff296ae7f787fdbfccfaecb78d1ebdf96738f9ea7f78e9f3971f637cc43e77dffbe3b6f9cdbc57fbf9ff25df9fdaef77bf5be5e77d77721fbffe4f5f6cee7d5a7e8fd3fee81669feabedf6ffbff5e26f7d7f6fd5b7cca7f0a4c9cc7dffc3b03ead4a9b176b6bde77dfc99ffafc307fde63264f39ff377fbabfff5fddcf1dd3cf175af6defde35f17e2bd89d77ffe7b7d7b4cfb2c7db9ff5fffd3e7657f2cf452924ebde1ffda7ff0156f4f0dbedbfffb17e3f3ddef17ce1ffe5bdf99c59f85d31cddddef29efb79d39f3eff5f7ec63ebddbbd5f76bebb04399fdbc35cd2fc7c91692eef7bdbcabf9e576bdc5aaaf095fffc9b77dfdbff),
    (4889, 0x3ffeffe2639f2deddbdbbf7aef7c9f3796a7fcfb71de9fdb1b09df3ddb7fc5fae75fcfc7cabe1c676f9ecf8df2ff1a37a67ff15fefcaedef317a2fdc8eed7b9d3e35feef7fde6bed1eb8f8f5f7ecb6fa9beff7f32126e2796f5f75b9eddb3f9f2e9d93dfeb7a8e7d95ca3e7ffb5fafbce9277f56dbef3fa2b9b9765edd2561f6bfad236d56ed39efb9286e49c767bb76ff73f773797f2e97ef3fa7fddcd7f6785464ddffb737e7cfd7dcdecb76f1e7e7f2ebdd53bdf47eedeef70355d7b77f4fff1622f5e7db369fcf6eea25f32dff2fe779f8cf977b637dfaef8aebcaad6cafff7bfb6fb7fbe2f07655ffdc589ffd5ff9535bf49b7a1f5dbfd4ff7edfee863d9696b1616feb75dbecab605d3bb5b9bf8fa3e9f77c6b579fa6efcbfc98575dff8e7bb7fde7e6edfb7f95fab54f677e8e3f03f1c5fb9bcab57ea7fb7edd9f9effb779c7feeba864ff4fdd97e7ab58fbbe5f17c7f676b772e81b54df6ebb5fda1a35a5a6f185dfedfbfcaff6ebe17b64bf6b2a7feaffe468effea9b83d1f7fb7db7f7bffd4dad54f5d47dd7efb1b7ba7cc7e7b9fd3fed33e915ddbcfe5b36f9ebd11a3ffcbfbb7aeab03bddeddf8bef72aef5d3f9f9e3dbb4decefafcf9fb3b7feec98a879bfaceeff97f3dfa5d3fa7b3bbf3bfdbb779b8e49d85277de72ddaadb12d7f5be1a92ede9ba767517f3df6dabfb925cf7d7eb7ff9f14ea6f9c57b5fef26e5d3e7f36ede76bbebda791d92133fbfdf657db4dfbebc7c75e2df59effbddfeb1f2e77addc4efd17a33dedd4fdfea3ff997b163fd3ec7cde7db98e1f54f8fcfeb9d7e8ffb6ef3ee43636fe5ee3b7cff95a7b3e4fbdd7bf76f6eded3e7191ffdfff1),
    (4177, 0x149b9ffadb5d3fffbfafc45fb7576fbfe6eddb5426fe7c9cf8c7bf4b3a2e8963dfbfe8efaf97347cf8b6a1af3e2ffec5ff787ac87d6fa96a56f6f837feb7e9fbadded9fed1f6dd54bdf2ddd6dcd97df26bf1cfb9d5e60b77f937797fbdf73d63a1e3f739de4abff7679fd5a473273ba3fcbcbab90f26fbfd9557faf6b7752de72855ec7ff8bbff2bd4d3f7df1ffbf6d77b3ffbced63a76b5f5ade4bab96ffff63e28f2bd13357ab7ffd8cf5ebdfeeeef5f3c67a71edaf7f3bcfc9c6d27187df9d16ae6dbef7f5b3f74738baf57f7d3975cd9995f3cfffbdffd5664cb5bcfafdb7f6c76e1cd9fe91ee97effcd87ffdef7ebfc2e9bb6e5f7fdd2d7fbf5d4dc1f7f74bffdadfffffed6fff4bbfbe0ecaebf7fad2effbe9db765d0ff5fbdefff86cffdfa5de25fe6ce1db8dbfb6fd7cf6b4c99aaffef7ffcf3ea666ceba72fbfabd74738bbf36bfbdf6d9d5a2e7ef86392d8e4fcf73fbd6de39798f3ebddddfef5ebcc6fffb57ab322f53c51f1bfffda75749ed6beb5b971adcf7ff37badbf7fe3efbf2caf53ff747ff8dea8539ed2bbb5bd7faaa6ff7d93c27574f4ff1773933896afe79bbff549ee73bf1e171af3bef7fa7bb27fbb419eae77ce3f593efa6cedaeed3ef4aaedbe2dfe6deed77e5fb5ffb07dbda95a57daf84d787bfe8dffd1f3d615b47cf8b3a7d7dc5ff7ef1a45d1734bf78c7ce4f9fd90ab6edd9ff7dbabb7e88fd7f7fff2eb6d7fe764b),
    (4937, 0x17bfb7a3773b6af7ffff8f037d7336a7f37b7dfa7b79d7bb73b7fddffdbeeaf5dda557ec7b943deebfefb2f3faccacdedafbde217cbeadd9ededdd2b5a6fdf7fe4f958fdfb7eb94fbc562b7770dcd3bfb97ff3f59c7fa7f5f2d8eb3e277cb9cff97ff9b5ddff6fa8f57fe67462efefaf02ffa745af65cbdffdc6af4af73bae77f3cf0bb51bfc69fb3fffed6bcfde7131effccfbae1797f3fe7fbc51bceffed97db7eae199729b12f167da71f1b67ddb7ab5f796fbf5a90dfc4cffafdaeff7770ef16bb652d53db37afafbfb7ffc305fff6ac78ad7adeffaeddd79b7fddcfeae58eff7fd9e7cea49f7bb4dd59c7bbebf732fb5dfb5fbfa77eacbbb9d4ffedfbf5efda2d33405d6f239516bf9a80bdde476bb70fd9e5f95f7f9e5f56d1bb13e5b72f7fb208fffbff78a738f71b7a16975b7ec32a3acfcd71530dfb6ba5a17b63bc73947bff7ffc4137fbd3b69f23762dabe9e7fbea7e9e6fc3b75b89eef40567f5a2a713dae80b32d16fdebf7edffcae7774d5fb97f7eb7eeb7d33bf5f778e6aecb77be495cf9e6ffbfdc69d5fceeffb67aeedd7fded7ad478d5bffe830fffb7f7d7d7b36f2ad29b75a3dc3bbbfdd6fd7fcc8fec256bf7da7beb57b6ef9b63e396f9a3d23653a661d5fb6fa6dffdcf628f7f9ff3fa7a1d77ccffde3239efcf5adffff37e58ff62b743cf3fb9d773bd4bd58effef4e9bd68b97fd03d7dfdd18b99ffabc57dbfeeeb67ffa7fce74fb91f35c6d3ebf97f8e6bf3ffa77f72cec3bbb51a8f7ca75fb7efc6a7c9ffbefd96b52eedede6ed5f4fa11ef7d6decd4cd7f3d37dff5def0a778dfaa96eebd5df6ffeeffb73b77ae7b797efb7b3f95b33afb03c7ffffbd5b73bb17b7f7b),
    (4463, 0x6fb7ebf6f6803bc9eb9d1f3f62f5b3e2fb7d5edff6d8ddedf9fce7cbb2b3e57c7ddffaeff73f4c7af752d1bf799e3cafdbfe6b7dfed6e7c775dfdaed3e495ff7d4b7f2f7d16f6737f13db7dd323fa6ef5fe5e7fee5fe6cf8afb5f7c0d758ffffeeffb0b7dbb396fde99aae097bfcaf2ffcd98d9b15fdbd5d7ffdfdcf3fec3079ef8f5f659cdbf5a1df054fbf55faebf3fba67fee5cef5fb30b53b5ae416cffebfef1bedae3fff887378ef3a0efd5993bbaefadbd41affb7776cfff59beb13bbfc6f95f6e97a87a49dabe3ef2cfb93f7d273bf74dffefefd7f4d4befbf37ddcce73fa6deb5f6376ca6b957e1cfb3ee7b5b667763e6a5f2ef5ee196effdf6ffcf5d5656d3b6a95ebb964eb7f6c664f29eee7fbaff89fc4a7e523f91ff5dfe77794f26636fed7269dd7a956dcb6a6abaf3ff6fbff769877af74fa567c6ee66dade77cdf387ea9d6536ec6fad7b65fce733bbecfdf7d2b2febf7f7ffb2efdce4befc9df34f7c7d5b925e15e976fa9f63fddc8d7d9afff36eeedff582bdb5f75ddc99abf705cf71ece11fffc75b7d8f7fd7ff368275adcad0cdfaf73a77fe65dfcfd75faafdf2a0fb85afdb39a6faf1f79e0c37fcf3bfbffebabdbfa8d9b19b3ff4f53fde90755997bf69cddbed0dff77ffff1aeb03efadf51f367fa77fe7a7faf765fc4cbbedbc8fece6f68bef4fed2beffa927cb75bfbaee3e76b7fbed67fdbf53c799efd8b4aef5e32fceff75ffbbe3ea7cd4dd3e73f9fb7bb1b6ffb7abedf47cdaf46fcf8b9d793dc016f6fd7edf7)]
  refine verify 3 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude4 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 4 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4139, 0x50da02037acc13a800449082db80e690055520945a0ca36a1a40058e0c0a211b041209a3c438da960209489082438404c84d214c1f001a095e30b407807320206503c268d458672a0728e0508264d20254472c4830f6111457051fc851976f9c1add9c39c33290224200d8dad08f7039322460628ba36488147b29a201bd417106101c6a02ca84f4118d225505008445938860e6a05488085941050411ec77a3b204350080001c50e0de200e91d35302002227bb702a00cd0bb20981000ad035d8a4182070238062bcaaea4ad1d508e13161dc4c929c3a80a3569c892125487a410dc622a0ca844c544241018910445d71b1a242c4c00de94940a21b35812278478c8143081004e9d80c9e2a84242127d31232a94941133149b1d4365613032891686e3125f603a42da5a30a544bfa0f12d213112588633541d284222108c7a040c76f9e42914f921cbdf9064035134aadc0882eed307c0051c839ea006391025f71494d6c88e84020db4c6d00841829126a41658850517bf55d56c801844320925e0110da39c07501aea1a885578b4420ba24c40ec10e4031801191b6548fd8c0b10a10129d18044906b01560464dc643c9200c62107ed3064303230c54a0279353a090ad25ebc08530020044151c9f981d014d23933668b6f34b8416ba1a8289506918c82c1dc02d3e0177969a24011400196c410652626892d95327c220493280721a905),
    (4153, 0xf7914bb80067c7820992b614c203d0c5c86b69288df62039302e252391086093620a0481b7540c50d0cb5e5082200142b543245484318df79b0b22643122638b154ed8ccab009283eb85a0128a5090a02382536c377d9180041e8411a03b000dd40b2a24061a9110209625c160d1591d5707002fa00410b02539062e16a140dd4a9530d4f0c058bae46743006302618e2a040306450b5ba042807942e001ce082f04620ac367864904972dd3630861a41208a1b8d2b82102cc0881ad29a0887f701069c4036e0623001a0884610329201c80c51c0e015c8936a4d82015d139e901f14c9caa2294f75690281803b0ad1044b105e82c122a76aa56cc111a80bb119a07a0bd076251900f0950827702c42e74503497b0882208140840181009682a395415b91a2f09931c19a8c50a65449132807018b3413804d4458622d07c00c86073e08394848cbc51019487810433c1861c4b3f806959258694a6cb0ce0e49868a683504680dd506384d742062242859a5026e042a53ab182408600c0e6065d1d038d221cc990ab22b4487464942505282026d40040301abe830487a46d0208081840a458c98be000d000893278620185bee4365b400a05001b41ca8de8f7494b09d513197089e5c444ac660150cf6db09c610a2082ad4280a1250a1cc903083038ada328534e800e5083eca4349e18c47ba334fed6130303c402a05c4d91d3e3c2389554a929),
    (4129, 0x1fdf34784c539a09949a38c717214e04990c0448d68d12f2705348322b40bf86ac20370099090c85134a4d5c002b624b02b302d1c64874084c7b802e7d4c2b44d322488b55d00284749100109800ab0810518dc1831896000221c25f7241c47ab2cc40d092453a8f8b6d84a1d2251c02271b46d26a20c04245119102ac1d034d9459e28304848c9369b5900a87ee2906718a3010088a1c8cbd6800a80c7aa020308330f02f3500144723461e1f52a802b0ce4a0b92d00d53500bca15e605def4426f85200a031204126223946441837c24102fd4ab0400259c56603c05004870435086381bc79148626263a4813220111538b478329002e7a5019530a25941a601b336ddc86d824a110c298426a3505594327d04b88800c481754740449201b3089e6d00c20e3200843c8622298c0404d431b600243e84e22729d4c65c2048c02884a0f64a2b63a067b853520ac0b98981c952321d44144ef51158caa6284040e00e006308442d1e323590163d31385190090c550a208073e05000ad15477101288247de81b680b8324028583a82a324106a68d8c49408a5db842176117b0d82480b10334d9e23844ef243010000b98ea18221494818d520f91820012f20700aaad10a462321c0203e7504ce9010261323cb488c4ad046de0812f27248a038129100fa0c3d21f800f4dc16ca8e4fc1b5201a6814181032848ce908d0a99671caba5ef8d2f),
    (4253, 0x92832180d3048e370ed00d450382e0e29d01067d25a046a2cc98141a223d01c89028d018a4a3e20693468202c1c033c0022122b374004499b36a400ea45a2a9c0e159b9f805c163580c42b920059f5412658e1239c3a40d00588a5fd5252085c9cc25a6e58c118a248a769c50f45bc9232f2ca03e1f78301828e622b23931e8174294a628a909e88a1c56201c4417aaa1cdf0167328a285313966006a00e0f7093ab4813a952819a1823f0b325b722fc1f801525004c280004134c61559ca0053c240778c6128b0106008c94549b89014914018aa1040e2c0c2ae9c032ae3869725122a086335cf88144806008529e10175212a948499032fa5a2e50daa91036004010988381431931918a51bc29113788482104cb8811b0a7456590c8b820295409ae82fdc0a3c060133011c1294e08f418a0c941cc54c1397003015500001530128838c1089220931286280d0486302e01018a025312f8a32c02005143288a4a820fedb04ee36094be07803132b85e114d2cd06f0540120266bc898141d5ee600fa38575e02034054156d117805514636814c9168c1445446710180c9afa348504f0c2825e243898767125518931a565a43893a004a427fa130a00f024c1142851c64c3b78a854acc220904603a0199ddca7850151e3f65025e418802022e9d64a44182cc03b38e4166c24041c5ad180b10099f80be455ae8132b45a204843671d4ad450341c0b2b00a006e6122c80b844161),
    (4201, 0x1e7d2993f714ae57636203acd168010192521a62145cec05111b4c18181a541da0c2d035584744a8014035204b9c2134101c0421ad2c14809e023cd9190c8d265223e0557201e5320da16a5a898d4e601a1306907a924913ac160dc8223a51200a8611881b25f894cd36e4841b864c845e0c20c07543bc980811050d94ca31631380435f4a27b0135a408085d18050901506c038e6590452a69c0792c341ea00446018da638e10215a1c3a68029270e8671a924837b50c04426a52c910e0e006044c43a0e834862cf4080004f48c80000026b8458b44a74a3ed501692306208b95fb8d28c007ca2a5115a5de414c1400b608801c2108488e20053441d20fea480058228382e58af9af43c5442a101a57f84ba22c8884399508141c0910ec1028333a23a5e88ad452a103049158a9118561849684ab3812a00393229f2ce0a049312628801c2f30614cd507c232286011174097625643e4302da402c8c8a05a49097090186a0b840871d01b08072a01570221c5c03867601e9a67dc0348a80008118a2901004ec08df6627bc603c085875ba8f0818038085d03ae0104129a2120631871877db3011ba44c11a4454904c24503119862b48c9048560944c8480676b185dc508530ccaf804e8356c44a24f93290837c0169154935b18f2819080c8459f2808892881322a63abe05461cbd2888081930d9818115326057078e439e8894aa30d84a4ea86d28ced92e9bd),
    (4621, 0x1b89138b2e81d0aeb223dd40ebd1a001a5a61702c2ea3f78110849490f753103060822a70e8f2b10113230b40a062368ed2931749b02510a108c0cc485886d8e081793cf1d83322840119807a0040c15444e243b035084b96111d016bb000ac2108c99c605482438638ed83c6506d28e2551d2ddd2d03c992463915888218086d2ed4881438a1021c843edad0c8f11f68f7706c101dff00131818ce56aa94404b04478a3102a8b0734862b2872592200a7a54c486dd5228b8029163f31885d976202825109605291184e5b5116c40150978ad818880b82142404d03884a1f23498068daac19a8828679243198219cbc6a0740a028f40c11052d623408dd956b227a000e4aa12f524d881512485e510205966552abaa910456043020721402e125000a485500a5f012520ea208851150aa2e1204088f212cc2809104e7c715270005e4496010a10270e8c0808312c78078631562d08a418ac208e6164119a644334200484705a00949240c2a40e310181ed1f90604eb688ada722919420696084942e239b851c47c69b401d4466b961232a46003401a68c494612cc0d0e668e51a222d1022b40e9339b8ad001b334442b0e8f12b8cf9b0b5350012d40a515200328b4b610984011b81420e90011b08af43c8b2614662a6342330c21c2502256191340003d420d1c003a8cc9c201ee49ca0f204c8f0a045f008840a144449b0f359e832a4ef11a027300100c08242db6f88969398445010410904804cecb572f5448068c38626f1839210801ede364740e8e1a590019bd602b3c04df01a01e491cc94d),
    (4111, 0x4105a844218042478e8e0a80c014a015a593019e0b11a901e80a244b5020ec4110eb04f00127e768318c2325b28c828531a0a9329002eb94cd82900a53cb4a4c81814350c8f74ec00084b04c1274d628b20e5d4118113041be2521c2989ba8ce7ac0382011063d13240042b259b9aa43684d82192e0280bec621c0140a18420100452a84400e44c14190b4546419e00a802320039400674cced2d4692c5693031470815c4d466295ad00e4493e294a6f955c126608ac481117032757338b09d06f50e0bfa5829864260c22c11b400d841848080b7029361e452515eb2268c0bcebacc9cb18a816823279283003241721c2ea144f422e0c404b1d3520c8811226388062ec11393a80c0cb2532e2cb4305a82f0c01d6065478c04c0481f8a90312220810bb2808c21492902180d8b003e9e178608166409d06e1e0d438ad84803e1c407c010888c540cbc541985289a6603140020158e082643e1295886213701fbc404dc1247250610d2103023b208f560ed6a99619146010041f132741b7748a5526de0a788a751714e02002aba2d846911a0c2290814c283df6c850a78d16588720633a81a80a1a5440870491788d4100e41a4500215174b63bbe21402b250d5f95a24b490d49bc219305080c59a89a8e945386b3809682101cf840065df4074011571220894b564b30195a91c2c0194106956834fa32a9c380870e7e88113a979b)]
  refine verify 4 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude5 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 5 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4211, 0x2f3e352d6d965fb8ec2aea52dae7d7f046f1fb8a7ed5b77f5fff7edcede6acfdcaffbffaaf5bf63766fadfc9fabd2d92ee76dffdfded9fb5f87cfcf2ebabb8cfee6bfce83fc6ad6def1fd2743fe5f2c34374eeee7f859deef7b7e0af33fad7d94d3fd5f62f5c991567b1bec90bc615b749ecf7fde667fff5fb6feb7d42107ee767913a4bda7e76641770cef4dfc9ddfdc545b5e35ffeb96f3df9bfa7e3237247fbe3fb7cfcb37c4f1d2e4fdd5ba71f3abab7f9eb3fc3ec22f4edb7dfdfe76bfb17adb15db5a4ebff658df7f2fed282fc4e3f4e7d669aedba8ffdf05a7fd608b757be778d8e9ed51523e5c4d9861e195a7abdde1b642995f7870d0c02036edeb6cd4197fbde97bdfbde97bdfe982b36d7b76c04030b0e1efa99426d87bbd5e5a9878619b23a7c4a8ab7971b1ee7deaed106bfe5a0fbff15db75966be72fc723f414b7f4fefb1a6ffd725adba8db5e8dfd6e7fbfbedb72f4437c3fcd79fed5d5cf8e5dabbf274b8f23ecd3f3edfc7dfe24ec4c7e5fd9fbcf69d7ffac7ada2a3bfbb93fb2f730ee8266e7e5bd25c89e6e77e0842bed7f6dfafffe667bfef3792eda863d0937d8de6a8993af46fabfcb29beb5fccf507edef77b9a1fe77772ec2c34fa7fc2e4bf8f7b6b563fc173fd677f31dd5d74f3f3e1fadf9b7bfbffb6e7749b4bd5f93fb5f66ec6fdaf55ffdff53bf3567b73b7efffafeedab7e51df8f620febe75b4a5754371dfa69b6b4ac7cf5),
    (4153, 0x19b733d1fec1bcd2acbc63bf65c41ff8d7fdba7765f6cbbeb833db69a87ddc31fdb5df7af1cfaf0b738eff87fb1d79f6dfe777febebde905f555747d7ef3fbe57e6fd33fb898ae9ffa3dbffbf178d87e38a9fb7afd338cfe52afaa3fff3b7d92a03dbdbdef7788a6dc2dfaaf777efacaee8d77a32eaaaa5ca9ea94c46e9e9d6eabfbebfd59ee537fddf7ae9fe179a157cfde979ce7d7b67d96ff66fbc5d8ccfdeaf687b39becfeafefd6df5ffff2ff5ed846edba76766dd7dfb39365b6e2d5cfe4becfadefb6cffdbdd076e7b39a8319d285d9420195ef6fd25f5c7f25fd9476b5a7b7ffef7b0858a9bb9b59955532e9fe69e97bdb6fb267ffc6b6f37fcecb01189c9f787be4e462034dcffb3db58fff9937db6f7a5e59fe5d32aaa66b67765468437bdfffb796b5b8a6fe93f8ebe92fdbdea6010a6e852e630567379db82ef6ffcdb7ded7cdf49fcead1db69b2737efaed9b9b976dd886debfd3fffebedafdfd5fcdf673785bd5efccc6e8f7d9bfda6f9b7af9ce7a5efcfaa167a1fe5d7beeffb29de6aff5f7f55dae5e5d88ca55e54e95555d317bac5dd4d7dfbbbd57ed0ed9447bbdef6f6f01526fb73fff157d529fcc732fd7b7e5471f86c7a3f7ff6f17fe5d46477f32fd9fa9f7f3dfaf8baaabe825ef5f5ffbb9fedbe7ae37f87fdc73b43d7ce3d7beeb6fe30eef8565b6f3075f74dbe9bb976ffac7fe08e9bf718f4d52cf60dfe2f33b67),
    (4133, 0x1fa9a5fdc98bead55fcf4efd8d9f9ff5ed33fbed3dff8b6735ff69e8f6758967b4e7395b9fe8a67d5675fdeffcf36f37faa0b06bdadba7fdf7fe08901ef78da494778693ef4bcdfba28a4ce1fa8e97cdff5182eaebcbfd729c7fff8feffe747ebabf4babfbcfb4fd29c381deeb9e38f5bf2bf57ddfb38d7f716fffef3366fe7aca2349af8bfdbf3aedd7fefc3e5e7d3b357edf73f9f31dcfb537d5c9b9768ef7b99e6bfd22980babe8eb260d5f997dd3efe36f9effeafc5e66ff3fd59f166b93e479d8757fff768dd131d7b8af865d17bc7cfb334debd575cfe9d77def3737aadcf6385b7f92975fef8d6bc53bacb61df04111cbde575b1dffd74fdfea88e8fd1779ffe7ba2fc5c455fefcbaffee36ba9ef4e22083ee1b4d7728f5ac7dfeba527fb6871bced57b3b3defbae5fcebaaf5ecb337cf8f7a2e987d477ae322ec5bbfffab86e789f2759a3e6aff3fd99e8fd5ffde7db1fdf2efa67eac1935c5f57406512ff59e677bdc5ba764eafb2b7cee33e7f3bedfab372f9e9f0fdffaedd73f6ff47d64b114d79fd9b33dfffda3bfac737eefabf53f6bc71e75dee070e52fcb7cf7f574bf575f8b9ffdfc7fff8e53aff4f5d5d062bfecfa5c57e1cc945177ecf4bdf2587b8a496c7bde02441ffbeff976d6f5834157fb3db3cffdefeb9aaf9945fe76a739cb79a46b9bc5e5bfeb39b47fef2df7f32debfe7e6c6fdcbcfeaad5f464efe9657f),
    (4243, 0x7abe53ffb72ee767ff623d5dea57fbff76d7fb4ffc1fd04ed7cd8b779f626bd4fefd757ef773979fb9f51b60b6c4f9bde7eb9ebc3e0fb4f68feec8b7e92b6bbc7fababb16cb546b277dddd577af2fd8c7ba57582ccd59ee5c7938c7aa35b27756e93310db686cda531cbbcf7f726e99d9189ebb26963fbdaef75fa1feb279b8ba1feb5540ac94fb52eeb030f78f57ae5933fcf4a4dcaeef725ff9e1df63737676b52fddd71de83ef72754f5d5ecfcdc1a9696ffe7adebf6187e8962dfbfb8dae2698feeee9f92ab6bbd2bb5d46efe1e5cfe3effff552e2d55237cdea27ef76f14f47dee2f9397efcf4fbbebbe5f53fd364bcfae8ef57fc5b44a7b960db34a4ef07fb7b1ffbdffbccfffff33dffbdff8dedfe0f7252cdb069de522da3feaf7175f3d26cbfcafa7dd7ddf2f3f7e9c9f477be2f28f6ef7e457b3ec4aab474aaffff7c7f3a787f762badd4bdd6d549f97777f196475b1dfdfb46917e186fd7b5e7ff6969583b3f37abaf2ae4ef7c17b8ebbbf4ad6e6ecec6fb879ffa4ef7753b252f3fcc9a75eaf1ef0c0d774adf293502aad7f85d1d9e4d7f85faef75bdfc6964dd79189b99764efef3dd38ca5b3616db08cc976aee4dac55e31c9e3a779ab3341aea5de31bf4f5eeabbbbee4d62ad368dd5d5fe3dd6d497ed1377f16f2df07c3d79d7e7bd9f236d06d8af9df9e9ceef7eaebf7f2bd646f9eed1b3eb720bf83ff2dfeb6effdfea57babc46ffe6e774edffca7d5f),
    (4219, 0xb78b1e357fe7ceb2fe7fdabf5ccf87493eb6b963f7c1efdf37ff1b6ce3ffae77656b3f5ff8e5e49db8c57d8b3edba5a8e241fe07de1d73cf5796becb7fbfa7f758d99d740ef9ac790dff9ddce7765929762fcf77173de31f5cfe73897b71fb7eea93bcf36a3e9b7f935d4df7fd7f7c24ca51dc5edfee8a9fef4ebfbbbccf7c97ff386b2c7dfb027bbeb5dc7c77e3cf3eba6c7efea9b19e5976be5594aa7dc8f047e2ddac06befb74f30aa6ecf657be0feb7ddbb3cf52b6eff137dfbf65ee5f135dffcb6ebacd2a5a311beaa7773f7f15fb99bdf3e7fef145dbff8d49d3fdeed9e05ff6989fa8de5cbe7a473bef5bf3cff3c54f5bc0607c6bedff527d03f37db1ffae21f7fcd8fff1b3fef8475ff8dbecfc0be4affb7d63e0603daf2a3cff3cfdaf7dce25e7d3a7b15f9196ffa079b77bfcb92b1ffdba28f7fe7cfbd99dfa8fefceee557d88c5a54b35d76d3ffbac8fa77a6fdfbec8ff76d4af3cddbbed7f07dea6f376550cf2edf7d6035bb47e20f13be5529aa7d6e9a798d957f7e365d7cf3c7ee3e3bad7dde40dfbe34d61cffe93ef33dddfd72f7f95177fb7a3b8a53243efebfefb2bac9fed97c56cf3dc9577edf8ede91ce7f3af8c7bce8eef3f46e949a6ee73bb9ffb09e359f702eb99b1aefe5fdfed37d69eaf3ceb87be07f824715a5db7cd1bea31db927a71ffafcd6a6ee75ffc736d8ffecfbf783efc69d6d7c92e1f33afd5bfe7f4d73e7feac78d1ed01),
    (4391, 0x640fbdacf3d561ff3257e67369eecefeeffd1f56ddefe4e67a72fb0d595fbb3375e8581e7aac6f1ce10f65e79f6ffa1237eae5fbdeeedc6e7f2fe1986a39dbc6fbfbbfeeb56489af637fdfd25ffdae6c4dfdd9b885777f59f8bff76faffbd5caff1ac6fa3ef7e3b14d7b20447febb0ef74b1c9bdffe7cfd37adffa2a7c6ecc759d55c8ebd60c5e556b3bd3beac77b0076dd2dc9538dbabbb9f99e6777ac0f15e725bd7f86fd304cfbd56fe7f5baffddfbf3b7a56e548fe5fc3eb7b5ac8aedf54776e4abafa35edca3bf7eeaf27fbb792d737ffc6b97b2a8c2f35ffe54c6af0494bfefcbebed3d96fbef9ddf1f7d7da77ac67cd9fcfbe4ffbe3e26bfbff4a3d91a7ffb8652fa7411cf1f775b5b2cea7816855c3aa1681e5734dadaeef8f3882e5f4a61dffe589bc52ffdfd647c7dff27df3f9b3e635ee5bebef8fbb9f7df69bcb7d7d3f7fd2920f5632a7ffacf43154de9d63ffeceb49eddfe4f577efdc53b7ac5f5d5276ee2afb75135aded7c3fa7f12a76a5edcfdfbbff5dafe7f6abdf320cbf61febda4e7a8f035eee6799f9ddd5db1ca93b4bb6e00dee357dcbdcd6aa7a306bd713aab9ae33763e545ffb5ecbf3e7ffbd938d2ef70dd7fe2204deb28dc7ef7c5f6358ff53abdff5f6effd1f9afeeea11d9bbfb23675bffa4bfbfec6f59126ad77fddfdf63db9c561987f4fe763b777bdfa757ec485ff6f9e7a6f08738f6355e781a17aeccddfa9ab0df4e5e6727f7bb6af8bff77f737796ce67ea4cff86abcf35bdf027),
    (4283, 0x743c1bdfa6e95ad8df5ffb1ca377f5bbfb98f69dfb2a2569facffbbddeffb73bfb6f3f9b2fe624f73df57261d61cedc2c69ddf9ee2f9679f583ed92f65f9fd5c77915dbcf07d13ffe7dd5ee657f3b4f9eff0290bcc535d57f9aff7f454f3ee1feeb6afbdfbce066cfbeeef0b0fbdc1f5fd80feaef5d39cc5f8d39f75ff37a89a8b5b7f7edfb53ff35d45bfc2767b4db5ff3be6479a9c2a5c0f7b753ed1bcf5fa9cce77c4e5ff4bef9ff7f38dbefaadb54f31b6dfc7615e2ffa1fdfeeff9f3ac93754bd3c37fae4d9f89f79d72be5fd3bb9c6d89a7ecd37e8ed52ef477f2e36fcf6dbfb3be4feeafe3b7b3c48f97780093ab55f6fbf253ba3e8779aff51347edfec7cc2dbf5a76c860bfb66ef766dfd06136e5afdb433e37fb7e2c8aff59ee17c5dca4fdf6faad5c9001ee9f123cdedc7f577f27dcdfdb6f3f6c74fee2f74ab717ecb37e591b639ddcbfa7d4eb9ef91f9b275fec3cbd2aec935cf9ff77fbf85ff47a86e3fb6d8cf2adb55f7db1cfeff9f7d2ffa723ee73395faf3d8b7caedef03a543959e267dcffadb2de6e43fda2bacffcadfb7efedad15915ecffaef9cb1fa339cbaf757f01bfaf83bdf0d0f777df366073dfbdf56d77f877cf2a2feff59feabaca33d0940ff79f2dcfea677abbe7ffc8be0f3dba89ee3abf9fa6f49b7c1af9e69f4779fbb96343b7386b864eafbcef2467f4d9fcf6dfdcedff7bbddff35f96a454dfb96f19dfddafeec538dffafb1b5a9765fbd83c2f),
    (4201, 0x1dad29edbb9f55c3ff59e6dbf69c3eabf7fef2bdee7b316033f969f46a9f3cd8be6b8fd9df7dc5398972bf1397dcd63f7dbd45e9e4bb7aefaf2fec69db91ff4b71715fcf24fdd6ab0de8ee80efdfdfa07940d74de0db14a59de4fdeb26af770f3176e0e7972c17f676dc1eeedc8b0ee59ff6f97bf3bf1bc93b6ffefdcd9e2ff679bafc3ba7f45bdb3b35d0fe4153de72eb37e36b9dfc3bf7f358ef7dfb9e73f0f8b3a78a698436cc18f78c3f6188d5ddb48a995f7ffc78e0193bbd0ce8ffe73ffb79dffedc5ff5eacc3fdc5375c646e8ed93db7f5a7d37df9dafffaba56b9a79f56bbcf7391d5ad7a70efb9ba361ec9bdf5fecffa61fdddf77774bd9dd5deff57fb3f0bbdae9dfee5d6f743f37fabfdeeaee6f4bbbbbeeefe197fcdfebef64de1b17677dc397ad6ae273bcf75abe79675a9757ffd6e7efb2f96bfb6f26dc5d898ebb28eff0cd5ebfe8edffee7b7ff39ffc5cc2f772601c78fffbea6544b6eeac461bf0c7bc60cdb086594797347c3f39e77efbdc6b3fbf70fee75b1fb35d39ef2a09fc2eb3736f68bf9770fd7679bfd1e6cefdffdb724f63f73f7a7dbfe69dc344eddde0edb9bfa0d3a79c1dba33c3bbd5935efc9ee694a36c1ecbac0a7817efefdc05dc5ec355aefc93cfea3a3b4bfe276e58dfd3d7dd7b749e5e8af6fbf1acefa723f53a46728efbee6fc759f46cf3e558be5a7f301a3379def53dffbf55f0e5bf6d9e6bff0eabe776de52d6f),
    (4111, 0x6bf175375ffc27c21e35d6bd731febec749f6db667bf1684e3f6ff9d8f6ab66efd89f5e6e24ffca0dfdeffe8445ffcd9fdc72d373fb7b8af8f8e3c9feb47c92e7f73cc6276d3d25bd5f569a3a3ff60cddfe7ff8f3ff9f16ae9f48e5bfb6cf6f3f6ff1d71e577672f69f3a4b2bcdee14fca3e3dcbebddcaece37ab77d6b73dc5245d6d1d4d7f7197eef386adabab248cf96abab699fd8fbefbabc33ff7cdef38b6ffffbfbbddffbebfd60eb4f43a766a3bbea1b9a3d9cbd327eecef7ff6b28af74fad63acf8fdcd4f6cfca364afa6bf76aa8b2eee7ecde55ddfe9d8ada4f2fffefdb0066e73fa509dd7adbbf59ecfeca7baf34dfbafbffb6ba6ce9e4f327edf9ff99ff9fb7e4cf2797365d6dffdf5dfb2cf5de537f379afddb5ebb90a5fce76600dbf7fff4f25b51b97fbbaa7b37e7774d1556efd65f526c53f36f2b3bf1f35c6b5f2ef514d6ffef7377e4cbd39bc59d857ddc566e5c2f2d706bfd7dffbbddfdffff6d1cf7b3effcc3d5df7df1bf996d5d569f3124d5d5b561cf77e98efeb2b8b6ba24a3bced6beed5ec73753bbd7d3bc7c53f2877b3d4d25cf96f4e6eea78eb8ff6fcf6f36dfda712f97568f9ffcf1ffe7fbb306ffc5c596afabda4bcb6e4633cefe7493e2d7f93c71f1f51dedfcecb4e3bf9b3ffa2217ff7bfb053ff24767af91bf766d56f1b9ff6fc72168fde66db6f92e37d7f8cebd6bac7843e43ffaecae8fd7),
    (4129, 0x59b05ad72efa76daa5556cad4dc81e7fdf7d7db6b03d5cf50e5ffee7934dbfffae35dfe1da1c279c7d56c762f3e5e0fdeffe0c467f4daef587feb7be5d060f546f3f27b5efdbf61aa830c3e0bedbfef21e27a13dcdb7f6bfecba5265a7c47bcfbffdeb2e69bf3deb74374d7fff3b37e71fbd78b9626094ffd9b7ff296db3b8e95f20afed4257b4e7cbbffdcefdfbdffffddfdf5eac6f6ce92f747b69ff6ba3d4f153fefff9a8b3f2cf4adf579e25e0f5fdbdb869dbfb9d72cd6eb55b7edecdc9b4241bbccffd5c7df176697a45ff26deccfbebaade823f07fbfaf3e1e4f78ecbecebcff23fcb5950f5fedcbbef2b5efe342e6b92be51d7678c5b9aec7e11fedce1d7ae1cedfe21f8dd6768c79bae29f52759d0b1fdeb53df74edfebc2a6b4ff13fcf5cdf4dc7bc9e1f3d7f7f83f105ed575f7ccded93fe897a59ba3ef8eaffccf76090b64ecdedfb6ab5dacd3ae77f6e5876f6febc1e91e7abed4bcd3f34567ffdff2a3caf175bfe5b78bbd25cdbd8d5ebefeeffffef7efdcefff74f9cb7a90adfd413ea5c7736da53ffb66ffca4191a747af7e39fb373fffacbb0bb5ef3f659d35efff7cf788f96992974dff5bfb6cef21791e13dff6df41f0c305561bf6fdeb793f3d8abc182e9f7b5ff86bdd6cbf988c1ffdefc1e9f3d1b8daaf8e790e16e1feeb1d7fff6cb279dffe9c2bceaf035b6fafbeff9e04ecad4daaa956db97dd3ad683669),
    (4127, 0x585b8ef9c4b64a9287962df9ec9d31d3ee4ffcb4cfa7d5549cf9767eebffb7b372ffbb7b9dfd5f04ffd7555ef3afb742f82c2fbd0bcae737adb22399cf6dfb3b1faf37d2ffd5effede0d5cffa9b27a65e376d3afad2db7d2ff8da78d5da9bdafe0fff857e6a7ae3ff6b7e76ebbe934d55ba2da5fdeebd6cdc757773a1063fb2b7fdfbfaf3f76b44f17dcfbfbf69e79b5adefdfaef74abbbb71f673af9644a28c6756d9f7d74158e2c382c7a9f9fde25e7692a75fe7ff3fadfed0039d7c17d413fdc3a612fe6f83a1b9e6659f34e9304fbef76fe837ff573b766ff741adb57df437dab2eb85fbead6731fbfc7c391ffefb7b7ed7aa7bfb6997ddf75372795836ff38bd1cff6c1a9e4ecaefbbe996dfde55eb7ededf7ff89c3e3fdf8ce6b57dfa1d74d5bec2fbeadb582eff66edceaffec17f6ef7df20c972cf9a6679d85c1f67f4865c3bfc82be83eb9c00b7fb5fcffe7fae5496e7a47bf9f95e341c3471a82ebef9b6ae631452269f5ce6f8edddd52ef75fbf7b5ad9e796fdfdf3be8f22d6efcf5fdfbfed4dfc6085ceeeae3b36bd77bfa5b45daab2c97dd76e7ed6ffc75e567ea1fff07f5bd95bab1e5b1ff4bedb4b5f5cb6ec7a65e4d95ff3ab07b7ff7abff4becf5f8dcdfb6f399c44db5ece753d0bdf4341f42edf5cf7aaaebff20fabfb9deddff4ecdedffd77e6e9f392aabe5f32d3ff277cb8cb9379fb469e149526d239f71da1b),
    (4139, 0x3fcebf8f7bcaef2a3214be36fa8ad7e7f23f7e57bf4737199fbfe118ebf5f7db58fdf8ba16eed7f9f0d9bf7def4cfee7eeedbe3bbfdf344d4dfffaaabf52c7bdc5e7c3efbb559dfbb526fece2c65ff7edb33cdd209d859ad4c68deec7ad53d7c3d63fbf3be9e75a2ecff7b80783ff3aa4cfa1d9f5877795beaebbe2766f62e662fa8bad068fe5cfdcff0e9d7cf6a616fbebedf94d7dccb69ff17fc3f8c55fe36ef2f6bef765effdf6f2e2affba67fe779deffb5fefecdbf3077f1e75d3776d87dff6e3f6837de7fd7ff377e876a136bd7ab768f1afe7a6f079b6fa3c7c5ff0bd71c56077d670ecff5bebfcdc9e717463fcf7e88be68fcc39ebe78e6df9a76b3eb33d5fabccd7cd6e59fb671e7d79c33f167d117ef3fc62e8e793b3fd7daff370e6bee06a38ebd0ffa3e3c5f6d9e0f65e7f58f16ed5ebd6c856e17eecffebfe7bec16fc76ffbe1b6eecbae78fee0cfdb37f7fadff7b9ee7fe65dff5474f6fbff7a6ef7d6f4f76c7faa31fc3fe8ff96d33beb29fb7d7df68656f3eb970ff3bf3a7f160b5d15f466746f66e47dd757da9eee1af9b85f3255cffc1e01deff3745ae797dcfdfc6bc3ebcab5e377b1632b59a1b904bb3ccdb7effa634737f64addfb9aaddf7c3e7a3bde34afd555fffb2b22cfbfddc7db777e77f32f7befd9b0f9feb77685d1fbf1adbefafd71887fdf998ece2fdea7efc4fe7eb515f6c7d284c54f753def1fd73fd)]
  refine verify 5 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude6 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 6 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4157, 0xa50ec0292342a00007212b2b350e7989858820209449a05598924041724a06e89e18ef2c50386282454050058256a40c90bc48c14d44e54624c21c338ce2080f84577d22c0a41a9e2cf990c21d072648a12f691ef0589036c1cac748b127e4a605c803900a2290b13ad26490123a9e126100005979da21dc1d000960a745a387a620dc3340d11518b4ee15919960f174e19242f053b811081a7843a083a68b080a2b02be260754601341d2201a0446f1a93438c92cd001584c1500586ca8ae0bb5e0c255645842400a648289e90d5013b068d42c322503277248842003c7923894c168ba8252a01090a241be2042c5487e46b9e48c8e9005290dcab70bc3a5d94a48e1d0c260385a106202d6f1c409a03f281b3259da0507451b5112cf44910113082060c0635d989f010650bbea50e508e1d83823a3a941038491a691960a9088a0122ae0539e44605d20622c17042100c3a0384c0513482f866e9105ac80742f065f093228603dc67393c6413702750cb27893ec20d50096ba59c5db411c8a10e1008babc41c7a00c8b536c1a5a10290942a090451f00bdfda245d1d99991300158c76b80648244011c6834476c49000621383a0858b701009b3958584d9c71a960238a9a19a5319857116963622ab9c123e5a341417c05e9aa11a27bf03310cde6e07285fab5a9423ab5dbc82208315894672e85ccda605da69512b3c82b0c8007b0b336e04b),
    (4153, 0x184d181042330d1311a281e379299049a3906af5c8405a387abe290c60b6c270514540e50605240a85176e450110b4132377b3ad8e3b900881b751651eb6c217450e0f380425a42a0f84a914f5d04001c93060b308941d00204486f1063003a30d513301081d4a344084bb670099a0c1ba9a090104dd02a7118c84849001972c3449804dbc8190cd10336077ae26b10bb88f55c810942415d07010440614e45c5083a94caa59118feac900a26b54fc9135b00132c39af2afcb2f13680001a71e726dd8245e483864114588b55c1c3114b680810c414319d217cb51cac217d9e0a026c4b4e68cc2720a0294f25e309917724a28038a3c902688e92061503202d3023d808912908f1530685214068bad5306a0aa2d3f4b2225c27a116a64e0683214711eec13a11a2e290995aa0a2086d51180547250b881c0d942ce94c0ac3022c1f05802032e00701114a154a044cc9e002398c014ae912fd4a5918406546102519cf42a006463180c825406a220be5ee0d41755803b4c21052213201a6056fa817c04ac4601f0d83e41024313a56039b03101338e42b058c0f300010d9a991d8edb8b40916688633c9970eb656ac5c8295ec4474840405e05b8099251a485a0aac31015b9188ecc02b604412c80782912d927250300c8717c81a260c2ba9c1c00668e16e2d61600588f361bd56b802cd5b1cc29011d4295dbcac80329f0a828842cc9228267b7),
    (4259, 0x3943d9028720015b1219184e940dc23e9a0024651ae948a05e2cc31cfc48996c52cfc01c2cfb3a9815c1a0f106f5301cc088be63aca0a2f1003e0958882c13052ecb4a0db641e643fc86e850af7c20034e09c5232a4bee2d82703740948194f8e39c4620763003f01036c408a0f0518336c180d20bafc266a38874766c948c32c0a515174f4408482406340d125960212e80062d7daf1f2b6ca7fa2c8051a3a940e11a754056c806841083828be601f9481880018c9317031196ab4bd20673a8270220386825aae2c737b343322a7901a9c6870a850e90153ca1d1c4cdd27dcca714c00af2042028814084c0e12e7d09c55abcf2c92c0590b22e59a3c4310010715f704a005a0c18a488a67622c485489cf48620082dae9aa1d214f1100b8ddc04a4098ca8971482e0e8a0442962306073a3b4aea28628042e868712bc7807a8da4a9ba009e2a100a8a2180563481481f60003c0c9051028143a173d309ae11a1e5e2a4d8c11ca5040094f0a7a6b4c0c43d1e129c2ba76baddac042d0e0b052045a9a423d400041ce6552137aaa453a78af21b1f9afd50081060c2468880db0e14b48f187192fb812c8e8b93a5a4de6cc47c73115ac34c2c281a1a694161dc992980390094380ed150464869000e1a57b134315811c729864b400138000c202440c280c00303e9b069e025e51c4229802210448b3eccb456f3791c847aa32335f8c1c4422005c22897649634560143498b1160321),
    (4139, 0x262088c07922c213ea104a6104b44301b341bb2002292e2ca2005b00e6ab8c189c1263b18885bf40975c4614fcea4980416b8455a3e77894895491aa68c88020f2678106d1c09b20a0b7506869aa17630004b20a926409199d10f36afc93ad54408cd049d2c441e6c84461ecc807cf7223a899c858ea53d0a8b6b699420a57c410039c69020048848a118c31a40203f4c08438ca72028334a276ef360ecc9d7355344baf1064cf044694245623809c429c7ba49601cb41644987d0dd45488552fce8c35142028193661864db340d180126257a985533567ccd99d1620c341900aef8c004314e945a5287138d2072d267a06e018021df6c72aaac4c33dcd909e6d869c804933a9002071c263001ce4a0208ea64740332b7080d0e12ca1af866a030cd45294768d1779486972023dcd2d3899139ce094e1292a4e070030948905ac2dd5b5080ce67f8164dda9d23516486a625bb429cd34542041248e0705014546665b402878aa264152082a8572e0a331003f4008be1c40ea6daa9149893d460dd20212e4e058684514d92a96712164e221933c4a2d24a0e017c71082810a800adb8846b101862a2c053aabfac0e48510540d800aa62bba9e812001400b2825092e1115a49a2b2cc22269e25b19cd401727651d6a286ae22018b894446132640e102c072d4c84a81aa5a4a5b22c090052864a2098ef7f73c1a4a3d203b212543989dd02e079),
    (4397, 0x8b4188807837444e95d35944f09023aa0810b8683f5e0c22572733e901aa6ba01a2c92ce006004a1b3a043e680a42110cba104a0dd0e0482b56212e676647024ce34431009af11d34583641307a0e0444b1eb63509bac4824507e65d0226a300a42402ca0ede802da904c6ce9818ba9f169228965e668f9b650021012228cc0ba4450001e58bf86e0048d850116b900c8d33af39a38004813f235081d42011b618096a40659361ae1f8254c21291207a96a3c084a03c65a88e2c1d6c900101a21b84800ea002c1117ca2d4176e2a090fdc814630a51166b152018889c47c410adc95a66932607bc593c704906e771fc252037f81d501ea6fd0174c722d4240870224f06687574821247452121d2c6889a6c8240c00450d530a0126c80754766eca0938bd13c3b8211828a18800ca90dc0562788071c0eaa11f09b10ce03ca06dd04745d3084e51492eb7dc086c04ba40663b00b8084d6e9714c60034c6c0fd897aeb29c075b809c740ba06bc4c10640ef20345b440007528491e0200e298b30fac80c60364d0296521e0868236e6c02814861e046208841280205b96028d1d2388280e3ba485335c64101fa1ab086cd89055a438aca8a069e93e4a117b9e148cb71f0c08742c9304dc4a799517a8011d558c40c9c4e1c8fb09a4b1200673c8e4f0ed647a04642cb01a59b02c04e466d2773d888ad8261389bd3927820c9d66a3bc84a2298063e48b1badfe456f02e430281b0c083404ab739ad330219606ea08ce01a120917),
    (4657, 0xf5465c82181ea9f287395228c8339666a482004d620b4207a0112119188f006ca0de63fa43e0815348a11228929924084722fc20478007482c847b4401441925383302d061a10067d5ea005acb5ca94d1214558db99a8b4287a00da8b25da814439208287c4676808800228646a045f527113f08842e30258c493f810a85265d0800bc5b2343c81634c6a9279c509cc99e69c0853280c9cec9854658aa34ef2d0a1d81b896118902862fb3a20a048ad06954b71a0d08a712e00b253031048670ca98621a3ba22cf2148c1c35966920b06934b13c403613543a2514e10a42500616781fa32180e067b50a462c44b50137d382952205288e36076362c9cd0a454806866b860c01e6300cd066ec69a1b7124505d9214b062140504442689701030b15404ec810d214713253d4f08993889513147430b89dbc40429d0a86144924d5cc530fa91566c2f6a9a0040ad68750e88b1bc10207960ced2ba642a4c1dac9103080774b8317a810ed13c059dc0b2493209d92c00c6ea83f782295d001c0264a182701a7c34430e883804989a214e4182073053241ccc907ad8ab522b5c641fa03fd4e2e12a285953840d1a51555e08158178426b7f44000c7c424386a78382005a4053212a110498278e6cc6722532d80e5359442d196358878223938be2025c639933c009e9f82459e0449b5b0927ff3aae2389d37c0b18602c2e3563bd3f246a802fa7b344c041e7deb420092c90a0621e0294c65de0da304092a9402416ac009383ce43cc887600486ee4c0061161580271641cb3e0a404b0503940105f1dba7c2d60e99)]
  refine verify 6 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude7 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 7 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4111, 0x5e6fca2e49a9f99f7f97557bac9f076ef97b74ebf472d6fb5edce96927fefb7d9f93e2bb37b5ffecaf8ebff24d4e74b99edcd489e317f0de5beaa35fd77d9e7d6ffd0f9ce9cf7b91d83fda5f2ddcf7c37abe5f9f6299779ba736d6ced517f5de5a5de7f34f170d41af6b4bff96e019cbdf8bfff4f587eb4eba52d6a490eed1beff32edc857e57facffaefbe317e7d76af4edfd2bfd2d7b2e79d67e68fb4377fe34f05f36eb5dd272eafc3fbbff9be0ef637092eac4b55cf50faba615dafcff17ffb03060fc81f5f8d8fe26fbda9e027aecb4ff32e5eac1efaef940ff7dfec7d7899ee9d6efb7e092f772e61b3eabb267f9fcf9c7cf23f9dc62d9bf16bdfb27f76ff6efe4dfbd68fd9b463b9fc4f3e39f3f9fe64dd57cd8674eef4907edf76b977991ebe37fbeff029f75f78357a74cff2d375e40795bdf647f1b1faf813f060c0dffe8ff3f5ba865d5f0af3aad2357490ec6f707d9ffddfc3f574e4bbad76cfa0f2c7feec2df167e6b9e74deb4bfd4bfb72f56ebe7e8c7df75ff35fea7ea13b74cff7d8b7709256b4a5d72d7e1af2fffd1fbd3980769ffd2d6f582b0e8f2cfe7ba5a7bafe8ab736b6ce5d9ee9946f9fa7d5ec3ef3bb4fa5bfc1b89def39739f0bff6be79beebfac557da7b0fe8c7912b3b799d2e72b24ffd71f537ffadecdd47c9f9bedf7fe496973b7adf6b4e2fd72ede9f76e0f935deaae9fef99f95927453f67b),
    (4373, 0x90cd5f62c99fbfbbd9ae72ddfebceaa2ebbf03d57d85f74f29cdd7d5923f5baf23f565c279ef7da7da6a6dbffd35ae7f65ef50afcebb9296fde07d1d7f33affe7c47ef3cb3df9ae6d9f28b4fb71e7b9edbf5fe7fec82fbdb6ef2b26b189249babeabf1186fe3bfbebe1da9ddfffffb66c4e73462311def934de4cf20dee777cd2f2fe07bd76eeea5e40f5bf40e4b779bf7650703ffc4c995f7f576565bb37bc6b568cdef735ae7ff8bcafb7e31f54afef6de4bbabbf279c1b2d8e3ef6d56e6d77553ff745fae9ffd99bf2dd734f4b7c3bebb27614ddedfd7f87bab32f9e6d1f3d5a5d8feeeef5c999fffe755b69eed7eedc6f7517f6df37e45dbfefa64e37fd4c9b32b0bd6de6e63f7bf161c57f6dcfed926dfcedbfa8e1a3f7bf19d9edaf4353364caffb1c997dff6e89fb3edbfa2bbd8eddfadde5b6ab9fffe664ebddddfc6e96af3e2d9e7d3357787fafedeeca1b9375f70fb4bcb3aed3f666ffe5d7e8bbff2abbad9daadbdf1c6d360e793f757749edbdfd4abe31fb7d4f47ff9d6b3bdecc5ab58f7b3769a9babfbea64c8fff03829bbf67bb49c0bf6bc09e95dddbaf781fd3d2cfbb9dec13cc9ecb27dee23118b39c8d9b7ffffeee56e1f5f7f71fd8623f55f57649246359353ddb6f7d04dff9febf6de779e3b7cb453e6d9d67ef34f3df88f9ffd733fae2f81efda52775cfd42bde9bf9d6b2fff6d9596f96fbde790e9abf13d76bf126afaece53cbbe86faaf03f75d155cf5feed39d66f77f7e64d1beacc25),
    (4157, 0x1f3fb4ff7fd1c9afbde86d7f278bbda64ddf355eb1f4fdff6ce26609badffb8be9e6d5f19177c50a735c5cdefd8afd9f9edaed3726d8cc5fbc96bf56a7ffc520e9dfde5dbdf4caf8fefc9e115bf6de507fdfe0e51fb7abfe7f6dba7dc74c3dda77b9e9eecc980ba559fbd6d5afb3fff7e22bdcdccfffef1bff35dd4285e77fafadaee6d9c1fd7dd2ed9eebf29c2d1f11bbbf7ac8fcc22f6d5d6abcb2ee3ad459bf7ffff5973fd7ffb5fa33ef8ad8d5e3ba0bc3cba56bf58ff72fc3f75b6fbecf7566b955ddbf61d67b1b0fdcff0bcc95117da37e0f9eb4fccc077ced6b3754ffebf1fafda9bebc7bf561e3fcd4f40657b69ef7eca76acf1e3ebc7ca7c45d04aabe6fef2bf53dfd9f55482e88f94f8f5f1e3cd5b94dfbde5b7a980bcacff1e1abf78f5f656fd7e3f5ffcabb35adcfb80ccfcb5e7c1fb16fa22a4cf43fcefc36379ae1bf6eeaa759abbcdf7db6bbf0fd3bfc6bf5a974f0f41771eac6d47df317eb7ffaff3a6bffffbf668ad71dd34f55aeadbd10cfc4d7bf77623e2d0e53f5de6dd2efafe0e6d9dd6d7d7fb9e850aeeb3ff63dfffccecef511fbfff37d6adaf7e6a974064cdde5e77b96ef0cb8ef976dbf9ff57b7e29c1feff829edbf6a21e4fdfc7d4cbef6e9efee5c128fff95abf5a4f7e8cc6d93b2dd6de7e6fd46fdece8eb39428fba263ead9e5f477fed7641991cdbfefcbe35eab3eec996f74793fad85ef7d64e2ffbfcb7f3f),
    (4349, 0xaf0c77fb36ff3fe0ec9d3ce6ff157197fd39eb7ee8f9f7e8dfffba0eff2c4364de3f99adc6a24ffc2f17feb1d20dfc3e75fbcf3cdfc39f38dbafe8fb9dc59df5f9bd9fdd0fe1607c6e33ebefd1dc64ded3595ad6eff3db9cc1bf5e8ea77f41f5cf43df777b68ee673999e5767347f79a373efd7baed63e16ce3ad8bc9fa77576f19fe7cb3527a2772e19e9c299fedcc8381fbff4f3dad375cbbb56663f44e77dedb7bbfae458b5a9db3197d77fddf9b55c81cdd4bcbb23f6ae3de9dcb52bdef7eb1d3eeb6ebfe4dfdcf37fd8ae3dfefe600dfd67e7ff5fffdbfdef6956d4415fdefdfffc5baec3fbd6f323c74ffec541c150b9e9e8b3f54f9fa5f1b8c29a0f7debf8fbf8efeb4effb9fefbfef8de7cedcf9ec7dff7dfe77fdcb5fdc7f7c7f5efbc1650c763e97e7cabf345e5e742a0e0a8dffcb8f133daf7f0dd768fffefdefea08adaa5bdeff6fffebff9f9afec019fdfef1d46ffb3cefec9ff5db5df2e35fbdef52b4ee5ef1d5bf1374f4aece04eab67eeffbafa6336e56b4689d7f77b6defb9c8bf199ab774ebb2d6f3cbff7e0704cedfe650e5e61d3b91792b34f9fe63dbabb97e4f46d71cda1f1add77afdf3b167bf8b39ba9e667399dc5b7bbbef0bcebe0bfb95c5ebf60ce76f3fddad6a6b2dec98ee2fdf5f31d8f81a1fc2efe6f67ebee68ee77c5fd76c73e70fecf3cf7eb9f0fec12e35ffa3d0ffc9158ed667f1ec9b08d3fdc177ffec5fbe7c5dfb5e72ffa63aa3fd9cf2e4dc1ff3fdb37fb8c3d5),
    (4099, 0x3afb686ff5d0113afae29015cb99f35fdcf05e7f747fc59a79b5fd2ff75e8afbd5dda9aa8f34528efafb66fb7ffec3cb7c46f95f6dc15e7b3cf6aee6e62abdebceeb89dcccd5f41355bfd7f27dfd4c5dbf8e26fbffdedfdfee7dccbab53de25a1fb7d417ecfb38b31353cdf2f1b675febe9bbb7268bfbdff68aef2272fc1e7f76fddeeb34d27ee3c6af6a6f358eaa695e3e31fff5ccbbdcdf7f6ea4cbffd2376f95f6f8617d4f8feb2356f9fff75d777fc7a4495a67cf93ef8cebbbcabfee32355f86fffa05f7a3fe1dfe951b4f3f1ccc6c8f6fdfabfe6d9674575fde6feb9f7fbef6f3c0e72b25af2187e2d7dfcdb5f7d3738bb57cc1fb5ddeababe37cbbfb5fadfdd3ec7d5d57bbadf833eadd1cecbefadb3fbeb47e184f5a4d4e703cf6f7dfef9d7f67bfaea2e69b67fd5fbf6f1363338fcf2d8a97fb87fc5efa05fff61faac4c77fd53ddd731f7c9f3e65a9225e3feeebaefff9f6ac4d7f1f2be861f6fa9f6ec4bffd32576fefb3bdd33afff8c7c7a965571acf656f563c77e4b2cd77bbf6efe783f4e44f7516ffbdfd164eddd97d7fae6d8f4fb3cac8cd1cdf37e82bedf85a47bcad5d33be77fbfb7bffdf6471fdba32bfbe4febfdaac82fab333b91d773d7bd546767756f3cde7a83b6fa9f623ed3c37ffedf66df5f714a2cf15595bbabdf517aeff4bfad9e59a3fe2efe7a0f3bfacf99d3a809475f5c880baff616df5d),
    (4133, 0xf7ff8efffcefaffeef4133f4d03d5e15a79afaffa8cbd9ff7dd1c1fc489e82ef3192d5cffdc6eb34b08cba7baf9be772dd42ee7fb96de81edb51dd7abbffdf06cfde7e9d77adedbcb85fd7a361ebbf5544de9b575faf7c6582bfcebb3a1ffc5bb4dfce6d579cc9eafdecb379e9ef76db05cc39ed1a371adf5ffff9fef6e3e52cbc2c9b56b7a4efffffc9af3d7b7a047d973cc62fc3735d365e7c3ef2a2ca9db7e5eeefacf93f1fdbfa5316af4fdf4f9d46e7f5fbe9dda2faa3ee5ed2fc71eee524ebe48afdad1864ecdb6ba2ffdf6f0d0bfd976c59faaef77eb3bee7e6914eb97e97d1dfddce634fdafce7cfbdcfefa7bdfded9587d2dbedfbffcd4763df4e47aff3f3fd789cbef1b8acfff7edf6d2f86a6defef797dfcef7cf9cfd6fcb19ceefee2fa5fa75ca259f9df735fbbdd57e68dba6ff42c3dbeffd175b6cdc9862d6fd449f5c929dde38fd2de9df157d16ee5f7ebf9d8ae7cbefcbd5a3297f6fe3f27cd7ddde9fb6e54d153df0f9e9b2eb3b0fd18cf3a6f8817b7af3d64fffffdc97b5ab64d0f4d29f1dbdfe7fffebed63b162de70ce836dbbde5e7b34defd5e4ce7aad9cfecb768ffe17375cff50698fbd7ebab65ec8aabf75e1b17afe874f6ded7bae5f9efcd83efff757aee2b6de05eda77f9dd0aed3b9f67d77974c434b35d8effcead2633dd05e448fe0e2efbfe6f4c57fd7d6796a1eaf02cbf320bddffd7dcfffdc7ffbd),
    (4259, 0x3f17d7095e52df83f0fdd75b91dfd3bd7fa79489373aedb79adc4d797f89fc97bb637fe27da331e6bf3239b5ee77fffeeca1a9595f7dd2ecfb7a17ea0deedf77686fbef202ff70e7ee9aecffef097b1527df89b3676fcbe0b53efaf3afd57ef7d7fdc3efd9ca1e0cdfd7168ada6f4ffcfa77f9c717653abf7762bfc03ee1ede15fbfeae96377fb6be5f36c3d19527eb6928f45fe4fe4fbfbffb2c1e65f77e37edfe31fe7e9ddf7426e1eb75df3b6d3fca4d73dfacbdfda293f7fd1f87070585deba983fa683cfffd2b4deaa77d0b1ffdc7ffbd62c6f1fed989fd343f4fee87cdfe77e8e7dc61ef2355349fadc067e4fe7a5eff9ff67ffc437736a87afbe5bfb236fa74672b8ff73ddef76ef7bbceff1d4e62e5f6c4dfda7df5e156ceec23ffe6ff9ff7a5e7f27e603b5f92caac4f7863be717ee7fb3e177f2fc2cbf919b7f8f6346bdffe3bff8d0bee557b2d4bfff3c165fc195d7ba1a0e0e1f8bfefc945bfbd35fbceb253fcb6dcfbaed787642efbb97e7f8c7fb7ec7eefa67834dffdfdf27f27fa2f1496d7e4a98bc36cfa7d6dfeec69757fdfa87b7877c03fd46eefd5ca6e8e39fee5f3ff2f65b5168ebfb3078539bf7c3bfebef7eabf5cf5f7cad07d3f6e6cd91fbe4a8de90f7ff375977e70eff404f7df616eefb77b057e85edf374bbefa9a9585377fffee77ad9c4cfd678cc5be47fec6dde93f91fe9eb23b59edb75cec9129e5febdcbfb89daebbf0fc1fb4a7a90ebe8fd),
    (4513, 0x107cebcb281918eac59f6bbeabeef9cc6fe272bf663f24e128dda1d50d657fceb5fff7ddddf5cc6d5e6b9aadd8bffffda6b76d7fde3f0f92f3b909ff3eef3d5af296df17ae1473203b7b293f7ded11a76db717ffed9c85a6fbd5767c45d3395df5f3f1b3817babffdb5e9d33b3fcd5d77f8fd1eff4dfcbf3b76b23ab6e32fc57ead7f9b726de3fcc17f7feebfa95ff13f30126a77f162925517f63c7753fe7fbf1ece746fe0196774edef7ef8d4f86057b7d7f55bd32ce4ff1dd7ced2ce1fcfed9aa298a9fdc4cabfee6fd7fc36dfde9a8bdbdf007cf9af8b768c9c7d8d77a1e57f5fe3f7ef8fd5f7de286e1fa5f7abbdd42cec5abeb3bdb86da6e87fdbac9fef5f2fdd6dddcb4b5e8be25c6777bdfacbaf3c2e879d6bf7baf5bcf6bd77bf5ae785d0f3d74d7ef7bb98e91f45eb4b4eeedaefd3ebdfe4d76ff85d96d876f735f568dcd0aef757be97e1d851efbeafc7dfbf1febfa9e17bac6f8e4c5bb47d67cf803ef6f4565efedb0ffafd9dff54c8efe54651566dfcfe1cd2dcfaee3fc9cd32f6abfafb7a8187cac7dfbdedcbb9a601fd8b9cde3f7f9ff2bb8f1bfa2a9251a3fb9592033f23fea57f5dffbfa0cff1ed93b67fad5fa8fd31db57135bb73f4fecbfde2fc7fbaeacff3732e5eb6fff577a07363f3ebeea732e88f9baaf7d9684e6dfffa3b6db9622defbf2537b701338a1d7a3eda53d6af3ddf3fe42773d27c3f1effadbb596fffff46ed56759ead8cebeeeefbffeb5cffa9ac2ae16ec521c93f19bf5391fd8ce7ddf55f75be68d5c6260534f5cf83),
    (4877, 0x1b8dd8ff657edbfddec79bdbc5eae57f7e6f796b651f7dbdfb7bd7ba0e5e776e6699f4c942ce37ad4b3eda3da19a5cfcee7f7b0efbf7f9fbcfe3d3f8f87f6fbffda1123b2e97346b366fbddf7edf13ff12f75adab8a4fafa7a46de7053ffd6b711fa955f7361fea32b48fd05fe78594df4ccdd4ffbba9e3bea60e97fdb47ab2ebedfdfb8ec7dedad8ed7e6e83fffbfe7b74be65b716c2f7a2d9e7fcefac7687d5d1d2e77cff9ff870f7f0af1429d4d59dfde2b3dffd261d39f554ec1c9ee9bf9d98d5edfb06ecb9dadbb5ad67359377f8951a6f3e87d5e6dce08cc9c2ddd2ddff3cb5ab66a46993e1376ab2aa58797acdebf9a5ddff7fddff11ffae0a046e7cf189bbff9d86c51ba5177ce3befbef4c7bb6d7badade55bafbd2b767fff8eabff31dfdef8d52359f98fbfbd5b39cfaf262b35193d7ce736af7f7c67e6b12ac7defee33ff55c7fff9bb52f7d76a9ed6d77adb778cbdf7df71cfba297628d86e7ff76463cf9d88141d7fe23feeffbfeee967f5ecd7a786955355bb21f2658959b56b4f3feed2eed0e4cc41ced9eaf85f3d962a47fbb26b39ad6b76d6e74dd837edeac66e7f65de4e0dcaabe72e192ffef351efee6acae50a3d43fbc387fe7fcfb9d2e2eaf85b8d7dcff9e6d17bd0da3b699f4bb79ff7fff05d9fadc6d6def8dc77efedf5d3578b6ffa5c195f71e5777fcaecccbeca6879fe82fc4b5315fe1b3beaa57e23b5afff2839ed89797d7c94756d6bbd23ff23edfbeef7d9b358b3a5d3712216fff7dbf87c7f2f1fcf7e7fbf7dc37bf9dcfce96616f16df34ad7b1cd0a4cbe6599dbb9e9c177af7b7ef6fbe29b5a7bd9fbfa9d5e8f6f678deeff6dfa9bfc6ec77),
    (4217, 0x1b8ceb3eb9cbde5efe7ea3cd5f21bff7dfb83eff6f95eebbc6b9fc47d5bbe60ff8b45d073b59e531933c656f817ecbeef9ffc73debaf67b1e7ee3e544f33be2af8f5edab450e3cbbfcecfeffec388d95ef7ba6ab7b26bd5dffdefbecf2fe51168e99b929dfefe25d5ff68caed6209f1d169ffe1068e8dd7df143ee9be5e49fcefbbbba1bed9ffb77ffb7adc91bf5723f7e137e455214c3b57c4dd7f5f6fdf7dd66d66bece9788f7bdfd77472faed93a7cd6e3f98392edcdf9b01dff784bad5bdbdf6de4d4e5258ded977cd6de76dc558dfec6f86f2e6ec3faaeeff07e7b4cf3fdfab21a688f702ffefded3e1dd73f33d8fc6f5da8f193b83450a31f92af653dda3e6fb3f4e2bddacd6ef51cbf37d9f16ef29bd527e31428b077263c56ebd8fc6f33f3aee1f2defdffd03bc45961357eff3ccb79f83fddd57f0dd9d3d87d8dfec6a8edb9edacfba6dec6929cac9edbef6f6ad7487bfee0367ecedd27067f1dacf9726dd7d38bbafef7bc47a5cdf59ad9aefbefdbebfaec8fab70ca12a89fb21fbf13abf624ed7b7ffbb7fe6df6177777dcfe49e9f65df0a3efaec5c5821ffe5a2e3e411add4c5bfeae91fdfee527665c5a229fd3cdf7deffeeaf5937b55977bdea6c470dffdfcdcff74f1c28b56debc7d51f733c8a9f1df9e379bd75ef38ffe7ddf4dfa07da98f326329e6b7382e8b47fc19f76af88fe758f75dea7dbfdf077efbff613eacf15f9fde9ef4e75f35cc77),
    (4721, 0x1af91ebd66fd70feb3c6d9c234eabe65a673c3cce64ff97c28dfc98cf53fef9ebf1530dfeb9f8f7a69ddb6ef7667d0feaed71b4cc5ffffc4f8e7b5503eff1ed7bcdcef7dbdabbeff0a6fda7f63f6f150cc43f3bfa9ae4071eb178907f33d371723da3436f7aef7f53fefa959a7f1d7e579e2f6efd7af559070aa713f177d5aff9bedfe8f7f5d46cf1ab7df815975e9f6f97f66cf7c0cbbed5e77ff97339df31b9dbffbf0ff63fc34fe474ddff7ff77cd32d9dfd4bf673685e5779abf5e35495bcaea4c8fab4fe7fb4f7ffc2af34cef2bbedc3ff7f37fc9f27dbffaef5fdd91bbbc7f6fe3ca364de3796ecf675ddf853eededb12abf9d2f5feef7bf2d7a77ffedf6baa77f8d14ea6f4d7df1f7d82b6b9d3a15eb96be4e57aa769f1bf3636beff2e7c7ddf5df93f3ff3f27eebeef8f9d3fdf5b1b3f63e5b957a9c9f5a75ea172e75b506fbe3efacbd95ca2c7fb9575bedfffb97ad3f7bddfebd2e7f55236deddf287eeeb9bcdda7b1ec9b14f1fdbf8f77626efebdd7ff6f93e4ffb3fbff0edf753dccb3d50fffbcb7f9fcb57c4c95d4f6a4ab1ebf567ba9e85b39bf4afee6d32cfbbffbfeecb89fcb0ff1bfc3f7ff6e7633ee733a7ffb9eadf74c0fbcd9bfa7dbe5eba6a07efb563cd8aebfbc5fedf67fd6afba3f239543826abd7afddbd1e7a9fae3f966a57dff2bfbdd7bdb0b16f13a3b2f33f8247a35e3809d657f73f08cc2a3dbf1bf96fd943fdf756f6fbdcecf7ade3fdf02ab79c7c8ffffe8ccb63add5fc2f99bbddb6ee597bc7e75fec32a3f5e7dff2bcc64fec50fa7fc99ccf0f399699f55cb10e6d8f35fc3afd9af5e27d7),
    (4159, 0x62c6db0adf0d6b5f38dc519e3c86d5373c76dff9757abf31ab5bd69ab47577727bd2fa76fffccdf77bed2e5f751d3eb9bb39d7f47c5684ffdeeffece5b1ffe9f5ffbf17453eb3b9c0b45f9add1ac1dfcdd7e38846ffb7b8db3153aedebdedc05d7b43382cef3fe7af8a0be9c7ba27f9ca74f4c2bdf7911a5f3f35607dffdbf62b3ddd7d7a9d5b7d749ff88fbc64bb1900eb9fdf3eff7bde7dcbb7ffb3e6e760d1faa6eb8434763fc3fb3f9aafffdf69f5c4a3fcddfef83bf0b95ee99d7bcd7299c07cb6b6afdde3419dfbdff73edb753bdff7fff1ed70e9d0f337f60fddb8969fd7fed6ffbfb3601752fb7983b39fffe34dbacaceaf0f3e4ebdcf3377ab2976e49b7e645a267ed9276e94d5eeccf3bd727cf0f573535db2c7fff9cdc19edf4ae806cdfdff6b7febf9691dbbf06feccf0b970eb78fffeffbdcaedb7ceffbdfb982c7bbf56d6d3e03994eb3deb9977a9d0fdc1f7fbb3fc523af96fbfff559fcdfc3fc6e2c21d7655f8b06e767cdffedd3be7bdeff7cfbf9d70098dd263df11ff92ebedab95ebebbbcd46fdbffbe06acfcfa5889efbd432f2e539fe45de397d051f5e7fcf7341cc2deba03b7bd7b75ca8cdb1dedff6211c7ebb3fb8358bb59fa2d039dcd7ca2e8fdffaf97ff8da737ff77bff216a3e2feb9cdd9d7cb8aefa74b7deefb33fff6e5f4bde4eeeae2d596bdad58cfd5eae9ffb6e3cecab613c798a3b1cfad6b0fb50db6347)]
  refine verify 7 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude8 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 8 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4139, 0x5654101b1721c174859252b8b8211e75d01985f3e44538cbf224712a954601b29462988576001691ac41abc2e346a0b0cb26485b462ee28db6943d44629fa684c4d208a4026b664579a92c0201151c9084b0cc42417cdc44973816b141092c85014055160502102476e083a0f37881463db042008824033c209884804951246e821258c83bcacd570c0889a014f64e5608d00397e20240108c88101620423758ae26923a34f140e1a08154030ae509308308d25e0024acac87a1c940534e18903766476041785d59e1c6ba88deb52290065ebd2c41980160b43ca0b0c902c8f04b017c8230955c00b9129341355a0c0523748381eb01b351459224a818dfce87c1d92d35e0a0348a21ea868b1abdb79d4128c18d7a4c8e968ced4641fccd3ed20256a9cb633e10b6295481a45a0078436de8c430220209446031356c31938524b5051104a1172a171c1ab7504222882180438cf7029320594e64c48d7abd200a6f00942ab434040e9726a481c41a153a48d8a5910204c17cb617482885090044a5a8a883f130c23c44a05860e21ba349c894c22e1153179c1065124da07887ab1881063c82c80300ac1452556110b0b18168c2e03306b1853c04850d0259c6364e3b2522012b64890e0351c018cc2b01eb1593d0bd140c8120d389c3121b375628012010a8264a253302022a910842a918c1690d26f9ed0a35095d8d813f60640b8dd432657),
    (4327, 0x3ece08bb493c6c4611e8520823284c182a6d2e14ca5d00088b18de731e3325923162321a362cd8e6eb29590448301f1c9155c4454c629c0f004b36018b11100092dabcd6b3f1c132b76aab07ac142cb0900814b27b420b0f804038cc08e584a255716d4a1eb1e30b02708354a4292cacf6f5c401ac3c8cc162790360b949c46153470561dc528639998c8c38d0c1d221c605a3c8e92a850902741d270204cc6fb665292b0009b502a5d1168290c1d670cf000036320af67060d971622c13d051140e88a4dc4695885b06b846498272af149d99aa0802c39008979668ace8a0182421a457afc15196d58b0919880990161c0995aa01013529201c4caa46391972501aadc85b08845c9d7bd5ea8042800e89042809b0491e6201a4c04906c09d1a6edb2294a139e04918c62d2a555280035c219a880fd864671a65c4285e2043b01dc52d5b8982048171223453f000a022bd514e83380a20a00f93925aa4721e88430e61ea61da189738500c41c90310ed6a084a86c146c2a8d1cc98291171d32a08261180281081f0a4f2a10819284068f1a46a1d49c3513981009192d0003d39104068b960000d3c693228849311d1c682040212018090e9c40401091cf181ce08541a253794a68733396c0900e7c2865ba34200374058600ac2e425fa2175aa06238e934bdcc39891628cae0d7602819a20da68e29a6fd898500363e0417328af693fc05b811da660102b0c01b083038688e68813c6a1a6e628924213),
    (4129, 0x38e35d721a1ac72e729bc2429b0a64c0aa0a50b0c007e5780510cd3381a71359f2067e899805bf8542484450050c43b2d77207e1070f11d3d10c6678a0ed252b08e041f6408816ce62410c63a43903b920882e7d0b0958718814128020b090aee705c1c67a805a10944dd04a0adc0ad41b1a5759aa48227d9894ce5255580d020d091313c09e9059a7324a1a4a0535ae0294310a90ec2344094c2142314a786a999398c2741b026461a47d4f9260e5514122fb55ce142c87998302008c58841e02ac869096ace180862844c84e0c010184058f784b13c70467810ad4849249b420e11c11e43c826578960c321bebd0016c9a92e8ae9d15a9d930100a43493a9a8489b49133598f058a70f3148491892e62807703c49201201234ba05b9c344116a723a0a9818af6de756f7ef773130147a4d019ec860ccc451630866e480b591400206082b2002000186e9045d1777895c00a8030191655c12400e86ac170e3840086116f48c8212a98019ffe278b1e835112851049196a4494506370c812435d2ac205204951800a0a169a1a13458c60630474e3337015f1684a2112288458e03281acb8117736882481804e4ac9cd40ed2396477a148920a1528008115e21113801e002b782535d801042480e2f08940e91dc71792860a098b8b28085554c133c7c08723a637614484159e52304c74fa430735004a107c0ab94420c484601098aaa941),
    (4519, 0x209897a00a5801011cd851686530b6a2202772e1624d504346826870bee04fb438a8184b23863a129190f68319f6683ae1ba68636990c800a3515e5ac18952c20a03073eae29060d440147a30e35d5ace920cc09f52688200c467510808d3827e11c00257a8879b0b9608835f0d45ea12048997f9f20d04c63081172e0c682497d5e14be0435386025a4f6302ea807a8ec608cf4c6a8038c0808515180349e280a222309313f8a60c90ca89811d2e033a80401212aa8142890a7309104017a69614d8c67ba343ad04c7c66c868463b080382a14282388152408dca4d66442472dc080e04b741013de31d62891389c8119cdbc89968c8289686231a9e4741a066a3e682933b0818f18113b0c0e1cc4401a1313888e4995207816602e42fc4602108709301df3154086a61d53801540df50e8e609802622e76a092f2a20e3986208a4741bc485532550192497cce040b145a5142c642900264c58250f9610d0a980cbdf91d7a46c36e4dc03a1a5b0306c04a01150064380e439a08acb9b9aaa3240f7528b5aa963826f71727d80b3028658414d908291e640c14ac0086014aba6dc83026bc90c3a4f1b117276d2da004c220b1aa9684911921f680aeb8a392908b88ce01824300043fb431241857c889c1002020e31af40a9c284599446cd72c7208e14a71dc014809c502a029c2894d3ba156000e999c8b1e95001c510ad036474e8081eb8037444f114372b1200c46985bcec74006741251904c4011d12521809c048547e626315ecd25810c588f19ce4810904097),
    (4793, 0x1412d19a14617040c8411809501602f74d9459590b314c0b25898b0f899542aa603d480c532829ab5ba1fb226201a240a01203bea4d59c6d204069b52188592f0292c0488da01f0c88b140c4f829e128620801a8058085422be61f4164992d927ad2db200692584636a4ce05476c22ccd0173064168b9ed01f04308662accd0a3499b885dce93bc50994d93ac820906c9c0487e246e5ec514c060b8b00080822d0e0684ed3c93e1ce32048622b6f3a6326c01552a60c9313294581398c9896210c0e0581038e21226149e12cc96220b60500d6a40475702a59bce00c630c19288b4dbee419ba4082848f0a44500094492113134ce1672e0a423b7e80c18cfe9019b42108e800571da22e406d0d12e02a2d5ce1921b3198a101944b03041395e68a8c0b0017099f109256e496031017425901d0701138f479a3cc06a33696c062958288021709593eac6d2216522cf0904bd3202c7ad0c4651498681af9f5443b1286a1666e7b441991a508992102baa4c30000fa1a00e1020cd9875a5aa3c680043850a5f20004c07c997b2ce7002632c86e30690d092a102b0b7b81302c0adc31d4d8d94fb9bb78eae68aba3d05200e000c7cc44b430f2f7c6cb8833928f12060751d9920cc23930107c149f2074d6c618293963b538380880290a0d3c87050ea85cbc00089b07ce2e0220241d0005194b085b41c241006466ab8f850202318918950340125703af48b063db5f804992701ca0a43ce25c4a0b162455466e00866d2852002e86c4042991655021558071d704711280c02b94008243c79906d6524640c6518b8f8770372e06010f158d43b1a69c21561363),
    (4201, 0x1715e4a1ace81561c1644b08068098e046c347059cf4048146041c0a34c8cfc50a68a9aa74804a41989d5e0319c62952f824889b68e7866047a15e31852c8419952692114506ce05a60c5802ee149b265a58486942aaa30a7d841bd8eca4029cd025e0803943daa48143c181010238610146e840814a70c234c6b0f809e085bba01144625c8a9681441f338279080006a14c2b0244b906192851a562400800d445ce1698961726a95a001d662f82b8da098462cba08ce6a8980d0408d01f28012c3331d0a1d6d670080e006341e98a32889ad2d8407829c38834924d14da400108291154715276802007abeadd29943e00a00df23d11d1245014cdf228c5a944e9b19d8631a878a598077046f43875344524c1248441201af49450c092a34cf38a695a984bba178195d144b12a5a1e0c46b5906433ebb3e9a1a420845002280627608b3d4e5478c8a492bca86aa89e1e9a41322f24b0042caa841fb107209d348118590a889da154089021808828c8c60210c7386008510acfa88814a3a04c00311a21f101e88024adf11fdd1000027500055272f420f85230039b7019c2740f4a806c6c8884c383d29468b4800155a943d38129f054fb01e4ed994cda1338bafcd0c2557b37606101c42c00eaada8012a810e2450c467a3837a007d01a111b088eb2141399b37c69fe647fb2601a20541db010c08ca25859617309001a2294ac654981188aa3c520817475859),
    (4127, 0x898f0001e52168657ea6d4126a004cc2c370b3acd91908c1be814002178030a080684a3c1e656c2101221de101242088a08e9074538a482207e510450e8304cd14019f05a1cc134c280e101ee428840d05f21005236215982f82ed48941680010142f4151b88655019890c13849ecaa988368c05a15c2c18d239093fb04079b5b0d3605b1a74901f6d97a43200d8012081c85fbb03862cccfe6e688838a26302a4a604c0de27ee118e7097a12fcf812481b017e0d057a83d5d18c082e28838c5d5ac9748c21da158c56fae9f50423cc8c877f800d1d58b0856560afba13013329020872250e302453a4121e240818209e054ea882c42eb5a0268c46d3ca59eb19f54e8058f6303c10b03abd8211431501092108b3b695667061213341a0c1e58c050a762060ba726c4f1a43329a9e64e4114111b254b354991700c82c2406d62ae88505899891c9cd55b42013f14523570ab6240061862438b58041cc4224b8adc00d7b9d0973088574203a008d65ad4f890944043644bd80c1c468e4b4a85918fb20e38c83d7ce92149e0b83810cc230033a317d425079028b10ea3e6849d7599c0391db2be8f42b9f2c24bee21091401c0c00b47d88c5521c4240930517543540098300df2561220888da291843393e5910ba02500468193a33401408041b0a8c041a8087def6029750a5063d9124dc607171d4115360c142f28433a4bba29512c81b)]
  refine verify 8 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude9 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 9 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4201, 0x1af41b2dce27a168fe6f4e06fe2def7f4eb97abf3fc78fff778ffdec2e7dfcbb37f37bbfd3935f389cebf6ebcf739ef61fd5b64a62ccf5d7a1d3728950febd755997565ce2db827a7ac5df126bf7dffecb559e4cef269c7f37bdf42dcc73d5b73a3abbcdc94aa1ffd43fa9ff2d8be0fdab919f1f6bff7fdc0bd19c7a5d7dbfb0ef8d215afbc97bb7e9916766fcebe6ac2d5b54af85f647c761fef9d78e9bf9c358ca737ec9b5bf57df07c3e30139fb9fe7fed1ffcdddacfb4b96483bfab28c79cd787ff7a3c3f6c9aff3b98c218ca3fc6dfe8e7fbf9da76edebc4ebaffbfabe54eb36b9bfcb38cbe60cfda0968cdbaa4b5ec6b7c79f9fd9bb77fad9e6894777bbac85ebbfb94e85ca77f75e84d777bb8a459e6d7fbb766fe7e78fb58deb49576cc5a416fcc19f4c734ff675b35ca9f57f7fd75c8f5eddb96e7f7f9c5fed8ff14c610c6773fd64dbf0f17bff87ace78c5357f7049a74b7cd6eecffe2dff9fe77e72031f0f83efabf6b64dfb394c6b0e7f65c7ae7dfe1b8f89be87d4ab6ad0d59f5cfd9b9a265fb77a4f7d6a12c7dc37f6fae978e62f40effbff5be3e62756fc1f46d3fe57f0affe154a4ecf757173b6af38ced0bef7b3f8e593dcc9e6ab4dffefbf5923ee8d7979076d1ce9aba66abaf5fc2a453b2e17aebccd1949b6afe1bde73bcf5dbf5ce473eb272ff77b3fb374fef9d0deffc7bbffc78ff3f57a75cbfbded1fd81cbd9fc5a1791ced360bd7),
    (4111, 0x5a60e6f283fa3af6ffb2f4357f9f7e77d850bb6bb23b4a5a65ebef77df272e914a7b79fdbbfbff31b5a399ccb73ffcf7e19bbefeb4c6787af46fdd69f9ee5bed893d57579636fedabecc15e2f9e5f2c338f9db35f7f73536fb1e3f2f9d7cfedfdb3b326d77f7ded0b7535a2ce99bc9280f46539fbfb8feace43d7fa52b61afd6191e38b1dcbb57f3ff5dd0a9f3c35ad11ea5d36bc57f6fb7ff3bd27233e190fe7ab3b5d5fb3affe2bcf695faebf3fafbbe0d7efbd768db1f61febd109c0fac77742977f46bb36dfd26ff9f45687dfffd500b9e54748c3fcdfaafe4bb1fcd13be6ad183ddd9ec5bde3b9fa9f7d3ef3bbbf91de5fc495db79629dcedbddd8bfe7fcff3fe7fd1bbbdb73b9469edba923fa7b89fdddcf7cbef95f9dc7bda379bbbc18b567dc8b3f8dd27f55fb3fc312e2a79d00abfffbe16a2f9ff64bfb6cdd62fee942eee35f03908bd7f86f8db16ebdf7eb07ddf5fcfd75fa96f3d47ff5cdfabadcd5e7f0987cc4e4bdcffedf6fea3d6cba5788b5ac3cf950bbaffcfeadd3b8d1c78986bf586d4a5febc27357f1dfdf9ca62f01493d997345acaed0b7befeeb64cdcdbfb7f3eb9f4fc78df6cacefefacdb9f1cc34fa79f47a8337d5b7f6c69eaeabc91b7da779f96bbf62f5e1e632d7f7dd987ef3ffced3399c5ad8cffdfddbf9ede528974e4fbeef7d7a65a52dc4dd6dd0a1bee7ef9feac2f4dff6f5c5fc14f67065b),
    (4273, 0x413bf7f57357ff4bb6599bebc07f3a7fa75b5d0622e03f7da42f5e9fba2b374fea9ebc3b1b6f7575fc473dd41ec7dbf7a39d2778498bbc9dd879c1e3f5f76606e01329e3154f7bf747dd1e15fb153599b7bffd54e5ea46f3affecbddefebab68fe2def4b3f277ef67dbd32731359c797697bd3fda6fab057fbf76fdf3ace711fe8f2bbc94b7b68cfe0f8db21d8ff53a4eff6aaabab96f6f8b7d963bab4e5fddfe73855ff6f0366bbfb3ff41e7f7f7eef9d5357c7886f1f0abfd9f5704fbb1d5d6effc7f5436e7ebf5e9ff397cf5bbab4a727e6ab48f2eb2bdfa7f8d13bbfefedebadfff9beef75a78f572bb15ef5dc5569eaff8a674f791ceb7db6fceb7c708f3f59eb51d96f1ff37f17e31fa3fb3fe3da6e2b5e6bf3c438fb5cfdb6fb5ce27bcb9947fd5e5aa8eebdea3753abc796bbddf67ffed75edfdff7722c7f97ef535d3c4b559f9394b5776bcfa73fe5ebf5f9db0abf8ffddaeae377c83abe6ff543e3d8478fab2ae7ddfbfbf9e0bff37f759b03dbfea8739feefe9cb5771a6fb47dbda7575555bfdc972bfc6e136c7c1fcc5b7b4a4f753c5fe239cd73efdbbf7fa8357d96ff2f7a5ba78e6b233932f6f9bdfb93f34bded1fc5b575fdeef4dffd73d895e9caafff7b666b2a37ea1e2ef8bbf7bcaa31e53201d819bbebf1e0e786ee4f746487b92e717bf6f8de0aef388febabbdb6370f5e55fcbb35177e5ebd096fbf01d1182eb6b97f973f80f5f6669b74bffab3abfbf7209),
    (4591, 0x1c9d1b0fbbf381bde7fe94fcadb5fa7eb30d31db2678b9df729f6bbe7efc70dd5b69bfdd6ce4b4964bb178fef546cd1d4d2fb3cb6d4daafe8f9f11f24ff5a86e0bfdaddfd9ef8f03fa6f9aff87f32fc67e9ca507ef459a264b1abbcc9bde7afc717b5175af862a9ceb17e9ef89f9b36ffa949c5d7f2fe97f6faf36e72e4d71b67ef77bab09ff7ee8e7fffe1bdbd24a6ab6f4d7f20f9a4db983fd73fb937fb2947ce539ffb67d63ee9ad9adeef8b5522b792ed1ffdfa77f1d299fb5df8e64b3f75c79f03bef7e7ea9d9915fbf9f91fb5cf529f7eec6055f0d9bfecdcec1bc96afd9fd6fad1fc5fb1a6dd3f127e2f4ff448f416f352ce5f7d7fd8df9cfb46596b977a56f69e9fe33e24f79debbffd98d5d368c7ff7fdf7ad3fad7edbb6d563f66fc6ab6ddb7eb5fcb5efbfeffe316cbab19bffdd7b9ef247cc7f9796f6a5ee9d69a62df39fb1bfebefa734acf682f122ff2f47e48fcbb658dfa3f8b5f6bf9bf5693d8373b37fd9b0faa06377ef94af3adf89f9fdfa899b957e7ef7dc0f9e3aefcd2671fbadf994b8fee5fbff8b749ed44aad1f77b59b5977c6be6dff9ca73e294dfec9dfcebfc19db259f04feb2f6d56524bdbd87fffe7177eff90d5deef7e6d8eb274e76cf5f6fe97f4feba39295ff6cd9f91f797e8d7395461f5ae8ade8e3f5e7bd933dd58d26459a2f7e0a5397e63f4cfe1ff59f65fc0f1f79bfbb5bfd07615aff24f88f9f17f55b2b6d3cdf4b2b8b362af7f1e8dd2692d2736bbfd96dabb0e3f7e7dd6f94efb9d1e64db8cb0cd7e5fadb53f297fe7bd81cfddf0d8b939),
    (4129, 0x17a3fdd19695348b8d5d7d994860bffaba6f0f73f9ff6d57fdbb5ee216bbaa3eee7efbd037eb7f0535f2b3dec57f5dfcd93d4737cdefc1e1d3ad96a70396d83dee4b37de5fd3ac571b196dbefbda4c11f948bf74fe3350b75f64776fbd5d7cbf16dfbfb616e73dd9f777882fe7d5b8febdd79ecf7eb7c7f3d0b3cca8fef37abdd65b4eeaeffb3a2f3b9f77e2e05ae5acbdf1ff335bda7c9d8ab9dfe5ffdabffa9e1ecb5fe6d99f7fee97bbc77c8f7ce632ceacbfe74efb56ed6e6ad69c633fa9ccf2de7cd465b2bbe4fb5357fc61b9efe512777ffb3783cf16b97764b5fdbf733ae738faf3e2d4b6bcf767ccc82fb32fbbd6ffb2e7a8eedecf6eb2bbe732ff89535fffeb2a47fd339f7535dbcdeddc579d37fdaf77d337d04ccf9bbcf5b4ad1f3d7c739d733bf6feb49bba75a3cf07b37ffbb9229fde7618ffab2b7c9f753698acf9ed3cce57f318e5ad59daddab7dcb9ff4d5cd319cfbc4fb8f77a5dffbe66d9feb4de1e57ff56ffe9fee7546e4f96f6b33fe3ef4d69d681d1fbbe773d1737fdd5dcb69aef57b3dfc54cf342f3f8fb5fbcde7aef5fc76af9fd047bbbe6ef39da1b7f7eda3f4faeaf7dbb89bebb42b31fcbbf44a7e20c96f7df6da6363a8d72fe9efb349def06da70395a6d72e1e0fdecfb38af26cfeebfa8def353eb283fb5fb02f7df9ddf15775a11deb76ffaadbfe7f3bc3d9757ff4184a66faeac744b2a5a62eff17b),
    (4099, 0x7dfced642515b380ff13beab575bf7d0771f433f12efffdf4f57059bfbeaa5ffb84bf5f7be127e4ef5bbdb83e78fd9455ba4b163bc6f9f6f5fa4fd7d199dd37bce7e3fb0fbefdefac7ded71bf637ab7fc5ab5bf99ce1c47f9ff6dfb7ffd514a777ac9d4db64a481ff7fbede7dfffa6317e26b8d377be7bffe97e26bddce77b3e7a25e9e4dbb2d157ba1cfdd8fad4576b7ffa99bedab5fffd4fe3339473d2fa4a77fe57a96df99dde8eed2bfcc0f1b9ee7c6b0f66957d5e2edb98f317abc931d5b6f7faeda7b5af6569bffb717ee25a9fe2eef7333c1164fbbcdf8e5bde2ffa6ee9ffd9a8de164e5bfb7955de63fbfad5d3dcee0b2d038947dbb67ce2e1ef9dd3fcbb9f787473e6ddbe291c0b4d0773bcbab5fdfc67baa9edfda72687b159bff97765ff47bda71fb3ddf26883cccef7747f95a477e8edffd96a6f5ade5b75fef6dab8c93d5e8cf19db747abea966f0d63e779d8f033fd4b7717bb99fb695ea7fee525f4bce29ccc7f2bfffad5b7d995ffed6ea2b5f1bbf385dea8b4ddb2797a45e7cdee73bbd647e97ffde7deecb1d647e8c65fffbe7b7dfeff812526db2b935eee528abffedfb6ff9fe2387399fdad5a3fed5ec6fd8eb7be35f7bf7df0dfc7e73decbb998bebf25faf6f9f63dc68d25daa29bf1e7c1dbddaf727e487defafd21dffa557dfd9a0eaf2fbfff748fcc2f8ee0befdaead57dc8ff01cda8a426b73fbf),
    (4259, 0x6ff7fb766f4af6b85676a7e9f7af68dd7ef9b390dfcd6f3629ef3bff9b8fe8ce49332ab7dfaf1d23b559fe24bfaecff7a8fbb7f8d3f361ce032c21d3e7172fe0beca7cb24defbd69e972350ffadfcbd5ff3a5ff5b1f7d2d3d9caf27ea6379b09fdff977f9abde89bdb14735cf85ca4e7db56a8b4c16a771f67afa5c4deaadcaaeffc49d97d7c41e5c68b47bef4f9ff6edd27ad3effe558fabbc69fa56d34abeffffa9c732f5f0efdb3bb7b112e749ee27ddbd4fe5d65e75bae51ce3e4691b0f6a62249889ccfff39feb76aa976de7d57eaadf46edb156fe7b4fdb5535fd54eff937e7ac3d7908937df7cd9aeb04d39f8aef715873b4770e79e351f4b6fdd54f7e4affdff1efdf5b77d3e97cbeedafbf78ffbff527ef2abbf6d2f8ac79e70ee2dce1a8ef751f9cb20d759b3efbec9109ebc35e7ec9ff72abfacaadbf2de7f6a8db762fb557eabe7b6e9556ed7f9cfff339119244656f0d89627c738a75dae7a6ba7f2bdbbe47792e7488deddcdbf70faf4ce395ffff7d52cb6a5f963dd5f1aa7ff7cb5e4bb76ff9f2f7de2d163a7823ebe9b923ff7553b557b23a5f5e6f8ee56832d156adbe7253a1f3ace28dbd917bd59fee9ffbf90d9ec657e4f539bcb4bef8daffa5cffabd3fb5ff0ac4e9796bdf7b24d3e537d07f4e8e7cb8434c07386cfcb1feddf15eff375fd247f9aadc4b8f5fbed54cc927317f1d9ffdcf7946cf6b3fb09cd9f7ebb16f5ef97e56e6a1d6f52f66edfeff7),
    (4271, 0x47f8e44e35dfa9e959945fac5724ef9ae55ded584deaaf3e60bc3f37b7027dbafe77a78f132a4e9e548efe89fecb4e5f77c677fb6a5ffe5bacdfffe9ffe6da376a9fcfff6f4f193a09ce3ff60d17effbf5f9ebbe9c8f9bb9f76c95b7ad1745afd9fb6a55fdc763bbd54fe2ffc48bf4fbcb1c3ae39eff97ea7dc936f8b1c5e049cfa58e50f5b4c5fa88fbffef3a90ff7bcd3b3eb76fbce8c8083fc535fe9d5b20ffe7bfef9f35ba67bfa605f763a83fb86f1d0efa1bd77cede39dba9b71fc9f8f6bfaed7f928fbcd1bdb89af167f7bcba5bbfa1f3fb99a626bfb7a4ef7d9ede3af47efbb95bc5fa7f7cf8e0fdfda3062dfe7ffbcbb775edff2f0c7267dbfa6d2f17f73f624901deeb47fcebd73fe2d77b809246fcefe8f4b65fdbe64e30f4ffb7aeedd3dffe7fb460c5bfbf071f3efe5fa3da9ddf7e2f5c7b79bef725edfd646599dfcf85fdda5d3defe68f591dbd8b3df149feb75fd6f1f93f8ed95db9c7b73eebd85f70b8f61dfc15c6efa065fde65dacf9f7fde7ff04dab97faca3fc1013173df6ed7cdcb3deff095cf7ffdf115fa32daf0a71a5f39207a38d1f6c93be57e9ff79c75c38d3df2fd123ff47f2abddc6e3bfaa56df9bf5a2e8b5eda936ef9dd9f1397dd79fafdff7e8b06ffc73905c98f2f6fff3f956ec5b67ff97fffb35da7ffa56dfee63eefa72d37f917f712a797254c8f1e5ee7f5dbe40edecfc3d067cf557b21ab7baa759f724ea35fa299a9795fbac72271fe3),
    (4157, 0x963fb79f2ffeffbf77d7eb531f1d7558cfe9c5fecc67d9b5bd20917975eecd9375f7d8f79dce7f63f7735815a1c52bcf7e771b5cf8fe75f793f26ecbdd8f99fe5e5dde7ce5c67c9f0bc2fdb7d6faef7d5747e5aed9fbff5f5b7eed73b673957a6e64f2357e6bf97490a9389fcf5bbf77bee417f6ebd3edef63cdf254677ff3df066c192adceb9affadf613ebf72b97369fe73175eaedeae21ee3ffb99e73fcd6e72d37ff77efdcfe9ff9ff5efdf85c577caf2f2dc92cf7fb6bb1b733bfdb7881cbff3cfc8b27f69f4b7c64a98b960be95cedebfecefbb9767b7d360cffac6b9ddc357e8ce60fd5677bcaddc59dffa0ddf6b6475faf78ef7278bff9fe5a3cbd4c3f75294ca52bbf0caf4f169fe7ff4793bdc7bd7eb89b5beec17fee68eed4f7b9aafc19cc5fab0eee758d7fcc1b2fb79ba777dcdff5edcea5f41a7465498fb4be5bf9344fcf3ff4e047b6ff733b6375b7fbcd24ed3d3d4fba8e87efdebfe7fe5fcefdfbbffb2d39dacff39e677ff1de11d5edd5eba339fe5b3a753bf5f21bed7fd675ced5260d983ef3ffb98a93ecf1bdedf2f5dbfa09df7bbf76bcfe4725424ba7f59fab13c99d97aa739b73addfb6bebff7e6dd69f8baafbdd7dafb6fd0f43e4f98e9cf9eee9e9fe67c6ef4dd93f27beb9fc7ceb63b9fbcf528e16a06b3bbf1bf9cee7bc6fbebb26cddeba7a2412f6b66f98cdfe8e5fcc6abae3e32b5fafbbf7fdffd3e7b7f1a5),
    (4799, 0x755d4c3fef77eb9f7c3bedf32fd460fff9ca8ec6cf27ee7ccaadf6ad7f3deb6b3f7cee7d70689065be2af6b5cff2b9ec8a733873d71e7a9a8becf9c8db2dab7efe0bde508f4efd935ecf7fbe9f3fefdde3bb7fc9be9ae759bedbaaeff1b53afdfbf31527fdf75fd9f83b3949f59ed4f6ed7e305ce6e93fc32f2ae9768ca779e2ef7beff7f8d7778f057758ab3f6b59bee5abf7c7b99e65c707f8f9e97fcb6edba98dec66d3dffdb2fc86b2eccb5b439bbee0aff7e3f3ea7dfcb133fbacdeaeebabaabe3dc75fbaef316b53f4e7fff9f74be20be9ff7b7ed9f3fcbb4d42087bfb11ff5bacb7af1cd692ba7ad52fc1046e032b6d52a71f7a0ed3efffac8c3176c8a3fc2d5e333dec71efbeedbe47daae871fe77363bf34bb33e5c3da73ff05fadfc3aa047d4fdffde7f3fdddffffbbbfcfe7bffbf2be2055c3fb5fa0ffce5bc3a7ccdd2cfdc6cee7f8e1755be27db77df78e37bccc7ab43fc5136e8c3135fff7cb705ef8e54ab6d4c0762083f4ab5e5d496b38f5ed35daff88dfde1042b2dd3fcf9b7edeff97d047d2ef9fffe72fcad68cf75dfae3bc7d55d5d7757b35dfcc8d3fbe57cfc7eff5077dd9c2dad3374d613f4dbffbcb6637b195db76d3fe979f1fe0e3a6799de3efd5a77d9ad6fcd51aeea0f1eeeb1feff7def7479ee5316e9754f4c3fc97673a0c7eb76f2b79af929cdc1f9bfaefbfe4a8cfdfbf5cad8ff755db7d9ae7597d93feddc7bbf7fcf97dfef37ac9bf72f10a7bd07f7ed5b4db139f37d1595e78ebce1cce51379d4ff3ad6f547da609160ebe773efcd6d7bcfeb56fb5533e77e4f36371539fff062bf4cfb7dc3ef9d7eef7fc32baaf),
    (4421, 0x134af03f7733aae73bcedf9eef717b7d9dbe61ea6c7cde52daedffff8fedff33d6dde68eb6473d7fb653f15216c7b76d5ee37ce2c90cca6179e8ada3eff4e05b2f7c26e75afad82bbd6afbfb7dfc145e015b752f36afff9bcdaff71effec8b6caa6d8bafc493fef7ddf5cfdf7fe65f5fe3bffb94d2fbd674f72c7e920fe59fdfaf5f68cfdfdbc0cdab6bbcd74c9d61af7eecd9e3af1a76302b5d6bc98b0977874f49f7ff4fff5ff7c41757db7d8b5ed7dfd8855864bfd2af72b6bf59ff746f7753ddb235b8dd3aa7ff6c6bf0ffac4fe046eee63a81c77f1dbb9bfdddf937c7b67d6a43f07e5371fe4c7637f6f77b7ce13b637c7d60bad34b9502fad5fffe7fef474b769ffd3127d7f39c7e7ef6edfe767fec1fbda16f7e0dff9b9feddbdf9f8e73faf9232ffe5bb4b8bdff9fffead7d02a74b2d741af8fb1b721cfb7bbdbfb1b8c9fe3b29f83f095af9b78fb27eeeff6776e3fb8e05719ddd881fc8d7fc3f58dbff9572ec76b136ef2bbbd8bbfe6bf5b53bd52ff4986a846fefadeb46fb6faba08fbfebffcbffbe4bcb87ba43464f5aeb5031b963d71e6cddfbd61ae4cbacf75b56cc0f6fefcc5bebd7efe69fc125f8d3bcb9af7d2ca77ff71febe99ffbefcebeefbdff248fd746d954db44dffde3bfd6cf67ffd5b3d2bb6a01e8a0fefb7f7d5af7506d7d6b9d90fbd3681cbfdf16d45e7a194cc24d1cfb1deadbb78da12a3f29b7faf389b5c59eedaf33fedfc7fffedd6d29ecf8d95e19f6e6fb7a3bdde7edcf739d5733bbf03d4b3),
    (4517, 0xde397fe8eadfafffb7a4f9b6dd1626ebbbf8485eee6e7b738fb3efdf64f6ff3d5c72fb3ae0eb4278daeba72bf5ec779aee159f7790cf347d122c9ff56d4da6e425877ee629d877bdd37639b0acdef32f8fd9b358273fb71ff5bd520ddbb1cf726f565c378b190f747ffe82dfdfa87dcf8c3e06f9f37f6687edf6d6856b787c7fffd7d97f995ada94e39fefb7e75f776f98f377a196b3ff929d71a57bf7fdf5712b7ef95bfe9f8c317c796177ef6b87abd3fbbd3704dbbcfee9f4f5abfaef4bb3d2f1ad9ad43a1fe1ce27fc74be37aef55fbf0eadb8aed9ad6eeeabf34feb9dfb753e1b8c57af4c9df9edeb5eb72da6a76b7bcdadf25d5ef1ef7877ae97fd0da23477ff7ff55ab3bc7bea7bfb73cbc1fa7f79eddca9ee3d6bff99e67ff5af1de54eede7bf97e0f4f3b7f795f78f7356abffbffb8b116c2ffa5d7b87bde3deae93ed6cf7b5b9596d3b5eb5ede7ee4cbd7a8c761f2bb7ee75fcb3f55dddad66dd476d5c3f7eabdd7b1f4b8ff91ce1fe170ad66d63d2f374bdd7f56bcbe5dfcf76c83b2f77f2f57875bdfba1a78fa30c7e5ff6a7dfb523abeffbf7a963ae527ff35a617bb3c67dbbbeb9fb7dfe71ca56d6a67fa6faffff8f87b5a85adbedf859bfb3e7d81f0c7cef857efed05fff8bbc26347b0e9abd93bce376ec12af6bfe3b7f3906b366fc7d33decd43671bb2ef7b86e519dfb86909d96cadabfe4d122f8b3cc27bbe6a1dd67b8debf53975d6c790b5c1d737d38eaf3fdbc9befdf37c73b79d9dde8487f775d91a2edb67c97b7ffd7ed5c5ffa71ed)]
  refine verify 9 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude10 {b : Nat} (hl : 512 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 10 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4159, 0x5b601b0d0f522b7e4fc0238b17e5012060c01e2c088233009820a798470c3821491309ee43cad21382199490467326449d7cd25b11f80847017035447e5f44904001927a94101100003d3ed6f14843464495368538210c008c8b0b540650c4310405484e84b418761166684255408743000b8420dac64eb30bb1902192c03c122d83da002410ec28c36aa68642bda34b8e3404497ec021927a1911043a9f6836b7453005c039e8a38b570451f453408155079aa1a69c9911001223111a54728b1205edfdc3c63ab104de0814949200408416a35543c291c20e20bc98010bcf5d8519ab851acd006026ad8582602504024804868b40941414653105032b0409cc486a20792ca81e51883f209a622d281009c3045d01050848946004cada9b517085efbd554188580f23170410caa266ffb78a16880ca8801ee36504845062990f87d8902c3917413fc11eb1601e9a2b835014052d84c987a11b8a29362830fcc0285ce760b11482282002450e8d564f3f31ca9040643bb28a87e2ae735aa2b6536e001e02beb974bf538d0100d1b08048002450920315d404b121d04c416ad4c838110a48045e72b5008d01420384dac0d1a288c40391c493c2346c8442948bb62244a0489e2b7a9818b8b9858260c9f6acce0fae800c144708814d8ca94e5000357ab332800065465b4c215344891041d0406971777760846665ae46a4aaa2e95a356925d1210011),
    (4259, 0x593d84128af054168383a420b004b69022d221bc1a90a3640143a43525c8a9470995e4808af4b45c5f0c42011ae6c8011a4d3e0851068f40b261640f8640628a9161931a56a84446be60c620fd946c9b000121b0a222d5404258260904204396a2a53e192206f385a0b801fe8889c042a20242209030c06feae8c22aa6800960491c5a6d1d640478aaf234b15a942ff48b508bc00250400a1ca8be81170b3863424033694088c25a86012451527921489409a6c42db1069f883913fa16404459208247020f28420d03256300a29882d11331005310b39898e2bbb4b394c4f2910b9411a8409d1143f1462b553c1b456540e4a0000ea9f1fe875a1d1cde0eb224a421b015061e604b2200912ce6889721225cba220a032c04a082cf9a05e0269dca03d8c88229c368e74eb1686020034a03bca22001998473e088475b38d41ac84cdab40f8a6cea17c87d68a085d10afbd2d2d032b16b25a28a169c28a0eee58b3f89ff9d0afc004048346fcc0a842b750d19fe6981752e8b05ce6c0bb0c5b758a83908723521505a87c5854c43ee06d1b0238389f88828b8ea3262282b1a4239d1c009069416c0c5f5914f14157818b4300d00b50aa44431a1641141702814a0b005aa111021060c9638c12429df3813290a21ea36b20c400cada88c8d3099a10ca7751282c824611a0b6002e8aa62984909921206e204abd8093a874b02420e4aca0971fc22750dfa7a184a51f04a15014700449),
    (4327, 0x60914a401c2306b1938e0462510065801a24d214e2b68a84d926b24c0c6430102aa7ec28015cff9146d503658211242669b6320584ac54806100b4220da9885c8de06218351edadacf0cb182206b28e9e63a3c69cd4c4415bd0241006168192190752cc1a61720c35067a2820456080d840f815f843410ff4090218608bc29d98dc4a05448acd734a54862e14a80ac6687c385e8d339f08c8ea38234cd80e90220c2c1adb288e59e75b3635512024c47c6000759009bd28ae1674180cc8046a8ba80710b49057e9459ee160c1fa5d201e8aa87e820816d1874b19880b6b64a1662934d040b180482a2c18030ae7c95635002725d485d79a8c5440dc8850161c1ee67e182149c0a00140c8207689a88b65c21818c09a6495c1492adee3b824604e326614180884ad4808018139f0d5515c734203d0ca80418f758712401148d420c6a80105089133d50611b04d961530590201c91460b0eab6adadd02f4124f30c1a5228c5079614d10c8044a3a1240d80f5cd0004200b41ea0776848043a654f822d824dba51775c678009d67241818fa83e5003dc12180ca2af2716d044550921c8d30eaea2b74449cc473a639c10b01170d49a329232125208030028121e0d552b3f192ceb4551ee0f17cb69c370b0d59cba706ea4e2c308609cd58816be40d4103b188a0ac228859848082182b8296ec8cfc76ca81d54e0668a552232900d17d98bc9f864875268c08511934428c6818e732067d8d2400bc979c4a1),
    (4139, 0x2eac7c9e1845594c90c37420d8a481e0410704c9e00088e8b2e7d9ace28eb7c0684b73e49268e229a7ff75749d07b270062dc560a8412c720c6f2e2930771b010d7b91290c155603204669045d05908c972a7fa08d5e8e02729005803d313ba22843814462159017160422a07298b1a21a20a10b03a2d18cb326226a4940dd48d1c802946415142c02d1c7581402cd0050154333e158c4321568f77bcad8cca104e35140d5f0f260b337061f48a0a016008dd1e46b881b1b30237082fcbea38282cb834036830e874b9c5d5b822649d658308f922066689cc41811b6228c14c3828018244c908ca0071b02c2401042410a185810d85fb886268b0466095a0a52e6edb3c647e222d32410094501a83109cd4f8078518465c102655ee0f71a0e2cc213892c14c3c35e840d25a422020d49b4406409c0bf00857584048008e506055108082c1151f4495868907850f002a4872332ea04ea7c1a44296604204044aeb40661b219ab5c8800757a0831628a156c270b049745e5f90154c04b1a5d09032890120a71540ec0a10439301e432cc142cc0548cfb059d86302083b2fc0ca154698c1a75988b1e30e4c0546251ea31b03169d894e586940a0a028e2950520089006314533861428e42a798c6000ed2255501749d50344c440b506c0cd4fc9093be134078088a865cfcc38ddd76741c6345a1e4d8d57114234b9c03260c9c2836020c51008d),
    (4241, 0x13908600456d11847060f40b356c89f4136d837be01a111c2741120568a3e024edcc325022d08a10b40400f0a84002cfb770f83c35740280a95b37d0109e6ab1c58f20c15d2804e17d2a9880c671622203c0479d841a9664c5202ace14908257828c414d78b086454a05b3e107391435d624ca652514129c1034095c59f48517986f589092da15aaf1095b256e6994e90ea2e800c9d02286305008a8061437b03f5155479b422e313541072a904686033ba308a201432c298821d9a48cdac062092806d078d4630312856032049e1650192aad0cba0063c90858bd12d060a1e4715c0834508ed1598713020a23804e30721e2728b06cb5df7400c80cc969b270340ca0044834930700826d20f577b64c325a780080165af351853300b68408fcaa7a40aa38e98187d00038416d3824ff894ae98215288c4b08ba8000c492d310a9742d607f8840b022652fce7d08045ea111211c58ea80cc83878054e11faca08af411cf869402fd9fb0605d1ecd4690142b0d8b647148500ab681a9914141a46c40d811ae048c0c722a7152af5290e385d4a7e4bf289559d218196e55cc73aa47936f16fc8516f81e4de30c53b408686950160988b2f2f8e52c6a30dd6c4d011d2080f06d0b97a891105232046c32095752812024ab461109b034472d81cb446c78c00c5e4380d258425cc115042e74cc10813701e4c636c1c124f60892184a008d1a4b81541de240861c94d28a484ca8c37),
    (5233, 0x433c82520f1012cc7480fea22fd05b082540ece3fb9f1f141c16f0021bf6471501ac45b1058080d9b20020689000d72099281d1e25227403400286e82045b82134b96d3657328c403b490b6a249d2207c428380a0300e70505500eb83010c4a0d12663d3aac434581a126239e2f8d549e09c44ae05c45109408c07f6e4d3043e8b62c84962481c58ab070a769e81991121088862d82b117321d22ec52009cf284c0c11025f49638311419c8738120014c5184c92ce4c886205c81370c92c0234b662d144940151644c00df9880d96082a2a6f438a760c0862882804700753e2614c4ae1a4706a0ec75590a3490086b0491c100105c66b041c609e32ca208856393c52824143503e5b23508aa02292ec47fd0f44d160cb1023233210d7206a49a322d08e84be36db81acc3221215293a6112417e3950d50a63c6556aa40c8308116b447902ed47cd00200f474f72604b77839a85028e2d11b2e48bc2384900202444188e0842088e32184e8a28fe2d3251c8a1200718b0b51889e2b468e05af96aa471e2f0abd78558b82edac00c460502cc3ac56e30294ea024190208b238221042ec076a028ba072c340c905045092793584ec092ee995ae32f0304a832b4684e5bc3a042515cf809034871a12c95486a40ba50f0a31300451501c1c273c5ba6770b688a4658a84c09194c0b70857136f61e5c28eb99d9ba004063dc1397c26424743808bf08847003a024219b7b4d07b64c1eb39c0e3e80b32278ea8b86cb88a924e18b4325084000522808e064520d525ea220b260c44c95dc315c2e6384fc10c107246b48c18680c720c032569aeb5ca8a5c85300899e651228e29047114099d4e3e0b80b8108e01e412526cf28491b7e9026762c3bb4ff0315ad89c531484110a423284e1068015f585010d)]
  refine verify 10 512 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude11 {b : Nat} (hl : 1024 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 11 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4099, 0x2e9fd38c9a0cbb6c845e808bdf7f87b5263721b8c51e2f5f93acfa894b6fffff9a7b4b7ebfea7cf97db5c527cbfca5e37bb7f2c21bab6f6c74d79b69ee734c85dd2df6e7fde9dca99bbff5dfedfedfa75e27aeee5a8e2ffe50f0ef5a76bf6f28eb3b5c7adfa5dcb997e5fcdddeb9ca7cfabebee5730da7b75d96cf95a53d576baab7f7fccc07bbfee06fdd9ebdb69fd4b22eabd77efd37c7c1ddbeaabedc3d0b1fdbd7fc5917475b9bedfcbfedbbfde76f79b7baad3f11b7577c7f97acddae934b4fb96cba7aeff30f476fee99f2dff04dfeb7ee5697dfd3669cacefadaf563e4f4ca09bf9cdd4efda4a4bcf7ebfecfe5ebdb5e9856f6a22923d661fe3979af6f6f59e9c7f866bc494456f6a197adbd7a7f37fd7ef3d2525bf72bb39fd90532f27c6af5b5f7353966cbfbe96a77ed7fb20ffb4f9977f6e2f0cff75e5d369df2d2c975bb35e9fe3eeaed88fcb55ded9ef6e7bfddb7fd3fb7d9dae2e89a3febdbf8d0bc3b7d557dbb83e3ecbf7eebd5744d2bf96dbd79bbf6077fdde0333fefed55d6eabca5a9f369baede5b0cea77d7d5f3e539d7bbb3fa7e99d3ba5fb5e3adcd714f6fd6e5af70f0a7ff4715a7775e47ae5fb7fb7fbaffdd9953b97bfe76fb4bba132ce7796d9eb2e36f6d5d8434feddec7a53fd3e4a3adbe9f3e57fd7ed2de59fffff6d2915f35c9faf478a31d84ec64ade1fefbd1017a2136dd305931cbf975),
    (4289, 0x7876d537a57c2d07dfbed7ea95136eebf9e7eaf7fd43aec7696bfed6aebdfbbed53f5b1bfb7218e5e7a321d7e1b29f3f7eed8eff3f951f55bf662bdf556636f62ec9e34537ff37aeec5f74edf4e1c353deacf94963157bea3d75bead3afe7f6ca6ff9c7fffc365ffd3a41ab9c7efdf6cbe1bbe63adad7a6e50789fbfce5deab5d59ab4dbf7961ebfcdc8b30eb37a3d77f6d97e55eae9c74559ef6ecfbdd315e5fe77bf2dae3ecbdce4feebdbb5b1fbf3a37e4f2ff72fcf1f5dcaf6bd027bdfed8a79dacaf574a9ff93c99fe5f37f1c2ffddefde1fd72b1d3cdf3c116de6baaec68af7b0ef9fa737ddd43b9e825ebefda7edc63abdfb68c94bfebf1237336c613aaff679a9fb73fdcfc2559ecde6a90fceff3b7e5679bfd57218db33b123f5ff4a4c5b7ef5718edf96fdf5e905e770aeefb397e7dc37bd458dd5759eda20f3ecf2e353afe1efdeeffd0e3fb3e9fe64f27fe54babd4d6e7946dfef7902f5bd4eebe3cfd3bfd3c9fb173f7e36b76f5dfc9cef4df1d6d3f7b9fe9ea32ef7cddbde6a8b8e5d5ea9fa6dbfbaf17b35c3344ecff5e1a7bf6cb566aeb55ee9cff7e47829d97ad6d719f761f4dbefdf8e7560972ffe9b0ffff8e7fd94dbf9fd72d5f6baf15f7aa31a4a7cd5ef2b0e1cbedcbbe8ddd7b3ffb28b1e4dd1bdb19aabef519bf6abe2a7f3fdc6ddfbf3e5361fae13179e9c613b7f636bf2adf77ef5d5adff5a5b8dd70affbd5f9e7f5ddb22a55fadf7ef82d0fa97b2adb879),
    (4231, 0x7b7af666875aecda236da3bcfd9b3bf729eedf37e748b6ffe25af75df605f77bbf7c9f3baf7f9f795d8d7dcb01cf90fe124ba26893ebd51effe46d95ff23ee5d9ffbb77ffd4abedd7f17efa7bcf5d3e3769652906dcdb70e6b3c3f9d3eeb895e4abeffde6ffedce0bfbbee755b767f32e7107f94763e35df9ffa3a24f1957f39fba0effdd867e377ffcbc0679f4c5d40b8aa67bfebf7fadb5a3fe1a77776de4cf70eafcf77d5eb99f727317ac7e9219c3275b7fdffe77f60f72f7ccddeda6da7c3fd3e9bb443ef3c46ddbfbeb16876af58fbbbfc9d58bfb1af31bf8ed57755459fa339bfee7f95ec77df35b79594a2304b53d35f5f9f2595fe7f19f7a2ba6c13779cffbe5bbef56be7d6af7dda7dff39eec8365d45ef98fe7fa9a4f9fafacbcad20c4529a9edacfbee37a9fe77fd9cc5f9a2aaeeab71fd8cf58dfd1ab93fdddf1af56e168d7dfdbb623cf7c22dd97cbfc3e5b65b7bb33ef4ef06fee7ffbfedae4c398497e35e8ce4ef99d7abeef3f570ef327b6eeee587fc5adb5fefd7fde6551d02ba32f9e603d3ffeec7e61bbff705df9cfea98f245c5ff9fbac7c6e29fe08e74cfe6edaae77ddfd073b7ff67bff7d527a91d77cb9fc3cd670edb3b6094a696ec7cbaf3de5f7e8febb7d52bffeeddff9ba77c4ffa9b627ff78abd7c91645d2487f09f380d3beb1ba9ef9fef5dcf93efddeefa06fbaef5a47ff6d12e7ecfb7794efdcd9bf3dc5b6c45b375ae1666f5edf),
    (4253, 0x1fdedfb9c5effba98d8f2ff1efe36acfcdb79d7667bbefe6daef68d55fefffd27dc54f7e7b63f6063edf2ff7873af73b35e4b2eb72ea767dfb5ffdb23a44db3c7ffb2796ee00ff6bcbf1baedf2dfcc8dc5a579fd9bd0e7d58dddcbd7ca8e2ec83a6fd7bafac6d546b95adf67ab7cff9fde3f66d11f041ff9b9f56fb37bbfbc2b46f059a6d4a46ee1fcdb774fcc4db6a6aea535451fefb3af7f3dcd97b1fdd97ad2771cfd7dff49ce39f9fd5d839ed3b6a39bbe6ad52273f7676f3fbb10f7d325a6bf67abf5dd9ebb7bbeed56aa62fd9e7ffaedd861efad7eb7349e0aaba1607bf29d2b49317f7e6f7db5b270fdda27fd6cf80f0f8ec91d7035afbb9af5bb3e74f1ecfbcfd28c1cdecf7ccfbcdece0c52fcf7cde3cb9f376bd6777d6b03ae24dc7c3c07cdaff916efc3936b6fbd9fbfa324b52e53f781a175541e4b3b5fad7de186edd7ff9e6fd1955aaddf77b75e6eebf579bf596932fbc2377f3db9bbf3912ad59f76715b72de706eafe7e71ce4bfefafce3b92d7a6efe37a6cef3fbd737dfe28ab295d595b6c8cfcbbb6cfe1dd894ad96683d8b50f7f77b37dabe767fe083e22d9bf1efe7fcfb579bed6a758aad8d7d77afd9704dd1c54faf4eeec6af9c2f66fe7a968ec4cfed3edd763f4f5bfc01dda7937ff8f36c897136ffeb7ef9b95d3b5d349eb373bd7387bfd3edf181bf1b79fbca8ef92fffdfeaac5bdd6d9fdf7799bae7b6cfcd5b1fde3fd3c6c6577fde8e77edeff),
    (4177, 0x1583dccfb5f7f77f5de358fdbe9edbe275b6bb563565ef16ddffe7ddebec5d953ae53cff08fa8d5bdfb57a7ddf3173552acd2d3afcde5d9b5d7bbd8fbca5d1d9cf85eaa9d597bfba6de5c893f9feeccdd6d97c1553efff77afb2d6c1977fecda6dfe7dedde5bfd23c0df77e696feefa0fdbb20f3f353ccfe3fd6eb1ad5ff922d6b03b32f26b77da7af64ddfe7ff8ef14f762c735bcf2376fefbfdf08ab39e970bdbefdd47bc5127f5a3ec679d6abfde8cff9bdfffe6efde7af97efc6f3153dfea5dd75587ff803fe4ee7db8df536b976ff572176c5adba6fafbcaf3b773badc3be039f956ba06f6bf26a33786f77fbea8fd39a13fd0deee59ffdeea12d75fff62deb2ea5d484ae95d35ed1bffebad215deffe69ddec2ff21672fc55f7fbbd87b31593f5bd8175aa7e701f70ed773bb73d4f7d7d976d68dba13abfdba75b2bec76f9dc9ff007ff86abaee95fef2a33d8fdfa7d79efdd9fffef67fcc5eff55ae798df16bf9228f78aefdf6f43a5e735443eff7dfdbb13cf6b38d1bbca3dc7ff9feec9bd796fbb593d337035ad127fead635daff1fccf2b3f3c1376fc17ddfda59fbbec0f12ff69eedef9fed96cdffba60dad37d7bbffdf2aa0fa6daeccddfe7f244e9ed977f7a6ae555e87ce6e2e94f7c6f77aeb66e9ecfd72d2cd52ab3a33eef97ab7ef6ac57c43fcf29d72a6e8df5eef9ffeeda3de9ab1ab75b6b91f6de5f6fc6b1eebfbbfbeb7ccef06b),
    (4139, 0x4fae69c86dd77eea46b90f575bdc4edbca5eda645dcbf6dd3a36fd9f77deeff0fdfa76acab76ab2ff9d1a72e17b35ad9f974fba7adbb7e7f7799afdedf7a3fc6dc1ae7de9af43bb453f689d9fef1c492b46b4975d6fc36e5b2e600f2d8af317ef6e9d097ff5164cb5fc2dfa3f5b8e3872ceff27d2cfa65fcf557775ef83cf38473dcbbacdeae29bdf363dbfd1de9bbe0f9d038d27dd8cff8f4bcbef1d0b947ff8dec5efdbffa67fff6bfffbce2e78bda7ed72a3fb7b25bff5ddd00f7f77e9e7b57bbbbc6dc3ff87895efd6e3b08edfb4efedfe1b3a1fdf3e3efeb55da7bab1bf53f6f3f3a24b9f77d9fff6cfb1f2ebb77bb63323fe83ea28abf4f9fd97f985fd1f0fd9bf0f8bfa19fe9bf9f2fd51457c17fc4cc6ddeedd74f8df36fff9beef9d245cfcf6fcafd8d5de5baad7f7c7cfbf85cd87fb7f72dfb710dc76bf7a91e1ffc3b63ddddeade797eefef00bbbaffda4dedfc54eb7e5bd1e7473dfffd6fffe65ffdbf7a37b1ffe29d0b8f7d3d2f1ff31bbe4b1c0b9f07dd97b8bfdbc6cfbd94757b35dd3bce21cf3c1f7aeeeaaf3fa65f34be4ff734e1c71dafc5fb43fad3268affe90b976f7e8cf51b4f00674da76c3f6bae92d62d49238f7f9b916fca2ddc2f597be7583b63fc5efb7bf599eefe7eddb5e5df2e9f9b5acde874e58b9ff4d56ed5356e5fbf0ff77beef9bf6c5cbb6fd3ba265b7a53db723bdaeaf09d62577eebb6139675f3),
    (4349, 0x139dea5bde9dc157d76b2d769f63b7de7fe896fc4e78b2e212ff7e25fc67f0faf1b076af2c67067cd5ffde07cf016dbf7889dbbed55f497f7de0b83dfa763f5cb9a3e296f617df7f6e4f7aed4efb95f5fd157a73bedf57f77a7b76f6ea239fc17f4f9efffebe63f697f347b7ff2a5dded62f48f9f69b7df3cafcdccf786981d3f76979a0df4de948c62ed5c59391295dbe3774dea3ce2ffb6735ef17fc274bfe66197d51eadf2608bfe7df24dd28dfe7ed564d575fcba771ae0dbf63743bfd77f75617af0deceeafdf7dfb1c5feefba8d5a3f5ed4dcde7fffe3cf1fdedffddfff4bf3c563fbdabf4dd8efc42bad78ab579cf7939ffa7b6e6b7f27b57b99dfad71028baf6fdeb2482306b6e58d3f77b4738b7bbf2c69db583104935efdbd745023ad7ee677ab793fb59db797fe727bce7ab547ad7508fdc6ecbf56f7f1a8f3f4bffeeffedefe3cf1ffff9ececadebf16ac577ddfe8e37efbefd5dcdec3d7a1abbfbaff70bb1bf6c1d63b974febaac9aadf9fec52ec93ef9ff44193ed5e2afa6199ff4b90ffa3deb39b7fd1cf15ecbbb1f6ea5227268eadd18c4a5ecbec167a5bbf2e06587bccecfd4f3efb65be7c4bd1adeee953ffb78b3fa5bf19f5fffde7cbfa0fe7115dbdbb797bbfabedf7397aa2febea77dcadd7bc9dbfbefa1bda51f1674ebf1b97ef0741efbfa4beaadf76e447bf6da03cf81effeacf98398d3d5b8363d7c3f98fe91fbfd211d3479c8fda45ff9efb71be5bad35bafaa0ee5ef695ee73),
    (4583, 0x43dd4c6ff8a1bb99fdff3f3fff6fed5d974f37fbaf36dc6fb39db3ae2eef9fbbb7a897f1d46e3ed35f2fe7cf238d5d6f43d79274f26f3d6cbf790c393f18dcd1ab86fe377df0331ebfbd2fadef7cff73d74e73af9bffbcfacc7bb7fb196abe5e6e37ddaf37ffed41a7cbde3475ddf77bd1e2f2e25da6e1051ce27f66b4e8fd5365f55fecf796373de5cdd6bedbfd8f5aa2d679b5ffd45c4bc96baeb8fe709dcfd4bfb9f57bfae505fbafef8df8555edd6fd50fc5ffec093da1a5db59e8baddee82eefded659fbbd5fb9d855ff8ec3e92e4d9fbfaa3248b7fff7edf55cf5cecfd7ba756acfa5d9457bbb636b453fe97fdeba2f2b6fff9dbf9f7be4bfaff70d3fc81bccead979357e2a64b57dfb572ebe3b72edd4fb68f6a1daae45a4f09fd5abf90f25a2755b856f16df2bb74edc7d74eadfbead26547eac9e9b5733d813fcb0eff5fd27def9fdb9fff6d4f45d7bfe97fca2d6c6dddea29ba5f356ae5debf373af3aafb7efffed124c55fdf9b27497c371ffaa1b9dfabddf9a6b7bf774177bb5d179adba585bc9037ffa3f0abf6bb7aaa1fb1f7f5dfa0a75fdeaf9dfd2bf3b90e7f1d75d693d23a2bffad9e6b455af1bfdb7d6bb3a7bcec69ef37faafa6cabf172d66fe4738a08765ba474f478bdeefbbae2c7bd3e582b7ffecf5bbec767a7d5698dfedde335f3dffd9f5ce72ebceff3ef7b5f4bdfd78cc0fbeec7f61d58b3b18fc9c309efd36bcf64f2e49ebc2f6bab1c4f3e7f4facb7c762b8fe915edddf9f77475cdb9cdf63b6cf5dfecf2e9bab7f6fffcfcffbf99dd851ff632bbc3),
    (4127, 0x5a3febf1ffb17fe9f92d9e7e7df99e313f1fbc357354b9e5fedef7f5fb5bfcf6fc709c762ef45ef7a097856b5c4b0cce4fe361badc2fbf76b291a5263ca58ad0fbdffdef3565eeb9c5caa3dcddeb7bfee9838f68f6864bd3fe928ce5d76f6a6e5cae3c9afd3febbfbf77cf83ae3b081bdedffaf1e798efd975b77ff9ffc719bfdaedb83999d34fefa1becf020eddbf1f3ccc670463bffe2f98ca6dd5bb7b56e77f2fd3ff53af1ff74fdd3fb91fbfbbd7a56c65e98f6f5f9efdfe5f7ede57847619fd8509dbc8e6fb85edcf7b8cdef76e250facddf938e4ae577fd7adf62b1b53b5626f931bf7f733ebbfaf9bf3e36c59ade3e3c358bed6d62dddfe7ff7bceeffad9bd9b5ff773deffe7fbbb46b6b7d1ac3c7c7b59a36c7cfd9f5fdd7ccefefd8c9f646adcad8d46fb5ebfeea75271c9fbb35f0a476ef7b31def3b7a1df6713db90a1bf986e21ea7b7efa7fbf79faf6f197a636a5ebddfdf89dfcbbf2eff8f5caffcbf4fee76adeddabb65319f47ffdc620e6333cf8fdbb7040f37d85f7f2cb999c1db75bfd98e3ff9ffeedae9bf719e78f5ffb7bd810dc75c1f3eefdfdd7fcbf593c753a7656f6eba731497fcbd2616f16f1c1977fded7bb3bc553a39d77a6acf7bffbdf0b51a53c64a5894d6efdf43b5d86c7f27330d23ad6a1e905ef7a2f746e390e3f6f3fdadfafef7b7fa79d2aceac3df8fc8c799fbe7e79b49f97fe8dff8fd7fc5b),
    (4639, 0x33feac8e5dd1aedacf9f6ffe599c7893ed5c176accade6f95ad93ddaeb3357f7dfb4eb7b73b59cffdeffeaf79107a362ebf4eceefad3ffb3bff7eceef8fc8e7e7ef5d8f6a7df87fff07b374fcbfeef79feb37f11faf6e6daefabb63ced2bf86344e5dfdae19b6ff5dea5d4d55ebc5f5edac49652e3f7ecff1de92cdff1fa3f9f66d7e354f2b7cb59a3829b90fff349d6e96fc946b0e6bb903abbab717eb8a97523fbc679699efed77f4c14ee54ecda3f0ac1f77ae7f4f98935e74f077bf3fcb47e87deff1bdf853daef9b2ee9f9e77f1be33bfd29d3e8ebde5ccafa8f0857df3d0e0a5768f35d9d58379934befea93f5aaf9cf6f2bde9f83f3fbf74efaf7f96cd1b9dbd3fef67ccb19bc3fb9849889ef5e9e5fa77ede3ddcfd43de5eef55e996876e76e16997aaf77a7bc2bf3bbc7b7ee5fa797af79119219dfc3d98d33e6f7fcbdb9d8b369fef5f72efdfcfc1f97bd4f6f39f55afc957f7d2c99ec1ab9bacf16ea5070bcfbea10f15f533a7bd717cb94bfdcc7d8fee79f9774d9f75bca1fbd8ff7be17e2d3fcfdee0f2e7ac919f2fe75eef8350fc5b372a772832feeb7f79969e63dfc4ae951d7e8ed5dd5c09dd670d6293f6976b92cfff09d941c59ad3ed4f2ac7eb66f9fc5f8ffb3497b8ff37efc74a69235b7afa3d7aab2ba57baff6d9875bfba722c61fd4b73c6dd5f75b676f5f88fecd7f9ef77fd3f2ecde0fffe1fbe56f1baf7e7e713f1f7737effdcdffcb5f77372fd746c5e089ef57ff7bff39adceded72dfbefeaccd75bbc9b5a9f67b53356e83ab7c91e399a7ff6f9f35b758bba71357fcd),
    (4799, 0x5f395ef9c86dd72dfc7e5b7fda6ceb4b257efe2bbf7b8ce0ab978dfe67ebeb6946cfe74c69a87ae69741ffa336aa34fb6c599b747f92278f3aeafaf8cdf9c58be35fb0ae3ffd71d16faf9e5fe62ef6b5f86df7fdcfec97d5a3767e6f7ba452e37f9bfecc35ad7fffc6e482deabef82dff9dffd65fbcd4c7e72e49cb5e9ffcbcd2fda9e6a1eefefe9dfaedbff6ab75a7b320f589f91f4fbd5bd9df3f858f7ed78ba7fe62f6dc2f82bde1b4e1da9abf8d47a99b9e2eff5a3acfd9867edb493d575f16ebfc777a9aff75cbfce0d76e73ddbdfd7279d8ce67dfff497b7d1fbafe7dee6fbb9255baf90c3591bdd638d7abc5f67f69b79a70e87badd77fb07ffed73ba391eadefce399f777e5cdfc0edbf5769a3a5deeee6c3d639958fea976e30aaffee4effd603a9fcfd1fee72fa5f4e77f8bf3f95c06bff7277ff550c76e957f1a99c6bc367777ba5c596eafdb703fb3a7eeef99c73f7b5789c5dceb7ffe0dfeebb5de170e59ed96fe6fa3d5eb1c6bbd89ac309f5daa49ddf677be7f5df8bede92fffbe6731b9e4ebfbdbbce76eb073fd3aeff595eee3fd768faeabc92db7e619bf35c5aff7479d995e2b1fd595b872d87bd41f43b6f467fe5d1eb7ef1a1fcfb9bdabdf2f89f91af04cde5aed56ffdb75fb97f7f77856795bf4b3d3ff97ad39274e7e32b3dfa6bffb9ffb41f7d57b412763fffeb5ac337fd9fec74a25def67e6ec5abe937f3bfefb61fad6f7467fa79f5f68b8ebffc750dfac7d1a39fb31f5f575cf1e449fe2ed99a36df2c556cc5ff82e9675e159632e7f36296d7d7e67fb1e9d50731defdd47f7ea4d2d7365bfeda7e3fb4ebb6139f7a9cfb),
    (4129, 0xdcdebe1afbbd9eec3d7baff9bd677fd348dc0fd93ff7db7bdaadf5cb75f20faf2fa0fdcae2ba6dfecbbba669e547ab4f375edd87da4e371f5ae67b67b0fd4acedf922c995bbed096fe376f7d32177befe4774f6bedc8b75cf7d8ff56957267f6bfb5f5db269eb8aebb6ac5a8048f2fb9e7f2d83ee7c37919ebe7fe3e7d00f7caf9ae99c56fbcf3ebebf75dcc21d083e7ff52cbc42565aefffe84fabdb535bda35d739ffee8af5ffcd27ebdb7d5bd6e3fcf85cf0f65afa6b5277f4abda98be837f725f1effcff2ffe4997c890bbfb9b6d99de6f2a3701afb8bfdddbbe338fbbd727dfb47f6f308a549f61177f75f3d7f7fec7cfd3afa326f737585f095fdd83b3d7ecdfaf3706efea43e86bb3bd9317d72fcf8dffbfaf3ebbfba21be4a94433dbf8b7ef93af77c731f76eeff477d603b153d9ee66db677f74244fa649ffd3fcffde3e93bfb05f4656f54bfb92b597d69bc3ce87cff1daf6afb6f5f92cffebd45dffe73aeb16f6b2b6f57c85fffdd69a908f4d2bff9f042e10ceebbf5f5f3cf7da8e65d67d4fbc02f9f1ff9f5e627b0f9df06d3f9e77d3c480568d5b75d475e5936ebeb7f5bf993aa5abfc6fbcebb44edf5bcbb89fdf7ba132fbdbb1fda42df76a64d127edcd4afc379b799d6be3b1c96f86edebb3cb578a9e5997774dfed9751d4efc17d3d7c13ebb4ebed56f7b6fbff26fc0ec4b2ffb9af67fd77af0dde6f77d61f5eced)]
  refine verify 11 1024 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem exclude12 {b : Nat} (hl : 2048 ≤ b) (hu : b ≤ 4095) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial 12 % p ≠ b.factorial % p := by
  let ts : List (Nat × Nat) := [
    (4099, 0x1202452e813c2b292b4063a900654002f56ca9406d2af61434461360022444f752492b00829340e707da9e74709177299912e2cfdbad0520610604008430305b16c00c200e6994a0506aa99026a449088c892501ab9f84c8051caeec3552cc75aacc850e52fb28b27945701a10956402ad280900500a0ee8621fd2700c9b91153482196d153c4112249d28230602ccf204a57a908ff9c017004302a03153c05d77baeb02a002c009e28811a4af9a832002e000053b70f63021200ec791ab3c48e041a4a82210442929ef311011688dce19c1063d4e05eef96c40211009cd7e52e740157ed7c00aab6030452dc1038f12e85118658a200d0100542084d14cb860918d0d250e10005c20c788010a9c5213b8c3459cc415af8e4428000d34091d215103320f7090e1a12885c432c983e3037db790016001c4ba052a06c9662678a2752243d0061a9c40ddc5a352534d442469f241024c840a4432047312b8381aa6cc3cd94c4806b9c000c799222380ab8461500492df9a9f1f602c59b180412550648b889ef10114c5d2e201843a38e02d3f01b527d940500850f34010491990889b289560ad9354cd3805b0012f4b7178c96e9e81030749c8409eb4612619046691a006b122dca1d5a2d0b740154a8129374656d50a5b0c205fc0d91a33803f0a56510245813a1900a8153e408805a065843786741599f898312cca6ed403c00a3),
    (4129, 0x436e3e8d6186ee111e673ea5b758f49f2020a2a186611219c73b3028000d480070e043ae4096484200584069004ae533a718200ba0594221d09c847848642126231e83802eac4fc13c459824012d9c32a8b08c23d082e840ca1cf79002d23d1004001225860708f157e98140c574d6006a93c3211ed5b73596754f2e342f6cb31068a6824104208102369aae9288840720d59400b0549e57b9234660518500500288d230cd1590b1e834a1078d2a2de4e14316f066c791620aa31038f2b444a228248a055a23100229804204240314d62a87032017909eb40210259042c0b5289448d080aa7c12660217a23cf006d2528ba06bdecbf4520400a961136558058ae8030ccd8a198bc4274b0443972022d21905a8a3124e9849c2d72c2c8622e00231b8a1b8e500952604a26ba60805a23b4b682c2c24ad285088e1f909e2e15c812202bd963e9044a8c1991834d43599b1c88e18049e112ac4002c60528a12a22460171ca0c78217ebba50bca5e81b2058832c120be064e3d34b4d2db30d6b98a00c0200c20016a0804a66821051686d92111980604059d57399c8150872acd1929f221413ce8530c0b7395b9aea22e6f0e0a56d1b96c10185fa22460d8b2000de1982d31b5a83073b269194dcb3c97e08a1410ffe8869a4161d805e5891558f796143c4408c2c92de38174108d293022496332c25fed521bd1a846a40920cd22396451a03),
    (4201, 0x82428bf0004c2c14430285156cad5410dd12ad790d3503683bb1796702810a270dab8589548550102c488049eac25a545a4c0104a517c98a33251c1485066998071ab51d104d022c182797401ad9f1b754c2ca50d9affbf823a8049009c36204c18302d6f01b00f0a67a87690252900cc798826246a5a83e2402f84202a0ae82753fc001e1b9cb828e2439aa80423023b148247ee3c2180ad427449580b8384172f81a5051a0692181c5949edeb286517c0964f028e20364507393494d44c25082893031c358a80108cab10a2ae1c2aaf8dcc842818404dcd7414b618e0c8a2c845a266c52a0d0458216000161a02f9ce44b3c0a81386c8cb67740a16929471b1826cc511ac61c120c9051455816c2d89891711e899e824886528c4b1946e098024a078ba6021ff2010cbc81a2a800cc2f2a1a1b440c8ec342829821ce1d8974be982530f89f65681049046d854282c7c5068a0884ca6200c5300038a21002808d43286e500099a1f0d57e8036f0cc111477e320d5d6925959326d9d52c56615016fe0c388c060355bf52585a2d2419e4b61051b44f0331a2097cdb483c9660c7b88a88f876089853e0a2664a3c4242912c6caa32b12012b91358084a9668671041d0192284000a02680424b62309c2cbda01e786411244f431dc832140c3012245015a6342568442fa5295355964388c5348444a048f6848938dc305d4f1e3618c0a20a3a3011cc84569c0107),
    (4153, 0x40d696b18de287c01c4928903254ddd392309861bb2290420431f2e8c6401de8699353b0a478b63520fc9c91000a139996c24801c2b9472581f28908db01228c0c50bb23c6240d1182043100d357c7c58409e096a33f88298a181ec80340768013684e2040a16c64ce0308347299a1c58a8589588c8542a26eca7ba8283115d2800143bd4848908f2987b2801008d091210301b7a26c065b99527e480645c4f1f2480a53810382c9762c59b88a510f80080895e6205440041e0c0e4846c3d5e003050a19c973f2410c890284b68e83f913b869a05665273cc894270442903090248a2b201025c0aff63d19020173000d820740949259abb35365c6132461fc580c36b6b30871d44b8d82fc9064824166c09424c5668688a2351990510a020360d0cedb0d05b3a10a0001840f75590c402060b729a913849149e04ff9ad4803145ea0145b289c6160189693ac6c31e8f15405076226802b121807a1049c01c844bb33d0a18220130379f2c923429054e378d40671711818b4dd74b44a3170380fe433aaa20c4b40cd50392a0f86f0453a0f3135424a8540c0113039113e77408d3809e66e75b2d109f1834b8e2c15a49f8c7e120231495a0148313aa906eba10cd9c70e20432e89631877b60278171a19d82699baecc688f8c4aa4c50a8214870a05a62284e45d260749028c563d188a8a70c9dd62fd8291280e0117e0d350ce4d04c0130eaa3),
    (4273, 0x10f41008a8cb966427276042fe260643897c081fb3a08aa8100182912027f920a4e186970c040b9430204b9e1e24095905c00a5d021233225602a59fca0c0a0084d1a00e1f2460cdc2f04b60e560564af029c228c12aa6cba94a1680e76b935204bce2852d4e4416c42858b280f26c205c231e20058b3a43c6c4ba86cdc090001d5ee09b4fae00e8b0842bbeb308494236154e2853814044bc8191439445538094654c3cc9d505502438ce010b854f92b01be4622b2901b798fc324f8180a00aae115c31832fec071a68042584b8634290312c5787206c20522aedc78203a802c01bac53c85da3488caf9e329f10dc560840ba58a92cc8808060aa2017488389975386174a8180a1e4809e66686f300a1e1f6b850497cf6d3218482c059b320db54822fc781597070398811ac2439b8eb2a84c80a60253d8429d5aaa03640513524162af8e7fa07cc012045798068c158a557144f4c2c9162274a048280904a5317510cbaa81652c34d235a0e99ea182684900a54a456f825077ac860a4661481020b09828734dc69291475280b993421c52c96e12a158e0462c89b4ed292276a71bc4167c0063330003982c9d7409011216424022a292fa1c090bc17a17001a098ad12e080a428e46072279e2700a9557065071043bd44c855185f828c294219e0207995501f21608e315a00058058e2006194c21ab18521730ac0ded2116240d681f43140275633ad3d6088020d438ca328c0102913),
    (4253, 0x134691300e721c3411546604b15a41ccac40208719c80a1946921920480aa4126dfa60134d4545009f3b98ec220e812ee62c2815b4c29909201c414dcbc6fb0266ccc3c54682ac26dc07292084ca0802d700c08a80253602d283e2234255c502884df84090b300302b00f41a114cd0e94c308d222621a1190e226031840628a10648ad0e90ea284ba4f06949098172287211c80d21030ad6c82252a9243ac4741a4059cbb5cf04161042b207e61a1c249553d2a2361f940041d38920c542c8562387a244223c2f50c05f5082181d709ad24824a1440a5e0832010204741182b5b80af6a85431f4844b440317181c046aa988855082622ae228349122c8220687f750a74a822a00090739a931a61d02f0cb2a8e1fac1e58402820d22036995c3998895c4680c3dd60a08c568647803e2664ad71070c118bc0c18fd0c5bc632d5944aa0f0c6200980ed6e3029bac7e046f10400205805488486515625689c385896129479ba50f50c090040b0130f24557129b92f51e052c420b07d01796ac407901db58a8c8a082617508862d42082db602ffe0965a81504247c0ac191e60f168899dde0857cd9a700b4209fc50798fc1dd2970ca6c031770bb068128856291576aad5294c341d6c043812685bf8ef406499208860000893baf444316043017562847117080548e9b6ea503c4813cb00b92ff41d70068cb0bb700920541d426588e171048ca3dcc6a4014904bd725d0ce0e2ce057)]
  refine verify 12 2048 ts ?_ ?_ hl hu
  · unfold ts
    simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' first | apply And.intro | decide +kernel
  · unfold ts
    decide +kernel

theorem covered4095 (b k : Nat) (hl : 512 ≤ b) (hu : b ≤ 4095)
    (hk : 2 ≤ k) (hg : k ≤ b.log2+1) :
    ∃ p : Nat, 0 < p ∧ ∀ x < p, x.ascFactorial k % p ≠ b.factorial % p := by
  have hpow := Nat.log2_self_le (by omega : b ≠ 0)
  have hmax : b.log2 < 12 :=
    exp_bound (Nat.lt_of_le_of_lt hpow (by omega : b < 2^12))
  have h11 : 11 ≤ k → 1024 ≤ b := fun h =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ b.log2)).trans hpow
  have h12 : 12 ≤ k → 2048 ≤ b := fun h =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ b.log2)).trans hpow
  have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude2 hl hu
  · exact exclude3 hl hu
  · exact exclude4 hl hu
  · exact exclude5 hl hu
  · exact exclude6 hl hu
  · exact exclude7 hl hu
  · exact exclude8 hl hu
  · exact exclude9 hl hu
  · exact exclude10 hl hu
  · exact exclude11 (h11 (by decide)) hu
  · exact exclude12 (h12 (by decide)) hu

theorem exponent_floor (d : Nat) (hd : 12 ≤ d) : 4072 + 2*d ≤ 2^d := by
  induction hd with
  | refl => decide
  | @step d hd ih =>
    rw [Nat.pow_succ]
    omega

theorem size_lower {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b)
    (hbn : b ≤ n-k) (he : n.descFactorial k = b.factorial) (hl : 4096 ≤ b) :
    2^4071 ≤ n := by
  have hg := gap hk hkb hbn he (by omega)
  have hne' : b ≠ 0 := by omega
  have hl' := (Nat.le_log2 hne').mpr (show 2^12 ≤ b from hl)
  have hlow := Nat.le_trans (exponent_floor _ hl') (Nat.log2_self_le hne')
  obtain ⟨y, hy, hyn, hd⟩ := close hk hkb hbn he
  have hexp : 4071 ≤ b-k-b.log2 := by omega
  have hle : 2^(b-k-b.log2) ≤ y := Nat.le_of_dvd (by omega) hd
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hexp).trans (hle.trans hyn)

theorem exclude_middle {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b)
    (hbn : b ≤ n-k) (he : n.descFactorial k = b.factorial)
    (hl : 512 ≤ b) (hu : b ≤ 4095) : False := by
  obtain ⟨p, hp, missed⟩ := covered4095 b k hl hu hk (gap hk hkb hbn he hl)
  exact sieve_sound (by omega : k ≤ n) hp missed he

/-- Every solution with b > 8 requires both a large smaller argument and
an upper argument of at least 1226 decimal digits. -/
theorem necessary {n k b : Nat} (hk : 2 ≤ k) (hkb : k < b)
    (hbn : b ≤ n-k) (he : n.descFactorial k = b.factorial) (hb : 8 < b) :
    4096 ≤ b ∧ 2^4071 ≤ n := by
  by_cases hs : b < 44
  · exact (small hk hkb hbn hb hs he).elim
  by_cases hm : b < 512
  · exact (below512 hk hkb hbn he (medium hk hkb hbn he (by omega) hm) (by omega) hm).elim
  have hl : 4096 ≤ b := by
    by_contra! h
    exact exclude_middle hk hkb hbn he (by omega) (by omega)
  exact ⟨hl, size_lower hk hkb hbn he hl⟩

/-- The gap-two case. Only the integer square root of b! needs testing.
One of the two consecutive factors must pass the power-of-two test. -/
def H1 : Prop :=
  ∀ b : Nat, 4096 ≤ b →
    let r := b.factorial.sqrt
    let M := 2^(b-2-b.log2)
    (M ∣ r ∨ M ∣ r+1) → b.factorial - r*r ≠ r

/-- For the remaining logarithmically many lengths, separate the k-th
root of b! from multiples of M. This sufficient condition involves
ordinary powers alone and can be checked one b at a time. -/
def H2 : Prop :=
  ∀ b k : Nat, 4096 ≤ b → 3 ≤ k → k ≤ b.log2+1 →
    let M := 2^(b-k-b.log2)
    ∃ q : Nat, (q*M+k-1)^k ≤ b.factorial ∧ b.factorial ≤ ((q+1)*M+1-k)^k

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H1 := by
  intro sq higher n k b hk hkb hbn he
  apply Nat.le_of_not_gt
  intro hb
  obtain ⟨hbig, _⟩ := necessary hk hkb hbn he hb
  have hgap := gap hk hkb hbn he (by omega)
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
