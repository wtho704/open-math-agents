import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# A reciprocal-product bound for prime sets avoiding five

The reduction author @ryansolves described the prime-path argument and checked
two of its parts in desk notes #190885 and #191056. Here the finite table and
the estimate for its complement give a complete proof of the catalogued step.

Join each prime to one prime factor of its successor above three, when one exists.
The unique-source assumption makes the resulting paths disjoint. The table below
bounds their weights from the small end. Primes whose successor is divisible by
five cannot occur. At the ends of the paths, the successor is 2,3-smooth.
The small ends have total weight at most 933/500. An Euler product bounds
the weight of all remaining ends by 5000/4997.

The application below also covers exponents smaller than five by counting the
factors of two in the unitary-divisor equation.
-/

namespace OMA.PrimePath187

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

-- Each row gives a prime, a weight in millionths, and the first multiplier
-- at which monotonicity replaces the checks of individual predecessors.
private def rows : List (ℕ × ℕ × ℕ) := [
  (7, 1245531, 4), (11, 1121069, 7), (13, 1089839, 13), (17, 1077466, 7), (23, 1054025, 9),
  (31, 1051593, 4), (43, 1027646, 11), (47, 1026041, 10), (53, 1026366, 6), (61, 1018730, 15),
  (67, 1017606, 12), (71, 1018403, 7), (101, 1010642, 28), (103, 1011993, 9), (107, 1011120, 11),
  (127, 1009311, 12), (137, 1010107, 6), (191, 1005516, 38), (211, 1007359, 4), (257, 1004290, 20),
  (281, 1004665, 7), (283, 1004258, 10), (383, 1003911, 5), (401, 1002641, 34), (421, 1002607, 21),
  (431, 1003032, 7), (487, 1002298, 17), (547, 1002787, 4), (617, 1002262, 6), (641, 1001757, 16),
  (647, 1001837, 11), (761, 1001425, 24), (823, 1001453, 11), (853, 1001357, 13), (863, 1001261, 23),
  (971, 1001116, 24), (1093, 1000957, 44), (1123, 1001102, 9), (1531, 1001296, 3), (1697, 1000721, 9),
  (1723, 1000710, 9), (2221, 1000733, 4), (2423, 1000517, 8), (2467, 1000640, 4), (3061, 1000642, 3),
  (3083, 1000357, 20), (3881, 1000290, 16), (4111, 1000397, 4), (4201, 1000278, 12), (4441, 1000282, 8),
  (4583, 1000250, 14), (4933, 1000234, 13), (4937, 1000237, 12), (5051, 1000231, 12), (5347, 1000219, 12),
  (5843, 1000244, 5), (6121, 1000315, 3), (6737, 1000211, 5), (6823, 1000184, 8), (7577, 1000198, 4),
  (7691, 1000196, 4), (8221, 1000153, 8), (8821, 1000146, 7), (9623, 1000139, 6), (10181, 1000131, 6),
  (10337, 1000129, 6), (12241, 1000151, 3), (13697, 1000110, 4), (13807, 1000102, 5), (14537, 1000104, 4),
  (16741, 1000090, 4), (17477, 1000086, 4), (23371, 1000072, 3), (24481, 1000069, 3), (26947, 1000062, 3)]

private def major (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def weight (p : ℕ) : ℚ :=
  match rows.lookup p with
  | some (v, _) => (v : ℚ) / 1000000
  | none => major p

private lemma lookup_mem {c v k : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : l.lookup c = some (v, k)) : (c, v, k) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨b, a⟩ := a
    by_cases e : c = b
    · subst b
      have ha : a = (v,k) := by simpa [List.lookup] using h
      subst a
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using h))

-- Cross-multiplication keeps the kernel check entirely in natural numbers.
private def frac (p : ℕ) : ℕ × ℕ :=
  match rows.lookup p with
  | some (v,_) => (v,1000000)
  | none => (p+1,p-1)

private lemma frac_weight {p : ℕ} (hp : 2 ≤ p) :
    weight p = ((frac p).1 : ℚ) / (frac p).2 ∧ 0 < (frac p).2 := by
  cases h : rows.lookup p with
  | none =>
    simp [weight, frac, h, major, Nat.cast_sub (show 1 ≤ p by omega), show 1 < p by omega]
  | some r => obtain ⟨v,k⟩ := r; simp [weight,frac,h]

private def compositeWitness (p : ℕ) : Bool :=
  (p < 2) || [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,71,73,79,83,89,103,107,113,131,157,173,191,193,197,211].any
    (fun f => (1 < f && f < p) && p % f == 0)

private lemma witness_excludes {p : ℕ} (hp : p.Prime) : compositeWitness p = false := by
  apply Bool.eq_false_iff.mpr
  intro hw
  rw [compositeWitness, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · have := hp.two_le; simp at hw; omega
  · obtain ⟨f,_,hf⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hf.2)).elim (by omega) (by omega)

-- If p+1=c*d, large d are covered by the decreasing majorant at c*k-1.
-- For d<k, check the weight directly or exhibit a reason p cannot occur.
private def rowOK (r : ℕ × ℕ × ℕ) : Bool :=
  let c := r.1
  let v := r.2.1
  let k := r.2.2
  let t := c*k-1
  decide (2 ≤ t ∧ 7 ≤ c ∧ (c+1)*1000000 ≤ c*v ∧ v*(c-1) ≤ (c+1)*1000000 ∧
    (c+1)*(t+1)*1000000 ≤ c*v*(t-1)) &&
  (List.range k).all (fun d =>
    let p := c*d-1
    compositeWitness p || decide (5 ∣ p+1) ||
      decide ((c+1)*(frac p).1*1000000 ≤ c*v*(frac p).2))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma all_rows : rows.all rowOK = true := by decide +kernel

private lemma checked_rows (c v k : ℕ) (hr : (c,v,k) ∈ rows) :
    2 ≤ c*k-1 ∧
    (1 + 1 / (c : ℚ) ≤ (v:ℚ)/1000000 ∧ (v:ℚ)/1000000 ≤ major c) ∧
    (1 + 1 / (c : ℚ)) * major (c*k-1) ≤ (v:ℚ)/1000000 ∧
    ∀ d : Fin k, let p := c*d.val-1
      p.Prime → ¬5 ∣ p+1 → (1 + 1/(c:ℚ))*weight p ≤ (v:ℚ)/1000000 := by
  have h := List.all_eq_true.mp all_rows (c,v,k) hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht,hc,ha,hb,hd⟩,hsmall⟩ := h
  have hc' : (0:ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have ht' : (1:ℚ) < (↑(c*k-1):ℚ) := by exact_mod_cast (show 1 < c*k-1 by omega)
  have hc1 : (1:ℚ) < c := by exact_mod_cast (show 1 < c by omega)
  have hfactor : 1 + 1/(c:ℚ) = ((c:ℚ)+1)/c := by field_simp
  rw [hfactor]
  refine ⟨ht,⟨?_,?_⟩,?_,?_⟩
  · rw [div_le_div_iff₀ hc' (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using ha : (c+1)*1000000 ≤ v*c)
  · unfold major
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have g : (v : ℚ) * (↑(c-1) : ℚ) ≤ ((c:ℚ)+1)*1000000 := by exact_mod_cast hb
    simpa [Nat.cast_sub (show 1 ≤ c by omega)] using g
  · let t := c*k-1
    change (((c:ℚ)+1)/c) * (((t:ℚ)+1)/((t:ℚ)-1)) ≤ (v:ℚ)/1000000
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hc' (by dsimp [t]; linarith)) (by norm_num)]
    have g : ((c:ℚ)+1)*((t:ℚ)+1)*1000000 ≤ c*v*(↑(t-1):ℚ) := by exact_mod_cast hd
    rw [Nat.cast_sub (show 1 ≤ t by omega),Nat.cast_one] at g
    linarith only [g]
  · intro d p hp hf
    have hi := List.all_eq_true.mp hsmall d.val (List.mem_range.mpr d.isLt)
    change (compositeWitness p || decide (5 ∣ p+1) ||
      decide ((c+1)*(frac p).1*1000000 ≤ c*v*(frac p).2)) = true at hi
    simp only [hf,decide_false,witness_excludes hp,Bool.false_or,decide_eq_true_eq] at hi
    obtain ⟨eqw,hpos⟩ := frac_weight hp.two_le
    rw [eqw,div_mul_div_comm, div_le_div_iff₀ (mul_pos hc' (by exact_mod_cast hpos)) (by norm_num)]
    have g : ((c:ℚ)+1)*(frac p).1*1000000 ≤ (c:ℚ)*v*(frac p).2 := by exact_mod_cast hi
    linarith only [g]

private lemma weight_bounds {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ weight c ∧ weight c ≤ major c := by
  cases h : rows.lookup c with
  | none => simp only [weight, h]; exact ⟨one_add_le_B hc, le_rfl⟩
  | some r =>
    obtain ⟨v,k⟩ := r
    simpa only [weight, h] using (checked_rows c v k (lookup_mem h)).2.1

private lemma edge {c p : ℕ} (hc : c.Prime) (hc7 : 7 ≤ c)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hf : ¬ 5 ∣ p+1) (hd : c ∣ p+1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hw := (weight_bounds (c := p) (by omega)).2
  have hw0 : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  cases h : rows.lookup c with
  | none =>
    simp only [weight, h]
    exact (mul_le_mul_of_nonneg_left hw hw0).trans
      (B_step (by omega) (two_mul_le hc (by omega) hp (by omega) hd))
  | some r =>
    obtain ⟨v,k⟩ := r
    have tab := checked_rows c v k (lookup_mem h)
    obtain ⟨d, hd⟩ := hd
    have ep : p = c*d-1 := by omega
    change (1 + 1 / (c : ℚ)) * weight p ≤ _
    conv_rhs => simp only [weight, h]
    by_cases hk : d < k
    · simpa only [← ep] using tab.2.2.2 ⟨d,hk⟩ (by simpa only [← ep] using hp)
        (by simpa only [← ep] using hf)
    · have hmul := Nat.mul_le_mul_left c (show k ≤ d by omega)
      have hmaj := B_anti (a := c*k-1) tab.1 (b := p) (by omega)
      exact (mul_le_mul_of_nonneg_left (hw.trans hmaj) hw0).trans tab.2.2.1

private def smoothPairs : List (ℕ × ℕ) := [
  (0,0), (1,0), (0,1), (2,0), (1,1),
  (3,0), (0,2), (2,1), (4,0), (1,2),
  (3,1), (0,3), (5,0), (2,2), (4,1),
  (1,3), (6,0), (3,2), (0,4), (5,1),
  (2,3), (7,0), (4,2), (1,4), (6,1),
  (3,3), (0,5), (8,0), (5,2), (2,4),
  (7,1), (4,3), (1,5), (9,0), (6,2),
  (3,4), (0,6), (8,1), (5,3), (2,5),
  (10,0), (7,2), (4,4), (1,6), (9,1),
  (6,3), (3,5), (11,0), (0,7), (8,2),
  (5,4), (2,6), (10,1), (7,3), (4,5),
  (12,0), (1,7), (9,2), (6,4), (3,6),
  (11,1), (0,8), (8,3), (5,5), (13,0),
  (2,7), (10,2), (7,4), (4,6), (12,1),
  (1,8), (9,3), (6,5), (14,0), (3,7),
  (11,2), (0,9), (8,4), (5,6), (13,1),
  (2,8), (10,3), (7,5), (15,0), (4,7),
  (12,2), (1,9), (9,4), (6,6), (14,1),
  (3,8), (11,3), (0,10), (8,5), (16,0),
  (5,7), (13,2), (2,9), (10,4), (7,6),
  (15,1)]

private def smooth : Finset ℕ := (smoothPairs.map (fun t => 2^t.1 * 3^t.2)).toFinset

private def roots : Finset ℕ := ([
  7, 11, 17, 23, 31,
  47, 53, 71, 107, 127,
  191, 383, 431, 647, 863,
  971, 1151, 2591, 4373, 6143,
  6911, 8191, 8747, 13121, 15551,
  23327, 27647, 62207, 73727] : List ℕ).toFinset

-- Finite reciprocal-sum and Euler-product lemmas of the project's 223-family
-- reduction (@adammcarter, PR #6451), on a different import branch.
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

-- A finite geometric sum with ratio 1/z is at most z/(z-1).
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

private lemma smooth_support (u : ℕ) (hu : u ∈ smooth) :
    u ≠ 0 ∧ ∀ p ∈ u.primeFactors, p = 2 ∨ p = 3 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  refine ⟨by dsimp; positivity, ?_⟩
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp (hprime.dvd_of_dvd_pow h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ends_checked :
    ∀ u ∈ smooth, u-1 ∈ roots ∨ u-1 < 7 ∨ compositeWitness (u-1) = true := by decide +kernel

private lemma small_ends (u : ℕ) (hu : u ∈ smooth) (h : (u-1).Prime) (h7 : 7 ≤ u-1) :
    u-1 ∈ roots := by
  rcases ends_checked u hu with ok | bad | composite
  · exact ok
  · omega
  · exact False.elim (Bool.false_ne_true ((witness_excludes h).symm.trans composite))

private lemma roots_ge : ∀ q ∈ roots, 7 ≤ q := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma smooth_sum : 3 - 1/5000 ≤ ∑ u ∈ smooth, 1/(u : ℚ) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma root_product : (∏ q ∈ roots, weight q) ≤ 933/500 := by decide +kernel

-- Partition terminal primes by the explicit list of small roots. The successors
-- outside this list use at most the remaining 1/5000 of the smooth reciprocal sum.
private lemma end_weights (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ 7 ≤ q)
    (hs : ∀ q ∈ L, ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    (∏ q ∈ L, weight q) ≤ 187/100 := by
  classical
  have hsum0 := smooth_sum
  let T := L.filter (fun q => q ∉ roots)
  let U := T.image Nat.succ
  have hu : Disjoint smooth U := by
    refine Finset.disjoint_left.mpr fun u hu him => ?_
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp him
    obtain ⟨hqL,hout⟩ := Finset.mem_filter.mp hq
    apply hout
    have h := small_ends (q+1) hu
    simp only [Nat.add_sub_cancel] at h
    exact h (hL q hqL).1 (hL q hqL).2
  have htotal := smooth_recip ({2,3} : Finset ℕ) (by decide) (smooth ∪ U) (by
    intro u hx
    rcases Finset.mem_union.mp hx with h | h
    · refine ⟨(smooth_support u h).1, fun p hp hd => ?_⟩
      simpa using (smooth_support u h).2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,(smooth_support u h).1⟩)
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      refine ⟨Nat.succ_ne_zero _, fun p hp hd => ?_⟩
      simpa using hs q (Finset.mem_filter.mp hq).1 p hp hd)
  rw [Finset.sum_union hu] at htotal
  norm_num at htotal
  have hrec : ∑ q ∈ T, 1 / ((q : ℚ) + 1) ≤ 1/5000 := by
    have hsum : (∑ u ∈ U, 1/(u : ℚ)) = ∑ q ∈ T, 1/((q : ℚ)+1) := by
      dsimp [U]
      rw [Finset.sum_image (fun _ _ _ _ e => Nat.succ.inj e)]
      simp
    simp only [one_div] at hsum0 hsum ⊢
    linarith
  let x (q : ℕ) : ℚ := 2 / ((q : ℚ)-1)
  have hnon q (hq : q ∈ T) : 0 ≤ x q := by
    have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast (hL q (Finset.mem_filter.mp hq).1).2
    exact div_nonneg (by norm_num) (by linarith)
  have hsum : ∑ q ∈ T, x q ≤ 3/5000 := calc
    _ ≤ ∑ q ∈ T, 3 * (1 / ((q : ℚ)+1)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast (hL q (Finset.mem_filter.mp hq).1).2
      dsimp [x]
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  have hprod0 : 0 ≤ ∏ q ∈ T, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hnon q hq]
  have hprod := one_sub_sum_mul_prod_le T x hnon
  have htail : (∏ q ∈ T, weight q) ≤ 5000/4997 := calc
    _ ≤ ∏ q ∈ T, (1 + x q) := by
      apply Finset.prod_le_prod
      · intro q hq
        have hq7 := (hL q (Finset.mem_filter.mp hq).1).2
        exact (show (0 : ℚ) ≤ 1+1/(q : ℚ) by positivity).trans (weight_bounds (by omega)).1
      · intro q hq
        have hq7 := (hL q (Finset.mem_filter.mp hq).1).2
        have hqq : (7 : ℚ) ≤ q := by exact_mod_cast hq7
        calc weight q ≤ major q := (weight_bounds (by omega)).2
             _ = 1+x q := by
               dsimp [major,x]
               field_simp [show (q : ℚ)-1 ≠ 0 by linarith]
               ring
    _ ≤ _ := by nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hsum) hprod0]
  have hfirst : (∏ q ∈ L.filter (fun q => q ∈ roots), weight q) ≤ 933/500 := by
    apply le_trans _ root_product
    apply Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
    · intro q hq
      have hq7 := (hL q (Finset.mem_filter.mp hq).1).2
      exact (show (0 : ℚ) ≤ 1+1/(q : ℚ) by positivity).trans (weight_bounds (by omega)).1
    · intro q hq _
      have hq7 := roots_ge q hq
      exact (show (1 : ℚ) ≤ 1+1/(q : ℚ) by linarith [show 0 ≤ 1/(q : ℚ) by positivity]).trans (weight_bounds (by omega)).1
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ roots) weight]
  have htail0 : 0 ≤ ∏ q ∈ T, weight q := by
    refine Finset.prod_nonneg fun q hq => ?_
    have hq7 := (hL q (Finset.mem_filter.mp hq).1).2
    exact (show (0 : ℚ) ≤ 1+1/(q : ℚ) by positivity).trans (weight_bounds (by omega)).1
  exact (mul_le_mul hfirst htail htail0 (by norm_num)).trans (by norm_num)

theorem product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p)
    (closedP : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (uniqueP : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) :
    100 * (∏ p ∈ P, (p+1)) ≤ 187 * (∏ p ∈ P, p) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have child {p : ℕ} (h : g p ≠ 1) : (g p).Prime ∧ 5 ≤ g p := by
    obtain ⟨hp,h2,h3⟩ := (hg p).2.2.1 h
    have hh := hp.two_le
    have hn : g p ≠ 3 := by simpa using h3
    have h4 : g p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
    exact ⟨hp, by omega⟩
  have pos p (hp : p ∈ P) : 0 < p := (hP _ hp).1.pos
  have hne p (h : g p ∈ P) : g p ≠ 1 := by have := (hP _ h).2; omega
  have hno5 p (hp : p ∈ P) : ¬ 5 ∣ p+1 := by
    intro hd
    have := (hP 5 (closedP 5 (by decide) (by decide) p hp hd)).2
    omega
  have hpaths := path_bound g weight P.card P rfl pos
    (fun p hp hc => by
      have := two_mul_le (hP _ hc).1 (by have := (hP _ hc).2; omega)
        (hP _ hp).1 (by have := (hP _ hp).2; omega) (hg p).1
      have := (hP _ hp).2
      omega)
    (fun p hp q hq hc e => uniqueP _ (child (hne p hc)).1 (child (hne p hc)).2 p hp q hq
      (hg p).1 (e ▸ (hg q).1))
    (fun p hp => (weight_bounds (by have := (hP _ hp).2; omega)).1)
    (fun p hp hc => edge (hP _ hc).1 (hP _ hc).2 (hP _ hp).1 (hP _ hp).2 (hno5 p hp) (hg p).1)
  have ends := end_weights (P.filter (fun q => g q ∉ P))
    (fun q hq => hP q (Finset.mem_filter.mp hq).1) (by
      intro q hq r hpr hd
      obtain ⟨hqP,hout⟩ := Finset.mem_filter.mp hq
      have hg1 : g q = 1 := by
        by_contra hn
        exact hout (closedP _ (child hn).1 (child hn).2 q hqP (hg q).1)
      by_cases he : r = 2
      · exact Or.inl he
      · exact Or.inr (Finset.mem_singleton.mp ((hg q).2.1 hg1 r hpr he hd)))
  have bound := hpaths.trans ends
  have equal : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ)+1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : (0:ℚ) < p := by exact_mod_cast pos p hp
    field_simp
  rw [equal, div_le_div_iff₀ (Finset.prod_pos (fun p hp => by exact_mod_cast pos p hp)) (by norm_num)] at bound
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  linarith

private lemma small_exponent_gap (P : Finset ℕ) (a e : ℕ) (ha0 : 1 ≤ a) (ha : a ≤ 4) (he : 3 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p)
    (balance : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) : False := by
  have oddP : ∀ p ∈ P, Odd p := fun p hp => (hP p hp).1.odd_of_ne_two (by have := (hP p hp).2; omega)
  have hpow : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    simpa using (Finset.prod_dvd_prod_of_dvd (s := P) (fun _ => 2) (fun p => p+1)
      (fun p hp => by obtain ⟨k,hk⟩ := oddP p hp; exact ⟨k+1, by omega⟩))
  have htwo : 2 ∣ 1+3^e := by
    obtain ⟨k,hk⟩ := (show Odd (3:ℕ) by decide).pow (n := e)
    exact ⟨k+1, by omega⟩
  have hl : 2^(P.card+1) ∣ (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) := by
    rw [pow_succ, Nat.mul_comm (2^P.card) 2, Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul htwo hpow) _
  have cop : Nat.Coprime 2 (3^e*(∏ p ∈ P, p)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p,hp,hd⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h
      exact (Nat.dvd_prime (hP p hp).1).mp hd |>.elim (by decide) (by have := (hP p hp).2; omega)
  rw [balance,Nat.mul_assoc] at hl
  have hc : P.card ≤ a := by
    have h := (cop.pow_left (P.card+1)).dvd_of_dvd_mul_right hl
    have h' := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h
    omega
  have hsmall : 7^P.card * (∏ p ∈ P, (p+1)) ≤ 8^P.card * (∏ p ∈ P, p) := by
    have expand : (∏ p ∈ P, 8*p) = 8^P.card * (∏ p ∈ P, p) := by
      simpa using (Finset.prod_mul_distrib (s := P) (f := fun _ : ℕ => 8) (g := fun p : ℕ => p))
    simpa only [expand,Finset.prod_mul_distrib,Finset.prod_const] using
      (Finset.prod_le_prod' (s := P) (fun p hp => (show 7*(p+1) ≤ 8*p by have := (hP p hp).2; omega)))
  have hmain : 7^a * (∏ p ∈ P, (p+1)) ≤ 8^a * (∏ p ∈ P, p) := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hc
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 7 ≤ 8) t) hsmall
    simpa only [ht,pow_add,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h
  have b : 27 ≤ 3^e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have gap : 8^a*((2^a+1)*(1+3^e)) < 7^a*(2^(a+1)*3^e) := by
    interval_cases a <;> norm_num <;> omega
  have hD : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hh := Nat.mul_le_mul_left ((2^a+1)*(1+3^e)) hmain
  have ll := Nat.mul_lt_mul_of_pos_right gap hD
  nlinarith only [hh, ll, congrArg (fun k : ℕ => 7^a*k) balance]


/-- In a unitary perfect number whose only repeated odd prime is 3, the prime 5 occurs.
This is the application described by @ryansolves in desk note #190885. -/
theorem five_dvd_of_three_only {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p : ℕ, (p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) ↔ p = 3) : 5 ∣ n := by
  have hn0 := hn.2.ne'
  have h3sq := ((hk 3).mpr rfl).2.2
  have he : 2 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h3sq
  have ha : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hk r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏ p ∈ P, (p+1)) =
    2^(n.factorization 2+1)*3^n.factorization 3*(∏ p ∈ P, p) at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨closedP,_,uniqueP,_,_,_,seed,_⟩ := facts hP hK E
  by_contra hn5
  have no5 : 5 ∉ P := fun hp => hn5 (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  by_cases h2 : n.factorization 3 = 2
  · apply no5
    exact seed 5 (by decide) (by decide) (by decide) (by rw [h2]; decide)
  have he3 : 3 ≤ n.factorization 3 := by omega
  have hlow : ∀ p ∈ P, p.Prime ∧ 7 ≤ p := by
    intro p hp
    obtain ⟨pr,n2⟩ := hP p hp
    have n3 : p ≠ 3 := fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)
    have n5 : p ≠ 5 := fun h => no5 (h ▸ hp)
    refine ⟨pr,?_⟩
    by_contra! h
    interval_cases p <;> contradiction
  by_cases small : n.factorization 2 ≤ 4
  · exact small_exponent_gap P _ _ ha small he3 hlow E
  have outside : ∀ {c : ℕ}, 5 ≤ c → c ∉ ({3} : Finset ℕ) := by simp; omega
  have bound := product_bound P hlow
    (fun c pr hc => closedP c pr (by omega) (outside hc))
    (fun c pr hc => uniqueP c pr (by omega) (outside hc))
  have hpow : 32 ≤ 2^n.factorization 2 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ n.factorization 2 by omega)
  have hb : 27 ≤ 3^n.factorization 3 := Nat.pow_le_pow_right (by decide : 0 < 3) he3
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.deficit_contradiction
    hpow hb (Finset.prod_pos fun p hp => (hP p hp).1.pos) bound
  simpa only [Nat.add_comm 1 (3^n.factorization 3),pow_succ 2 (n.factorization 2),
    Nat.mul_comm (2^n.factorization 2) 2] using E

end OMA.PrimePath187

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.PrimePath187.product_bound
