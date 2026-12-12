import OMAReductions.R_Erdos963_erdos_963_variants_positive_R2

/-! Dissociated subsets of real numbers.

* positive_threshold gives k dissociated points for 8|A| ≥ 25·2^k
  for positive reals. real_threshold requires 4|A| ≥ 25·2^k without
  any sign condition.
* middle_extension uses a single point in a gap of the signed sums.
* constant_error proves the absolute bound f(n) ≥ floor(log₂ n) - 3.
* positive_constant loses only two in the positive case.
* modular_sharp gives the sharp threshold for positive sets whose
  subset-sum equalities preserve cardinality modulo some q ≥ 3.
* residue_sharp includes any single reduced residue class modulo q ≥ 3.
* prefix_extension proves this by a multiscale packing argument.
* packing_obstruction restricts possible failures of the sharp bound.
* wide_interval proves the conjectured bound on intervals of ratio 64/25.
* short_interval gives one additional generator at ratio 8/5.
* four_interval gives this at ratio 21/5 for q ≥ 4 under the modular hypothesis.
* separated_intervals uses different centers for the two real scales.
  Separation forces balance in the upper group. A short reserved interval
  of valuations then forces balance in the lower group.
* four_log_bound gives an unconditional bound with quadruple-logarithmic
  loss for arbitrary real sets, including 0 and opposite pairs.
* energy_parity bounds additive energy by point and parity multiplicities.
* parity_selection finds dissociated sets by independent random sampling.
* high_rank gives the sharp bound away from rank O(k / log k), even
  without a sign condition. Here k is the desired dissociated size.
* short_rigidity restricts even integer counterexamples. All real labels
  preserving the short relations are determined on O(k / log k) points.
* Only H3 below remains to prove the original positive conjecture.
-/

-- Reduction Erdos963.erdos_963.variants.positive.R2.H2.R1
-- Credit: @wtho704
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44d1acef518f262f14d8b37294c5f4081316a9ed/proofs/Erdos963.erdos_963.parts.i.lean (via LTS Wiki)
-- The integer tree, projection, and minimum valuation arguments adapt the work
-- of @PostRoadDotDev. Here we sharpen the branching threshold, localize the
-- tree simultaneously in the real metric and prove a new bound on total radius.

namespace OMA.R_Erdos963_erdos_963_variants_positive_R2_H2_R1

open Finset

private lemma par {k : ℕ} {a b : ℤ} (ha : (2 : ℤ) ^ k ∣ a) (hb : (2 : ℤ) ^ k ∣ b)
    (ha' : ¬ (2 : ℤ) ^ (k + 1) ∣ a) (hb' : ¬ (2 : ℤ) ^ (k + 1) ∣ b) :
    (2 : ℤ) ^ (k + 1) ∣ a - b := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity)] at ha' hb'
  rw [pow_succ, ← mul_sub]
  exact mul_dvd_mul_left _ (by omega)

private lemma level_dvd {x y : ℝ} {A : Finset ℝ} {g : ℝ → ℤ}
    (hg : Set.InjOn g A) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (k : ℕ) :
    (2 : ℤ)^k ∣ g x - g y ↔ k ≤ padicValInt 2 (g x - g y) := by
  have hn := sub_ne_zero.mpr (show g x ≠ g y from fun h => hne (hg hx hy h))
  have h := padicValInt_dvd_iff (p := 2) k (g x - g y)
  rw [or_iff_right hn] at h
  exact_mod_cast h

private lemma kraft_half {A Y : Finset ℝ} {g : ℝ → ℤ} (k : ℕ) (hY : Y ⊆ A)
    (hg : Set.InjOn g A)
    (hclose : ∀ x ∈ Y, ∀ y ∈ Y, (2:ℤ)^(k+1) ∣ g x-g y)
    (hs : ∃ s ∈ A, ∀ y ∈ Y, padicValInt 2 (g s-g y) = k ∧ s ≠ y) :
    let d (Z : Finset ℝ) (z : ℝ) :=
      ((Z.erase z).image (fun x => padicValInt 2 (g x-g z))).card
    (∑ z ∈ Y, (1/2:ℝ)^d Y z) ≤ 1 →
    (∑ z ∈ Y, (1/2:ℝ)^d A z) ≤ 1/2 := by
  intro d h
  obtain ⟨s,hs,hsy⟩ := hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 1/2) |>.trans_eq (one_mul _))
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  have he : d Y z + 1 ≤ d A z := by
    let v := fun x => padicValInt 2 (g x-g z)
    have hnk : k ∉ (Y.erase z).image v := by
      intro hmem
      obtain ⟨x,hx,he⟩ := mem_image.mp hmem
      obtain ⟨hne,hx⟩ := mem_erase.1 hx
      have hle := (level_dvd hg (hY hx) (hY hz) hne _).1 (hclose x hx z hz)
      exact (Nat.not_succ_le_self k) (hle.trans_eq he)
    have hsub : insert k ((Y.erase z).image v) ⊆ (A.erase z).image v :=
      insert_subset (mem_image.2 ⟨s,mem_erase.2 ⟨(hsy z hz).2,hs⟩,(hsy z hz).1⟩)
        (image_mono v (erase_subset_erase z hY))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnk] at hc
    exact hc
  rw [← pow_succ]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) he

/-- Depth in the binary residue tree satisfies the Kraft inequality. -/
theorem kraft_levels (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A) :
    (∑ z ∈ A, (1/2:ℝ)^((A.erase z).image (fun x => padicValInt 2 (g x-g z))).card) ≤ 1 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.card ≤ 1
    · refine le_trans (sum_le_card_nsmul _ _ (1:ℝ) ?_) ?_
      · intro z hz
        exact pow_le_one₀ (by norm_num) (by norm_num)
      · simpa using hA
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.1 (not_le.1 hA)
    let v := fun x => padicValInt 2 (g x-g a)
    obtain ⟨s,hs,hmin⟩ := exists_min_image (A.erase a) v ⟨b,mem_erase.2 ⟨hab.symm,hb⟩⟩
    obtain ⟨hsa,hs⟩ := mem_erase.1 hs
    let k := v s
    have hdiv (x) (hx : x ∈ A) : (2:ℤ)^k ∣ g x-g a := by
      by_cases hx' : x = a
      · simp [hx']
      exact (level_dvd hg hx ha hx' _).2 (hmin x (mem_erase.2 ⟨hx',hx⟩))
    let p := fun x => (2:ℤ)^(k+1) ∣ g x-g a
    let X := A.filter p
    let Y := A.filter (fun x => ¬p x)
    have hX : X ⊆ A := filter_subset _ _
    have hY : Y ⊆ A := filter_subset _ _
    have haX : a ∈ X := mem_filter.2 ⟨ha,by simp [p]⟩
    have hsY : s ∈ Y := mem_filter.2 ⟨hs,fun h =>
      (Nat.not_succ_le_self k) ((level_dvd hg hs ha hsa _).1 h)⟩
    have hltX : X ⊂ A := ⟨hX,fun h => (mem_filter.1 hsY).2 (mem_filter.1 (h hs)).2⟩
    have hltY : Y ⊂ A := ⟨hY,fun h => (mem_filter.1 (h ha)).2 (mem_filter.1 haX).2⟩
    have hx (x) (h : x ∈ X) (y) (h' : y ∈ X) : (2:ℤ)^(k+1) ∣ g x-g y := by
      simpa using dvd_sub (mem_filter.1 h).2 (mem_filter.1 h').2
    have hy (x) (h : x ∈ Y) (y) (h' : y ∈ Y) : (2:ℤ)^(k+1) ∣ g x-g y := by
      simpa using par (hdiv x (hY h)) (hdiv y (hY h')) (mem_filter.1 h).2 (mem_filter.1 h').2
    have hxy (x) (h : x ∈ X) (y) (h' : y ∈ Y) :
        padicValInt 2 (g x-g y) = k ∧ x ≠ y := by
      have hn : x ≠ y := fun e => (mem_filter.1 h').2 (e ▸ (mem_filter.1 h).2 : p y)
      refine ⟨le_antisymm (Nat.le_of_not_gt ?_) ?_,hn⟩
      · intro ht
        have hh := (level_dvd hg (hX h) (hY h') hn (k+1)).2 ht
        exact (mem_filter.1 h').2 (by unfold p; simpa using dvd_sub (mem_filter.1 h).2 hh)
      · apply (level_dvd hg (hX h) (hY h') hn k).1
        simpa using dvd_sub (hdiv _ (hX h)) (hdiv _ (hY h'))
    have h1 := kraft_half k hX hg hx ⟨s,hs,fun x h => by
      obtain ⟨he,hn⟩ := hxy x h s hsY
      rw [← neg_sub, padicValInt, Int.natAbs_neg]
      exact ⟨he,hn.symm⟩⟩ (ih X hltX (hg.mono (coe_subset.2 hX)))
    have h2 := kraft_half k hY hg hy ⟨a,ha,hxy a haX⟩ (ih Y hltY (hg.mono (coe_subset.2 hY)))
    rw [← sum_filter_add_sum_filter_not A p]
    exact (add_le_add h1 h2).trans (by norm_num)

private lemma deficit_linear (m d r : ℕ) :
    ((m-d:ℕ):ℝ) ≤ r + (2:ℝ)^m * (1/2:ℝ)^(r+1) * (1/2:ℝ)^d := by
  by_cases h : m ≤ d+r
  · exact le_add_of_le_of_nonneg (by exact_mod_cast (show m-d ≤ r by omega)) (by positivity)
  let t := m-(r+1+d)
  have he : m = t+(r+1+d) := by unfold t; omega
  have hf : (2:ℝ)^m * (1/2:ℝ)^(r+1) * (1/2:ℝ)^d = (2:ℝ)^t := by
    rw [he,mul_assoc,← pow_add,pow_add (2:ℝ) t, mul_assoc,← mul_pow]
    norm_num
  rw [hf]
  have ht : t < 2^t := Nat.lt_two_pow_self
  exact_mod_cast (show m-d ≤ r + 2^t by omega)

private lemma total_deficit {A : Finset ℝ} {g : ℝ → ℤ} (hg : Set.InjOn g A) (m r : ℕ) :
    let d (z : ℝ) := ((A.erase z).image (fun x => padicValInt 2 (g x-g z))).card
    (∑ z ∈ A, ((m-d z:ℕ):ℝ)) ≤ r * (A.card:ℝ) + (2:ℝ)^m * (1/2:ℝ)^(r+1) := by
  intro d
  refine (sum_le_sum fun z (_ : z ∈ A) => deficit_linear m (d z) r).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ),← mul_sum]
  exact add_le_add_right (mul_le_of_le_one_right (by positivity) (kraft_levels A hg)) _

private lemma fill_one {A T : Finset ℝ} {v : ℝ → ℕ} {W z : ℝ}
    (hw : ∀ x ∈ A, |x-z| ≤ W)
    (ht : T ⊆ A.erase z) (hi : Set.InjOn v T)
    (hc : T.card < ((A.erase z).image v).card) :
    ∃ U ⊆ A.erase z, U.card = T.card + 1 ∧ Set.InjOn v U ∧
      ∑ x ∈ U, |x - z| ≤ (∑ x ∈ T, |x - z|) + W := by
  classical
  have he : ∃ x ∈ A.erase z, v x ∉ T.image v := by
    by_contra! hn
    have hs : (A.erase z).image v ⊆ T.image v := by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      exact hn x hx
    exact hc.not_ge ((card_le_card hs).trans card_image_le)
  obtain ⟨x, hx, hv⟩ := he
  have hxt : x ∉ T := fun h => hv (mem_image_of_mem _ h)
  refine ⟨insert x T, insert_subset hx ht, card_insert_of_notMem hxt, ?_, ?_⟩
  · rw [coe_insert]
    refine (Set.injOn_insert (by simpa using hxt)).2 ⟨hi, ?_⟩
    rintro ⟨y, hy, heq⟩
    exact hv (mem_image.2 ⟨y, hy, heq⟩)
  · rw [sum_insert hxt, add_comm]
    exact add_le_add_right (hw x (mem_of_mem_erase hx)) _

private lemma fill_to {A T : Finset ℝ} {v : ℝ → ℕ} {W z : ℝ}
    (hw : ∀ x ∈ A, |x-z| ≤ W)
    (ht : T ⊆ A.erase z) (hi : Set.InjOn v T)
    (k : ℕ) (hc : T.card ≤ k) (hk : k ≤ ((A.erase z).image v).card) :
    ∃ U ⊆ A.erase z, U.card = k ∧ Set.InjOn v U ∧
      ∑ x ∈ U, |x - z| ≤ (∑ x ∈ T, |x - z|) + (k-(T.card:ℝ))*W := by
  induction k with
  | zero => exact ⟨T,ht,by omega,hi,by simp [show T.card = 0 by omega]⟩
  | succ k ih =>
    by_cases h : T.card = k+1
    · exact ⟨T,ht,h,hi,by rw [h, sub_self, zero_mul, add_zero]⟩
    obtain ⟨U,hU,hu,hui,hus⟩ := ih (by omega) (by omega)
    obtain ⟨V,hV,hv,hvi,hvs⟩ := fill_one hw hU hui (by omega)
    refine ⟨V,hV,by omega,hvi,?_⟩
    rw [Nat.cast_succ]
    linarith only [hus,hvs]

private lemma child_cost {A B : Finset ℝ} {v : ℝ → ℕ} {b W z f : ℝ}
    {m : ℕ}
    (hb : B ⊆ A) (hw' : ∀ x ∈ B, b ≤ x ∧ x ≤ b + W/2)
    (hz : z ∈ B)
    (h : ∀ T ⊆ A.erase z, T.card ≤ m → Set.InjOn v T →
      f ≤ (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*W)
    (T : Finset ℝ) (ht : T ⊆ B.erase z) (hc : T.card ≤ m) (hi : Set.InjOn v T) :
    f - ((m-((B.erase z).image v).card:ℕ):ℝ) * (W/2) ≤
      (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*(W/2) := by
  let d := ((B.erase z).image v).card
  have hd : T.card ≤ d := by
    rw [← card_image_of_injOn hi]
    exact card_le_card (image_mono v ht)
  obtain ⟨U,hU,hu,hui,hus⟩ := fill_to (W := W/2)
    (fun x hx => abs_le.2 ⟨by linarith [(hw' x hx).1,(hw' z hz).2],
      by linarith [(hw' x hx).2,(hw' z hz).1]⟩) ht hi
    (min m d) (le_min hc hd) (min_le_right _ _)
  have hh := h U (hU.trans (erase_subset_erase z hb)) (hu.trans_le (min_le_left _ _)) hui
  rw [hu] at hh
  have he : ((m-d:ℕ):ℝ) = m - (min m d:ℕ) := by
    rw [show m-d = m-min m d by omega, Nat.cast_sub (min_le_left _ _)]
  change f - ((m-d:ℕ):ℝ) * (W/2) ≤ _
  rw [he]
  linarith only [hus,hh]

/-- A dual bound for the cost of selecting m distinct levels. Missing
levels cost W each. Split the real interval in two and use a different
linear bound for the residual costs at each depth. -/
private lemma dual_radius (m r : ℕ) (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a W : ℝ} (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ a+W) (hp : 0 < W)
    (f : ℝ → ℝ)
    (h : ∀ z ∈ A, ∀ T ⊆ A.erase z, T.card ≤ m →
      Set.InjOn (fun x => padicValInt 2 (g x-g z)) T →
        f z ≤ (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*W) :
    ∑ z ∈ A, f z < (((r:ℝ)+1)*A.card + 2^m*(1/2:ℝ)^r)*W := by
  suffices aux : ∀ j : ℕ, m ≤ r+j → ∑ z ∈ A, f z < (((r:ℝ)+1)*A.card + 2^m*(1/2:ℝ)^r)*W from
    aux m (by omega)
  intro j hj
  induction j generalizing r A a W f with
  | zero =>
    have h0 : ∑ z ∈ A, f z ≤ ∑ _z ∈ A, (m:ℝ)*W := by
      exact sum_le_sum fun z hz => by simpa using h z hz ∅ (empty_subset _) (by simp) (by simp)
    rw [sum_const,nsmul_eq_mul,← mul_assoc] at h0
    apply lt_of_le_of_lt h0
    apply mul_lt_mul_of_pos_right _ hp
    have hm : (m:ℝ) ≤ r+1 := by exact_mod_cast (show m ≤ r+1 by omega)
    rw [mul_comm (A.card:ℝ)]
    exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
  | succ j ih =>
    have hb (B : Finset ℝ) (hBA : B ⊆ A) (b : ℝ)
        (hB : ∀ x ∈ B, b ≤ x ∧ x ≤ b + W/2) :
        ∑ z ∈ B, f z < (((r:ℝ)+1)*B.card + 2^m*(1/2:ℝ)^(r+1))*W := by
      let d (z : ℝ) := ((B.erase z).image (fun x => padicValInt 2 (g x-g z))).card
      have hi := ih (r+1) B (hg.mono (coe_subset.2 hBA)) hB (half_pos hp)
        (fun z => f z - ((m-d z:ℕ):ℝ)*(W/2))
        (fun z hz => child_cost hBA hB hz (h z (hBA hz))) (by omega)
      rw [sum_sub_distrib, ← sum_mul, Nat.cast_succ] at hi
      have hd := mul_le_mul_of_nonneg_right (total_deficit (hg.mono (coe_subset.2 hBA)) m r)
        (half_pos hp).le
      unfold d at hi
      linarith only [hi,hd]
    let p := fun x : ℝ => x ≤ a+W/2
    have hl := hb _ (filter_subset p A) a fun x hx =>
      ⟨(hw x (mem_filter.1 hx).1).1,(mem_filter.1 hx).2⟩
    have hr := hb _ (filter_subset (fun x => ¬p x) A) (a+W/2) fun x hx =>
      ⟨(not_le.1 (mem_filter.1 hx).2).le,by linarith [(hw x (mem_filter.1 hx).1).2]⟩
    rw [← sum_filter_add_sum_filter_not A p f,← card_filter_add_card_filter_not p, Nat.cast_add]
    rw [pow_succ] at hl hr
    linarith only [hl,hr]

private lemma dual_twice (m : ℕ) (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a W : ℝ} (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ a+W) (hp : 0 < W)
    (f : ℝ → ℝ)
    (h : ∀ z ∈ A, ∀ T ⊆ A.erase z, T.card ≤ m →
      Set.InjOn (fun x => padicValInt 2 (g x-g z)) T →
        f z ≤ (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*W) :
    ∑ z ∈ A, f z < (A.card/2 + (3:ℝ)/2*2^m)*W := by
  have hb (B : Finset ℝ) (hBA : B ⊆ A) (b : ℝ)
      (hB : ∀ x ∈ B, b ≤ x ∧ x ≤ b + W/2) :
      ∑ z ∈ B, f z < (B.card / 2 + (3:ℝ)/4*2^m)*W := by
    let d (z : ℝ) := ((B.erase z).image (fun x => padicValInt 2 (g x-g z))).card
    have hi := dual_radius m 0 B (hg.mono (coe_subset.2 hBA)) hB (half_pos hp)
      (fun z => f z - ((m-d z:ℕ):ℝ)*(W/2))
      (fun z hz => child_cost hBA hB hz (h z (hBA hz)))
    rw [sum_sub_distrib, ← sum_mul, Nat.cast_zero, pow_zero] at hi
    have hd := mul_le_mul_of_nonneg_right (total_deficit (hg.mono (coe_subset.2 hBA)) m 0)
      (half_pos hp).le
    simp only [Nat.cast_zero,zero_mul,zero_add,pow_one] at hd
    unfold d at hi
    linarith only [hi,hd]
  let p := fun x : ℝ => x ≤ a+W/2
  have hl := hb _ (filter_subset p A) a fun x hx =>
    ⟨(hw x (mem_filter.1 hx).1).1,(mem_filter.1 hx).2⟩
  have hr := hb _ (filter_subset (fun x => ¬p x) A) (a+W/2) fun x hx =>
    ⟨(not_le.1 (mem_filter.1 hx).2).le,by linarith [(hw x (mem_filter.1 hx).1).2]⟩
  rw [← sum_filter_add_sum_filter_not A p f,← card_filter_add_card_filter_not p, Nat.cast_add]
  linarith only [hl,hr]

/-- With q = 2^m, two explicit total-radius bounds are
    (n + q/2)/(n - q/2) and (n/2 + q)/(n - q/2), in units of the width. -/
theorem radius_tradeoff (m : ℕ) (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a W : ℝ} (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ a+W) (hp : 0 < W)
    (c : ℝ) (hc : 1 ≤ c)
    (h : min (A.card + (2:ℝ)^m) (A.card/2 + (3:ℝ)/2*2^m) ≤
      c*A.card - (c-1)*2^m/2) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < c*W := by
  classical
  let v := fun z x : ℝ => padicValInt 2 (g x-g z)
  let d := fun z => ((A.erase z).image (v z)).card
  let f := fun z => c*W - ((m-d z:ℕ):ℝ)*((c-1)*W)
  by_contra! hn
  have hcost : ∀ z ∈ A, ∀ T ⊆ A.erase z, T.card ≤ m →
      Set.InjOn (v z) T → f z ≤ (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*W := by
    intro z hz T ht htm hi
    have hle : f z ≤ c*W := sub_le_self _ (mul_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.2 hc) hp.le))
    by_cases hd : m ≤ d z
    · obtain ⟨U,hU,hu,hui,hus⟩ := fill_to (W := W)
        (fun x hx => abs_le.2 ⟨by linarith [(hw x hx).1,(hw z hz).2],
          by linarith [(hw x hx).2,(hw z hz).1]⟩) ht hi m htm hd
      exact hle.trans ((hn z hz U hU hu hui).trans hus)
    have htd : T.card ≤ d z := by
      rw [← card_image_of_injOn hi]
      exact card_le_card (image_mono _ ht)
    have h1 : (1:ℝ) ≤ ((m-d z:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m-d z by omega)
    have h2 : (1:ℝ) ≤ m - (T.card:ℝ) := by
      rw [le_sub_iff_add_le]; exact_mod_cast (show 1+T.card ≤ m by omega)
    have hf : f z ≤ W := by
      unfold f
      linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.2 hc) hp.le)]
    exact hf.trans (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => abs_nonneg _)
      (le_mul_of_one_le_left hp.le h2))
  have hl := dual_radius m 0 A hg hw hp f hcost
  simp only [Nat.cast_zero,zero_add,pow_zero,one_mul,mul_one] at hl
  have hr := dual_twice m A hg hw hp f hcost
  have hb : (∑ z ∈ A, f z) < (c*A.card - (c-1)*2^m/2)*W := by
    rcases min_le_iff.1 h with hl' | hr'
    · exact hl.trans_le (mul_le_mul_of_nonneg_right hl' hp.le)
    · exact hr.trans_le (mul_le_mul_of_nonneg_right hr' hp.le)
  have hd := mul_le_mul_of_nonneg_right (total_deficit hg m 0) (mul_nonneg (sub_nonneg.2 hc) hp.le)
  simp only [Nat.cast_zero,zero_mul,zero_add,pow_one] at hd
  unfold f d v at hb
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at hb
  linarith only [hb,hd]

theorem radius_three (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a W : ℝ} (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ a + W) (hp : 0 < W)
    (m : ℕ) (h : 2 ^ m ≤ A.card) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < 3 * W := by
  apply radius_tradeoff m A hg hw hp 3 (by norm_num)
  exact min_le_iff.2 (Or.inl (by linarith only [show (2:ℝ)^m ≤ A.card by exact_mod_cast h]))

theorem radius_double (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a W : ℝ} (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ a + W) (hp : 0 < W)
    (m : ℕ) (h : 2 ^ (m+1) ≤ A.card) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < 4/3 * W := by
  apply radius_tradeoff m A hg hw hp (4/3) (by norm_num)
  rw [pow_succ] at h
  exact min_le_iff.2 (Or.inr (by linarith only [show (2:ℝ)^m*2 ≤ A.card by exact_mod_cast h]))

-- A discrete upper bound for the cost of passing from a block to its parent.
private lemma tangent_price {k u s : ℕ} (h0 : u ≤ k*2^s)
    (h1 : s = 0 ∨ k * 2^s ≤ 2*u) (d : ℕ) :
    d*u ≤ (s*u - k*2^s) + k*2^d := by
  have hbase : s*u ≤ (s*u - k*2^s) + k*2^s := by omega
  rcases le_total s d with h | h
  · induction d, h using Nat.le_induction with
    | base => exact hbase
    | succ d hd ih =>
      have hge := h0.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0 < 2) hd))
      rw [Nat.succ_mul, pow_succ, ← mul_assoc]
      omega
  · induction h using Nat.decreasingInduction with
    | self => exact hbase
    | of_succ d hd ih =>
      have hle := Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ s from hd))
      rw [Nat.succ_mul, pow_succ, ← mul_assoc] at ih
      rw [pow_succ, ← mul_assoc] at hle
      omega

private lemma num_sum {n : ℕ} (f : ℕ → ℕ) :
    (∑ j ∈ range n, f j) = ((List.range n).map f).sum := by
  rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]

private lemma num_all {n : ℕ} (f : ℕ → Prop) [DecidablePred f] :
    (∀ i < n, f i) ↔ ((List.range n).all fun i => decide (f i)) = true := by
  simp [List.all_eq_true]

-- Costs in this integer certificate use a target of 2^20 per center.
-- A block with 2^l tiles and index i uses position 64/2^l+i in K.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private lemma weighted_certificate :
    let R := fun (l j : ℕ) => max (j % 2^l + 1) (2^l - j % 2^l)
    ∃ (k : ℕ → ℕ → ℕ) (r v : ℕ → ℕ) (p e : ℕ → ℕ → ℕ),
      (∀ j < 64, r j ≤ 12 ∧ 0 < v j ∧ p 0 j = v j ∧
        1048576 ≤ 2*(∑ l ∈ range 7, k l (j/2^l)) ∧
        3*(1048576 + (r j + 1)*v j + ∑ l ∈ range 6, e l j) ≤ (320+3*j)*v j) ∧
      (∀ l < 6, ∀ j < 64, p l j ≤ p (l+1) j ∧ R (l+1) j * v j ≤ p (l+1) j ∧
        ∀ d : ℕ, d*(p (l+1) j - p l j) ≤ e l j + k l (j/2^l)*2^d) ∧
      (∑ j ∈ range 64, v j*2^(12-r j)) +
        4096*(∑ l ∈ range 7, ∑ i ∈ range (64/2^l), k l i) ≤ 1048576*4096 := by
  intro R
  let K : List ℕ := [
      0,279693,195912,213901,97956,40605,28550,26738,24489,7943,7392,10152,12462,1895,3647,6182,
      12245,2866,2651,2227,3696,721,812,5076,6231,446,394,948,456,452,418,1672,
      4592,766,815,813,786,413,471,824,1848,150,134,287,271,363,365,1269,
      3116,237,223,112,180,37,34,421,228,27,39,120,162,105,126,836,
      1531,383,383,383,383,114,98,204,393,103,47,112,118,124,122,279,
      462,116,58,62,38,19,30,91,94,102,64,91,92,87,159,635,
      851,147,107,61,56,31,29,31,50,10,5,19,17,16,27,119,
      72,24,14,14,7,5,7,53,53,27,27,53,53,53,105,418]
  let T : List ℕ := [
      3,4,5,5,5,6,6,6,5,7,8,7,6,8,7,6,
      4,7,8,8,9,10,10,8,8,9,9,7,8,7,7,5,
      4,7,8,9,8,10,10,10,9,12,12,10,10,10,10,7,
      7,10,10,10,11,12,11,8,8,9,9,8,8,7,7,5]
  let P : List (List ℕ) := [
      [12240,24480,48960,97920,195840,391680,783360],
      [12156,24312,36468,85092,182340,376836,765828],
      [12240,24480,36720,73440,171360,367200,758880],
      [12240,24480,48960,97920,159120,354960,746640],
      [12240,24480,48960,61200,146880,342720,734400],
      [12240,24480,36720,73440,134640,330480,722160],
      [12468,24936,37913,87276,136189,331841,723144],
      [12990,25980,51960,103920,152882,348732,740430],
      [12573,25146,50292,100584,116466,312340,704088],
      [12930,25860,38790,90510,129300,323250,711150],
      [13659,27318,40977,83363,150249,346028,737586],
      [14328,28656,57312,99706,171936,367752,759384],
      [14844,29688,59376,76919,192972,385944,771888],
      [15873,31746,47619,95238,222222,417989,809523],
      [16782,33564,59897,124731,251730,447520,839100],
      [17799,35598,71196,142392,284784,480573,872151],
      [14592,29184,58368,116736,233472,313635,700416],
      [14592,29184,58368,116736,218880,299043,685824],
      [14775,29550,44325,88650,206850,288019,679650],
      [15438,30876,61752,119995,200694,308760,694710],
      [17019,34038,68076,86087,204228,357399,748836],
      [18627,37254,55881,111762,204897,409794,800961],
      [20574,41148,61722,144018,205740,473202,864108],
      [23013,46026,92052,184104,227977,552312,943533],
      [23847,47694,95388,190776,271856,596175,953880],
      [27372,54744,89001,191604,273720,711672,1067508],
      [31995,63990,95985,191970,351945,863865,1215810],
      [22854,45708,91416,114270,274248,639912,845598],
      [23178,46356,92712,140076,301314,672162,834408],
      [21816,43632,65448,145440,305424,654480,763560],
      [20283,40566,60849,141981,304245,628773,689622],
      [20283,40566,81132,162264,324528,649056,669339],
      [24879,49758,99516,199032,398064,796128,821007],
      [26766,53532,103240,202657,401490,829746,910044],
      [27111,54222,81333,180740,379554,813330,948885],
      [30120,60240,120480,219794,418422,873480,1084320],
      [28092,56184,112368,140460,337104,786576,1039404],
      [30777,61554,117736,184662,381051,830979,1169526],
      [29163,58326,90724,204141,304097,758238,1137357],
      [28422,56844,113688,227376,326727,710550,1136880],
      [25086,50172,100344,200688,225774,602064,1028526],
      [22329,44658,67491,156303,223290,513567,937818],
      [20238,40476,60714,121428,222618,445236,870234],
      [18324,36648,73296,98087,219888,384804,806256],
      [16905,33810,67620,100007,219765,338100,760725],
      [15738,31476,47214,107419,220332,299022,723948],
      [15132,30264,57169,105924,226980,284000,711204],
      [15144,30288,60576,121152,242304,299369,726912],
      [14577,29154,58308,116616,233232,286681,714273],
      [13740,27480,56625,96180,206100,259533,687000],
      [13266,26532,39798,79596,185724,252054,676566],
      [13326,26652,53304,67841,173238,266520,692952],
      [13341,26682,53364,67793,160092,280161,707073],
      [13281,26562,39843,79686,146091,292182,717174],
      [13332,26664,39996,93324,133320,306636,733260],
      [13356,26712,53424,106848,135988,320544,747936],
      [13356,26712,53424,106848,156250,333900,761292],
      [13239,26478,39717,92673,141642,344214,767862],
      [13188,26376,39564,79128,145068,356076,778092],
      [13200,26400,52800,66000,158400,369600,792000],
      [13353,26706,53412,80118,173589,387237,814533],
      [13302,26604,39906,87824,186228,399060,824724],
      [13359,26718,53436,93513,200385,414129,841617],
      [13359,26718,53436,106872,213744,427488,854976]]
  let k := fun (l i : ℕ) => K.getD (64/2^l+i) 0
  let r := fun (j : ℕ) => T.getD j 0
  let p := fun (l j : ℕ) => (P.getD j []).getD l 0
  let v := fun (j : ℕ) => p 0 j
  let u := fun (l j : ℕ) => p (l+1) j - p l j
  let t := fun (l j : ℕ) => if u l j < k l (j/2^l) then 0
    else Nat.log2 (u l j / k l (j/2^l)) + 1
  let e := fun (l j : ℕ) => t l j * u l j - k l (j/2^l) * 2^(t l j)
  refine ⟨k,r,v,p,e,?_,?_,?_⟩
  · simp_rw [num_sum]
    rw [num_all]
    decide +kernel +revert
  · have h : ∀ l < 6, ∀ j < 64,
        p l j ≤ p (l+1) j ∧ R (l+1) j * v j ≤ p (l+1) j ∧
        u l j ≤ k l (j/2^l)*2^(t l j) ∧
        (t l j = 0 ∨ k l (j/2^l)*2^(t l j) ≤ 2*u l j) := by
      simp_rw [num_all]
      decide +kernel +revert
    intro l hl j hj
    obtain ⟨hp,hr,h0,h1⟩ := h l hl j hj
    exact ⟨hp,hr,tangent_price h0 h1⟩
  · simp_rw [num_sum]
    decide +kernel +revert

-- The second certificate has left endpoint 20 and slope 4 in tile units.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private lemma four_certificate :
    let R := fun (l j : ℕ) => max (j % 2^l + 1) (2^l - j % 2^l)
    ∃ (k : ℕ → ℕ → ℕ) (r v : ℕ → ℕ) (p e : ℕ → ℕ → ℕ),
      (∀ j < 64, r j ≤ 12 ∧ 0 < v j ∧ p 0 j = v j ∧
        1048576 ≤ 2*(∑ l ∈ range 7, k l (j/2^l)) ∧
        (1048576 + (r j + 1)*v j + ∑ l ∈ range 6, e l j) ≤ (80+4*j)*v j) ∧
      (∀ l < 6, ∀ j < 64, p l j ≤ p (l+1) j ∧ R (l+1) j * v j ≤ p (l+1) j ∧
        ∀ d : ℕ, d*(p (l+1) j - p l j) ≤ e l j + k l (j/2^l)*2^d) ∧
      (∑ j ∈ range 64, v j*2^(12-r j)) +
        4096*(∑ l ∈ range 7, ∑ i ∈ range (64/2^l), k l i) ≤ 1048576*4096 := by
  intro R
  let K : List ℕ := [
      0,296235,218062,224411,109031,8671,5722,5715,54516,3338,3543,2829,2861,15,26,26,
      27258,1856,1740,981,1772,244,451,1415,1431,6,5,8,4,1,1,7,
      13629,897,868,483,870,237,263,310,508,32,38,96,113,153,118,354,
      716,7,4,1,2,1,1,4,2,1,1,1,1,1,1,4,
      4246,866,434,311,390,119,117,122,218,57,46,63,66,36,39,78,
      222,15,8,9,19,11,15,48,57,29,29,52,45,49,45,177,
      358,12,4,1,2,1,1,1,1,1,1,1,1,1,1,2,
      1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]
  let T : List ℕ := [
      1,4,4,5,5,6,6,7,5,8,8,8,7,8,8,8,
      6,10,11,11,11,12,11,9,10,10,11,9,9,9,8,7,
      6,11,12,12,12,12,12,12,12,12,12,12,12,12,12,12,
      12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12]
  let P : List (List ℕ) := [
      [13574,27148,54296,108592,217184,434368,868736],
      [13797,27594,54743,109041,217637,434828,869211],
      [13789,27578,41367,95604,204077,421024,854918],
      [14286,28572,57144,111431,220004,437152,871446],
      [13817,27634,55268,69085,177647,394771,829020],
      [14336,28672,43008,86016,194560,411648,845824],
      [14751,29502,44719,103257,210729,425672,855558],
      [15498,30996,61992,123984,232470,449442,883386],
      [13798,27596,55192,110384,124182,340351,772688],
      [14469,28938,45870,101283,144690,361725,795795],
      [15132,30264,45396,90792,166452,383344,817128],
      [15869,31738,63476,118849,190428,407304,841057],
      [16522,33044,66088,96995,214786,429572,859144],
      [17563,35126,52689,105378,245882,462492,895713],
      [18568,37136,56829,129976,278520,495147,928400],
      [19689,39378,78756,157512,315024,531603,964761],
      [14098,28196,56392,112784,225568,242819,676704],
      [14813,29626,47859,103691,222195,266634,696211],
      [15910,31820,47730,103561,222740,302290,731860],
      [17258,34516,69032,112203,224354,345160,776610],
      [18948,37896,75792,94740,227376,397908,833712],
      [20532,41064,61596,123192,235271,451704,882876],
      [22647,45294,93492,158529,247149,520881,951174],
      [24162,48324,96648,193296,305439,579888,990642],
      [28371,56742,113484,226968,405300,709275,1134840],
      [28371,56742,85113,198597,287763,737646,1106469],
      [34519,69038,103557,207114,385451,932013,1311722],
      [25838,51676,103352,131723,310056,723464,956006],
      [29723,59446,118892,208061,386399,861967,1070028],
      [24318,48636,72954,162120,340452,729540,851130],
      [22292,44584,66876,156044,334380,691052,757928],
      [22292,44584,89168,178336,356672,713344,735636],
      [22597,45194,90388,180776,361552,723104,745701],
      [23320,46640,91725,181896,362237,722920,792880],
      [23378,46756,70134,160306,340651,701340,818230],
      [25248,50496,100992,191163,371506,732192,908928],
      [23523,47046,94092,117615,297958,658644,870351],
      [25763,51526,100532,154578,334919,695601,978994],
      [28475,56950,85425,199325,379667,740350,1110525],
      [29473,58946,117892,235784,416131,736825,1178920],
      [26005,52010,104020,208040,234045,624120,1066205],
      [23268,46536,97351,162876,232680,535164,977256],
      [21052,42104,63156,126312,231572,463144,905236],
      [19221,38442,76884,109646,230652,403641,845724],
      [17684,35368,70736,115802,229892,353680,795780],
      [16374,32748,49122,106167,229236,311106,753204],
      [15244,30488,59009,114576,228660,274392,716468],
      [14261,28522,57044,114088,228176,242437,684528],
      [13815,27630,55260,110520,221040,234855,676935],
      [12993,25986,39802,90951,194895,233874,649650],
      [12311,24622,36933,73866,172354,233909,627861],
      [11681,23362,46724,58405,151853,233620,607412],
      [11931,47724,47724,59655,143172,250551,632343],
      [12123,36369,36369,72738,133353,266706,654642],
      [12555,37665,37665,87885,125550,288765,690525],
      [13815,27630,55260,110520,124335,331560,773640],
      [13815,27630,55260,110520,124335,345375,787455],
      [13240,26480,78094,92680,132400,344240,767920],
      [13270,39810,39810,79620,145970,358290,782930],
      [13625,27250,54500,68125,163500,381500,817500],
      [13281,26562,53124,69146,172653,385149,810141],
      [13815,27630,41445,82890,193410,414450,856530],
      [13815,27630,55260,96705,207225,428265,870345],
      [13815,27630,55260,110520,221040,442080,884160]]
  let k := fun (l i : ℕ) => K.getD (64/2^l+i) 0
  let r := fun (j : ℕ) => T.getD j 0
  let p := fun (l j : ℕ) => (P.getD j []).getD l 0
  let v := fun (j : ℕ) => p 0 j
  let u := fun (l j : ℕ) => p (l+1) j - p l j
  let t := fun (l j : ℕ) => if u l j < k l (j/2^l) then 0
    else Nat.log2 (u l j / k l (j/2^l)) + 1
  let e := fun (l j : ℕ) => t l j * u l j - k l (j/2^l) * 2^(t l j)
  refine ⟨k,r,v,p,e,?_,?_,?_⟩
  · simp_rw [num_sum]
    rw [num_all]
    decide +kernel +revert
  · have h : ∀ l < 6, ∀ j < 64,
        p l j ≤ p (l+1) j ∧ R (l+1) j * v j ≤ p (l+1) j ∧
        u l j ≤ k l (j/2^l)*2^(t l j) ∧
        (t l j = 0 ∨ k l (j/2^l)*2^(t l j) ≤ 2*u l j) := by
      simp_rw [num_all]
      decide +kernel +revert
    intro l hl j hj
    obtain ⟨hp,hr,h0,h1⟩ := h l hl j hj
    exact ⟨hp,hr,tangent_price h0 h1⟩
  · simp_rw [num_sum]
    decide +kernel +revert

private lemma label_tiles {β : ℝ} {A : Finset ℝ} {w : ℝ} (hw : 0 < w)
    (ht : ∀ x ∈ A, (β)*w ≤ x ∧ x ≤ (β+64)*w) :
    ∃ J : ℝ → ℕ, ∀ x ∈ A, J x < 64 ∧
        (β+(J x:ℝ))*w ≤ x ∧ x ≤ (β+(J x:ℝ)+1)*w := by
  refine ⟨fun x => min 63 ⌊x / w - β⌋₊,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := ht x hx
  have hn : 0 ≤ x / w - β := sub_nonneg.mpr ((le_div_iff₀ hw).mpr hl)
  dsimp only
  refine ⟨by omega,(le_div_iff₀ hw).mp ?_,(div_le_iff₀ hw).mp ?_⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr (min_le_right 63 ⌊x / w - β⌋₊)
    linarith only [h, Nat.floor_le hn]
  · rcases le_total 63 ⌊x/w-β⌋₊ with h | h
    · rw [min_eq_left h]
      push_cast
      linarith only [(div_le_iff₀ hw).mpr hu]
    · rw [min_eq_right h]
      linarith only [Nat.lt_floor_add_one (x/w-β)]

private lemma tile_radius {β : ℝ} {A : Finset ℝ} {w : ℝ} (hw : 0 < w)
    {J : ℝ → ℕ} (ht : ∀ x ∈ A, J x < 64 ∧ (β+(J x:ℝ))*w ≤ x ∧ x ≤ (β+(J x:ℝ)+1)*w)
    (l : ℕ) {z x : ℝ} (hz : z ∈ A) (hx : x ∈ A) (he : J x / 2^l = J z / 2^l) :
    |x-z| ≤ (max (J z % 2^l + 1) (2^l - J z % 2^l) : ℕ)*w := by
  let R := max (J z % 2^l + 1) (2^l - J z % 2^l)
  have hm := Nat.mod_add_div (J x) (2^l)
  rw [he] at hm
  have hn := Nat.mod_add_div (J z) (2^l)
  have hu := Nat.mod_lt (J x) (by positivity : 0 < 2^l)
  have h1 : (J x:ℝ) + 1 ≤ J z + (R:ℝ) := by
    exact_mod_cast (show J x+1 ≤ J z+R by unfold R; omega)
  have h2 : (J z:ℝ) + 1 ≤ J x + (R:ℝ) := by
    exact_mod_cast (show J z+1 ≤ J x+R by unfold R; omega)
  obtain ⟨_,hzl,hzu⟩ := ht z hz
  obtain ⟨_,hxl,hxu⟩ := ht x hx
  change |x-z| ≤ (R:ℝ)*w
  exact abs_le.2 ⟨by linarith only [hxl,hzu,mul_le_mul_of_nonneg_right h2 hw.le],
    by linarith only [hzl,hxu,mul_le_mul_of_nonneg_right h1 hw.le]⟩

private lemma grid_extension {v : ℝ → ℕ} {w b z : ℝ} (m : ℕ)
    (B : ℕ → Finset ℝ) (p : ℕ → ℕ)
    (hsub : ∀ l < 6, B l ⊆ B (l+1)) (hmono : ∀ l < 6, p l ≤ p (l+1))
    (hp : (p 0:ℝ)*w = b) (hrad : ∀ l ≤ 6, ∀ x ∈ B l, |x-z| ≤ (p l:ℝ)*w)
    (T : Finset ℝ) (ht : T ⊆ (B 0).erase z) (hc : T.card ≤ m) (hi : Set.InjOn v T) :
    let d (l : ℕ) := (((B l).erase z).image v).card
    ∃ U ⊆ (B 6).erase z, U.card = min m (d 6) ∧ Set.InjOn v U ∧
      (∑ x ∈ U, |x-z|) + (m-(U.card:ℝ))*((p 6:ℝ)*w) ≤
      (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*b +
        (∑ l ∈ range 6, ((m-d l:ℕ):ℝ) * ((p (l+1)-p l:ℕ):ℝ))*w := by
  intro d
  suffices aux : ∀ n ≤ 6, ∃ U ⊆ (B n).erase z, U.card = min m (d n) ∧ Set.InjOn v U ∧
      (∑ x ∈ U, |x-z|) + (m-(U.card:ℝ))*((p n:ℝ)*w) ≤
      (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*b +
        (∑ l ∈ range n, ((m-d l:ℕ):ℝ) * ((p (l+1)-p l:ℕ):ℝ))*w from aux 6 le_rfl
  intro n hn
  induction n with
  | zero =>
    have hd : T.card ≤ d 0 := by
      rw [← card_image_of_injOn hi]; exact card_le_card (image_mono _ ht)
    obtain ⟨U,hU,hu,hui,hus⟩ := fill_to (hrad 0 (by decide)) ht hi (min m (d 0))
      (le_min hc hd) (min_le_right _ _)
    refine ⟨U,hU,hu,hui,?_⟩
    rw [← hu,hp] at hus
    rw [hp,sum_range_zero]
    linarith only [hus]
  | succ n ih =>
    obtain ⟨U,hU,hu,hui,hus⟩ := ih (by omega)
    have hn' : n < 6 := by omega
    have hd : d n ≤ d (n+1) :=
      card_le_card (image_mono _ (erase_subset_erase z (hsub n hn')))
    have hU' := hU.trans (erase_subset_erase z (hsub n hn'))
    obtain ⟨V,hV,hv,hvi,hvs⟩ := fill_to (hrad (n+1) hn) hU' hui (min m (d (n+1)))
      (by omega) (min_le_right _ _)
    refine ⟨V,hV,hv,hvi,?_⟩
    have he : ((m-d n:ℕ):ℝ) = m - (U.card:ℝ) := by
      rw [show m-d n = m-U.card by omega,Nat.cast_sub (show U.card ≤ m by omega)]
    rw [sum_range_succ,he,Nat.cast_sub (hmono _ hn')]
    rw [← hv] at hvs
    linarith only [hus,hvs]

private lemma price_real {u k e : ℕ} (h : ∀ d : ℕ, d*u ≤ e + k*2^d)
    (m b : ℕ) :
    ((m-b:ℕ):ℝ) * u ≤ (e:ℝ) + (2:ℝ)^m*((k:ℝ)*(1/2:ℝ)^b) := by
  by_cases hm : b ≤ m
  · have hh : ((m-b:ℕ):ℝ)*(u:ℝ) ≤ e + k*(2:ℝ)^(m-b) := by
      exact_mod_cast h (m-b)
    have he : (2:ℝ)^m * (1/2:ℝ)^b = (2:ℝ)^(m-b) := by
      rw [one_div, inv_pow, pow_sub₀ _ (by norm_num) hm]
    rw [← he] at hh
    linarith only [hh]
  · rw [Nat.sub_eq_zero_of_le (not_le.1 hm).le,Nat.cast_zero,zero_mul]
    positivity


private lemma price_path {X : ℝ} (m r v : ℕ) (p d e k : ℕ → ℕ)
    (hh : 1048576 + ((r:ℝ)+1)*v + ∑ l ∈ range 6, (e l:ℝ) ≤ X*v)
    (hs : ∀ l < 6, ∀ b : ℕ, b*(p (l+1)-p l) ≤ e l+k l*2^b) :
    (1048576 + ((r:ℝ)+1)*v) - (2:ℝ)^m * (∑ l ∈ range 7, (k l:ℝ)*(1/2:ℝ)^(d l)) +
      (∑ l ∈ range 6, ((m-d l:ℕ):ℝ) * ((p (l+1)-p l:ℕ):ℝ)) ≤ X*v := by
  have ht := sum_le_sum (fun l (hl : l ∈ range 6) =>
    price_real (hs l (mem_range.1 hl)) m (d l))
  rw [sum_add_distrib,← mul_sum] at ht
  rw [show 7 = 6+1 by rfl, sum_range_succ]
  have hx : 0 ≤ (2:ℝ)^m*((k 6:ℝ)*(1/2:ℝ)^(d 6)) := by positivity
  linarith only [hh,ht,hx]

private lemma grid_range {J : ℝ → ℕ} {A : Finset ℝ} (hJ : ∀ x ∈ A, J x < 64)
    {l : ℕ} (hl : l ≤ 6) (x : ℝ) (hx : x ∈ A) :
    J x/2^l ∈ range (64/2^l) := by
  have h64 : 2^l ∣ 64 := pow_dvd_pow 2 hl
  rw [mem_range,Nat.div_lt_iff_lt_mul (by positivity),Nat.div_mul_cancel h64]
  exact hJ x hx

private lemma grid_lower {β C : ℝ} (hC : 0 ≤ C) {A G : Finset ℝ} {w : ℝ} (hw : 0 < w)
    {J : ℝ → ℕ} (ht : ∀ x ∈ A, J x < 64 ∧ (β+(J x:ℝ))*w ≤ x ∧ x ≤ (β+(J x:ℝ)+1)*w)
    (g : ℝ → ℤ) (m : ℕ) (hG : G ⊆ A)
    (hd : ∀ z ∈ G, m ≤ ((A.erase z).image (fun x => padicValInt 2 (g x-g z))).card)
    (hn : ∀ z ∈ A, ∀ U ⊆ A.erase z, U.card = m →
      Set.InjOn (fun x => padicValInt 2 (g x-g z)) U → C*z ≤ ∑ x ∈ U, |x-z|)
    (k : ℕ → ℕ → ℕ) (r v : ℕ → ℕ) (p e : ℕ → ℕ → ℕ)
    (hr : ∀ j < 64, 0 < v j ∧ p 0 j = v j ∧
        1048576 + ((r j:ℝ)+1)*v j + ∑ l ∈ range 6, (e l j:ℝ) ≤ C*(β+(j:ℝ))*v j)
    (hk : let R := fun (l j : ℕ) => max (j % 2^l + 1) (2^l - j % 2^l)
      ∀ l < 6, ∀ j < 64, p l j ≤ p (l+1) j ∧ R (l+1) j * v j ≤ p (l+1) j ∧
        ∀ d : ℕ, d*(p (l+1) j - p l j) ≤ e l j + k l (j/2^l)*2^d) :
    let B (l : ℕ) (z : ℝ) := A.filter (fun x => J x/2^l = J z/2^l)
    let D (l : ℕ) (z : ℝ) := (((B l z).erase z).image
      (fun x => padicValInt 2 (g x-g z))).card
    let F (z : ℝ) := (∑ l ∈ range 7, (k l (J z / 2^l):ℝ)*(1/2:ℝ)^(D l z))
    ∀ j : ℕ, ∀ z ∈ G.filter (fun x => J x = j),
      ∀ T ⊆ (G.filter (fun x => J x = j)).erase z, T.card ≤ m →
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T →
        ((1048576+((r j:ℝ)+1)*v j) - (2:ℝ)^m*F z)*(w/(v j:ℝ)) ≤
          (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*w := by
  intro B D F j z hz T hT hc hi
  obtain ⟨hzG,hj⟩ := mem_filter.1 hz
  subst j
  have hzA := hG hzG
  have hlt := (ht z hzA).1
  have hsub (l : ℕ) (_ : l < 6) : B l z ⊆ B (l+1) z := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hx,by rw [pow_succ,← Nat.div_div_eq_div_mul,he,Nat.div_div_eq_div_mul]⟩
  have ht0 : T ⊆ (B 0 z).erase z := by
    apply hT.trans
    apply erase_subset_erase
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hG hx,by rw [he]⟩
  have h6 : B 6 z = A := by
    exact filter_true_of_mem (fun x hx => by
      change J x / 64 = J z / 64; rw [Nat.div_eq_of_lt (ht x hx).1, Nat.div_eq_of_lt hlt])
  have hv : (0:ℝ) < v (J z) := by exact_mod_cast (hr (J z) hlt).1
  have hv0 := (hr (J z) hlt).2.1
  have hdiv : (v (J z):ℝ) * (w / (v (J z):ℝ)) = w := mul_div_cancel₀ _ hv.ne'
  have hrad (l : ℕ) (hl : l ≤ 6) (x) (hx : x ∈ B l z) :
      |x-z| ≤ (p l (J z):ℝ)*(w/(v (J z):ℝ)) := by
    let R := max (J z % 2^l + 1) (2^l - J z % 2^l)
    have he : R * v (J z) ≤ p l (J z) := by
      cases l with
      | zero => simp [R,hv0,Nat.mod_one]
      | succ l => exact (hk l (by omega) (J z) hlt).2.1
    have he' : (R:ℝ) * v (J z) ≤ (p l (J z):ℝ) := by exact_mod_cast he
    have hhh := mul_le_mul_of_nonneg_right he' (div_pos hw hv).le
    rw [mul_assoc,hdiv] at hhh
    exact (tile_radius hw ht l hzA (mem_filter.1 hx).1 (mem_filter.1 hx).2).trans hhh
  obtain ⟨U,hU,hu,hui,hus⟩ := grid_extension (b := w) m (fun l => B l z) (fun l => p l (J z)) hsub
    (fun l hl => (hk l hl (J z) hlt).1) (by rw [hv0,hdiv]) hrad T ht0 hc hi
  change U.card = min m (D 6 z) at hu
  have hdz : m ≤ D 6 z := by unfold D; rw [h6]; exact hd z hzG
  rw [min_eq_left hdz] at hu
  rw [h6] at hU
  have hn' := hn z hzA U hU hu hui
  rw [hu,sub_self,zero_mul,add_zero] at hus
  have he := price_path m (r (J z)) (v (J z)) (fun l => p l (J z))
    (fun l => D l z) (fun l => e l (J z))
    (fun l => k l (J z/2^l)) (hr (J z) hlt).2.2 (fun l hl => (hk l hl (J z) hlt).2.2)
  have hc' := mul_le_mul_of_nonneg_right he (div_pos hw hv).le
  rw [add_mul, mul_assoc (C*(β+(J z:ℝ))),hdiv,mul_assoc C] at hc'
  exact le_of_add_le_add_right ((hc'.trans (mul_le_mul_of_nonneg_left (ht z hzA).2.1 hC)).trans (hn'.trans hus))

private lemma grid_charge {A G : Finset ℝ} {g : ℝ → ℤ} (hg : Set.InjOn g A)
    (hG : G ⊆ A) {J : ℝ → ℕ} (hJ : ∀ x ∈ A, J x < 64)
    (k : ℕ → ℕ → ℕ) :
    let B (l : ℕ) (z : ℝ) := A.filter (fun x => J x/2^l = J z/2^l)
    let D (l : ℕ) (z : ℝ) := (((B l z).erase z).image
      (fun x => padicValInt 2 (g x-g z))).card
    let F (z : ℝ) := (∑ l ∈ range 7, (k l (J z / 2^l):ℝ)*(1/2:ℝ)^(D l z))
    (∑ z ∈ G, F z) ≤ (∑ l ∈ range 7, ∑ i ∈ range (64/2^l), (k l i:ℝ)) := by
  intro B D F
  unfold F
  rw [sum_comm]
  apply sum_le_sum
  intro l hl
  let I := fun z => J z / 2^l
  have hi : ∀ z ∈ G, I z ∈ range (64/2^l) :=
    fun z hz => grid_range hJ (Nat.le_of_lt_succ (mem_range.1 hl)) z (hG hz)
  rw [← sum_fiberwise_of_maps_to hi]
  apply sum_le_sum
  intro i _
  let X := A.filter fun x => I x = i
  let Y := G.filter fun x => I x = i
  let d := fun z => ((X.erase z).image (fun x => padicValInt 2 (g x-g z))).card
  have hy : Y ⊆ X := filter_subset_filter _ hG
  have he (z : ℝ) (hz : z ∈ Y) : I z = i := (mem_filter.1 hz).2
  have hd (z : ℝ) (hz : z ∈ Y) : D l z = d z := by
    have h : B l z = X := by
      unfold B
      rw [show J z/2^l = i from he z hz]
    unfold D; rw [h]
  have hc : ∑ z ∈ Y, (1/2:ℝ)^d z ≤ 1 := by
    apply le_trans _ (kraft_levels X (hg.mono (coe_subset.2 (filter_subset _ _))))
    exact sum_le_sum_of_subset_of_nonneg hy (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (k l i:ℝ)) hc)
  rw [mul_sum]
  exact (sum_congr (show G.filter (fun z => I z = i) = Y from rfl) fun z hz => by
    rw [show J z/2^l = i from he z hz,hd z hz]).le

private lemma grid_total {β : ℝ} {G : Finset ℝ} {g : ℝ → ℤ} (hg : Set.InjOn g G)
    {J : ℝ → ℕ} {w : ℝ} (hw : 0 < w)
    (ht : ∀ x ∈ G, J x < 64 ∧ (β+(J x:ℝ))*w ≤ x ∧ x ≤ (β+(J x:ℝ)+1)*w)
    (m : ℕ) (r v : ℕ → ℕ) (hv : ∀ j < 64, 0 < v j) (F : ℝ → ℝ)
    (hc : ∀ j : ℕ, ∀ z ∈ G.filter (fun x => J x = j),
      ∀ T ⊆ (G.filter (fun x => J x = j)).erase z, T.card ≤ m →
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T →
        ((1048576+((r j:ℝ)+1)*v j) - (2:ℝ)^m*F z)*(w/(v j:ℝ)) ≤
          (∑ x ∈ T, |x-z|) + (m-(T.card:ℝ))*w) :
    1048576 * (G.card:ℝ) < (2:ℝ)^m * ((∑ j ∈ range 64, (v j:ℝ)*(1/2:ℝ)^r j) +
      ∑ z ∈ G, F z) := by
  have h (j : ℕ) (hj : j ∈ range 64) :
      (∑ z ∈ G.filter (fun x => J x = j), (1048576-(2:ℝ)^m*F z))
      < (2:ℝ)^m*((v j:ℝ)*(1/2:ℝ)^r j) := by
    let X := G.filter (fun x => J x = j)
    have hv' : 0 < (v j:ℝ) := by exact_mod_cast hv j (mem_range.1 hj)
    have hx (x) (h : x ∈ X) : (β+(j:ℝ))*w ≤ x ∧ x ≤ (β+(j:ℝ))*w+w := by
      obtain ⟨hx,he⟩ := mem_filter.1 h
      rw [← he,show (β+(J x:ℝ))*w+w = (β+(J x:ℝ)+1)*w by ring]
      exact (ht x hx).2
    have hh := dual_radius m (r j) X (hg.mono (coe_subset.2 (filter_subset _ _)))
      hx hw (fun z => ((1048576+((r j:ℝ)+1)*v j) - (2:ℝ)^m*F z)*(w/(v j:ℝ))) (hc j)
    rw [← sum_mul,← mul_div_assoc,div_lt_iff₀ hv',mul_right_comm _ w] at hh
    have h' := lt_of_mul_lt_mul_right hh hw.le
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h' ⊢
    unfold X at h'
    linarith only [h']
  have hh := sum_lt_sum_of_nonempty (show (range 64).Nonempty from ⟨0,mem_range.2 (by decide)⟩) h
  have hJ (x) (hx : x ∈ G) : J x ∈ range 64 := mem_range.2 (ht x hx).1
  rw [sum_fiberwise_of_maps_to hJ, sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum, ← mul_sum] at hh
  rw [mul_add]
  linarith only [hh]

private lemma price_budget {k : ℕ → ℕ → ℕ} {r v : ℕ → ℕ} (hr : ∀ j < 64, r j ≤ 12)
    (hb : (∑ j ∈ range 64, v j*2^(12-r j)) +
        4096*(∑ l ∈ range 7, ∑ i ∈ range (64/2^l), k l i) ≤ 1048576*4096) :
    (∑ j ∈ range 64, (v j:ℝ)*(1/2:ℝ)^r j) +
      (∑ l ∈ range 7, ∑ i ∈ range (64/2^l), (k l i:ℝ)) ≤ 1048576 := by
  have hh : (∑ j ∈ range 64, (v j:ℝ)*(2:ℝ)^(12-r j)) +
      4096*(∑ l ∈ range 7, ∑ i ∈ range (64/2^l), (k l i:ℝ)) ≤ 1048576*4096 := by
    exact_mod_cast hb
  have he : (∑ j ∈ range 64, (v j:ℝ)*(1/2:ℝ)^r j)*4096 =
      ∑ j ∈ range 64, (v j:ℝ)*(2:ℝ)^(12-r j) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [mul_assoc,one_div,inv_pow, pow_sub₀ _ (by norm_num) (hr j (mem_range.1 hj)),
      mul_comm _ (4096:ℝ)]
    norm_num
  rw [← he] at hh
  linarith only [hh]

private lemma price_shortfall (m j : ℕ) (d : ℕ → ℕ) (k : ℕ → ℕ → ℕ)
    (hp : 1048576 ≤ 2*(∑ l ∈ range 7, k l (j/2^l))) (hd : ∀ l : ℕ, d l < m) :
    1048576 ≤ (2:ℝ)^m*(∑ l ∈ range 7, (k l (j/2^l):ℝ)*(1/2:ℝ)^(d l)) := by
  have h : 1048576 ≤ 2*(∑ l ∈ range 7, (k l (j/2^l):ℝ)) := by exact_mod_cast hp
  refine h.trans ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  have hh : (2:ℝ)^(d l+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (hd l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [pow_succ,one_div,inv_pow]
  exact le_of_eq (by field_simp)

private lemma charge_all (A : Finset ℝ) (p : ℝ → Prop) [DecidablePred p]
    (F : ℝ → ℝ) (m : ℕ) (C : ℝ)
    (h : 1048576 * ((A.filter p).card:ℝ) < (2:ℝ)^m * (C + ∑ z ∈ A.filter p, F z))
    (hs : ∀ z ∈ A, ¬p z → 1048576 ≤ (2:ℝ)^m * F z) :
    1048576 * (A.card:ℝ) < (2:ℝ)^m * (C + ∑ z ∈ A, F z) := by
  have hb := sum_le_sum (fun z (hz : z ∈ A.filter fun x => ¬p x) =>
    hs z (mem_filter.1 hz).1 (mem_filter.1 hz).2)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hb
  rw [← sum_filter_add_sum_filter_not A p F,← card_filter_add_card_filter_not p,Nat.cast_add]
  linarith only [h,hb]

private lemma radius_certificate (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {β C w : ℝ} (hC : 0 ≤ C) (hw' : 0 < w)
    (hw : ∀ x ∈ A, β*w ≤ x ∧ x ≤ (β+64)*w)
    (cert :
    let R := fun (l j : ℕ) => max (j % 2^l + 1) (2^l - j % 2^l)
    ∃ (k : ℕ → ℕ → ℕ) (r v : ℕ → ℕ) (p e : ℕ → ℕ → ℕ),
      (∀ j < 64, r j ≤ 12 ∧ 0 < v j ∧ p 0 j = v j ∧
        1048576 ≤ 2*(∑ l ∈ range 7, k l (j/2^l)) ∧
        1048576 + ((r j:ℝ)+1)*v j + ∑ l ∈ range 6, (e l j:ℝ) ≤ C*(β+(j:ℝ))*v j) ∧
      (∀ l < 6, ∀ j < 64, p l j ≤ p (l+1) j ∧ R (l+1) j * v j ≤ p (l+1) j ∧
        ∀ d : ℕ, d*(p (l+1) j - p l j) ≤ e l j + k l (j/2^l)*2^d) ∧
      (∑ j ∈ range 64, v j*2^(12-r j)) +
        4096*(∑ l ∈ range 7, ∑ i ∈ range (64/2^l), k l i) ≤ 1048576*4096)
    (m : ℕ) (h : 2^m ≤ A.card) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < C*z := by
  classical
  by_contra! hn
  obtain ⟨J,ht⟩ := label_tiles hw' hw
  obtain ⟨k,r,v,p,e,hr,hk,hbudget⟩ := cert
  let good := fun z => m ≤ ((A.erase z).image (fun x => padicValInt 2 (g x-g z))).card
  let G := A.filter good
  have hG : G ⊆ A := filter_subset _ _
  let B (l : ℕ) (z : ℝ) := A.filter (fun x => J x/2^l = J z/2^l)
  let D (l : ℕ) (z : ℝ) := (((B l z).erase z).image
    (fun x => padicValInt 2 (g x-g z))).card
  let F (z : ℝ) := (∑ l ∈ range 7, (k l (J z / 2^l):ℝ)*(1/2:ℝ)^(D l z))
  have htotal := grid_total (β:=β) (hg.mono (coe_subset.2 hG)) hw' (J := J) (fun x hx => ht x (hG hx))
    m r v (fun j hj => (hr j hj).2.1) F
    (grid_lower (β:=β) hC hw' ht g m hG (fun z hz => (mem_filter.1 hz).2) hn k r v p e
      (fun j hj => ⟨(hr j hj).2.1,(hr j hj).2.2.1,(hr j hj).2.2.2.2⟩) hk)
  have hs (z) (hz : z ∈ A) (hn : ¬good z) : 1048576 ≤ (2:ℝ)^m * F z := by
    apply price_shortfall m (J z) (fun l => D l z) k (hr _ (ht z hz).1).2.2.2.1
    intro l
    have hsub : B l z ⊆ A := filter_subset _ _
    exact lt_of_le_of_lt (card_le_card (image_mono _ (erase_subset_erase z hsub))) (not_le.1 hn)
  have htot := charge_all A good F m _ htotal hs
  have hb := price_budget (r := r) (fun j hj => (hr j hj).1) hbudget
  have hf := grid_charge hg (Subset.refl A) (J := J) (fun x hx => (ht x hx).1) k
  have he := (add_le_add_right hf _).trans hb
  have hlt := htot.trans_le (mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [hlt,show (2:ℝ)^m ≤ A.card by exact_mod_cast h]

/-- There is a center with m distinct levels at total distance less than the
center itself among 2^m points of any positive interval of ratio 8/5. -/
theorem weighted_radius (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a : ℝ} (ha : 0 < a) (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ 8*a/5)
    (m : ℕ) (h : 2^m ≤ A.card) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < z := by
  suffices hc : ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < 1*z by
    simpa only [one_mul] using hc
  refine radius_certificate A hg (β:=320/3) (C:=1) (by norm_num)
    (by positivity : 0 < 3*a/320) (fun x hx => by
      constructor <;> linarith only [(hw x hx).1,(hw x hx).2]) ?_ m h
  · obtain ⟨k,r,v,p,e,hr,hk,hb⟩ := weighted_certificate
    refine ⟨k,r,v,p,e,fun j hj => ?_,hk,hb⟩
    obtain ⟨h1,h2,h3,h4,h5⟩ := hr j hj
    refine ⟨h1,h2,h3,h4,?_⟩
    have ht : 3*(1048576 + ((r j:ℝ)+1)*v j + ∑ l ∈ range 6, (e l j:ℝ)) ≤
        (320+3*(j:ℝ))*v j := by exact_mod_cast h5
    linarith only [ht]


/-- Center and representatives at cost less than four times the center. -/
theorem weighted_four (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a : ℝ} (ha : 0 < a) (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ 21*a/5)
    (m : ℕ) (h : 2^m ≤ A.card) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x - z|) < 4*z := by
  refine radius_certificate A hg (β:=20) (C:=4) (by norm_num) (by positivity : 0 < a/20)
    (fun x hx => by constructor <;> linarith only [(hw x hx).1,(hw x hx).2]) ?_ m h
  obtain ⟨k,r,v,p,e,hr,hk,hb⟩ := four_certificate
  refine ⟨k,r,v,p,e,fun j hj => ?_,hk,hb⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := hr j hj
  refine ⟨h1,h2,h3,h4,?_⟩
  have ht : 1048576 + ((r j:ℝ)+1)*v j + ∑ l ∈ range 6, (e l j:ℝ) ≤
      (80+4*(j:ℝ))*v j := by exact_mod_cast h5
  linarith only [ht]

private lemma projection (A : Finset ℝ) :
    ∃ g : ℝ → ℤ, Set.InjOn g A ∧ ∀ t ⊆ A, ∀ u ⊆ A,
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, g x) = ∑ x ∈ u, g x := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun i : ((A ∪ (A ×ˢ A).image (fun p => p.1 - p.2)).erase 0 : Finset ℝ) => (i : ℝ))
    (fun i => (mem_erase.1 i.2).1)
  have hfi : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := fun a ha b hb h => by
    by_contra hne
    exact hf ⟨a - b, mem_erase.2 ⟨sub_ne_zero.2 hne, mem_union_right _
      (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)⟩⟩ (by simp [map_sub, h])
  set D : ℕ := ∏ a ∈ A, (f a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := prod_ne_zero_iff.2 fun a _ => (f a).den_nz
    exact_mod_cast this
  have hg : ∀ a ∈ A, ((⌊f a * D⌋ : ℤ) : ℚ) = f a * D := fun a ha => by
    obtain ⟨e, he⟩ := dvd_prod_of_mem (fun a => (f a).den) ha
    have : f a * D = (((f a).num * e : ℤ) : ℚ) := by
      rw [hD, he]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    rw [this, Int.floor_intCast]
  set g : ℝ → ℤ := fun a => ⌊f a * D⌋ with hgdef
  have hginj : Set.InjOn g A := fun a ha b hb h => hfi a ha b hb (by
    have := congrArg (fun k : ℤ => (k : ℚ)) h
    simp only [hgdef, hg a ha, hg b hb] at this
    exact mul_right_cancel₀ hD0 this)

  have formula (t : Finset ℝ) (ht : t ⊆ A) :
      ((∑ x ∈ t, g x : ℤ) : ℚ) = f (∑ x ∈ t, x) * D := by
    rw [Int.cast_sum, map_sum, sum_mul]
    exact sum_congr rfl fun x hx => hg x (ht hx)
  refine ⟨g, hginj, fun t ht u hu he => ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [formula t ht, formula u hu, he]

private lemma key {z x₀ : ℝ} {t u : Finset ℝ} {g : ℝ → ℤ} {n : ℕ} (hx : x₀ ∈ t) (hxu : x₀ ∉ u)
    (h1 : ¬ (2 : ℤ) ^ (n + 1) ∣ g x₀ - g z)
    (h2 : ∀ d ∈ t ∪ u, d ≠ x₀ → (2 : ℤ) ^ (n + 1) ∣ g d - g z) :
    ¬ (2 : ℤ) ^ (n + 1) ∣ (∑ d ∈ t, (g d - g z) - ∑ d ∈ u, (g d - g z)) := by
  intro h
  rw [← add_sum_erase t _ hx] at h
  have a1 : (2 : ℤ) ^ (n + 1) ∣ ∑ d ∈ t.erase x₀, (g d - g z) := dvd_sum fun d hd =>
    h2 d (mem_union_left _ (mem_of_mem_erase hd)) (ne_of_mem_erase hd)
  have a2 : (2 : ℤ) ^ (n + 1) ∣ ∑ d ∈ u, (g d - g z) := dvd_sum fun d hd =>
    h2 d (mem_union_right _ hd) (fun e => hxu (e ▸ hd))
  have h' := dvd_add (dvd_sub h a1) a2
  rw [show g x₀ - g z + ∑ d ∈ t.erase x₀, (g d - g z) - ∑ d ∈ u, (g d - g z) - ∑ d ∈ t.erase x₀, (g d - g z) +
    ∑ d ∈ u, (g d - g z) = g x₀ - g z by ring] at h'
  exact h1 h'

private lemma shifted_radius (A : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g A)
    {a c : ℝ} (ha : 0 < a) (hw : ∀ x ∈ A, a ≤ x+c ∧ x+c ≤ 8*a/5)
    (m : ℕ) (h : 2^m ≤ A.card) :
    ∃ z ∈ A, ∃ T ⊆ A.erase z, T.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g z)) T ∧ (∑ x ∈ T, |x-z|) < z+c := by
  classical
  let B := A.image (fun x => x+c)
  have back : ∀ y ∈ B, y-c ∈ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    simpa using hx
  have hi : Set.InjOn (fun y => g (y-c)) B := by
    intro x hx y hy he
    exact sub_left_inj.mp (hg (back x hx) (back y hy) he)
  have hb : B.card = A.card := card_image_of_injOn (by
    intro x hx y hy he
    exact add_right_cancel he)
  obtain ⟨w,hwB,U,hU,huc,hui,hu⟩ := weighted_radius B hi ha (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hw x hx) m (hb.symm ▸ h)
  have hsub : Set.InjOn (fun y => y-c) U := by
    intro x hx y hy hxy
    exact sub_left_inj.mp hxy
  refine ⟨w-c,back w hwB,U.image (fun y => y-c),?_,(card_image_of_injOn hsub).trans huc,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hyB⟩ := mem_erase.mp (hU hy)
    exact mem_erase.mpr ⟨fun h => hne (sub_left_inj.mp h),back y hyB⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg (fun y => y-c) (hui ha hb hxy)
  · rw [sum_image hsub,sub_add_cancel]
    simpa only [sub_sub_sub_cancel_right] using hu

private lemma balanced_mod {z : ℝ} {S t u : Finset ℝ}
    {q : ℕ} (hz : 0 < z) (hmod : (q:ℤ) ∣ (u.card:ℤ)-t.card)
    (hs : (∑ x ∈ S, |x - z|) < q*z) (ht : t ⊆ S) (hu : u ⊆ S)
    (hd : Disjoint t u) (he : (∑ x ∈ t, x) = ∑ x ∈ u, x) : t.card = u.card := by
  have hb : |∑ x ∈ t, (x-z) - ∑ x ∈ u, (x-z)| < q*z := by
    apply lt_of_le_of_lt (abs_sub _ _)
    apply lt_of_le_of_lt (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    rw [← sum_union hd]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (union_subset ht hu)
      (fun _ _ _ => abs_nonneg _)) hs
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, he] at hb
  by_contra hne
  have hv : (q:ℤ) ≤ |(u.card:ℤ)-t.card| :=
    Int.le_of_dvd (abs_pos.mpr (by omega)) ((dvd_abs _ _).2 hmod)
  have hq : (q:ℝ) ≤ |(u.card:ℝ)-t.card| := by exact_mod_cast hv
  rw [show ((∑ x ∈ u, x) - t.card*z) - ((∑ x ∈ u, x) - u.card*z) =
      ((u.card:ℝ)-t.card)*z by ring,abs_mul,abs_of_pos hz] at hb
  exact hb.not_ge (mul_le_mul_of_nonneg_right hq hz.le)

private lemma modular_independent {A T : Finset ℝ} {g : ℝ → ℤ} {z : ℝ}
    (hg : Set.InjOn g A)
    (hf : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, g x) = ∑ x ∈ u, g x)
    (hz : z ∈ A) (hT : T ⊆ A.erase z)
    (hi : Set.InjOn (fun x => padicValInt 2 (g x - g z)) T)
    {q : ℕ} (hzp : 0 < z) (hmod : ∀ t ⊆ A, ∀ u ⊆ A,
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hs : (∑ x ∈ T, |x - z|) < q*z) : AddDissociated ((insert z T : Finset ℝ) : Set ℝ) := by
  classical
  by_contra hnd
  obtain ⟨t, u, ht, hu, hdis, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
  have hsub : ∀ d ∈ t ∪ u, d = z ∨ d ∈ T := fun d hd => by
    rcases mem_union.1 hd with h | h
    · simpa using ht (mem_coe.2 h)
    · simpa using hu (mem_coe.2 h)

  have hS : insert z T ⊆ A := insert_subset hz (hT.trans (erase_subset _ _))
  have ht' := coe_subset.1 ht
  have hu' := coe_subset.1 hu
  have hc : t.card = u.card := by
    refine balanced_mod hzp (hmod _ (ht'.trans hS) _ (hu'.trans hS) hsum) ?_ ht' hu' hdis hsum
    rw [sum_insert (show z ∉ T from fun h => (mem_erase.1 (hT h)).1 rfl)]
    simpa using hs
  have hW : ∑ d ∈ t, (g d - g z) - ∑ d ∈ u, (g d - g z) = 0 := by
    simp only [sum_sub_distrib, sum_const, hc, hf t (ht'.trans hS) u (hu'.trans hS) hsum,
      sub_self]
  by_cases hPe : (t ∪ u).erase z = ∅
  · have hall : ∀ d ∈ t ∪ u, d = z := fun d hd => by
      by_contra h
      exact notMem_empty d (hPe ▸ mem_erase.2 ⟨h, hd⟩)
    have h1 : t.card + u.card ≤ 1 := by
      rw [← card_union_of_disjoint hdis]
      exact (card_le_card (fun d hd => mem_singleton.2 (hall d hd))).trans (by simp)
    exact hne (by rw [card_eq_zero.1 (by omega : t.card = 0), card_eq_zero.1 (by omega : u.card = 0)])
  · obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ (fun x => padicValInt 2 (g x - g z))
      (nonempty_iff_ne_empty.2 hPe)
    have hx₀' := mem_erase.1 hx₀
    have hx₀T : x₀ ∈ T := (hsub x₀ hx₀'.2).resolve_left hx₀'.1
    have hlev : ¬ (2 : ℤ) ^ (padicValInt 2 (g x₀ - g z) + 1) ∣ g x₀ - g z := fun h => by
      rcases (padicValInt_dvd_iff (p := 2) _ (g x₀ - g z)).1 (by exact_mod_cast h) with h | h
      · exact hx₀'.1 (hg (mem_of_mem_erase (hT hx₀T)) hz (sub_eq_zero.1 h))
      · omega
    have hoth : ∀ d ∈ t ∪ u, d ≠ x₀ → (2 : ℤ) ^ (padicValInt 2 (g x₀ - g z) + 1) ∣ g d - g z :=
      fun d hd hne' => by
        rcases eq_or_ne d z with rfl | hdz
        · simp
        · have hdT : d ∈ T := (hsub d hd).resolve_left hdz
          have h1 : padicValInt 2 (g x₀ - g z) ≤ padicValInt 2 (g d - g z) := hmin d (mem_erase.2 ⟨hdz, hd⟩)
          have h2 : padicValInt 2 (g d - g z) ≠ padicValInt 2 (g x₀ - g z) := fun e => hne' (hi hdT hx₀T e)
          have := (padicValInt_dvd_iff (p := 2) (padicValInt 2 (g x₀ - g z) + 1) (g d - g z)).2
            (Or.inr (by omega))
          exact_mod_cast this

    have h' : (2 : ℤ) ^ (padicValInt 2 (g x₀ - g z) + 1) ∣
        ∑ d ∈ t, (g d - g z) - ∑ d ∈ u, (g d - g z) := by rw [hW]; exact dvd_zero _
    rcases mem_union.1 hx₀'.2 with hxt | hxu
    · exact key hxt (disjoint_left.1 hdis hxt) hlev hoth h'
    · exact key hxu (disjoint_right.1 hdis hxu) hlev (by rwa [union_comm])
        (by have := dvd_neg.2 h'; rwa [neg_sub] at this)

/-- A modulus on the cardinal difference permits a wider interval. -/
theorem modular_interval (A : Finset ℝ) {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    {a : ℝ} (ha : 0 < a) (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ a+3*q*a/5)
    (m : ℕ) (h : 2^m ≤ A.card) :
    ∃ B ⊆ A, B.card = m+1 ∧ AddDissociated (B : Set ℝ) := by
  obtain ⟨g,hg,hf⟩ := projection A
  obtain ⟨z,hz,T,hT,hc,hi,hs⟩ := shifted_radius A hg (a := q*a) (c := (q-1:ℝ)*a)
    (by positivity) (fun x hx => by
      obtain ⟨h1,h2⟩ := hw x hx
      constructor <;> linarith) m h
  have hz' := (hw z hz).1
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hs' : (∑ x ∈ T, |x-z|) < q*z := by
    linarith [mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hq')]
  refine ⟨insert z T,insert_subset hz (hT.trans (erase_subset _ _)),?_,
    modular_independent hg hf hz hT hi (ha.trans_le hz') hmod hs'⟩
  rw [card_insert_of_notMem (fun he => (mem_erase.mp (hT he)).1 rfl),hc]

/-- A bonus generator for any interval of ratio 8/5. -/
theorem short_interval (A : Finset ℝ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ 8*a/5) (k : ℕ) (h : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k+1 ∧ AddDissociated (B : Set ℝ) := by
  apply modular_interval A (q:=1) (by decide) (by simp) ha _ k h
  intro x hx
  obtain ⟨h1,h2⟩ := hw x hx
  exact ⟨h1,by norm_num; linarith⟩

/-- The base-two bound on the union of any two short positive intervals,
including arbitrarily large gaps between the two intervals. -/
theorem two_intervals (A : Finset ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ x ∈ A, (a ≤ x ∧ x ≤ 8*a/5) ∨ (b ≤ x ∧ x ≤ 8*b/5))
    (k : ℕ) (h : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  rcases k with _ | m
  · exact ⟨∅,empty_subset _,rfl,by simp⟩
  let p := fun x : ℝ => a ≤ x ∧ x ≤ 8*a/5
  have hc : (A.filter p).card + (A.filter fun x => ¬p x).card = A.card :=
    card_filter_add_card_filter_not _
  rw [pow_succ'] at h
  by_cases h1 : 2^m ≤ (A.filter p).card
  · obtain ⟨B,hB,he,hd⟩ := short_interval _ ha (fun x hx => (mem_filter.1 hx).2) m h1
    exact ⟨B,hB.trans (filter_subset _ _),he,hd⟩
  · have h2 : 2^m ≤ (A.filter fun x => ¬p x).card := by omega
    obtain ⟨B,hB,he,hd⟩ := short_interval _ hb
      (fun x hx => (hw x (mem_filter.1 hx).1).resolve_left (mem_filter.1 hx).2) m h2
    exact ⟨B,hB.trans (filter_subset _ _),he,hd⟩

theorem wide_interval (A : Finset ℝ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ 64*a/25) (k : ℕ) (h : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  apply two_intervals A ha (show 0 < 8*a/5 by positivity) _ k h
  intro x hx
  rcases le_total x (8*a/5) with h | h
  · exact Or.inl ⟨(hw x hx).1,h⟩
  · exact Or.inr ⟨h,by linarith [(hw x hx).2]⟩

theorem dyadic_interval (A : Finset ℝ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ 2*a) (k : ℕ) (h : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) :=
  wide_interval A ha (fun x hx => ⟨(hw x hx).1,by linarith [(hw x hx).2]⟩) k h

open scoped Pointwise in
/-- Both signs and opposite pairs are allowed. -/
theorem signed_interval (A : Finset ℝ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ A, a ≤ |x| ∧ |x| ≤ 8*a/5) (k : ℕ) (h : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  rcases k with _ | m
  · exact ⟨∅,empty_subset _,rfl,by simp⟩
  let P := A.filter (0 ≤ ·)
  let N := A.filter fun x => ¬0 ≤ x
  have hc : P.card + N.card = A.card := card_filter_add_card_filter_not _
  rw [pow_succ'] at h
  by_cases h1 : 2^m ≤ P.card
  · have hy : ∀ x ∈ P, a ≤ x ∧ x ≤ 8*a/5 := by
      intro x hx
      obtain ⟨hx,hx0⟩ := mem_filter.1 hx
      simpa only [abs_of_nonneg hx0] using hw x hx
    obtain ⟨B,hB,he,hd⟩ := short_interval P ha hy m h1
    exact ⟨B,hB.trans (filter_subset _ _),he,hd⟩
  · have h2 : 2^m ≤ (-N).card := by rw [card_neg]; omega
    have hy : ∀ x ∈ -N, a ≤ x ∧ x ≤ 8*a/5 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_neg.1 hx
      obtain ⟨hy,hy0⟩ := mem_filter.1 hy
      simpa only [abs_of_neg (not_le.1 hy0)] using hw y hy
    obtain ⟨B,hB,he,hd⟩ := short_interval (-N) ha hy m h2
    refine ⟨-B,?_,by rw [card_neg,he],?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_neg.1 hx
      obtain ⟨w,hwN,rfl⟩ := mem_neg.1 (hB hy)
      rw [neg_neg]
      exact (mem_filter.1 hwN).1
    · rw [coe_neg]
      exact hd.neg

private lemma add_large {B : Finset ℝ} {M : ℝ}
    (hp : ∀ x ∈ B, 0 < x) (hd : AddDissociated (B : Set ℝ)) (h : ∑ x ∈ B, x < M) :
    M ∉ B ∧ AddDissociated ((insert M B : Finset ℝ) : Set ℝ) := by
  have hup (t : Finset ℝ) (ht : t ⊆ B) : ∑ x ∈ t, x < M :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ht (fun x hx _ => (hp x hx).le)) h
  have hlo (t : Finset ℝ) (ht : t ⊆ insert M B) (hm : M ∈ t) : M ≤ ∑ x ∈ t, x := by
    rw [← add_sum_erase t _ hm]
    exact le_add_of_nonneg_right (sum_nonneg fun x hx => (hp x (subset_insert_iff.1 ht hx)).le)
  refine ⟨fun hm => h.not_ge (single_le_sum (f := id) (fun x hx => (hp x hx).le) hm), ?_⟩
  by_contra hn
  obtain ⟨t, u, ht, hu, hdis, hne, he⟩ := not_addDissociated_iff_exists_disjoint.1 hn
  rw [coe_subset] at ht hu
  by_cases hmt : M ∈ t
  · have hmu := disjoint_left.1 hdis hmt
    exact (hup u ((subset_insert_iff_of_notMem hmu).1 hu)).not_ge (he ▸ hlo t ht hmt)
  by_cases hmu : M ∈ u
  · exact (hup t ((subset_insert_iff_of_notMem hmt).1 ht)).not_ge (he.symm ▸ hlo u hu hmu)
  exact hne (hd (coe_subset.2 ((subset_insert_iff_of_notMem hmt).1 ht))
    (coe_subset.2 ((subset_insert_iff_of_notMem hmu).1 hu)) he)

private lemma dyadic_slice {A : Finset ℝ} {k : ℕ}
    (hn : ∀ B ⊆ A, B.card = k + 1 → ¬AddDissociated (B : Set ℝ))
    {X : Finset ℝ} (hX : X ⊆ A) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ X, a ≤ x ∧ x ≤ 2 * a) : X.card < 2 * 2 ^ k := by
  by_contra! h
  rw [← pow_succ'] at h
  obtain ⟨B,hB,he,hf⟩ := dyadic_interval X ha hw (k+1) h
  exact hn B (hB.trans hX) he hf

private lemma dyadic_slices {A : Finset ℝ} {k : ℕ}
    (hn : ∀ B ⊆ A, B.card = k + 1 → ¬AddDissociated (B : Set ℝ))
    (r : ℕ) {X : Finset ℝ} (hX : X ⊆ A) {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ X, a < x ∧ x ≤ 2 ^ r * a) : X.card ≤ 2 * r * 2 ^ k := by
  induction r generalizing X with
  | zero =>
    have h : X = ∅ := eq_empty_of_forall_notMem fun x hx => (hw x hx).1.not_ge (by simpa using (hw x hx).2)
    simp [h]
  | succ r ih =>
    let p := fun x : ℝ => x ≤ 2 ^ r * a
    have hc : (X.filter p).card + (X.filter fun x => ¬p x).card = X.card :=
      card_filter_add_card_filter_not _
    have hlo := ih ((filter_subset p X).trans hX)
      (fun x hx => ⟨(hw x (mem_filter.1 hx).1).1, (mem_filter.1 hx).2⟩)
    have hhi := dyadic_slice hn ((filter_subset (fun x => ¬p x) X).trans hX)
      (show 0 < 2 ^ r * a by positivity) (fun x hx => by
        obtain ⟨hx, hp⟩ := mem_filter.1 hx
        refine ⟨(not_le.1 hp).le, ?_⟩
        simpa only [pow_succ', mul_assoc] using (hw x hx).2)
    rw [← hc, show 2 * (r + 1) * 2 ^ k = 2 * r * 2 ^ k + 2 * 2 ^ k by ring]
    exact Nat.add_le_add hlo hhi.le

private lemma extend_from_lower {A : Finset ℝ} (hp : ∀ x ∈ A, 0 < x)
    {M : ℝ} (hm : M ∈ A) {a : ℝ} {k : ℕ} (hk : (k : ℝ) * a < M)
    (hb : ∃ B ⊆ A.filter (· ≤ a), B.card = k ∧ AddDissociated (B : Set ℝ)) :
    ∃ B ⊆ A, B.card = k + 1 ∧ AddDissociated (B : Set ℝ) := by
  obtain ⟨B, hB, hc, hd⟩ := hb
  have hBA := hB.trans (filter_subset _ _)
  have hs : ∑ x ∈ B, x < M := calc
    _ ≤ ∑ _x ∈ B, a := sum_le_sum fun x hx => (mem_filter.1 (hB hx)).2
    _ = (k : ℝ) * a := by rw [sum_const, nsmul_eq_mul, hc]
    _ < _ := hk
  obtain ⟨hn, he⟩ := add_large (fun x hx => hp x (hBA hx)) hd hs
  exact ⟨insert M B, insert_subset hm hBA, by rw [card_insert_of_notMem hn, hc], he⟩

/-- A uniform bound. Choose r equal to the ceiling of log₂ k for k ≥ 2. -/
theorem quantitative (A : Finset ℝ) (hp : ∀ x ∈ A, 0 < x) (r : ℕ) (hr : 0 < r)
    (k : ℕ) (hk : k ≤ 2 ^ r) (h : 2 * r * 2 ^ k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  induction k generalizing A with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨M, hm, ht⟩ := exists_max_image A id (card_pos.1
      (lt_of_lt_of_le (by positivity) h))
    let a := M / 2 ^ r
    have ha : 0 < a := div_pos (hp M hm) (by positivity)
    have he : 2 ^ r * a = M := mul_div_cancel₀ M (by positivity)
    have hl : (k : ℝ) * a < M := by
      have hb : (k : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast hk
      exact (mul_lt_mul_of_pos_right hb ha).trans_eq he
    by_contra! hn
    have hu := dyadic_slices hn r (filter_subset (fun x => ¬x ≤ a) A) ha
      (fun x hx => ⟨not_le.1 (mem_filter.1 hx).2, by rw [he]; exact ht x (mem_filter.1 hx).1⟩)
    have hc : (A.filter (· ≤ a)).card + (A.filter fun x => ¬x ≤ a).card = A.card :=
      card_filter_add_card_filter_not _
    rw [pow_succ, ← mul_assoc] at h
    obtain ⟨B, hB, hbc, hb⟩ := extend_from_lower hp hm hl
      (ih _ (fun x hx => hp x (mem_filter.1 hx).1) (by omega) (by omega))
    exact hn B hB hbc hb

-- Two centers and a short block of reserved valuations.
private lemma choose_levels {v : ℝ → ℕ} {B : Finset ℝ}
    (hi : Set.InjOn v B) (F : Finset ℕ) (n : ℕ) (h : n + F.card ≤ B.card) :
    ∃ T ⊆ B, T.card = n ∧ Set.InjOn v T ∧ ∀ x ∈ T, v x ∉ F := by
  let p := fun x => v x ∈ F
  have hf : B.filter p ⊆ B := filter_subset _ _
  have hh : (B.filter p).card ≤ F.card := by
    rw [← card_image_of_injOn (hi.mono (coe_subset.2 hf))]
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hi
    exact (mem_filter.1 hx).2
  have hc : (B.filter p).card + (B.filter (fun x => ¬p x)).card = B.card :=
    card_filter_add_card_filter_not _
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show n ≤ (B.filter fun x => ¬p x).card by omega)
  have hs := ht.trans (filter_subset _ _)
  exact ⟨T,hs,he,hi.mono (coe_subset.2 hs),fun _ hx => (mem_filter.1 (ht hx)).2⟩

private lemma exact_val (x : ℤ) (h : x ≠ 0) (n : ℕ) :
    (2:ℤ)^n ∣ x ↔ n ≤ padicValInt 2 x := by
  have hh := padicValInt_dvd_iff (p := 2) n x
  rw [or_iff_right h] at hh
  exact_mod_cast hh

private lemma least_val {f : ℝ → ℤ} {t u : Finset ℝ} (hd : Disjoint t u)
    (hi : Set.InjOn (fun x => padicValInt 2 (f x)) (↑(t ∪ u) : Set ℝ))
    (hn : ∀ x ∈ t ∪ u, f x ≠ 0) {x : ℝ} (hx : x ∈ t)
    (hl : ∀ y ∈ t ∪ u, padicValInt 2 (f x) ≤ padicValInt 2 (f y)) :
    let c := (∑ a ∈ t, f a) - ∑ a ∈ u, f a
    c ≠ 0 ∧ padicValInt 2 c = padicValInt 2 (f x) := by
  intro c
  let v := padicValInt 2 (f x)
  have hx' := mem_union_left u hx
  have hm : ∀ y ∈ t ∪ u, y ≠ x → (2:ℤ)^(v+1) ∣ f y := by
    intro y hy he
    apply (exact_val _ (hn y hy) _).2
    exact lt_of_le_of_ne (hl _ hy) (fun e => he (hi hy hx' e.symm))
  have hc : (2:ℤ)^(v+1) ∣ c - f x := by
    unfold c
    rw [← add_sum_erase t _ hx, show f x + ∑ y ∈ t.erase x, f y - ∑ y ∈ u, f y - f x =
      ∑ y ∈ t.erase x, f y - ∑ y ∈ u, f y by ring]
    exact dvd_sub (dvd_sum fun y hy => hm y (mem_union_left _ (mem_of_mem_erase hy))
      (ne_of_mem_erase hy)) (dvd_sum fun y hy => hm y (mem_union_right _ hy)
      (fun h => disjoint_left.1 hd hx (h ▸ hy)))
  have hnc : ¬ (2:ℤ)^(v+1) ∣ c := by
    intro h
    have hh : (2:ℤ)^(v+1) ∣ f x := by simpa using dvd_sub h hc
    exact (Nat.not_succ_le_self _) ((exact_val _ (hn x hx') _).1 hh)
  have hc0 : c ≠ 0 := fun h => hnc (h ▸ dvd_zero _)
  refine ⟨hc0,le_antisymm (Nat.le_of_not_gt fun hh => hnc ((exact_val _ hc0 _).2 hh))
    ((exact_val _ hc0 _).1 ?_)⟩
  have h1 : (2:ℤ)^v ∣ c - f x := (pow_dvd_pow (2:ℤ) (Nat.le_succ v)).trans hc
  have h2 : (2:ℤ)^v ∣ f x := (exact_val _ (hn x hx') _).2 le_rfl
  simpa using dvd_add h1 h2

private lemma reserved_levels {f : ℝ → ℤ} {B t u : Finset ℝ}
    (ht : t ⊆ B) (hu : u ⊆ B) (hd : Disjoint t u)
    (hi : Set.InjOn (fun x => padicValInt 2 (f x)) B)
    (hn : ∀ x ∈ B, f x ≠ 0) {c b : ℤ} (hb : b ≠ 0) {h : ℕ} (hc : |c| < (2:ℤ)^h)
    (hr : ∀ x ∈ B, padicValInt 2 (f x) ∉ Ico (padicValInt 2 b) (padicValInt 2 b+h))
    (he : (∑ x ∈ t, f x) - ∑ x ∈ u, f x = b*c) :
    t = ∅ ∧ u = ∅ ∧ c = 0 := by
  have hs := union_subset ht hu
  by_cases hh : t ∪ u = ∅
  · obtain ⟨rfl,rfl⟩ := union_eq_empty.1 hh
    simpa [hb] using he.symm
  obtain ⟨x,hx,hl⟩ := exists_min_image _ (fun y => padicValInt 2 (f y)) (nonempty_iff_ne_empty.2 hh)
  have he' : b*c ≠ 0 ∧ padicValInt 2 (b*c) = padicValInt 2 (f x) := by
    rw [← he]
    rcases mem_union.1 hx with hxt | hxu
    · exact least_val hd (hi.mono (coe_subset.2 hs)) (fun y hy => hn y (hs hy)) hxt hl
    · have hsu : u ∪ t ⊆ B := union_subset hu ht
      rw [union_comm] at hl
      have ha := least_val hd.symm (hi.mono (coe_subset.2 hsu))
        (fun y hy => hn y (hsu hy)) hxu hl
      dsimp only at ha
      rw [← neg_sub, neg_ne_zero, padicValInt, Int.natAbs_neg]
      exact ha
  have hc0 : c ≠ 0 := right_ne_zero_of_mul he'.1
  have hlt : padicValInt 2 c < h := by
    by_contra! hge
    have hdv := (exact_val c hc0 h).2 hge
    exact hc.not_ge (Int.le_of_dvd (abs_pos.2 hc0) ((dvd_abs _ _).2 hdv))
  exfalso
  apply hr _ (hs hx)
  rw [← he'.2,padicValInt.mul hb hc0,mem_Ico]
  omega

private lemma split_sum {α : Type} [AddCommMonoid α] (f : ℝ → α)
    {H L S : Finset ℝ} (hd : Disjoint H L) (hs : S ⊆ H ∪ L) :
    (∑ x ∈ S, f x) = (∑ x ∈ S ∩ H, f x) + ∑ x ∈ S ∩ L, f x := by
  have he : S ∩ H ∪ S ∩ L = S := by rw [← inter_union_distrib_left,inter_eq_left.2 hs]
  have hdis : Disjoint (S ∩ H) (S ∩ L) := hd.mono inter_subset_right inter_subset_right
  rw [← sum_union hdis, he]

private lemma split_balance {H L t u : Finset ℝ} {z : ℝ}
    (hd : Disjoint H L) (ht : t ⊆ H ∪ L) (hu : u ⊆ H ∪ L) (htu : Disjoint t u)
    (hs : (∑ x ∈ H, |x-z|) + (∑ x ∈ L, |x|) < z)
    (he : (∑ x ∈ t, x) = ∑ x ∈ u, x) : (t ∩ H).card = (u ∩ H).card := by
  have hz : 0 < z := lt_of_le_of_lt (by positivity) hs
  let f (x : ℝ) := if x ∈ H then x-z else x
  have hf : (∑ x ∈ H ∪ L, |f x|) < z := by
    rw [sum_union hd]
    convert hs using 2
    · exact sum_congr rfl (fun x hx => by simp [f,hx])
    · exact sum_congr rfl (fun x hx => by simp [f,disjoint_right.1 hd hx])
  have sumf {S : Finset ℝ} (hS : S ⊆ H ∪ L) :
      (∑ x ∈ S, f x) = (∑ x ∈ S, x) - (S ∩ H).card*z := by
    rw [split_sum f hd hS, split_sum (fun x => x) hd hS]
    have hh : (∑ x ∈ S ∩ H, f x) = ∑ x ∈ S ∩ H, (x-z) :=
      sum_congr rfl (fun x hx => if_pos (mem_inter.1 hx).2)
    have hl : (∑ x ∈ S ∩ L, f x) = ∑ x ∈ S ∩ L, x :=
      sum_congr rfl (fun x hx => if_neg (disjoint_right.1 hd (mem_inter.1 hx).2))
    rw [hh,hl,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have hb : |∑ x ∈ t, f x - ∑ x ∈ u, f x| < z := by
    apply lt_of_le_of_lt (abs_sub _ _)
    apply lt_of_le_of_lt (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    rw [← sum_union htu]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (union_subset ht hu)
      (fun _ _ _ => abs_nonneg _)) hf
  rw [sumf ht,sumf hu,he] at hb
  rcases lt_trichotomy (t ∩ H).card (u ∩ H).card with h | h | h
  · have hh : ((t ∩ H).card : ℝ) + 1 ≤ (u ∩ H).card := by exact_mod_cast h
    nlinarith [(abs_lt.1 hb).2]
  · exact h
  · have hh : ((u ∩ H).card : ℝ) + 1 ≤ (t ∩ H).card := by exact_mod_cast h
    nlinarith [(abs_lt.1 hb).1]

private lemma centered_total {g : ℝ → ℤ} {z w : ℝ} {H L S : Finset ℝ}
    (hd : Disjoint H L) (hS : S ⊆ H ∪ L) :
    (∑ x ∈ S, (if x ∈ H then g x-g z else g x-g w)) =
      (∑ x ∈ S, g x) - (S ∩ H).card*g z - (S ∩ L).card*g w := by
  rw [split_sum _ hd hS,split_sum g hd hS]
  have hh : (∑ x ∈ S ∩ H, (if x ∈ H then g x-g z else g x-g w)) = ∑ x ∈ S ∩ H, (g x-g z) :=
    sum_congr rfl (fun x hx => if_pos (mem_inter.1 hx).2)
  have hl : (∑ x ∈ S ∩ L, (if x ∈ H then g x-g z else g x-g w)) = ∑ x ∈ S ∩ L, (g x-g w) :=
    sum_congr rfl (fun x hx => if_neg (disjoint_right.1 hd (mem_inter.1 hx).2))
  rw [hh,hl,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

private lemma center_singleton {z : ℝ} {T U S : Finset ℝ} (h : S ∩ (T ∪ U) = ∅) :
    S ∩ insert z T ⊆ {z} := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_inter.1 hx
  rcases mem_insert.1 hb with he | ht
  · exact mem_singleton.2 he
  · exact False.elim ((notMem_empty x) (h ▸ mem_inter.2 ⟨ha,mem_union_left U ht⟩ :
      x ∈ (∅ : Finset ℝ)))

private lemma singleton_eq {z : ℝ} {M N : Finset ℝ} (hm : M ⊆ {z}) (hn : N ⊆ {z})
    (he : M.card = N.card) : M = N := by
  by_cases h : M.card = 0
  · exact (card_eq_zero.1 h).trans (card_eq_zero.1 (he ▸ h : N.card = 0)).symm
  exact (eq_of_subset_of_card_le hm (by rw [card_singleton];omega)).trans
    (eq_of_subset_of_card_le hn (by rw [card_singleton];omega)).symm

private lemma flex_centers {T U : Finset ℝ} {z w : ℝ} {g : ℝ → ℤ} {h : ℕ}
    {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ insert z T ∪ insert w U, ∀ u ⊆ insert z T ∪ insert w U,
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hw : g w ≠ 0)
    (hd : Disjoint (insert z T) (insert w U))
    (hforce : let H := insert z T
              let L := insert w U
              ∀ t ⊆ H ∪ L, ∀ u ⊆ H ∪ L, Disjoint t u → (∑ x ∈ t, x) = ∑ x ∈ u, x →
                (t ∩ H).card = (u ∩ H).card ∧
                  |((u ∩ L).card:ℤ)-(t ∩ L).card| < (q:ℤ)*2^h)
    (hf : ∀ t ⊆ insert z T ∪ insert w U, ∀ u ⊆ insert z T ∪ insert w U,
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, g x) = ∑ x ∈ u, g x)
    (hr : let f := fun x => if x ∈ insert z T then g x-g z else g x-g w
          Set.InjOn (fun x => padicValInt 2 (f x)) (↑(T ∪ U) : Set ℝ) ∧
          (∀ x ∈ T ∪ U, f x ≠ 0) ∧
          ∀ x ∈ T ∪ U, padicValInt 2 (f x) ∉ Ico (padicValInt 2 (g w*q)) (padicValInt 2 (g w*q)+h)) :
    AddDissociated (↑(insert z T ∪ insert w U) : Set ℝ) := by
  classical
  by_contra hn
  obtain ⟨t,u,ht,hu',hdis,hne,he⟩ := not_addDissociated_iff_exists_disjoint.1 hn
  rw [coe_subset] at ht hu'
  let H := insert z T
  let L := insert w U
  let f (x : ℝ) := if x ∈ H then g x-g z else g x-g w
  let c : ℤ := ((u ∩ L).card:ℤ) - (t ∩ L).card
  obtain ⟨hb,hc⟩ : (t ∩ H).card = (u ∩ H).card ∧ |c| < (q:ℤ)*2^h :=
    hforce t ht u hu' hdis he
  have hz0 : f z = 0 := by simp [f,H]
  have hw0 : f w = 0 := (if_neg (show w ∉ H from disjoint_right.1 hd (mem_insert_self w U))).trans (sub_self _)
  have hsub (S : Finset ℝ) (hS : S ⊆ H ∪ L) :
      ∑ x ∈ S ∩ (T ∪ U), f x = ∑ x ∈ S, f x := by
    apply sum_subset inter_subset_left
    intro x hx hn
    rcases mem_union.1 (hS hx) with h | h
    · rcases mem_insert.1 h with rfl | h
      · exact hz0
      · exact (hn (mem_inter.2 ⟨hx,mem_union_left _ h⟩)).elim
    · rcases mem_insert.1 h with rfl | h
      · exact hw0
      · exact (hn (mem_inter.2 ⟨hx,mem_union_right _ h⟩)).elim
  have e : (∑ x ∈ t ∩ (T ∪ U), f x) - ∑ x ∈ u ∩ (T ∪ U), f x = g w*c := by
    rw [hsub t ht,hsub u hu']
    unfold f H
    rw [centered_total hd ht,centered_total hd hu',hf _ ht _ hu' he]
    unfold H at hb
    rw [hb]
    unfold c L
    ring
  have split_card (S : Finset ℝ) (hS : S ⊆ H ∪ L) :
      (S.card:ℤ) = ((S ∩ H).card:ℤ) + (S ∩ L).card := by
    simpa using split_sum (fun _ => (1:ℤ)) hd hS
  have hdv : (q:ℤ) ∣ c := by
    have h := hmod _ ht _ hu' he
    rw [split_card u hu',split_card t ht,hb,add_sub_add_left_eq_sub] at h
    exact h
  obtain ⟨v,hv⟩ := hdv
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hv' : |v| < (2:ℤ)^h := by
    rw [hv,abs_mul,abs_of_pos hq'] at hc
    exact lt_of_mul_lt_mul_left hc hq'.le
  rw [hv,← mul_assoc] at e
  obtain ⟨ht0,hu0,hv0⟩ := reserved_levels (f := f) inter_subset_right inter_subset_right
    (hdis.mono inter_subset_left inter_subset_left) hr.1 hr.2.1 (mul_ne_zero hw hq'.ne') hv' hr.2.2 e
  have hc0 : c = 0 := by rw [hv,hv0,mul_zero]
  have hb' : (t ∩ L).card = (u ∩ L).card := by unfold c at hc0; omega
  have j1 : t ∩ H = u ∩ H := singleton_eq (center_singleton ht0) (center_singleton hu0) hb
  rw [union_comm] at ht0 hu0
  have j2 : t ∩ L = u ∩ L := singleton_eq (center_singleton ht0) (center_singleton hu0) hb'
  have h1 : t ∩ H ∪ t ∩ L = t := by rw [← inter_union_distrib_left,inter_eq_left.2 ht]
  have h2 : u ∩ H ∪ u ∩ L = u := by rw [← inter_union_distrib_left,inter_eq_left.2 hu']
  exact hne (h1.symm.trans (by rw [j1,j2,h2]))

private lemma modular_centers {T U : Finset ℝ} {z w : ℝ} {g : ℝ → ℤ} {h : ℕ}
    {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ insert z T ∪ insert w U, ∀ u ⊆ insert z T ∪ insert w U,
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hw : g w ≠ 0)
    (hd : Disjoint (insert z T) (insert w U))
    (hu : (insert w U).card < q*2^h)
    (hs : (∑ x ∈ insert z T, |x-z|) + (∑ x ∈ insert w U, |x|) < z)
    (hf : ∀ t ⊆ insert z T ∪ insert w U, ∀ u ⊆ insert z T ∪ insert w U,
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, g x) = ∑ x ∈ u, g x)
    (hr : let f := fun x => if x ∈ insert z T then g x-g z else g x-g w
          Set.InjOn (fun x => padicValInt 2 (f x)) (↑(T ∪ U) : Set ℝ) ∧
          (∀ x ∈ T ∪ U, f x ≠ 0) ∧
          ∀ x ∈ T ∪ U, padicValInt 2 (f x) ∉ Ico (padicValInt 2 (g w*q)) (padicValInt 2 (g w*q)+h)) :
    AddDissociated (↑(insert z T ∪ insert w U) : Set ℝ) := by
  apply flex_centers hq hmod hw hd _ hf hr
  intro H L t ht u hu' hdis he
  refine ⟨split_balance hd ht hu' hdis hs he,?_⟩
  have hu1 : ((u ∩ L).card:ℤ) < (q:ℤ)*2^h := by
    exact_mod_cast (card_le_card (show u ∩ L ⊆ L from inter_subset_right)).trans_lt hu
  have ht1 : ((t ∩ L).card:ℤ) < (q:ℤ)*2^h := by
    exact_mod_cast (card_le_card (show t ∩ L ⊆ L from inter_subset_right)).trans_lt hu
  rw [abs_lt]
  omega

private lemma joint_levels {T U : Finset ℝ} {z w : ℝ} {g : ℝ → ℤ} {F : Finset ℕ}
    (hd : Disjoint (insert z T) (insert w U))
    (ht : Set.InjOn (fun x => padicValInt 2 (g x-g z)) T)
    (hu : Set.InjOn (fun x => padicValInt 2 (g x-g w)) U)
    (hnt : ∀ x ∈ T, g x ≠ g z) (hnu : ∀ x ∈ U, g x ≠ g w)
    (hrt : ∀ x ∈ T, padicValInt 2 (g x-g z) ∉ F)
    (hru : ∀ x ∈ U, padicValInt 2 (g x-g w) ∉ F ∪ T.image (fun x => padicValInt 2 (g x-g z))) :
    let f := fun x => if x ∈ insert z T then g x-g z else g x-g w
    Set.InjOn (fun x => padicValInt 2 (f x)) (↑(T ∪ U) : Set ℝ) ∧
      (∀ x ∈ T ∪ U, f x ≠ 0) ∧ ∀ x ∈ T ∪ U, padicValInt 2 (f x) ∉ F := by
  intro f
  have et (x : ℝ) (hx : x ∈ T) : f x = g x-g z := if_pos (mem_insert_of_mem hx)
  have eu (x : ℝ) (hx : x ∈ U) : f x = g x-g w :=
    if_neg (disjoint_right.1 hd (mem_insert_of_mem hx))
  have cross (x y : ℝ) (hx : x ∈ T) (hy : y ∈ U) :
      padicValInt 2 (f x) ≠ padicValInt 2 (f y) := by
    rw [et _ hx,eu _ hy]
    intro h
    exact hru y hy (mem_union_right _ (mem_image.2 ⟨x,hx,h⟩))
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy h
    change padicValInt 2 (f x) = padicValInt 2 (f y) at h
    rcases mem_union.1 hx with h1 | h1 <;> rcases mem_union.1 hy with h2 | h2
    · rw [et _ h1,et _ h2] at h
      exact ht h1 h2 h
    · exact (cross x y h1 h2 h).elim
    · exact (cross y x h2 h1 h.symm).elim
    · rw [eu _ h1,eu _ h2] at h
      exact hu h1 h2 h
  · intro x hx
    rcases mem_union.1 hx with h | h
    · rw [et _ h]; exact sub_ne_zero.2 (hnt x h)
    · rw [eu _ h]; exact sub_ne_zero.2 (hnu x h)
  · intro x hx
    rcases mem_union.1 hx with h | h
    · rw [et _ h]; exact hrt x h
    · rw [eu _ h]; exact fun hm => hru x h (mem_union_left _ hm)

-- The material from the small-dimensional parity argument is due to @Yass89.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44d1acef518f262f14d8b37294c5f4081316a9ed/reductions/Erdos963.erdos_963.variants.positive.R1.lean#L68-L855 (via LTS Wiki)
-- We include these private lemmas because the required import is the sibling R2.
section DissociationTools

/- Dissociation helpers. -/

/-- Adding to a dissociated set `B` an element `x` that is not of the form `Σ t − Σ u` (`t, u ⊆ B`
disjoint) keeps it dissociated. -/
private theorem dissociated_insert {B : Finset ℝ} {x : ℝ} (hB : AddDissociated (B : Set ℝ))
    (hx : ¬ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧ x = ∑ y ∈ t, y - ∑ y ∈ u, y) :
    AddDissociated ((insert x B : Finset ℝ) : Set ℝ) := by
  by_contra h
  obtain ⟨t, u, ht, hu, hd, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 h
  rw [Finset.coe_subset] at ht hu
  have sub_of : ∀ s : Finset ℝ, s ⊆ insert x B → x ∉ s → s ⊆ B := by
    intro s hs hxs y hy
    rcases Finset.mem_insert.1 (hs hy) with h' | h'
    · exact absurd (h' ▸ hy) hxs
    · exact h'
  by_cases hxt : x ∈ t
  · have hxu : x ∉ u := Finset.disjoint_left.1 hd hxt
    apply hx
    refine ⟨u, sub_of _ hu hxu, t.erase x,
      sub_of _ ((Finset.erase_subset _ _).trans ht) (Finset.notMem_erase _ _),
      Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd.symm, ?_⟩
    have := Finset.add_sum_erase t (fun y ↦ y) hxt
    linarith
  · by_cases hxu : x ∈ u
    · apply hx
      refine ⟨t, sub_of _ ht hxt, u.erase x,
        sub_of _ ((Finset.erase_subset _ _).trans hu) (Finset.notMem_erase _ _),
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd, ?_⟩
      have := Finset.add_sum_erase u (fun y ↦ y) hxu
      linarith
    · exact hne (hB (Finset.coe_subset.2 (sub_of _ ht hxt)) (Finset.coe_subset.2 (sub_of _ hu hxu)) hsum)

end DissociationTools

/-- Every element of `B` is a signed sum of `B`. -/
private theorem ss_self {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {B : Finset ℝ} {b : ℝ} (hb : b ∈ B) : b ∈ SS B :=
  (hSS B b).2 ⟨{b}, Finset.singleton_subset_iff.2 hb, ∅, Finset.empty_subset _,
    Finset.disjoint_empty_right _, by simp⟩

/-- A signed sum of `B ∪ {b}` is `s`, `s + b` or `s − b` for a signed sum `s` of `B`. -/
private theorem ss_insert {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {B : Finset ℝ} {b x : ℝ} (hx : x ∈ SS (insert b B)) :
    x ∈ SS B ∨ x - b ∈ SS B ∨ x + b ∈ SS B := by
  obtain ⟨t, ht, u, hu, hd, rfl⟩ := (hSS _ x).1 hx
  have sub_of : ∀ s : Finset ℝ, s ⊆ insert b B → b ∉ s → s ⊆ B := by
    intro s hs hbs y hy
    rcases Finset.mem_insert.1 (hs hy) with h' | h'
    · exact absurd (h' ▸ hy) hbs
    · exact h'
  by_cases hbt : b ∈ t
  · have hbu : b ∉ u := Finset.disjoint_left.1 hd hbt
    right; left
    refine (hSS B _).2 ⟨t.erase b, sub_of _ ((Finset.erase_subset _ _).trans ht)
      (Finset.notMem_erase _ _), u, sub_of _ hu hbu,
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd, ?_⟩
    have := Finset.add_sum_erase t (fun y ↦ y) hbt
    linarith
  · by_cases hbu : b ∈ u
    · right; right
      refine (hSS B _).2 ⟨t, sub_of _ ht hbt, u.erase b,
        sub_of _ ((Finset.erase_subset _ _).trans hu) (Finset.notMem_erase _ _),
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd, ?_⟩
      have := Finset.add_sum_erase u (fun y ↦ y) hbu
      linarith
    · left; exact (hSS B _).2 ⟨t, sub_of _ ht hbt, u, sub_of _ hu hbu, hd, rfl⟩

-- A translate of the signed sums of the two groups has at most one
-- point in a separated set whose diameter is at most z - 2 R.
private lemma narrow_spectrum {H L : Finset ℝ} {z R : ℝ}
    (hd : Disjoint H L) (hs : (∑ x ∈ H, |x-z|) + (∑ x ∈ L, |x|) < R)
    {t u : Finset ℝ} (ht : t ⊆ H ∪ L) (hu : u ⊆ H ∪ L) (htu : Disjoint t u) :
    ∃ c : ℤ, |((∑ x ∈ t, x) - ∑ x ∈ u, x) - c*z| < R := by
  let f (x : ℝ) := if x ∈ H then x-z else x
  have hf : (∑ x ∈ H ∪ L, |f x|) < R := by
    rw [sum_union hd]
    convert hs using 2
    · exact sum_congr rfl (fun x hx => by simp [f,hx])
    · exact sum_congr rfl (fun x hx => by simp [f,disjoint_right.1 hd hx])
  have sumf {S : Finset ℝ} (hS : S ⊆ H ∪ L) :
      (∑ x ∈ S, f x) = (∑ x ∈ S, x) - (S ∩ H).card*z := by
    rw [split_sum f hd hS, split_sum (fun x => x) hd hS]
    have hh : (∑ x ∈ S ∩ H, f x) = ∑ x ∈ S ∩ H, (x-z) :=
      sum_congr rfl (fun x hx => if_pos (mem_inter.1 hx).2)
    have hl : (∑ x ∈ S ∩ L, f x) = ∑ x ∈ S ∩ L, x :=
      sum_congr rfl (fun x hx => if_neg (disjoint_right.1 hd (mem_inter.1 hx).2))
    rw [hh,hl,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have hb : |∑ x ∈ t, f x - ∑ x ∈ u, f x| < R := by
    apply lt_of_le_of_lt (abs_sub _ _)
    apply lt_of_le_of_lt (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
    rw [← sum_union htu]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (union_subset ht hu)
      (fun _ _ _ => abs_nonneg _)) hf
  rw [sumf ht,sumf hu] at hb
  refine ⟨((t ∩ H).card:ℤ) - (u ∩ H).card, ?_⟩
  push_cast
  convert hb using 2
  ring

private lemma spaced_translates {z R : ℝ} (hz : 0 < z) {P : Finset ℝ}
    (hP : ∀ x ∈ P, ∀ y ∈ P, x < y → x+2*R ≤ y ∧ y+2*R ≤ x+z)
    {X : Finset ℝ} (hX : ∀ a ∈ X, ∃ c : ℤ, |a - c*z| < R)
    (d : ℝ) : (P.filter (fun x => x-d ∈ X)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have opp (x : ℝ) (hx : x ∈ P.filter (fun w => w-d ∈ X))
      (y : ℝ) (hy : y ∈ P.filter (fun w => w-d ∈ X)) (hlt : x < y) : False := by
    obtain ⟨xP,xX⟩ := mem_filter.mp hx
    obtain ⟨yP,yX⟩ := mem_filter.mp hy
    obtain ⟨i,hi⟩ := hX _ xX
    obtain ⟨j,hj⟩ := hX _ yX
    obtain ⟨hu,hv⟩ := hP x xP y yP hlt
    obtain ⟨h1,h2⟩ := abs_lt.mp hi
    obtain ⟨h3,h4⟩ := abs_lt.mp hj
    rcases lt_or_ge i j with hij | hij
    · have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith only [mul_le_mul_of_nonneg_right h hz.le,hv,h2,h3]
    · linarith only [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ i by exact_mod_cast hij) hz.le,hu,h1,h4]
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (opp y hy x hx)) (le_of_not_gt (opp x hx y hy))

private lemma add_spaced {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y)
    {B P : Finset ℝ} (hb : AddDissociated (B : Set ℝ))
    (hc : ∀ d : ℝ, (P.filter (fun x => x-d ∈ SS B)).card ≤ 1)
    (j : ℕ) (hj : ∀ i < j, 3^i < P.card) :
    ∃ D ⊆ B ∪ P, D.card = B.card+j ∧ AddDissociated (D : Set ℝ) ∧
      ∀ d : ℝ, (P.filter (fun x => x-d ∈ SS D)).card ≤ 3^j := by
  classical
  induction j with
  | zero => exact ⟨B,subset_union_left,rfl,hb,by simpa using hc⟩
  | succ j ih =>
    obtain ⟨D,hD,hcD,hd,hc'⟩ := ih (fun i hi => hj i (by omega))
    obtain ⟨x,hx,hout⟩ : ∃ x ∈ P, x ∉ SS D := by
      by_contra! hall
      have := hc' 0
      rw [filter_true_of_mem (fun x hx => by simpa using hall x hx : ∀ x ∈ P, x-0 ∈ SS D)] at this
      exact (hj j (by omega)).not_ge this
    have hx' : x ∉ D := fun h => hout (ss_self hSS h)
    refine ⟨insert x D,insert_subset (mem_union_right _ hx) hD,by
      rw [card_insert_of_notMem hx',hcD]; omega, dissociated_insert hd
      (fun he => hout ((hSS D x).2 he)), ?_⟩
    intro d
    let F (a : ℝ) := P.filter (fun y => y-a ∈ SS D)
    have hsub : P.filter (fun y => y-d ∈ SS (insert x D)) ⊆ F d ∪ F (d+x) ∪ F (d-x) := by
      intro y hy
      obtain ⟨hp,hy⟩ := mem_filter.mp hy
      rcases ss_insert hSS hy with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,by rwa [← sub_sub]⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,by rwa [show y-(d-x)=y-d+x by ring]⟩)
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) (hc' (d-x))).trans
    rw [pow_succ]
    unfold F
    have h1 := hc' d
    have h2 := hc' (d+x)
    omega

-- A lower center has no distance requirement. Strictly more than half
-- the earlier count already forces a branch of the required depth.
private lemma deep_center (L : Finset ℝ) {g : ℝ → ℤ} (hg : Set.InjOn g L)
    {b : ℝ} (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b)
    (m : ℕ) (hL : 2^m < 2*L.card) :
    ∃ w ∈ L, ∃ V ⊆ L.erase w, V.card = m ∧
      Set.InjOn (fun x => padicValInt 2 (g x - g w)) V := by
  let d (w : ℝ) := ((L.erase w).image (fun x => padicValInt 2 (g x-g w))).card
  obtain ⟨w,hw,hd⟩ : ∃ w ∈ L, m ≤ d w := by
    by_contra! hn
    have hx : (L.card:ℝ) ≤ ∑ z ∈ L, ((m-d z:ℕ):ℝ) := calc
      _ = ∑ _z ∈ L, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun z hz => by
        have := hn z hz
        exact_mod_cast (show 1 ≤ m-d z by omega)
    have h := hx.trans (total_deficit hg m 0)
    norm_num at h
    linarith only [h,show (2:ℝ)^m < 2*L.card by exact_mod_cast hL]
  have hh (x : ℝ) (hx : x ∈ L) : |x-w| ≤ b := abs_le.mpr
    ⟨by linarith [(hl x hx).1,(hl w hw).2],by linarith [(hl x hx).2,(hl w hw).1]⟩
  obtain ⟨V,hV,hv,hi,_⟩ := fill_to (T := ∅) (v := fun x => padicValInt 2 (g x-g w))
    hh (empty_subset _) (by simp) m (by simp) hd
  exact ⟨w,hw,V,hV,hv,hi⟩

private lemma attach_choice (L H P : Finset ℝ) {a b : ℝ}
    {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ H ∪ L, ∀ u ⊆ H ∪ L, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hlt : b < a) (hb : 0 < b)
    (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hh : ∀ x ∈ H, a ≤ x)
    (s t h j : ℕ) (ht : t+1 < q*2^h) (hL : 2^(s+t+h) < 2*L.card)
    (hchoose : ∀ g : ℝ → ℤ, Set.InjOn g H → ∀ F : Finset ℕ, F.card = h →
      ∃ z ∈ H, ∃ T ⊆ H.erase z, T.card = s ∧
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T ∧
        (∀ x ∈ T, padicValInt 2 (g x-g z) ∉ F) ∧ ∃ R : ℝ,
        (∑ x ∈ T, |x-z|)+((t:ℝ)+1)*b < R ∧ R ≤ z ∧
        (((∀ x ∈ P, ∀ y ∈ P, x < y → x+2*R ≤ y ∧ y+2*R ≤ x+a) ∧
           (∀ i < j, 3^i < P.card)) ∨ (j = 1 ∧ ∃ p ∈ P, R ≤ p ∧ p+R ≤ a))) :
    ∃ B ⊆ H ∪ L ∪ P, B.card = s+t+2+j ∧ AddDissociated (B : Set ℝ) := by
  classical
  obtain ⟨g,hg,hf⟩ := projection (insert 0 (H ∪ L))
  have h0 : g 0 = 0 := by
    simpa using hf {0} (singleton_subset_iff.2 (mem_insert_self _ _)) ∅ (empty_subset _) (by simp)
  have hh' : H ⊆ insert 0 (H ∪ L) := fun _ hx => mem_insert_of_mem (mem_union_left _ hx)
  have hl' : L ⊆ insert 0 (H ∪ L) := fun _ hx => mem_insert_of_mem (mem_union_right _ hx)
  obtain ⟨w,hw,V,hV,hv,hi⟩ := deep_center L (hg.mono (coe_subset.2 hl')) hl _ hL
  have hw0 : g w ≠ 0 := fun e => (hl w hw).1.ne' (hg (hl' hw) (mem_insert_self _ _) (e.trans h0.symm))
  let F := Ico (padicValInt 2 (g w*q)) (padicValInt 2 (g w*q)+h)
  have hF : F.card = h := by simp [F]
  obtain ⟨z,hz,T,hT,htc,hti,htr,R,hi',hR,hP⟩ :=
    hchoose g (hg.mono (coe_subset.2 hh')) F hF
  let D := T.image (fun x => padicValInt 2 (g x-g z))
  have hD : D.card = s := (card_image_of_injOn hti).trans htc
  obtain ⟨U,hUV,huc,hui,hur⟩ := choose_levels hi (F ∪ D) t (by
    have := card_union_le F D
    omega)
  have hU := hUV.trans hV
  have ht' : insert z T ⊆ H := insert_subset hz (hT.trans (erase_subset _ _))
  have hu' : insert w U ⊆ L := insert_subset hw (hU.trans (erase_subset _ _))
  have hd : Disjoint (insert z T) (insert w U) := by
    exact disjoint_left.2 fun x h1 h2 => hlt.not_ge ((hh x (ht' h1)).trans (hl x (hu' h2)).2)
  have htz : z ∉ T := fun h => (mem_erase.1 (hT h)).1 rfl
  have huw : w ∉ U := fun h => (mem_erase.1 (hU h)).1 rfl
  have hc : (insert w U).card = t+1 := by rw [card_insert_of_notMem huw,huc]
  have hsub : insert z T ∪ insert w U ⊆ H ∪ L := union_subset_union ht' hu'
  have he : (insert z T ∪ insert w U).card = s+t+2 := by
    rw [card_union_of_disjoint hd,card_insert_of_notMem htz,htc,hc]
    omega
  have hs : (∑ x ∈ insert z T, |x-z|) + (∑ x ∈ insert w U, |x|) < R := by
    have hu'' : (∑ x ∈ insert w U, |x|) ≤ ((t:ℝ)+1)*b := calc
      _ ≤ ∑ _x ∈ insert w U, b := sum_le_sum fun x hx => by
        rw [abs_of_pos (hl x (hu' hx)).1]
        exact (hl x (hu' hx)).2
      _ = _ := by rw [sum_const,nsmul_eq_mul,hc,Nat.cast_succ]
    rw [sum_insert htz,sub_self,abs_zero,zero_add]
    linarith only [hu'',hi']
  have hza := hh z hz
  have hdis : AddDissociated (↑(insert z T ∪ insert w U) : Set ℝ) := by
    apply modular_centers (g := g) (h := h) hq
      (fun _ ht _ hu => hmod _ (ht.trans hsub) _ (hu.trans hsub)) hw0 hd (hc.trans_lt ht) (hs.trans_le hR)
    · intro p hp q hq heq
      have hsub' : insert z T ∪ insert w U ⊆ insert 0 (H ∪ L) :=
        hsub.trans (subset_insert _ _)
      exact hf _ (hp.trans hsub') _ (hq.trans hsub') heq
    · apply joint_levels (F := F) hd hti hui _ _ htr hur
      · exact fun x hx e => (mem_erase.1 (hT hx)).1 (hg (hh' (mem_of_mem_erase (hT hx))) (hh' hz) e)
      · exact fun x hx e => (mem_erase.1 (hU hx)).1 (hg (hl' (mem_of_mem_erase (hU hx))) (hl' hw) e)
  let SS : Finset ℝ → Finset ℝ := fun B ↦
    ((B.powerset ×ˢ B.powerset).filter fun p ↦ Disjoint p.1 p.2).image fun p ↦
      ∑ y ∈ p.1, y - ∑ y ∈ p.2, y
  have hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y := by
    intro B x
    simp only [SS, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨t, u⟩, ⟨⟨ht, hu⟩, hd⟩, rfl⟩; exact ⟨t, ht, u, hu, hd, rfl⟩
    · rintro ⟨t, ht, u, hu, hd, rfl⟩; exact ⟨⟨t, u⟩, ⟨⟨ht, hu⟩, hd⟩, rfl⟩
  rcases hP with ⟨hP,hj⟩ | ⟨rfl,p,hp,hlo,hhi⟩
  · have htr' : ∀ d : ℝ, (P.filter (fun x => x-d ∈ SS (insert z T ∪ insert w U))).card ≤ 1 := by
      apply spaced_translates ((hb.trans hlt).trans_le hza) (R := R)
      · intro x hx y hy hxy
        exact ⟨(hP x hx y hy hxy).1,(hP x hx y hy hxy).2.trans (by linarith)⟩
      intro x hx
      obtain ⟨p,hp,q,hq,hdis',rfl⟩ := (hSS _ _).1 hx
      exact narrow_spectrum hd hs hp hq hdis'
    obtain ⟨B,hB,hbc,hbd,_⟩ := add_spaced hSS hdis htr' j hj
    exact ⟨B,hB.trans (union_subset_union hsub (Subset.refl _)),by rw [hbc,he],hbd⟩
  · let B := insert z T ∪ insert w U
    have hout : ¬ ∃ v ⊆ B, ∃ u ⊆ B, Disjoint v u ∧ p = ∑ y ∈ v, y - ∑ y ∈ u, y := by
      rintro ⟨v,hv,u,hu,hd',he'⟩
      obtain ⟨c,hc⟩ := narrow_spectrum hd hs hv hu hd'
      rw [← he'] at hc
      have hz0 : 0 < z := (hb.trans hlt).trans_le hza
      obtain ⟨h1,h2⟩ := abs_lt.mp hc
      rcases le_or_gt c 0 with h | h
      · have he : (c:ℝ) ≤ 0 := by exact_mod_cast h
        linarith only [h2,hlo,mul_nonpos_of_nonpos_of_nonneg he hz0.le]
      · have he : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
        linarith only [h1,hhi,hza,mul_le_mul_of_nonneg_right he hz0.le]
    have hnot : p ∉ B := fun h => hout ⟨{p},singleton_subset_iff.mpr h,∅,empty_subset _,
      by simp,by simp⟩
    exact ⟨insert p B,insert_subset (mem_union_right _ hp)
      (hsub.trans subset_union_left),by rw [card_insert_of_notMem hnot,show B.card=s+t+2 from he],
      dissociated_insert hdis hout⟩

private lemma attach_groups (L H P : Finset ℝ) {a b : ℝ}
    {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ H ∪ L, ∀ u ⊆ H ∪ L, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hlt : b < a) (hb : 0 < b)
    (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hh : ∀ x ∈ H, a ≤ x)
    (s t h j : ℕ) (ht : t+1 < q*2^h) (hL : 2^(s+t+h) < 2*L.card)
    (hchoose : ∀ g : ℝ → ℤ, Set.InjOn g H → ∀ F : Finset ℕ, F.card = h →
      ∃ z ∈ H, ∃ T ⊆ H.erase z, T.card = s ∧
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T ∧
        (∀ x ∈ T, padicValInt 2 (g x-g z) ∉ F) ∧ ∃ R : ℝ,
        (∑ x ∈ T, |x-z|)+((t:ℝ)+1)*b < R ∧ R ≤ z ∧
        ∀ x ∈ P, ∀ y ∈ P, x < y → x+2*R ≤ y ∧ y+2*R ≤ x+a)
    (hj : ∀ i < j, 3^i < P.card) :
    ∃ B ⊆ H ∪ L ∪ P, B.card = s+t+2+j ∧ AddDissociated (B : Set ℝ) := by
  apply attach_choice L H P hq hmod hlt hb hl hh s t h j ht hL
  intro g hg F hF
  obtain ⟨z,hz,T,hT,htc,hti,htr,R,hi',hR,hP⟩ := hchoose g hg F hF
  exact ⟨z,hz,T,hT,htc,hti,htr,R,hi',hR,Or.inl ⟨hP,hj⟩⟩

/-- One point in the gap between multiples of the upper center suffices. -/
theorem middle_extension (L H : Finset ℝ) {a b W R p : ℝ}
    (hb : 0 < b) (hW : 0 < W)
    (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hh : ∀ x ∈ H, a ≤ x ∧ x ≤ a+W)
    (s t h : ℕ) (ht : t+1 < 2^h) (hgap : 3*W+((t:ℝ)+1)*b ≤ R)
    (hL : 2^(s+t+h) < 2*L.card) (hne : H.Nonempty) (hH : s = 0 ∨ 2^(s+h) ≤ H.card)
    (hlo : R ≤ p) (hhi : p+R ≤ a) :
    ∃ B ⊆ H ∪ L ∪ {p}, B.card = s+t+2+1 ∧ AddDissociated (B : Set ℝ) := by
  have hr : b < R := by nlinarith [show (0:ℝ) ≤ t by positivity]
  have ha : R ≤ a := by linarith
  apply attach_choice L H {p} (q:=1) (by decide) (by simp) (hr.trans_le ha) hb hl
    (fun x hx => (hh x hx).1) s t h 1 (by simpa) hL
  intro g hg F hF
  obtain ⟨z,hz,T,hT,htc,hti,htr,hi'⟩ :
      ∃ z ∈ H, ∃ T ⊆ H.erase z, T.card = s ∧
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T ∧
        (∀ x ∈ T, padicValInt 2 (g x-g z) ∉ F) ∧ (∑ x ∈ T, |x-z|) < 3*W := by
    rcases hH with hs | hsize
    · obtain ⟨z,hz⟩ := hne
      exact ⟨z,hz,∅,empty_subset _,by simp [hs],by simp,by simp,by simp [hW]⟩
    obtain ⟨z,hz,Q,hQ,hqc,hqi,hdist⟩ := radius_three H hg hh hW _ hsize
    obtain ⟨T,hTQ,htc,hti,htr⟩ := choose_levels hqi F s (by omega)
    exact ⟨z,hz,T,hTQ.trans hQ,htc,hti,htr,
      (sum_le_sum_of_subset_of_nonneg hTQ (fun x _ _ => abs_nonneg _)).trans_lt hdist⟩
  exact ⟨z,hz,T,hT,htc,hti,htr,R,by linarith only [hi',hgap],ha.trans (hh z hz).1,
    Or.inr ⟨rfl,p,mem_singleton_self _,hlo,hhi⟩⟩

/-- Attach j additional elements to a dissociated set built at two scales.
Any signed sum of the original set lies within R of an integral multiple of
the upper center. This leaves room for repeated extension inside P. -/
theorem spaced_modular (L H P : Finset ℝ) {a b W R : ℝ}
    {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ H ∪ L, ∀ u ⊆ H ∪ L, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (ha : R ≤ a) (hb : 0 < b) (hW : 0 < W)
    (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hh : ∀ x ∈ H, a ≤ x ∧ x ≤ a+W)
    (s t h j : ℕ) (ht : t+1 < q*2^h) (hgap : 3*W+((t:ℝ)+1)*b ≤ R)
    (hL : 2^(s+t+h) < 2*L.card) (hne : H.Nonempty) (hH : s = 0 ∨ 2^(s+h) ≤ H.card)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x < y → x+2*R ≤ y ∧ y+2*R ≤ x+a)
    (hj : ∀ i < j, 3^i < P.card) :
    ∃ B ⊆ H ∪ L ∪ P, B.card = s+t+2+j ∧ AddDissociated (B : Set ℝ) := by
  have hlt : b < a := by nlinarith [show (0:ℝ) ≤ t by positivity]
  apply attach_groups L H P hq hmod hlt hb hl (fun x hx => (hh x hx).1) s t h j ht hL _ hj
  intro g hg F hF
  obtain ⟨z,hz,T,hT,htc,hti,htr,hi'⟩ :
      ∃ z ∈ H, ∃ T ⊆ H.erase z, T.card = s ∧
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T ∧
        (∀ x ∈ T, padicValInt 2 (g x-g z) ∉ F) ∧ (∑ x ∈ T, |x-z|) < 3*W := by
    rcases hH with hs | hsize
    · obtain ⟨z,hz⟩ := hne
      exact ⟨z,hz,∅,empty_subset _,by simp [hs],by simp,by simp,by simp [hW]⟩
    obtain ⟨z,hz,Q,hQ,hqc,hqi,hdist⟩ := radius_three H hg hh hW _ hsize
    obtain ⟨T,hTQ,htc,hti,htr⟩ := choose_levels hqi F s (by omega)
    exact ⟨z,hz,T,hTQ.trans hQ,htc,hti,htr,
      (sum_le_sum_of_subset_of_nonneg hTQ (fun x _ _ => abs_nonneg _)).trans_lt hdist⟩
  exact ⟨z,hz,T,hT,htc,hti,htr,R,by linarith only [hi',hgap],ha.trans (hh z hz).1,hP⟩

-- After paying for the lower points, the upper width may grow
-- in proportion to the distance from the translated origin.
private lemma shifted_group {A L H : Finset ℝ} {q : ℕ} (hq : 0 < q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hLA : L ⊆ A) (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hHA : H ⊆ A)
    (s t h : ℕ) (ht : t+1 < q*2^h) (hL : 2^(s+t+h) < 2*L.card)
    (hh : ∀ x ∈ H, ((t:ℝ)+1)*b+a ≤ x ∧ x ≤ ((t:ℝ)+1)*b+8/5*a)
    (hne : H.Nonempty) (hH : s = 0 ∨ 2^(s+h) ≤ H.card) :
    ∃ B ⊆ A, B.card = s+t+2 ∧ AddDissociated (B : Set ℝ) := by
  have hlt : b < ((t:ℝ)+1)*b+a := by nlinarith [show (0:ℝ) ≤ t by positivity]
  have hsub := union_subset hHA hLA
  suffices ∃ B ⊆ H ∪ L ∪ (∅ : Finset ℝ), B.card = s+t+2+0 ∧ AddDissociated (B : Set ℝ) by
    obtain ⟨B,hB,hbc,hbd⟩ := this
    exact ⟨B,hB.trans (union_subset hsub (empty_subset _)),hbc,hbd⟩
  apply attach_groups L H ∅ hq (fun _ ht _ hu => hmod _ (ht.trans hsub) _ (hu.trans hsub))
    hlt hb hl (fun x hx => (hh x hx).1) s t h 0 ht hL _ (by simp)
  intro g hg F hF
  rcases hH with hzero | hsize
  · obtain ⟨z,hz⟩ := hne
    exact ⟨z,hz,∅,empty_subset _,by simp [hzero],by simp,by simp,z,by
      rw [sum_empty]
      linarith only [ha,(hh z hz).1],le_rfl,by simp⟩
  obtain ⟨z,hz,Q,hQ,hqc,hqi,hdist⟩ :=
    shifted_radius H hg (c := -(((t:ℝ)+1)*b)) ha (fun x hx => by
      obtain ⟨h1,h2⟩ := hh x hx
      constructor <;> linarith) _ hsize
  obtain ⟨T,hTQ,htc,hti,htr⟩ := choose_levels hqi F s (by omega)
  have hi := (sum_le_sum_of_subset_of_nonneg hTQ (fun x _ _ => abs_nonneg _)).trans_lt hdist
  exact ⟨z,hz,T,hTQ.trans hQ,htc,hti,htr,z,by linarith only [hi],le_rfl,by simp⟩

theorem spaced_extension (L H P : Finset ℝ) {a b W R : ℝ}
    (ha : R ≤ a) (hb : 0 < b) (hW : 0 < W)
    (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hh : ∀ x ∈ H, a ≤ x ∧ x ≤ a+W)
    (s t h j : ℕ) (ht : t+1 < 2^h) (hgap : 3*W+((t:ℝ)+1)*b ≤ R)
    (hL : 2^(s+t+h) < 2*L.card) (hne : H.Nonempty) (hH : s = 0 ∨ 2^(s+h) ≤ H.card)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x < y → x+2*R ≤ y ∧ y+2*R ≤ x+a)
    (hj : ∀ i < j, 3^i < P.card) :
    ∃ B ⊆ H ∪ L ∪ P, B.card = s+t+2+j ∧ AddDissociated (B : Set ℝ) := by
  exact spaced_modular L H P (q:=1) (by decide) (by simp) ha hb hW hl hh s t h j
    (by simpa using ht) hgap hL hne hH hP hj

/-- Combine a narrow interval with a separated lower set. The loss h
only has to encode the number of generators chosen from the lower set. -/
theorem separated_intervals (L H : Finset ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ x ∈ L, 0 < x ∧ x ≤ b) (hh : ∀ x ∈ H, a ≤ x ∧ x ≤ a+a/8)
    (s t h : ℕ) (ht : t+1 < 2^h) (hgap : 2*((t:ℝ)+1)*b ≤ a)
    (hL : 2^(s+t+h) ≤ L.card) (hH : 2^(s+h) ≤ H.card) :
    ∃ B ⊆ H ∪ L, B.card = s+t+2 ∧ AddDissociated (B : Set ℝ) := by
  have hne : H.Nonempty := card_pos.mp ((show 0 < 2^(s+h) by positivity).trans_le hH)
  simpa using spaced_extension L H ∅ (a := a) (R := a) le_rfl hb (by positivity : 0 < a/8)
    hl hh s t h 0 ht (by linarith) (by
      have hpos : 0 < 2^(s+t+h) := by positivity
      omega) hne (Or.inr hH) (by simp) (by simp)

private lemma halve {G : Finset ℝ} {a W : ℝ} {q : ℕ}
    (hw : ∀ x ∈ G, a ≤ x ∧ x ≤ a + W) (hc : 2 * q ≤ G.card) :
    ∃ B ⊆ G, ∃ b : ℝ, q ≤ B.card ∧ ∀ x ∈ B, b ≤ x ∧ x ≤ b + W / 2 := by
  let p := fun x : ℝ => x ≤ a + W / 2
  have ht : (G.filter p).card + (G.filter fun x => ¬p x).card = G.card :=
    card_filter_add_card_filter_not _
  by_cases h : q ≤ (G.filter p).card
  · refine ⟨_, filter_subset p _, a, h, fun x hx => ?_⟩
    obtain ⟨hxG, hx'⟩ := mem_filter.1 hx
    exact ⟨(hw x hxG).1, hx'⟩
  · refine ⟨_, filter_subset (fun x => ¬p x) G, a + W / 2, by omega, fun x hx => ?_⟩
    obtain ⟨hxG, hx'⟩ := mem_filter.1 hx
    exact ⟨(not_le.1 hx').le, by linarith [(hw x hxG).2]⟩


-- Partition at a point of prescribed rank.
private lemma threshold_point (A : Finset ℝ) (n : ℕ) (hn : 0 < n) (hc : n ≤ A.card) :
    ∃ b ∈ A, n ≤ (A.filter (· ≤ b)).card ∧ (A.filter (· < b)).card < n := by
  let p := fun b => n ≤ (A.filter (· ≤ b)).card
  obtain ⟨M,hm,ht⟩ := exists_max_image A id (card_pos.1 (hn.trans_le hc))
  have hm' : M ∈ A.filter p := mem_filter.2 ⟨hm, by
    unfold p
    rw [filter_true_of_mem (fun x hx => show x ≤ M from ht x hx)]
    exact hc⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image (A.filter p) id ⟨M,hm'⟩
  refine ⟨b,(mem_filter.1 hb).1,(mem_filter.1 hb).2,?_⟩
  by_contra! h
  obtain ⟨x,hx,hmax⟩ := exists_max_image (A.filter (· < b)) id (card_pos.1 (hn.trans_le h))
  have hsub : A.filter (· < b) ⊆ A.filter (· ≤ x) :=
    fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1,hmax y hy⟩
  exact (mem_filter.1 hx).2.not_ge (hmin x (mem_filter.2 ⟨(mem_filter.1 hx).1,h.trans (card_le_card hsub)⟩))

private lemma rich_dyadic (r : ℕ) (hr : 0 < r) {X : Finset ℝ} {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ X, a < x ∧ x ≤ 2 ^ r * a)
    (q : ℕ) (hc : r*q ≤ X.card) :
    ∃ Y ⊆ X, ∃ b : ℝ, a ≤ b ∧ q ≤ Y.card ∧ ∀ x ∈ Y, b ≤ x ∧ x ≤ 2*b := by
  induction r, hr using Nat.le_induction generalizing X with
  | base =>
    exact ⟨X,Subset.rfl,a,le_rfl,by simpa using hc,
      fun x hx => ⟨(hw x hx).1.le, by simpa using (hw x hx).2⟩⟩
  | succ r hr ih =>
    let p := fun x : ℝ => x ≤ 2 ^ r * a
    have ht : (X.filter p).card + (X.filter fun x => ¬p x).card = X.card :=
      card_filter_add_card_filter_not _
    by_cases h : r*q ≤ (X.filter p).card
    · obtain ⟨Y,hY,b,hb,he,hy⟩ := ih
        (fun x hx => ⟨(hw x (mem_filter.1 hx).1).1,(mem_filter.1 hx).2⟩) h
      exact ⟨Y,hY.trans (filter_subset _ _),b,hb,he,hy⟩
    · rw [Nat.succ_mul] at hc
      refine ⟨_,filter_subset (fun x => ¬p x) X,2^r*a,
        le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num)),by omega,?_⟩
      intro x hx
      obtain ⟨hx, hp⟩ := mem_filter.1 hx
      refine ⟨(not_le.1 hp).le, ?_⟩
      simpa only [pow_succ', mul_assoc] using (hw x hx).2

private lemma rich_short (r : ℕ) (hr : 0 < r) {X : Finset ℝ} {a : ℝ} (ha : 0 < a)
    (hw : ∀ x ∈ X, a < x ∧ x ≤ 2 ^ r * a)
    (q : ℕ) (hc : (8*r)*q ≤ X.card) :
    ∃ Y ⊆ X, ∃ b : ℝ, a ≤ b ∧ q ≤ Y.card ∧ ∀ x ∈ Y, b ≤ x ∧ x ≤ b+b/8 := by
  obtain ⟨B,hB,b,hb,he,hbw⟩ := rich_dyadic r hr ha hw (2*(2*(2*q)))
    (by rwa [show r*(2*(2*(2*q))) = 8*r*q by ring])
  obtain ⟨C,hC,c,hc1,hcw⟩ := halve (a := b) (W := b)
    (fun x hx => ⟨(hbw x hx).1,by linarith [(hbw x hx).2]⟩) he
  obtain ⟨D,hD,d,hd1,hdw⟩ := halve hcw hc1
  obtain ⟨Y,hY,e,hy,hyw⟩ := halve hdw hd1
  refine ⟨Y,((hY.trans hD).trans hC).trans hB,max e b,hb.trans (le_max_right _ _),hy,?_⟩
  intro x hx
  refine ⟨max_le (hyw x hx).1 (hbw x (hC (hD (hY hx)))).1,?_⟩
  linarith [(hyw x hx).2,le_max_left e b,le_max_right e b]

private lemma log_room (h : ℕ) (hh : 5 ≤ h) : h+2 ≤ 2^(h-2) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [show h+1-2 = h-2+1 by omega,pow_succ]
    omega

private lemma high_remainder (A : Finset ℝ) (a b : ℝ) (q : ℕ) (hc : 4*q ≤ A.card)
    (hl : (A.filter (· < b)).card < 2*q)
    (hm : (A.filter fun x => b ≤ x ∧ x ≤ a).card ≤ q) :
    q ≤ (A.filter (a < ·)).card := by
  let p := fun x => x < b
  let m := fun x => b ≤ x ∧ x ≤ a
  have hs : A ⊆ A.filter p ∪ A.filter m ∪ A.filter (a < ·) := by
    intro x hx
    rcases lt_or_ge x b with he | he
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx,he⟩))
    rcases le_or_gt x a with h | h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx,he,h⟩))
    exact mem_union_right _ (mem_filter.2 ⟨hx,h⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (A.filter p) (A.filter m)
  unfold p m at h1 h2
  omega

private lemma pow_h_room (h : ℕ) (hh : 5 ≤ h) : 2*h ≤ 2^h := by
  have hm := log_room h hh
  rw [show h = h-2+2 by omega,pow_add]
  norm_num
  omega

/-- For k up to 2^r, a factor of 2^h suffices, where t can be taken equal
to 3 + ceil(log₂ r) and h to max 5 (ceil(log₂ (t+2))). -/
theorem two_scale_bound (A : Finset ℝ) (hp : ∀ x ∈ A, 0 < x)
    (r t h : ℕ) (hr : 0 < r) (hrt : 8*r ≤ 2^t) (ht : t+1 < 2^h) (hh : 5 ≤ h)
    (k : ℕ) (hk : k ≤ 2^r) (hc : 2^(k+h) ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  induction k generalizing A with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    by_cases he : k+1 < t+2
    · apply quantitative A hp h (by omega) (k+1) (by omega)
      rw [add_comm (k+1) h,pow_add] at hc
      exact (Nat.mul_le_mul_right _ (pow_h_room h hh)).trans hc
    let s := k+1-(t+2)
    have heq : k+1 = s+t+2 := by unfold s; omega
    let q := 2^(s+t+h)
    have hq : 0 < q := by unfold q; positivity
    have hq1 : 2^(k+h) = 2*q := by
      rw [show k+h = s+t+h+1 by omega,pow_succ']
    have hq2 : 4*q ≤ A.card := by
      rw [show k+1+h = k+h+1 by omega,pow_succ',hq1] at hc
      omega
    obtain ⟨b,hb,hl,hsmall⟩ := threshold_point A (2*q) (by omega) (by omega)
    have hb' := hp b hb
    obtain ⟨M,hm,hmax⟩ := exists_max_image A id ⟨b,hb⟩
    by_cases hmax' : 2^r*b < M
    · have hj : (k:ℝ) < (2:ℝ)^r := by exact_mod_cast hk
      exact extend_from_lower hp hm ((mul_lt_mul_of_pos_right hj hb').trans hmax')
        (ih _ (fun x hx => hp x (mem_filter.1 hx).1) (by omega) (hq1.trans_le hl))
    by_contra! hn
    let a := (2:ℝ)^(h+1)*b
    have ha : 0 < a := by unfold a; positivity
    have hmid : (A.filter fun x => b ≤ x ∧ x ≤ a).card ≤ q := by
      have e : (2:ℝ)^(h+2)*(b/2) = a := by
        unfold a
        rw [pow_succ (2:ℝ) (h+1)]
        ring
      have hmd := dyadic_slices hn (h+2) (filter_subset (fun x => b ≤ x ∧ x ≤ a) A)
        (half_pos hb') (fun x hx => by
          obtain ⟨_,h1,h2⟩ := mem_filter.1 hx
          exact ⟨by linarith,by rwa [e]⟩)
      apply hmd.trans
      unfold q
      rw [show s+t+h = (h-2)+(k+1) by omega,pow_add,pow_succ' 2 k,
        show 2*(h+2)*2^k = (h+2)*(2*2^k) by ring]
      exact Nat.mul_le_mul_right _ (log_room h hh)
    have hhi := high_remainder A a b q hq2 hsmall hmid
    have hbig : 8*r*2^(s+h) ≤ q := by
      unfold q
      rw [show s+t+h = t+(s+h) by omega,pow_add 2 t]
      exact Nat.mul_le_mul_right _ hrt
    have hba : b ≤ a := le_mul_of_one_le_left hb'.le (one_le_pow₀ (by norm_num))
    obtain ⟨H,hH,c,hc',hcH,hbounds⟩ := rich_short r hr ha (X := A.filter (a < ·))
      (fun x hx => ⟨(mem_filter.1 hx).2,(show x ≤ M from hmax x (mem_filter.1 hx).1).trans
        ((not_lt.1 hmax').trans (mul_le_mul_of_nonneg_left hba (by positivity)))⟩) _ (hbig.trans hhi)
    have hgap : 2*((t:ℝ)+1)*b ≤ c := by
      apply le_trans _ hc'
      unfold a
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast ht.le) (by norm_num)) hb'.le
    obtain ⟨B,hB,hbc,hbd⟩ := separated_intervals (A.filter (· ≤ b)) H (ha.trans_le hc') hb'
      (fun x hx => ⟨hp x (mem_filter.1 hx).1,(mem_filter.1 hx).2⟩)
      hbounds s t h ht hgap (show q ≤ _ by omega) hcH
    exact hn B (hB.trans (union_subset (hH.trans (filter_subset _ _)) (filter_subset _ _)))
      (hbc.trans heq.symm) hbd

open scoped Pointwise in
private lemma signs (n p k : ℕ) (h : 2*p ≤ n)
    (hpick : ∀ A : Finset ℝ, (∀ x ∈ A, 0 < x) → p ≤ A.card →
      ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ)) : k ≤ Erdos963.f n := by
  classical
  apply Erdos963.le_f
  intro A hn
  let X := A.erase 0
  let P := X.filter (0 < ·)
  let N := X.filter (fun x => ¬0 < x)
  have hs : P.card + N.card = X.card := card_filter_add_card_filter_not _
  have ht : A.card - 1 ≤ X.card := pred_card_le_card_erase
  by_cases hc : p ≤ P.card
  · obtain ⟨B, hB, he, hd⟩ :=
      hpick P (fun _ hx => (mem_filter.1 hx).2) hc
    exact ⟨B, hB.trans ((filter_subset _ _).trans (erase_subset _ _)), he.ge, hd⟩
  · have hc' : p ≤ (-N).card := by
      rw [card_neg]
      omega
    have hp : ∀ x ∈ -N, 0 < x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_neg.1 hx
      obtain ⟨hy, hl⟩ := mem_filter.1 hy
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hl) (mem_erase.1 hy).1)
    obtain ⟨B, hB, he, hd⟩ := hpick (-N) hp hc'
    refine ⟨-B, ?_, by rw [card_neg, he], ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_neg.1 hx
      obtain ⟨z, hz, rfl⟩ := mem_neg.1 (hB hy)
      rw [neg_neg]
      exact mem_of_mem_erase (mem_filter.1 hz).1
    · rw [coe_neg]
      exact hd.neg

/-- The same estimate for unrestricted real sets, at the cost of a factor two. -/
theorem unrestricted (n r k : ℕ) (hr : 0 < r) (hk : k ≤ 2 ^ r)
    (h : 4 * r * 2 ^ k ≤ n) : k ≤ Erdos963.f n := by
  apply signs n (2*r*2^k) k (by rwa [show 2*(2*r*2^k) = 4*r*2^k by ring])
  exact fun A hp => quantitative A hp r hr k hk

theorem unrestricted_two_scale (n r t h k : ℕ) (hr : 0 < r)
    (hrt : 8*r ≤ 2^t) (ht : t+1 < 2^h) (hh : 5 ≤ h) (hk : k ≤ 2^r)
    (hn : 2^(k+h+1) ≤ n) : k ≤ Erdos963.f n := by
  apply signs n (2^(k+h)) k (by rwa [← pow_succ'])
  exact fun A hp => two_scale_bound A hp r t h hr hrt ht hh k hk

/-- A quadruple-logarithmic additive error in the original problem.
All ceilings, signs, zero, and the small values of n are included. -/
theorem four_log_bound (n : ℕ) :
    let m := Nat.log 2 n
    let r := max 1 (Nat.clog 2 m)
    m ≤ Erdos963.f n + max 5 (Nat.clog 2 (5 + Nat.clog 2 r)) + 1 := by
  intro m r
  let t := 3 + Nat.clog 2 r
  let h := max 5 (Nat.clog 2 (5 + Nat.clog 2 r))
  change m ≤ Erdos963.f n + h + 1
  by_cases he : h+1 < m
  · let k := m-(h+1)
    have hr : 0 < r := (show 0 < 1 by decide).trans_le (le_max_left _ _)
    have hrt : 8*r ≤ 2^t := by
      unfold t
      rw [pow_add]
      exact Nat.mul_le_mul_left 8 (Nat.le_pow_clog one_lt_two r)
    have ht : t+1 < 2^h := by
      have hn : 5 + Nat.clog 2 r ≤ 2^h := (Nat.le_pow_clog one_lt_two _).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      unfold t
      omega
    have hk : k ≤ 2^r := (Nat.sub_le m _).trans
      ((Nat.le_pow_clog one_lt_two m).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    have hn : n ≠ 0 := by
      intro h0
      simp [m,h0] at he
    have hpow : 2^(k+h+1) ≤ n := by
      rw [show k+h+1 = m by omega]
      exact Nat.pow_log_le_self _ hn
    have := unrestricted_two_scale n r t h k hr hrt ht (le_max_left _ _) hk hpow
    omega
  · omega

/-- In terms of m = floor(log₂ n), the error is at most
2 + ceil(log₂ ceil(log₂ m)). This applies even in the presence of 0 and opposite pairs. -/
theorem iterated_log_bound (n : ℕ) :
    Nat.log 2 n ≤ Erdos963.f n + 2 + Nat.clog 2 (Nat.clog 2 (Nat.log 2 n)) := by
  let m := Nat.log 2 n
  let r := Nat.clog 2 m
  let s := Nat.clog 2 r
  change m ≤ Erdos963.f n + 2 + s
  by_cases h : 2 + s < m
  · let k := m - (2 + s)
    have hm : 1 < m := by omega
    have hr : 0 < r := Nat.clog_pos one_lt_two hm
    have hk : k ≤ 2 ^ r := (Nat.sub_le m _).trans (Nat.le_pow_clog one_lt_two m)
    have hn : n ≠ 0 := by
      intro h0
      simp [m, h0] at hm
    have hb : 4 * r * 2 ^ k ≤ n := calc
      _ ≤ 2 ^ 2 * 2 ^ s * 2 ^ k := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_pow_clog one_lt_two r))
      _ = 2 ^ m := by rw [← pow_add, ← pow_add, show 2 + s + k = m by omega]
      _ ≤ n := Nat.pow_log_le_self _ hn
    have := unrestricted n r k hr hk hb
    omega
  · omega

private lemma interval_budget {S : Finset ℝ} {W : ℝ} {q : ℕ}
    (hs : ∀ X ⊆ S, ∀ a : ℝ, (∀ x ∈ X, a ≤ x ∧ x ≤ a+W) → X.card ≤ q)
    (n : ℕ) {X : Finset ℝ} (hX : X ⊆ S) (a : ℝ)
    (hw : ∀ x ∈ X, a ≤ x ∧ x < a+n*W) : X.card ≤ n*q := by
  induction n generalizing X with
  | zero =>
    have he : X = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (hw x hx).2.not_ge (by simpa using (hw x hx).1)
    simp [he]
  | succ n ih =>
    let p := fun x : ℝ => x < a+n*W
    have hc : (X.filter p).card + (X.filter fun x => ¬p x).card = X.card :=
      card_filter_add_card_filter_not _
    have h1 := ih ((filter_subset p X).trans hX)
      (fun x hx => ⟨(hw x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)
    have h2 := hs _ ((filter_subset (fun x => ¬p x) X).trans hX) (a+n*W)
      (fun x hx => by
        obtain ⟨hx,hp⟩ := mem_filter.mp hx
        have hh := (hw x hx).2
        rw [Nat.cast_succ] at hh
        exact ⟨not_lt.mp hp,by linarith⟩)
    rw [← hc,Nat.succ_mul]
    exact Nat.add_le_add h1 h2

-- Remove a short prefix at a time. The cardinality lost per chosen
-- element is bounded independently of the ratio of the largest to the smallest.
private lemma peel_prefix {S : Finset ℝ} {D : ℝ} (hd : 0 < D) {q N : ℕ} (hN : 0 < N)
    (hc : ∀ X ⊆ S, ∀ a : ℝ, (∀ x ∈ X, a ≤ x ∧ x < a+D) → X.card ≤ q)
    (r : ℕ) (hs : N+r*q ≤ S.card) :
    ∃ P ⊆ S, ∃ Y ⊆ S, P.card = r ∧ N ≤ Y.card ∧
      (∀ x ∈ P, ∀ y ∈ P, x < y → x+D ≤ y) ∧
      (∀ x ∈ P, ∀ y ∈ Y, x+D ≤ y) := by
  classical
  induction r generalizing S with
  | zero =>
    exact ⟨∅, empty_subset _, S, Subset.refl _, rfl, by simpa using hs, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a,ha,hmin⟩ := exists_min_image S id (card_pos.mp (by omega))
    let p := fun x : ℝ => x < a+D
    let R := S.filter fun x => ¬p x
    have hj : (S.filter p).card + R.card = S.card := card_filter_add_card_filter_not _
    have hsmall := hc _ (filter_subset p S) a (fun x hx =>
      ⟨hmin _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have hR : R ⊆ S := filter_subset _ _
    have hsep : ∀ x ∈ R, a+D ≤ x := fun x hx => not_lt.mp (mem_filter.mp hx).2
    rw [Nat.succ_mul] at hs
    obtain ⟨P,hP,Y,hY,hpc,hy,hpp,hpy⟩ := ih (S := R)
      (fun X hX => hc X (hX.trans hR)) (by omega)
    have ha' : a ∉ P := fun h => (lt_add_of_pos_right a hd).not_ge (hsep _ (hP h))
    refine ⟨insert a P,insert_subset ha (hP.trans hR),Y,hY.trans hR,
      by rw [card_insert_of_notMem ha',hpc],hy,?_,?_⟩
    · intro x hx y hyy hlt
      rcases mem_insert.mp hyy with he | hyP
      · exact (hlt.not_ge (he.trans_le (show a ≤ x from hmin _
          (insert_subset ha (hP.trans hR) hx)))).elim
      rcases mem_insert.mp hx with rfl | hx
      · exact hsep _ (hP hyP)
      exact hpp x hx y hyP hlt
    · intro x hx y hyy
      rcases mem_insert.mp hx with rfl | hx
      · exact hsep _ (hY hyy)
      exact hpy x hx y hyy

private lemma stage_parameters (j : ℕ) :
    6+7*j+1 ≤ 7*2^j ∧ 6+7*j+1 < 2^(j+3) := by
  have ha : 6+7*j+1 ≤ 7*2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  rw [pow_add]
  norm_num
  omega

private lemma stage_budget (j s d v : ℕ) (hv : v ≤ 3) :
    2*4^(j+d) * (24*2^(s+(j+3-v))) + 2^(s+(6+7*j)+2+j+d+1+d-v-5*(j+1)) ≤
      2^(s+(6+7*j)+2+j+d+1+d-v-5*j) := by
  rw [show s+(6+7*j)+2+j+d+1+d-v-5*(j+1) = 2*(j+d)+(s+(j+3-v))+1 by omega,
      show s+(6+7*j)+2+j+d+1+d-v-5*j = 2*(j+d)+(s+(j+3-v))+6 by omega]
  rw [pow_add _ _ 1,pow_add _ _ 6,pow_add _ (2*(j+d)),pow_mul]
  norm_num
  ring_nf
  exact Nat.mul_le_mul_left _ (by decide : 50 ≤ 64)

private lemma stage_interval {A L S P : Finset ℝ} {b : ℝ} {k j d q v : ℕ}
    (hv : v ≤ 3) (hmodsize : 2^v ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b)
    (hL : L ⊆ A) (hl : ∀ x ∈ L, x ≤ b) (hlc : 2^(k+1-d-v) < 2*L.card)
    (hS : S ⊆ A) (hlo : ∀ x ∈ S, 16*(2^j*b) ≤ x)
    (hP : P ⊆ A) (hpc : ∀ i < j+d, 3^i < P.card)
    (hpp : ∀ x ∈ P, ∀ y ∈ P, x < y → x+32*(2^j*b) ≤ y)
    (hps : ∀ x ∈ P, ∀ y ∈ S, x+32*(2^j*b) ≤ y)
    (s t : ℕ) (he : k = s+t+2+(j+d)) (ht : t ≤ 6+7*j)
    {H : Finset ℝ} (hH : H ⊆ S) (hne : H.Nonempty)
    (hsize : s = 0 ∨ 2^(s+(j+3-v)) ≤ H.card)
    (hw : ∀ x ∈ H, ∀ y ∈ H, x ≤ y+3*(2^j*b)) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image H id hne
  obtain ⟨hpar,hroom⟩ := stage_parameters j
  have hscale : (t:ℝ)+1 ≤ 7*(2:ℝ)^j := by exact_mod_cast (show t+1 ≤ 7*2^j by omega)
  have hbudget : 3*(3*(2^j*b))+((t:ℝ)+1)*b ≤ 16*(2^j*b) := by
    linarith only [mul_le_mul_of_nonneg_right hscale hb.le]
  have hsep : ∀ x ∈ P, ∀ y ∈ P, x < y →
      x+2*(16*(2^j*b)) ≤ y ∧ y+2*(16*(2^j*b)) ≤ x+a := by
    intro x hx y hy hxy
    exact ⟨by linarith only [hpp x hx y hy hxy],
      by linarith only [hps y hy a (hH ha),hp x (hP hx)]⟩
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hmodsize
  have hstep : t+1 < q*2^(j+3-v) := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hmodsize)
    rw [← pow_add,show v+(j+3-v)=j+3 by omega]
    omega
  have hinc : H ∪ L ⊆ A := union_subset (hH.trans hS) hL
  obtain ⟨B,hB,hbc,hbd⟩ := spaced_modular L H P hq
    (fun _ hu _ hw' => hmod _ (hu.trans hinc) _ (hw'.trans hinc)) (hlo a (hH ha)) hb
    (show 0 < 3*(2^j*b) by positivity)
    (fun x hx => ⟨hp x (hL hx),hl x hx⟩) (fun x hx => ⟨hmin x hx,hw x hx a ha⟩) s t
    (j+3-v) (j+d) hstep hbudget (by rwa [show s+t+(j+3-v) = k+1-d-v by omega])
    hne hsize hsep hpc
  exact ⟨B,hB.trans (union_subset (union_subset (hH.trans hS) hL) hP),hbc.trans he.symm,hbd⟩

private lemma stage_step {S : Finset ℝ} {b : ℝ} (hb : 0 < b) {k j s d v : ℕ} (hv : v ≤ 3)
    (hc : 2^(k+1+d-v-5*j) ≤ S.card) (he : k = s+(6+7*j)+2+j+d)
    (hs : ∀ X ⊆ S, ∀ a : ℝ, (∀ x ∈ X, a ≤ x ∧ x ≤ a+3*(2^j*b)) →
      X.card ≤ 2^(s+(j+3-v))) :
    ∃ P ⊆ S, ∃ Y ⊆ S, P.card = 2*4^(j+d) ∧ 2^(k+1+d-v-5*(j+1)) ≤ Y.card ∧
      (∀ x ∈ P, ∀ y ∈ P, x < y → x+32*(2^(j+1)*b) ≤ y) ∧
      ∀ x ∈ P, ∀ y ∈ Y, x+32*(2^(j+1)*b) ≤ y := by
  have hcost : 2^(k+1+d-v-5*(j+1)) + 2*4^(j+d) * (24*2^(s+(j+3-v))) ≤ S.card := by
    rw [add_comm]
    apply le_trans _ hc
    rw [he]
    exact stage_budget j s d v hv
  apply peel_prefix (by positivity) (by positivity) _ _ hcost
  intro X hX a hw
  apply interval_budget hs 24 hX a
  intro x hx
  have h := (hw x hx).2
  rw [pow_succ] at h
  refine ⟨(hw x hx).1,?_⟩
  norm_num
  linarith only [h,show 0 < 2^j*b by positivity]

/-- Multiscale extension. At stage j use up to 6+7j lower representatives.
A crowded interval gives the required set immediately. In the other case
we can afford to choose a new separated set, doubling the spacing. -/
theorem modular_prefix {A L : Finset ℝ} {b : ℝ} {k d q v : ℕ}
    (hv : v ≤ 3) (hmodsize : 2^v ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b)
    (hL : L ⊆ A) (hl : ∀ x ∈ L, x ≤ b) (hlc : 2^(k+1-d-v) < 2*L.card)
    (r j : ℕ) (he : k = r+2+j+d)
    {S P : Finset ℝ} (hS : S ⊆ A) (hlo : ∀ x ∈ S, 16*(2^j*b) ≤ x)
    (hc : 2^(k+1+d-v-5*j) ≤ S.card)
    (hP : P ⊆ A) (hpc : ∀ i < j+d, 3^i < P.card)
    (hpp : ∀ x ∈ P, ∀ y ∈ P, x < y → x+32*(2^j*b) ≤ y)
    (hps : ∀ x ∈ P, ∀ y ∈ S, x+32*(2^j*b) ≤ y) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  induction r using Nat.strong_induction_on generalizing j S P with
  | h r ih =>
    have hwin := stage_interval hv hmodsize hmod hp hb hL hl hlc hS hlo hP hpc hpp hps
    by_cases hr : r ≤ 6+7*j
    · obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2^(k+1+d-v-5*j) by positivity).trans_le hc)
      apply hwin 0 r (by omega) hr (singleton_subset_iff.mpr hx) (singleton_nonempty x) (Or.inl rfl)
      intro y hy z hz
      rw [mem_singleton.mp hy,mem_singleton.mp hz]
      exact le_add_of_nonneg_right (by positivity)
    by_contra! hn
    let s := r-(6+7*j)
    have heq : k = s+(6+7*j)+2+j+d := by unfold s; omega
    have hs : ∀ X ⊆ S, ∀ a : ℝ, (∀ x ∈ X, a ≤ x ∧ x ≤ a+3*(2^j*b)) →
        X.card ≤ 2^(s+(j+3-v)) := by
      intro X hX a hw
      by_contra! hh
      have hne := card_pos.mp ((show 0 < 2^(s+(j+3-v)) by positivity).trans hh)
      obtain ⟨B,hB,hbc,hbd⟩ := hwin s (6+7*j) (by omega) le_rfl hX hne (Or.inr hh.le)
        (fun x hx y hy => (hw x hx).2.trans (add_le_add_left (hw y hy).1 _))
      exact hn B hB hbc hbd
    obtain ⟨Q,hQ,Y,hY,hqc,hy,hqq,hqy⟩ := stage_step hb hv hc heq hs
    have hcount : ∀ i < j+1+d, 3^i < Q.card := by
      intro i hi
      rw [hqc]
      apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ j+d by omega))
      have h34 : 3^(j+d) ≤ (4:ℕ)^(j+d) := Nat.pow_le_pow_left (by decide) _
      have : 0 < (4:ℕ)^(j+d) := by positivity
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [hqc]; positivity)
    have hmin : ∀ y ∈ Y, 16*(2^(j+1)*b) ≤ y := by
      intro y hy'
      linarith only [hqy _ hx _ hy',hp x (hS (hQ hx)),show 0 < 2^(j+1)*b by positivity]
    obtain ⟨B,hB,hbc,hbd⟩ := ih (r-1) (by omega) (j+1) (by omega)
      (hY.trans hS) hmin hy (hQ.trans hS) hcount hqq hqy
    exact hn B hB hbc hbd

theorem prefix_extension {A L : Finset ℝ} {b : ℝ} {k d : ℕ}
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b)
    (hL : L ⊆ A) (hl : ∀ x ∈ L, x ≤ b) (hlc : 2^(k+1-d) < 2*L.card)
    (r j : ℕ) (he : k = r+2+j+d)
    {S P : Finset ℝ} (hS : S ⊆ A) (hlo : ∀ x ∈ S, 16*(2^j*b) ≤ x)
    (hc : 2^(k+1+d-5*j) ≤ S.card)
    (hP : P ⊆ A) (hpc : ∀ i < j+d, 3^i < P.card)
    (hpp : ∀ x ∈ P, ∀ y ∈ P, x < y → x+32*(2^j*b) ≤ y)
    (hps : ∀ x ∈ P, ∀ y ∈ S, x+32*(2^j*b) ≤ y) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  exact modular_prefix (k:=k) (d:=d) (v:=0) (q:=1) (by decide) (by decide) (by simp)
    hp hb hL hl hlc r j he hS hlo hc hP hpc hpp hps

/-- Failure at the exact threshold forces a packing restriction between
any two ranks. The parameters can be chosen after seeing the set. -/
theorem packing_obstruction {A : Finset ℝ} {k : ℕ} (hp : ∀ x ∈ A, 0 < x)
    (hn : ∀ B ⊆ A, B.card = k → ¬AddDissociated (B : Set ℝ))
    (j d : ℕ) (hj : 0 < j+d) (hk : j+d+2 ≤ k)
    (b c : ℝ) (hb : 0 < b)
    (hlo : 2^(k+1-d) < 2*(A.filter (· ≤ b)).card)
    (hhi : 2^(k+1+d-5*j) ≤ (A.filter (c ≤ ·)).card)
    (P : Finset ℝ) (hP : P ⊆ A)
    (hpc : ∀ x ∈ P, x+32*(2^j*b) ≤ c)
    (hpp : ∀ x ∈ P, ∀ y ∈ P, x < y → x+32*(2^j*b) ≤ y) :
    P.card ≤ 3^(j+d-1) := by
  by_contra! h
  have hc : ∀ i < j+d, 3^i < P.card := fun i hi =>
    (Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ j+d-1 by omega)).trans_lt h
  obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < (3:ℕ)^0 by decide).trans (hc 0 hj))
  have hmin : 16*(2^j*b) ≤ c := by
    linarith only [hp x (hP hx),hpc x hx,show 0 < 2^j*b by positivity]
  obtain ⟨B,hB,hbc,hbd⟩ := prefix_extension (k := k) (d := d) hp hb (filter_subset (· ≤ b) A)
    (fun x hx => (mem_filter.mp hx).2) hlo (k-(j+d+2)) j (by omega)
    (filter_subset (c ≤ ·) A) (fun y hy => hmin.trans (mem_filter.mp hy).2)
    hhi hP hc hpp (fun y hy z hz => (hpc y hy).trans (mem_filter.mp hz).2)
  exact hn B hB hbc hbd

-- Count successive intervals after translating their common origin to c.
private lemma geometric_count {A : Finset ℝ} {c r : ℝ} (hr : 0 < r) {q : ℕ}
    (hl : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a → (∀ x ∈ Y, c+a ≤ x ∧ x ≤ c+r*a) → Y.card ≤ q)
    {a : ℝ} (ha : 0 < a) (n : ℕ) {X : Finset ℝ} (hX : X ⊆ A)
    (hw : ∀ x ∈ X, c+a ≤ x ∧ x < c+r^n*a) : X.card ≤ n*q := by
  induction n generalizing X with
  | zero =>
    have he : X = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (hw x hx).2.not_ge (by simpa using (hw x hx).1)
    simp [he]
  | succ n ih =>
    let p (x : ℝ) := x < c+r^n*a
    have hc : (X.filter p).card + (X.filter fun x => ¬p x).card = X.card :=
      card_filter_add_card_filter_not _
    have h1 := ih ((filter_subset p X).trans hX)
      (fun x hx => ⟨(hw x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
    have h2 := hl _ ((filter_subset (fun x => ¬p x) X).trans hX) (r^n*a)
      (by positivity) (fun x hx => by
        obtain ⟨hx,hp⟩ := mem_filter.mp hx
        refine ⟨not_lt.mp hp,?_⟩
        simpa only [pow_succ',mul_assoc] using (hw x hx).2.le)
    rw [← hc,Nat.succ_mul]
    exact Nat.add_le_add h1 h2

private lemma start_tail {A : Finset ℝ} {m : ℕ}
    (hn : ∀ B ⊆ A, B.card = m+1 → ¬ AddDissociated (B : Set ℝ))
    (hc : 4*2^(m+1) ≤ A.card) :
    ∃ b ∈ A, 2^(m+1) < (A.filter (· ≤ b)).card ∧
      (0 < b → 2^m ≤ (A.filter (10*b ≤ ·)).card) := by
  obtain ⟨b,hb,h1,h2⟩ := threshold_point A (2^(m+1)+1) (by omega)
    (by have : 0 < 2^(m+1) := (by positivity); omega)
  refine ⟨b,hb,h1,?_⟩
  intro hb'
  let X := A.filter (fun x => b ≤ x ∧ x < 10*b)
  have hmid : X.card ≤ 5*2^m := by
    refine geometric_count (c := 0) (r := 8/5) (by norm_num) ?_ hb' 5 (filter_subset _ _) ?_
    · intro Y hY a ha hw
      by_contra! h
      obtain ⟨B,hB,hbc,hbd⟩ := short_interval Y ha (fun y hy => by
        obtain ⟨h3,h4⟩ := hw y hy
        constructor <;> linarith) m h.le
      exact hn B (hB.trans hY) hbc hbd
    · intro x hx
      obtain ⟨_,h3,h4⟩ := mem_filter.mp hx
      constructor <;> norm_num <;> linarith
  have hsub : A ⊆ A.filter (· < b) ∪ X ∪ A.filter (10*b ≤ ·) := by
    intro x hx
    rcases lt_or_ge x b with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    rcases lt_or_ge x (10*b) with he | he
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h,he⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
  have hj := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [pow_succ'] at hc h2
  omega

-- After subtracting 7b from both endpoints, each test interval
-- has ratio 4/3. The lower group uses at most seven points.
private lemma offset_bound {A L : Finset ℝ} {b : ℝ} {s : ℕ}
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b)
    (hL : L ⊆ A) (hl : ∀ x ∈ L, x ≤ b) (hc : 2^(s+8) < L.card)
    (hn : ∀ B ⊆ A, B.card = s+8 → ¬ AddDissociated (B : Set ℝ))
    (Y : Finset ℝ) (hY : Y ⊆ A) (a : ℝ) (ha : 0 < a)
    (hw : ∀ x ∈ Y, 7*b+a ≤ x ∧ x ≤ 7*b+(4/3)*a) :
    Y.card ≤ 2^(s+3) := by
  by_contra! hh
  have hsize : 2^(s+6+3) < 2*L.card := by
    rw [show s+6+3=s+8+1 by omega,pow_succ']
    omega
  have hne := card_pos.mp ((show 0 < 2^(s+3) by positivity).trans hh)
  obtain ⟨B,hB,hbc,hbd⟩ := spaced_extension L Y ∅ (a := 7*b+a) (R := 7*b+a)
    le_rfl hb (by positivity : 0 < a/3) (fun x hx => ⟨hp _ (hL hx),hl _ hx⟩)
    (fun x hx => ⟨(hw x hx).1,by linarith [(hw x hx).2]⟩) s 6 3 0 (by decide)
    (by norm_num; linarith) hsize hne (Or.inr hh.le) (by simp) (by simp)
  rw [union_empty] at hB
  exact hn B (hB.trans (union_subset hY hL)) (by omega) hbd

private lemma skip_bound {A : Finset ℝ} {b c r : ℝ} {q : ℕ} (hr : 0 < r)
    (hs : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a → (∀ x ∈ Y, c+a ≤ x ∧ x ≤ c+r*a) → Y.card ≤ q)
    {X : Finset ℝ} (hX : X ⊆ A) {x : ℝ} (hx : c < x) (hmin : ∀ y ∈ X, x ≤ y)
    (n : ℕ) (h : x+64*b ≤ c+r^n*(x-c)) :
    X.card ≤ n*q + (X.filter (x+64*b ≤ ·)).card := by
  let p : ℝ → Prop := (x+64*b ≤ ·)
  have hc : (X.filter p).card + (X.filter fun y => ¬p y).card = X.card :=
    card_filter_add_card_filter_not _
  have hsmall := geometric_count hr hs
    (sub_pos.mpr hx) n ((filter_subset (fun y => ¬p y) X).trans hX)
    (fun y hy => by
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact ⟨by linarith [hmin y hy],(lt_of_not_ge hy').trans_le h⟩)
  exact hc.ge.trans (by rw [add_comm]; exact Nat.add_le_add_right hsmall _)

private lemma start_pair {A S : Finset ℝ} {b c r u : ℝ} {q M : ℕ}
    (hb : 0 < b) (hr : 0 < r) (hcu : c < u) (hu : 0 < u) (hM : 0 < M)
    (hfirst : ∀ x : ℝ, u ≤ x → x+64*b ≤ c+r^11*(x-c))
    (hsecond : ∀ y : ℝ, u+64*b ≤ y → y+64*b ≤ c+r^3*(y-c))
    (hs : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a → (∀ x ∈ Y, c+a ≤ x ∧ x ≤ c+r*a) → Y.card ≤ q)
    (hS : S ⊆ A) (hlo : ∀ x ∈ S, u ≤ x) (hc : 14*q+M ≤ S.card) :
    ∃ P ⊆ A, ∃ Y ⊆ A, P.card = 2 ∧ M ≤ Y.card ∧
      (∀ y ∈ Y, 32*b ≤ y) ∧ (∀ x ∈ P, ∀ y ∈ P, x < y → x+64*b ≤ y) ∧
      ∀ x ∈ P, ∀ y ∈ Y, x+64*b ≤ y := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image S id (card_pos.mp (by omega))
  have hx' := hlo x hx
  let X := S.filter (x+64*b ≤ ·)
  have h1 : S.card ≤ 11*q+X.card := skip_bound hr hs hS (hcu.trans_le hx')
    hmin 11 (hfirst x hx')
  obtain ⟨y,hy,hmin'⟩ := exists_min_image X id (card_pos.mp (by omega))
  have hxy : x+64*b ≤ y := (mem_filter.mp hy).2
  have hlt : x < y := by linarith
  have hX : X ⊆ A := (filter_subset _ _).trans hS
  let Y := X.filter (y+64*b ≤ ·)
  have h2 : X.card ≤ 3*q+Y.card := skip_bound hr hs hX (by linarith : c < y)
    hmin' 3 (hsecond y (by linarith))
  refine ⟨{x,y},insert_subset (hS hx) (singleton_subset_iff.mpr (hX hy)),
    Y,(filter_subset _ _).trans hX,by simp [hlt.ne],by omega,?_,?_,?_⟩
  · intro z hz
    have h : y+64*b ≤ z := (mem_filter.mp hz).2
    linarith
  · intro u hu v hv h
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> linarith
  · intro u hu v hv
    have h : y+64*b ≤ v := (mem_filter.mp hv).2
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl <;> linarith

/-- A uniform threshold for positive sets. The first two removals are
controlled by geometric intervals centered at 7b. -/
theorem positive_constant (A : Finset ℝ) (hp : ∀ x ∈ A, 0 < x)
    (k : ℕ) (hc : 4*2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  by_cases hk : k < 2
  · exact quantitative A hp 2 (by decide) k (by omega) hc
  by_contra! hn
  obtain ⟨m,he⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  obtain ⟨b,hb,hlo,hhi⟩ := start_tail (m := m) (A := A) (he ▸ hn) (he ▸ hc)
  have hb' := hp b hb
  let L := A.filter (· ≤ b)
  let S := A.filter (10*b ≤ ·)
  have hl : 2^k < L.card := he.symm ▸ hlo
  have hl' : 2^(k+1-0) < 2*L.card := by rw [Nat.sub_zero,pow_succ']; omega
  have hs : 2^m ≤ S.card := hhi hb'
  by_cases hsmall : k < 8
  · obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2^m by positivity).trans_le hs)
    have hx' : 10*b ≤ x := (mem_filter.mp hx).2
    have hgap : 3*b+(((k-2:ℕ):ℝ)+1)*b ≤ x := by
      have ht : ((k-2:ℕ):ℝ) ≤ 5 := by exact_mod_cast (show k-2 ≤ 5 by omega)
      linarith [mul_le_mul_of_nonneg_right ht hb'.le]
    obtain ⟨B,hB,hbc,hbd⟩ := spaced_extension L {x} ∅ (a:=x) (R:=x) le_rfl hb' hb'
      (fun y hy => ⟨hp _ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
      (fun y hy => by rw [mem_singleton.mp hy]; exact ⟨le_rfl,le_add_of_nonneg_right hb'.le⟩)
      0 (k-2) 3 0 (by omega) hgap (by rwa [show 0+(k-2)+3 = k+1-0 by omega])
      (singleton_nonempty _) (Or.inl rfl) (by simp) (by simp)
    rw [union_empty] at hB
    exact hn B (hB.trans (union_subset (singleton_subset_iff.mpr (mem_filter.mp hx).1)
      (filter_subset _ _))) (by omega) hbd
  obtain ⟨s,he'⟩ : ∃ s, k = s+8 := ⟨k-8,by omega⟩
  have htest := offset_bound (L:=L) (s:=s) hp hb' (filter_subset _ _)
    (fun x hx => (mem_filter.mp hx).2) (he' ▸ hl) (he' ▸ hn)
  have hcount : 16*2^(s+3) ≤ S.card := by
    rw [show m = 4+(s+3) by omega,pow_add] at hs
    exact hs
  obtain ⟨P,hP,Y,hY,hpc,hy,hmin,hpp,hpy⟩ := start_pair (u:=10*b) hb' (by norm_num : (0:ℝ)<4/3)
    (by linarith) (by positivity) (by positivity : 0 < 2*2^(s+3))
    (fun x hx => by norm_num; linarith) (fun y hy => by norm_num; linarith)
    htest (filter_subset (10*b ≤ ·) A) (fun x hx => (mem_filter.mp hx).2) (le_trans (by omega) hcount)
  have hcount' : 2^(k+1+0-5*1) ≤ Y.card := by
    rw [show k+1+0-5*1 = s+3+1 by omega,pow_succ']
    exact hy
  obtain ⟨B,hB,hbc,hbd⟩ := prefix_extension (k:=k) (d:=0) hp hb' (filter_subset _ _)
    (fun x hx => (mem_filter.mp hx).2) hl' (k-3) 1 (by omega) hY
    (fun y hy' => by linarith [hmin y hy']) hcount' hP
    (fun i hi => by rw [hpc,show i = 0 by omega]; decide)
    (fun x hx y hy' h => by linarith [hpp x hx y hy' h])
    (fun x hx y hy' => by linarith [hpy x hx y hy'])
  exact hn B hB hbc hbd

/-- The original problem, including zero and arbitrary opposite pairs,
with an absolute additive error of three. -/
theorem constant_error (n : ℕ) : Nat.log 2 n ≤ Erdos963.f n + 3 := by
  let m := Nat.log 2 n
  by_cases hm : m ≤ 3
  · exact hm.trans (Nat.le_add_left _ _)
  let k := m-3
  have hn : n ≠ 0 := by intro h; simp [m,h] at hm
  have hs : 2*(4*2^k) ≤ n := calc
    _ = 2^3*2^k := by ring
    _ = 2^m := by rw [← pow_add,show 3+k = m by omega]
    _ ≤ n := Nat.pow_log_le_self _ hn
  have h := signs n (4*2^k) k hs (fun A hp => positive_constant A hp k)
  change m ≤ _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44d1acef518f262f14d8b37294c5f4081316a9ed/reductions/Erdos963.erdos_963.variants.positive.R1.lean#L68-L855 (via LTS Wiki)
-- Continued from @Yass89's parity argument above.
section ParityCharacter

/- Step 1: the parity character and the even/odd split. -/

/-- The additive group generated by a finite nonempty set `A` of positive reals carries an additive
`χ : G → ZMod 2` (extended by `0` outside `G`) that equals `1` on some element of `A`. -/
private theorem exists_parity_character (A : Finset ℝ) (hpos : ∀ a ∈ A, 0 < a) (hne : A.Nonempty) :
    ∃ (G : AddSubgroup ℝ) (χ : ℝ → ZMod 2), (∀ a ∈ A, a ∈ G) ∧
      (∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) ∧ ∃ o ∈ A, χ o = 1 := by
  classical
  let G := AddSubgroup.closure (A : Set ℝ)
  have : AddGroup.FG G := AddGroup.closure_finset_fg A
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : Module.IsTorsionFree ℤ G := inferInstance
  have : Module.Free ℤ G := inferInstance
  let bas := Module.Free.chooseBasis ℤ G
  obtain ⟨a0, ha0⟩ := hne
  have : Nontrivial G := ⟨⟨⟨a0, AddSubgroup.subset_closure ha0⟩, 0, fun h ↦
    (hpos a0 ha0).ne' (congrArg Subtype.val h)⟩⟩
  obtain ⟨i⟩ := bas.index_nonempty
  let χG : G →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (bas.coord i).toAddMonoidHom
  let χ : ℝ → ZMod 2 := fun x ↦ if h : x ∈ G then χG ⟨x, h⟩ else 0
  have hχ : ∀ x (h : x ∈ G), χ x = χG ⟨x, h⟩ := fun x h ↦ by simp only [χ, dif_pos h]
  refine ⟨G, χ, fun a ha ↦ AddSubgroup.subset_closure ha, fun x hx y hy ↦ ?_, ?_⟩
  · rw [hχ x hx, hχ y hy, hχ (x + y) (G.add_mem hx hy), ← map_add]; rfl
  · by_contra hall
    push Not at hall
    have h0 : ∀ a (ha : a ∈ A), χG ⟨a, AddSubgroup.subset_closure ha⟩ = 0 := by
      intro a ha
      have := hall a ha
      rw [hχ a (AddSubgroup.subset_closure ha)] at this
      generalize χG ⟨a, AddSubgroup.subset_closure ha⟩ = z at this ⊢
      fin_cases z
      · rfl
      · exact absurd rfl this
    have hzero : ∀ g : G, χG g = 0 := by
      rintro ⟨x, hx⟩
      induction hx using AddSubgroup.closure_induction with
      | mem x hx => exact h0 x hx
      | zero => exact map_zero χG
      | add x y hx hy ihx ihy =>
        have : (⟨x + y, G.add_mem hx hy⟩ : G) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, map_add, ihx, ihy, add_zero]
      | neg x hx ih =>
        have : (⟨-x, G.neg_mem hx⟩ : G) = -⟨x, hx⟩ := rfl
        rw [this, map_neg, ih, neg_zero]
    have := hzero (bas i)
    simp [χG, Module.Basis.coord_apply, Module.Basis.repr_self] at this

/-- `χ 0 = 0` for an additive `χ`. -/
private theorem chi_zero {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) : χ 0 = 0 := by
  have h := hχ 0 G.zero_mem 0 G.zero_mem
  rw [add_zero] at h
  calc χ 0 = χ 0 + χ 0 - χ 0 := by ring
    _ = 0 := by rw [← h, sub_self]

/-- `χ (−x) = χ x` (values in `ZMod 2`). -/
private theorem chi_neg {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {x : ℝ} (hx : x ∈ G) : χ (-x) = χ x := by
  have h := hχ x hx (-x) (G.neg_mem hx)
  rw [add_neg_cancel, chi_zero hχ] at h
  calc χ (-x) = χ x + χ (-x) - χ x := by ring
    _ = - χ x := by rw [← h]; ring
    _ = χ x := ZMod.neg_eq_self_mod_two _

/-- `χ` of a finite sum is the sum of the values. -/
private theorem chi_sum {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) :
    ∀ t : Finset ℝ, (∀ x ∈ t, x ∈ G) → χ (∑ x ∈ t, x) = ∑ x ∈ t, χ x := by
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simp [chi_zero hχ]
  | insert a s ha ih =>
    intro hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hχ a (hs a (Finset.mem_insert_self ..)) _
        (G.sum_mem fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)]

/-- An element with `χ = 1` can be added to a dissociated set on which `χ = 0`. -/
private theorem dissociated_insert_odd {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {D : Finset ℝ} {o : ℝ}
    (hDG : ∀ x ∈ D, x ∈ G) (hoG : o ∈ G) (hD0 : ∀ x ∈ D, χ x = 0) (ho : χ o = 1)
    (hD : AddDissociated (D : Set ℝ)) : AddDissociated ((insert o D : Finset ℝ) : Set ℝ) := by
  by_contra hnd
  obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
  rw [Finset.coe_subset] at ht hu
  have key : ∀ s : Finset ℝ, s ⊆ insert o D → χ (∑ x ∈ s, x) = if o ∈ s then 1 else 0 := by
    intro s hs
    have hsG : ∀ x ∈ s, x ∈ G := fun x hx ↦ by
      rcases Finset.mem_insert.1 (hs hx) with rfl | h
      · exact hoG
      · exact hDG x h
    rw [chi_sum hχ s hsG]
    split_ifs with hos
    · rw [← Finset.add_sum_erase s _ hos, ho, Finset.sum_eq_zero, add_zero]
      intro x hx
      have hx' := Finset.mem_erase.1 hx
      rcases Finset.mem_insert.1 (hs hx'.2) with h | h
      · exact absurd h hx'.1
      · exact hD0 x h
    · apply Finset.sum_eq_zero
      intro x hx
      rcases Finset.mem_insert.1 (hs hx) with rfl | h
      · exact absurd hx hos
      · exact hD0 x h
  have h1 := key t ht
  have h2 := key u hu
  rw [hsum, h2] at h1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hot : o ∈ t
  · have hou : o ∉ u := Finset.disjoint_left.1 htu hot
    rw [if_pos hot, if_neg hou] at h1
    exact h10 h1.symm
  · by_cases hou : o ∈ u
    · rw [if_neg hot, if_pos hou] at h1
      exact h10 h1
    · rw [Finset.subset_insert_iff_of_notMem hot] at ht
      rw [Finset.subset_insert_iff_of_notMem hou] at hu
      exact hne (hD (Finset.coe_subset.2 ht) (Finset.coe_subset.2 hu) hsum)

/-- The even/odd split: if every positive set with `d ≤ k` has at most `M` elements and every `χ`-odd positive
set (for any additive `χ`) with `d ≤ k + 1` has at most `N` elements, then every positive set with `d ≤ k + 1`
has at most `M + N` elements. -/
private theorem card_le_of_parity_split {k M N : ℕ}
    (hM : ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → (∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ k) →
      A.card ≤ M)
    (hN : ∀ (G : AddSubgroup ℝ) (χ : ℝ → ZMod 2), (∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) →
      ∀ O : Finset ℝ, (∀ o ∈ O, 0 < o ∧ o ∈ G ∧ χ o = 1) →
        (∀ B ⊆ O, AddDissociated (B : Set ℝ) → B.card ≤ k + 1) → O.card ≤ N)
    (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hdk : ∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ k + 1) : A.card ≤ M + N := by
  rcases A.eq_empty_or_nonempty with hAe | hne
  · rw [hAe]; simp
  obtain ⟨G, χ, hAG, hχ, o, hoA, ho⟩ := exists_parity_character A hA hne
  set O := A.filter fun a ↦ χ a = 1
  set E := A.filter fun a ↦ ¬ χ a = 1
  have hE : E.card ≤ M := by
    refine hM E (fun a ha ↦ hA a (Finset.mem_filter.1 ha).1) ?_
    intro D hDE hD
    have hoD : o ∉ D := fun h ↦ (Finset.mem_filter.1 (hDE h)).2 ho
    have hD0 : ∀ x ∈ D, χ x = 0 := by
      intro x hx
      have := (Finset.mem_filter.1 (hDE hx)).2
      generalize χ x = z at this ⊢
      fin_cases z
      · rfl
      · exact absurd rfl this
    have hins := dissociated_insert_odd hχ (fun x hx ↦ hAG x (Finset.mem_filter.1 (hDE hx)).1)
      (hAG o hoA) hD0 ho hD
    have := hdk (insert o D) (Finset.insert_subset hoA
      (fun x hx ↦ (Finset.mem_filter.1 (hDE hx)).1)) hins
    rw [Finset.card_insert_of_notMem hoD] at this
    omega
  have hO : O.card ≤ N := by
    refine hN G χ hχ O (fun a ha ↦ ⟨hA a (Finset.mem_filter.1 ha).1,
      hAG a (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩) ?_
    intro B hBO hB
    exact hdk B (hBO.trans (Finset.filter_subset _ _)) hB
  have hAOE : A ⊆ O ∪ E := by
    intro a ha
    by_cases h : χ a = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h⟩)
  have h1 := Finset.card_le_card hAOE
  have h2 := Finset.card_union_le O E
  omega

end ParityCharacter

section GreedyChain

/- Step 2: the greedy chain in a `χ`-odd set of small dimension

Throughout, `SS : Finset ℝ → Finset ℝ` is any function with `x ∈ SS B ↔ x = Σ t − Σ u` for some disjoint
`t, u ⊆ B` (the signed sums of `B`); here instantiated in `odd_card_le_small`. -/

/-- `0` is a signed sum. -/
private theorem ss_zero {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) (B : Finset ℝ) : (0 : ℝ) ∈ SS B :=
  (hSS B 0).2 ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _, by simp⟩

/-- Signed sums are monotone in the set. -/
private theorem ss_mono {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {B B' : Finset ℝ} (h : B ⊆ B') : SS B ⊆ SS B' := by
  intro x hx
  obtain ⟨t, ht, u, hu, hd, rfl⟩ := (hSS B x).1 hx
  exact (hSS B' _).2 ⟨t, ht.trans h, u, hu.trans h, hd, rfl⟩

/-- Signed sums are symmetric. -/
private theorem ss_neg {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {B : Finset ℝ} {x : ℝ} (hx : x ∈ SS B) : -x ∈ SS B := by
  obtain ⟨t, ht, u, hu, hd, rfl⟩ := (hSS B x).1 hx
  exact (hSS B _).2 ⟨u, hu, t, ht, hd.symm, by ring⟩

/-- The only signed sum of the empty set is `0`. -/
private theorem ss_empty {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {x : ℝ} (hx : x ∈ SS ∅) : x = 0 := by
  obtain ⟨t, ht, u, hu, -, rfl⟩ := (hSS ∅ x).1 hx
  rw [Finset.subset_empty.1 ht, Finset.subset_empty.1 hu]; simp

/-- For `B ⊆ G` with `χ = 1` on `B`, the value `Σ t − Σ u` lies in `G` and has parity `|t| + |u|`. -/
private theorem chi_signed_sum {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {B : Finset ℝ} (hB : ∀ x ∈ B, x ∈ G ∧ χ x = 1)
    {t u : Finset ℝ} (ht : t ⊆ B) (hu : u ⊆ B) :
    ∑ y ∈ t, y - ∑ y ∈ u, y ∈ G ∧ χ (∑ y ∈ t, y - ∑ y ∈ u, y) = ((t.card + u.card : ℕ) : ZMod 2) := by
  have htG : ∀ x ∈ t, x ∈ G := fun x hx ↦ (hB x (ht hx)).1
  have huG : ∀ x ∈ u, x ∈ G := fun x hx ↦ (hB x (hu hx)).1
  have hsG := G.sum_mem htG
  have huG' := G.sum_mem huG
  refine ⟨G.sub_mem hsG huG', ?_⟩
  rw [sub_eq_add_neg, hχ _ hsG _ (G.neg_mem huG'), chi_neg hχ huG', chi_sum hχ t htG, chi_sum hχ u huG,
    Finset.sum_congr rfl fun x hx ↦ (hB x (ht hx)).2, Finset.sum_congr rfl fun x hx ↦ (hB x (hu hx)).2]
  simp

/-- Parity recursion: for `B ⊆ G` with `χ = 1` on `B`, the even signed sums (`χ = 0`) number at most
`(3^|B| + (−1)^|B|)/2` and the odd ones at most `(3^|B| − (−1)^|B|)/2`. -/
private theorem card_even_odd_ss {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) :
    ∀ B : Finset ℝ, (∀ x ∈ B, x ∈ G ∧ χ x = 1) →
      2 * (((SS B).filter fun x ↦ χ x = 0).card : ℤ) ≤ 3 ^ B.card + (-1) ^ B.card ∧
      2 * (((SS B).filter fun x ↦ χ x = 1).card : ℤ) ≤ 3 ^ B.card - (-1) ^ B.card := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    have hS : SS ∅ = {0} := by
      ext x; constructor
      · intro hx; rw [ss_empty hSS hx]; exact Finset.mem_singleton_self 0
      · intro hx; rw [Finset.mem_singleton.1 hx]; exact ss_zero hSS ∅
    have he : ({0} : Finset ℝ).filter (fun x ↦ χ x = 0) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, -⟩; rfl
      · rintro rfl; exact ⟨rfl, chi_zero hχ⟩
    have ho : ({0} : Finset ℝ).filter (fun x ↦ χ x = 1) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; rw [chi_zero hχ]; decide
    rw [hS, he, ho]; simp
  | insert b B hbB ih =>
    intro hB
    obtain ⟨ihe, iho⟩ := ih fun x hx ↦ hB x (Finset.mem_insert_of_mem hx)
    obtain ⟨hbG, hb1⟩ := hB b (Finset.mem_insert_self ..)
    have hmemG : ∀ x ∈ SS (insert b B), x ∈ G := by
      intro x hx
      obtain ⟨t, ht, u, hu, -, rfl⟩ := (hSS _ x).1 hx
      exact (chi_signed_sum hχ hB ht hu).1
    have hmemG' : ∀ x ∈ SS B, x ∈ G := fun x hx ↦
      hmemG x (ss_mono hSS (Finset.subset_insert _ _) hx)
    -- `χ (x ± b) = χ x + 1`
    have hpm : ∀ x ∈ G, χ (x - b) = χ x + 1 ∧ χ (x + b) = χ x + 1 := by
      intro x hx
      refine ⟨?_, by rw [hχ x hx b hbG, hb1]⟩
      rw [sub_eq_add_neg, hχ x hx _ (G.neg_mem hbG), chi_neg hχ hbG, hb1]
    set Se := (SS B).filter fun x ↦ χ x = 0
    set So := (SS B).filter fun x ↦ χ x = 1
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hsub : ∀ c : ZMod 2, (SS (insert b B)).filter (fun x ↦ χ x = c) ⊆
        (SS B).filter (fun x ↦ χ x = c) ∪ ((SS B).filter (fun x ↦ χ x = c + 1)).image (· + b) ∪
          ((SS B).filter (fun x ↦ χ x = c + 1)).image (· - b) := by
      intro c x hx
      rw [Finset.mem_filter] at hx
      have hxG := hmemG x hx.1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      rcases ss_insert hSS hx.1 with h | h | h
      · exact Or.inl (Or.inl ⟨h, hx.2⟩)
      · refine Or.inl (Or.inr ⟨x - b, ⟨h, ?_⟩, by ring⟩)
        rw [(hpm x hxG).1, hx.2]
      · refine Or.inr ⟨x + b, ⟨h, ?_⟩, by ring⟩
        rw [(hpm x hxG).2, hx.2]
    have hcard : ∀ c : ZMod 2, ((SS (insert b B)).filter (fun x ↦ χ x = c)).card ≤
        ((SS B).filter (fun x ↦ χ x = c)).card + 2 * ((SS B).filter (fun x ↦ χ x = c + 1)).card := by
      intro c
      have h0 := Finset.card_le_card (hsub c)
      have h1 := Finset.card_union_le ((SS B).filter (fun x ↦ χ x = c) ∪
        ((SS B).filter (fun x ↦ χ x = c + 1)).image (· + b))
        (((SS B).filter (fun x ↦ χ x = c + 1)).image (· - b))
      have h2 := Finset.card_union_le ((SS B).filter (fun x ↦ χ x = c))
        (((SS B).filter (fun x ↦ χ x = c + 1)).image (· + b))
      have h3 := Finset.card_image_le (s := (SS B).filter (fun x ↦ χ x = c + 1)) (f := (· + b))
      have h4 := Finset.card_image_le (s := (SS B).filter (fun x ↦ χ x = c + 1)) (f := (· - b))
      omega
    have he := hcard 0
    have ho := hcard 1
    rw [zero_add] at he
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at ho
    rw [Finset.card_insert_of_notMem hbB, pow_succ, pow_succ]
    constructor
    · have : (((SS (insert b B)).filter fun x ↦ χ x = 0).card : ℤ) ≤ Se.card + 2 * So.card := by
        exact_mod_cast he
      linarith
    · have : (((SS (insert b B)).filter fun x ↦ χ x = 1).card : ℤ) ≤ So.card + 2 * Se.card := by
        exact_mod_cast ho
      linarith

/-- Symmetry: at most `(e + 1)/2` of the `e` even signed sums are `≥ 0`. -/
private theorem card_nonneg_even_ss {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {B : Finset ℝ} (hB : ∀ x ∈ B, x ∈ G ∧ χ x = 1) :
    2 * ((SS B).filter fun x ↦ 0 ≤ x ∧ χ x = 0).card ≤ ((SS B).filter fun x ↦ χ x = 0).card + 1 := by
  have hmemG : ∀ x ∈ SS B, x ∈ G := by
    intro x hx
    obtain ⟨t, ht, u, hu, -, rfl⟩ := (hSS _ x).1 hx
    exact (chi_signed_sum hχ hB ht hu).1
  set P := (SS B).filter fun x ↦ 0 < x ∧ χ x = 0
  have h0 : (SS B).filter (fun x ↦ 0 ≤ x ∧ χ x = 0) = insert 0 P := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, P]
    constructor
    · rintro ⟨hx, hx0, hχx⟩
      rcases hx0.lt_or_eq with h | h
      · exact Or.inr ⟨hx, h, hχx⟩
      · exact Or.inl h.symm
    · rintro (rfl | ⟨hx, hx0, hχx⟩)
      · exact ⟨ss_zero hSS B, le_refl 0, chi_zero hχ⟩
      · exact ⟨hx, hx0.le, hχx⟩
  have h0P : (0 : ℝ) ∉ P := by simp [P]
  have h2 : insert 0 P ∪ P.image Neg.neg ⊆ (SS B).filter (fun x ↦ χ x = 0) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_image] at hx
    rw [Finset.mem_filter]
    rcases hx with (rfl | hx) | ⟨y, hy, rfl⟩
    · exact ⟨ss_zero hSS B, chi_zero hχ⟩
    · exact ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.2⟩
    · rw [Finset.mem_filter] at hy
      exact ⟨ss_neg hSS hy.1, by rw [chi_neg hχ (hmemG y hy.1)]; exact hy.2.2⟩
  have hdisj : Disjoint (insert 0 P) (P.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    have hy0 := (Finset.mem_filter.1 hy).2.1
    rcases Finset.mem_insert.1 hx with h | h
    · linarith
    · have := (Finset.mem_filter.1 h).2.1; linarith
  have h3 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective,
    Finset.card_insert_of_notMem h0P] at h3
  rw [h0, Finset.card_insert_of_notMem h0P]
  omega

/-- Large even signed sums: if every element of `B` is positive and `< b`, `0 < b` and `|B| ≤ 4`, then at most
`8` even signed sums of `B` are `≥ 2b`, and none when `|B| ≤ 3`. -/
private theorem card_large_even_ss {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {B : Finset ℝ} (hB : ∀ x ∈ B, x ∈ G ∧ χ x = 1)
    (hBpos : ∀ x ∈ B, 0 < x) {b : ℝ} (hb : 0 < b) (hBb : ∀ x ∈ B, x < b) (hB4 : B.card ≤ 4) :
    (B.card = 4 → ((SS B).filter fun x ↦ 2 * b ≤ x ∧ χ x = 0).card ≤ 8) ∧
      (B.card ≠ 4 → ((SS B).filter fun x ↦ 2 * b ≤ x ∧ χ x = 0).card = 0) := by
  classical
  -- a large even signed sum uses all of `B`
  have key : ∀ x ∈ (SS B).filter (fun x ↦ 2 * b ≤ x ∧ χ x = 0),
      B.card = 4 ∧ ∃ t ⊆ B, x = 2 * ∑ y ∈ t, y - ∑ y ∈ B, y := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨t, ht, u, hu, hd, hxeq⟩ := (hSS B x).1 hx.1
    have hpar := (chi_signed_sum hχ hB ht hu).2
    rw [← hxeq, hx.2.2] at hpar
    have hev : Even (t.card + u.card) := (ZMod.natCast_eq_zero_iff_even).1 hpar.symm
    have htu : t.card + u.card ≤ B.card := by
      rw [← Finset.card_union_of_disjoint hd]; exact Finset.card_le_card (Finset.union_subset ht hu)
    have hu0 : 0 ≤ ∑ y ∈ u, y := Finset.sum_nonneg fun y hy ↦ (hBpos y (hu hy)).le
    have hsmall : t.card ≤ 2 → False := by
      intro ht2
      have hlt : ∑ y ∈ t, y < 2 * b := by
        rcases t.eq_empty_or_nonempty with he | hne
        · rw [he, Finset.sum_empty]; linarith
        · have := Finset.sum_lt_sum_of_nonempty hne fun y hy ↦ hBb y (ht hy)
          rw [Finset.sum_const, nsmul_eq_mul] at this
          have hc : (t.card : ℝ) ≤ 2 := by exact_mod_cast ht2
          nlinarith
      linarith [hx.2.1]
    have h4 : t.card + u.card = 4 := by
      obtain ⟨r, hr⟩ := hev
      by_contra hne
      have : t.card + u.card ≤ 2 := by omega
      exact hsmall (by omega)
    have hB4' : B.card = 4 := by omega
    have hunion : t ∪ u = B := Finset.eq_of_subset_of_card_le (Finset.union_subset ht hu)
      (by rw [Finset.card_union_of_disjoint hd]; omega)
    refine ⟨hB4', t, ht, ?_⟩
    have hsplit : ∑ y ∈ B, y = ∑ y ∈ t, y + ∑ y ∈ u, y := by
      rw [← hunion, Finset.sum_union hd]
    linarith
  refine ⟨fun h4 ↦ ?_, fun h4 ↦ ?_⟩
  · set f : Finset ℝ → ℝ := fun t ↦ 2 * ∑ y ∈ t, y - ∑ y ∈ B, y
    set Pp := B.powerset.filter fun t ↦ 0 < f t
    set Pn := B.powerset.filter fun t ↦ f t < 0
    have hsub : (SS B).filter (fun x ↦ 2 * b ≤ x ∧ χ x = 0) ⊆ Pp.image f := by
      intro x hx
      obtain ⟨-, t, ht, hxt⟩ := key x hx
      have hxpos : 0 < x := by have := (Finset.mem_filter.1 hx).2.1; linarith
      exact Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ht, by
        simp only [f]; rw [← hxt]; exact hxpos⟩, hxt.symm⟩
    -- complements pair positive values with negative ones
    have hcompl : ∀ t ⊆ B, f (B \ t) = - f t := by
      intro t ht
      simp only [f]
      have := Finset.sum_sdiff ht (f := fun y ↦ y)
      linarith
    have hmaps : ∀ t ∈ Pp, B \ t ∈ Pn := by
      intro t htP
      rw [Finset.mem_filter, Finset.mem_powerset] at htP ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [hcompl t htP.1]; linarith [htP.2]
    have hinj : Set.InjOn (fun t ↦ B \ t) ↑Pp := by
      intro t ht t' ht' he
      have h1 := (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1)
      have h2 := (Finset.mem_powerset.1 (Finset.mem_filter.1 ht').1)
      simp only at he
      rw [← Finset.sdiff_sdiff_eq_self h1, he, Finset.sdiff_sdiff_eq_self h2]
    have hPn := Finset.card_le_card_of_injOn (fun t ↦ B \ t) hmaps hinj
    have hdisj : Disjoint Pp Pn := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      have := (Finset.mem_filter.1 ht).2
      have := (Finset.mem_filter.1 ht').2
      linarith
    have hunion : (Pp ∪ Pn).card ≤ B.powerset.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ B.powerset)
        (Finset.filter_subset _ B.powerset))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powerset, h4] at hunion
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    norm_num at hunion
    omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact h4 (key x hx).1

/-- One step of the chain: if `b ∈ O` is not a signed sum of `B` and every element of `O` below `b` is one, the
elements of `O` that are signed sums of `B ∪ {b}` but not of `B` are `b + s` with `s ≥ 0` or `s − b` with `s ≥ 2b`,
where `s` is an even signed sum of `B`. -/
private theorem card_step {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {O B : Finset ℝ}
    (hO : ∀ o ∈ O, 0 < o ∧ o ∈ G ∧ χ o = 1) {b : ℝ} (hbO : b ∈ O)
    (hmin : ∀ a ∈ O, a < b → a ∈ SS B) :
    (O ∩ SS (insert b B)).card ≤ (O ∩ SS B).card + ((SS B).filter fun x ↦ 0 ≤ x ∧ χ x = 0).card +
      ((SS B).filter fun x ↦ 2 * b ≤ x ∧ χ x = 0).card := by
  obtain ⟨-, hbG, hb1⟩ := hO b hbO
  have hsub : O ∩ SS (insert b B) ⊆ (O ∩ SS B) ∪
      ((SS B).filter fun x ↦ 0 ≤ x ∧ χ x = 0).image (· + b) ∪
      ((SS B).filter fun x ↦ 2 * b ≤ x ∧ χ x = 0).image (· - b) := by
    intro a ha
    rw [Finset.mem_inter] at ha
    obtain ⟨haO, haS⟩ := ha
    obtain ⟨-, haG, ha1⟩ := hO a haO
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    rcases ss_insert hSS haS with h | h | h
    · exact Or.inl (Or.inl ⟨haO, h⟩)
    · by_cases hs : 0 ≤ a - b
      · have hχs : χ (a - b) = 0 := by
          rw [sub_eq_add_neg, hχ _ haG _ (G.neg_mem hbG), chi_neg hχ hbG, ha1, hb1]; decide
        exact Or.inl (Or.inr ⟨a - b, ⟨h, hs, hχs⟩, by ring⟩)
      · exact Or.inl (Or.inl ⟨haO, hmin a haO (by linarith)⟩)
    · by_cases hs : b ≤ a
      · have hχs : χ (a + b) = 0 := by rw [hχ _ haG _ hbG, ha1, hb1]; decide
        exact Or.inr ⟨a + b, ⟨h, by linarith, hχs⟩, by ring⟩
      · exact Or.inl (Or.inl ⟨haO, hmin a haO (by linarith)⟩)
  have h0 := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((O ∩ SS B) ∪
      ((SS B).filter fun x ↦ 0 ≤ x ∧ χ x = 0).image (· + b))
    (((SS B).filter fun x ↦ 2 * b ≤ x ∧ χ x = 0).image (· - b))
  have h2 := Finset.card_union_le (O ∩ SS B) (((SS B).filter fun x ↦ 0 ≤ x ∧ χ x = 0).image (· + b))
  have h3 := Finset.card_image_le (s := (SS B).filter fun x ↦ 0 ≤ x ∧ χ x = 0) (f := (· + b))
  have h4 := Finset.card_image_le (s := (SS B).filter fun x ↦ 2 * b ≤ x ∧ χ x = 0) (f := (· - b))
  omega

/-- The bound along a greedy chain `B` (each element of `B` lies outside the signed sums of the smaller elements
of `B`, and every element of `O` below it lies inside): `|O ∩ SS B| ≤ 0, 1, 2, 5, 12, 41` for `|B| = 0, …, 5`. -/
private theorem card_chain {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {O : Finset ℝ}
    (hO : ∀ o ∈ O, 0 < o ∧ o ∈ G ∧ χ o = 1) :
    ∀ j, j ≤ 5 → ∀ B ⊆ O, (∀ b ∈ B, b ∉ SS (B.filter (· < b)) ∧
      ∀ a ∈ O, a < b → a ∈ SS (B.filter (· < b))) → B.card = j →
        (j = 0 → (O ∩ SS B).card = 0) ∧ (j = 1 → (O ∩ SS B).card ≤ 1) ∧
        (j = 2 → (O ∩ SS B).card ≤ 2) ∧ (j = 3 → (O ∩ SS B).card ≤ 5) ∧
        (j = 4 → (O ∩ SS B).card ≤ 12) ∧ (j = 5 → (O ∩ SS B).card ≤ 41) := by
  intro j
  induction j with
  | zero =>
    intro _ B _ _ hc
    rw [Finset.card_eq_zero.1 hc]
    have : O ∩ SS ∅ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_inter] at hx
      have := ss_empty hSS hx.2
      exact absurd (hO x hx.1).1 (by rw [this]; exact lt_irrefl 0)
    rw [this, Finset.card_empty]; omega
  | succ j ih =>
    intro hj B hBO hgr hc
    have hne : B.Nonempty := Finset.card_pos.1 (by omega)
    set b := B.max' hne
    have hbB : b ∈ B := B.max'_mem hne
    set B' := B.erase b
    have hB'eq : B' = B.filter (· < b) := by
      ext x
      simp only [B', Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hxb, hx⟩; exact ⟨hx, lt_of_le_of_ne (B.le_max' x hx) hxb⟩
      · rintro ⟨hx, hxb⟩; exact ⟨hxb.ne, hx⟩
    have hB'O : B' ⊆ O := (Finset.erase_subset _ _).trans hBO
    have hgr' : ∀ c ∈ B', c ∉ SS (B'.filter (· < c)) ∧ ∀ a ∈ O, a < c → a ∈ SS (B'.filter (· < c)) := by
      intro c hc'
      have hcB := Finset.mem_of_mem_erase hc'
      have hcb : c < b := by rw [hB'eq] at hc'; exact (Finset.mem_filter.1 hc').2
      have hf : B'.filter (· < c) = B.filter (· < c) := by
        ext x; simp only [B', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, hx⟩, hxc⟩; exact ⟨hx, hxc⟩
        · rintro ⟨hx, hxc⟩; exact ⟨⟨(hxc.trans hcb).ne, hx⟩, hxc⟩
      rw [hf]; exact hgr c hcB
    have hcard' : B'.card = j := by rw [Finset.card_erase_of_mem hbB]; omega
    have ih' := ih (by omega) B' hB'O hgr' hcard'
    obtain ⟨hbS, hmin⟩ := hgr b hbB
    rw [← hB'eq] at hbS hmin
    have hBins : insert b B' = B := Finset.insert_erase hbB
    have hstep := card_step hSS hχ hO (hBO hbB) hmin
    rw [hBins] at hstep
    have hB'prop : ∀ x ∈ B', x ∈ G ∧ χ x = 1 := fun x hx ↦ ⟨(hO x (hB'O hx)).2.1, (hO x (hB'O hx)).2.2⟩
    have hpar := (card_even_odd_ss hSS hχ B' hB'prop).1
    have hnn := card_nonneg_even_ss hSS hχ hB'prop
    have hlarge := card_large_even_ss hSS hχ hB'prop (fun x hx ↦ (hO x (hB'O hx)).1)
      (hO b (hBO hbB)).1 (fun x hx ↦ by rw [hB'eq] at hx; exact (Finset.mem_filter.1 hx).2)
      (by omega)
    rw [hcard'] at hpar hlarge
    have hj4 : j ≤ 4 := by omega
    interval_cases j <;> norm_num at hpar <;> omega

/-- Existence of a greedy chain: for every `n` there is a greedy chain `B ⊆ O` that either covers `O` by its signed
sums or has at least `n` elements. -/
private theorem exists_chain {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) (O : Finset ℝ) :
    ∀ n : ℕ, ∃ B ⊆ O, (∀ b ∈ B, b ∉ SS (B.filter (· < b)) ∧
      ∀ a ∈ O, a < b → a ∈ SS (B.filter (· < b))) ∧ (O ⊆ SS B ∨ n ≤ B.card) := by
  classical
  intro n
  induction n with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, fun b hb ↦ absurd hb (Finset.notMem_empty b), Or.inr le_rfl⟩
  | succ n ih =>
    obtain ⟨B, hBO, hgr, hcov | hn⟩ := ih
    · exact ⟨B, hBO, hgr, Or.inl hcov⟩
    by_cases hcov : O ⊆ SS B
    · exact ⟨B, hBO, hgr, Or.inl hcov⟩
    have hR : (O.filter fun a ↦ a ∉ SS B).Nonempty := by
      rw [Finset.not_subset] at hcov
      obtain ⟨a, ha, haS⟩ := hcov
      exact ⟨a, Finset.mem_filter.2 ⟨ha, haS⟩⟩
    set b := (O.filter fun a ↦ a ∉ SS B).min' hR
    have hbmem := Finset.min'_mem _ hR
    rw [Finset.mem_filter] at hbmem
    obtain ⟨hbO, hbS⟩ := hbmem
    have hlow : ∀ a ∈ O, a < b → a ∈ SS B := by
      intro a ha hab
      by_contra haS
      have := Finset.min'_le (O.filter fun a ↦ a ∉ SS B) a (Finset.mem_filter.2 ⟨ha, haS⟩)
      linarith
    have hbB : b ∉ B := fun h ↦ hbS (ss_self hSS h)
    -- every old element is smaller than `b`
    have hgt : ∀ c ∈ B, c < b := by
      intro c hc
      rcases lt_or_ge c b with h | h
      · exact h
      · rcases h.lt_or_eq with h | h
        · exact absurd (ss_mono hSS (Finset.filter_subset _ B) ((hgr c hc).2 b hbO h)) hbS
        · have hbS' : b ∈ SS B := by rw [h]; exact ss_self hSS hc
          exact absurd hbS' hbS
    refine ⟨insert b B, Finset.insert_subset hbO hBO, ?_, Or.inr ?_⟩
    · intro c hc
      rcases Finset.mem_insert.1 hc with hcb | hc
      · rw [hcb]
        have hf : (insert b B).filter (· < b) = B := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx | hx, hxb⟩
            · rw [hx] at hxb; exact absurd hxb (lt_irrefl _)
            · exact hx
          · intro hx; exact ⟨Or.inr hx, hgt x hx⟩
        rw [hf]; exact ⟨hbS, hlow⟩
      · have hf : (insert b B).filter (· < c) = B.filter (· < c) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx | hx, hxc⟩
            · rw [hx] at hxc; exact absurd ((hgt c hc).trans hxc) (lt_irrefl _)
            · exact ⟨hx, hxc⟩
          · rintro ⟨hx, hxc⟩; exact ⟨Or.inr hx, hxc⟩
        rw [hf]; exact hgr c hc
    · rw [Finset.card_insert_of_notMem hbB]; omega

/-- A greedy chain is dissociated. -/
private theorem chain_dissociated {SS : Finset ℝ → Finset ℝ}
    (hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y) (O : Finset ℝ) :
    ∀ n : ℕ, ∀ B : Finset ℝ, B.card = n → (∀ b ∈ B, b ∉ SS (B.filter (· < b)) ∧
      ∀ a ∈ O, a < b → a ∈ SS (B.filter (· < b))) → AddDissociated (B : Set ℝ) := by
  intro n
  induction n with
  | zero => intro B hc _; rw [Finset.card_eq_zero.1 hc]; simp
  | succ n ih =>
    intro B hc hgr
    have hne : B.Nonempty := Finset.card_pos.1 (by omega)
    set b := B.max' hne
    have hbB : b ∈ B := B.max'_mem hne
    have hB'eq : B.erase b = B.filter (· < b) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hxb, hx⟩; exact ⟨hx, lt_of_le_of_ne (B.le_max' x hx) hxb⟩
      · rintro ⟨hx, hxb⟩; exact ⟨hxb.ne, hx⟩
    have hgr' : ∀ c ∈ B.erase b, c ∉ SS ((B.erase b).filter (· < c)) ∧
        ∀ a ∈ O, a < c → a ∈ SS ((B.erase b).filter (· < c)) := by
      intro c hc'
      have hcB := Finset.mem_of_mem_erase hc'
      have hcb : c < b := by rw [hB'eq] at hc'; exact (Finset.mem_filter.1 hc').2
      have hf : (B.erase b).filter (· < c) = B.filter (· < c) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, hx⟩, hxc⟩; exact ⟨hx, hxc⟩
        · rintro ⟨hx, hxc⟩; exact ⟨⟨(hxc.trans hcb).ne, hx⟩, hxc⟩
      rw [hf]; exact hgr c hcB
    have hd := ih (B.erase b) (by rw [Finset.card_erase_of_mem hbB]; omega) hgr'
    have hbS := (hgr b hbB).1
    rw [← hB'eq] at hbS
    have := dissociated_insert hd fun h ↦ hbS ((hSS _ b).2 h)
    rwa [Finset.insert_erase hbB] at this

/-- Small dimensions: a `χ`-odd set of positive reals with `d(O) ≤ k ≤ 5` has at most `1, 2, 5, 12, 41`
elements for `k = 1, …, 5`. -/
private theorem odd_card_le_small {G : AddSubgroup ℝ} {χ : ℝ → ZMod 2}
    (hχ : ∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) {O : Finset ℝ}
    (hO : ∀ o ∈ O, 0 < o ∧ o ∈ G ∧ χ o = 1) {k : ℕ} (hk : k ≤ 5)
    (hdk : ∀ B ⊆ O, AddDissociated (B : Set ℝ) → B.card ≤ k) :
    (k = 0 → O.card = 0) ∧ (k = 1 → O.card ≤ 1) ∧ (k = 2 → O.card ≤ 2) ∧ (k = 3 → O.card ≤ 5) ∧
      (k = 4 → O.card ≤ 12) ∧ (k = 5 → O.card ≤ 41) := by
  classical
  -- the signed sums of `B`, as an explicit finite set
  let SS : Finset ℝ → Finset ℝ := fun B ↦
    ((B.powerset ×ˢ B.powerset).filter fun p ↦ Disjoint p.1 p.2).image fun p ↦
      ∑ y ∈ p.1, y - ∑ y ∈ p.2, y
  have hSS : ∀ B : Finset ℝ, ∀ x : ℝ, x ∈ SS B ↔ ∃ t ⊆ B, ∃ u ⊆ B, Disjoint t u ∧
      x = ∑ y ∈ t, y - ∑ y ∈ u, y := by
    intro B x
    simp only [SS, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨t, u⟩, ⟨⟨ht, hu⟩, hd⟩, rfl⟩; exact ⟨t, ht, u, hu, hd, rfl⟩
    · rintro ⟨t, ht, u, hu, hd, rfl⟩; exact ⟨⟨t, u⟩, ⟨⟨ht, hu⟩, hd⟩, rfl⟩
  obtain ⟨B, hBO, hgr, hcov | hbig⟩ := exists_chain hSS O (O.card + 1)
  · have hBd := chain_dissociated hSS O B.card B rfl hgr
    have hBk := hdk B hBO hBd
    have hc := card_chain hSS hχ hO B.card (by omega) B hBO hgr rfl
    rw [Finset.inter_eq_left.2 hcov] at hc
    omega
  · have := Finset.card_le_card hBO; omega

/-- Small dimensions for all positive sets: `d(A) ≤ k ≤ 5` gives `|A| ≤ 0, 1, 3, 8, 20, 61`. -/
private theorem card_le_small : ∀ k, k ≤ 5 → ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) →
    (∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ k) →
      (k = 0 → A.card = 0) ∧ (k = 1 → A.card ≤ 1) ∧ (k = 2 → A.card ≤ 3) ∧ (k = 3 → A.card ≤ 8) ∧
        (k = 4 → A.card ≤ 20) ∧ (k = 5 → A.card ≤ 61) := by
  intro k
  induction k with
  | zero =>
    intro _ A hA hdk
    have : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have := hdk {a} (Finset.singleton_subset_iff.2 ha)
        (by rw [Finset.coe_singleton, addDissociated_singleton]; exact (hA a ha).ne')
      simp at this
    rw [this, Finset.card_empty]; omega
  | succ k ih =>
    intro hk A hA hdk
    -- `g(k + 1) ≤ g(k) + odd(k + 1)`, with the explicit values of both bounds
    have step : ∀ M N : ℕ,
        (∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → (∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ k) →
          A.card ≤ M) →
        (∀ (G : AddSubgroup ℝ) (χ : ℝ → ZMod 2), (∀ x ∈ G, ∀ y ∈ G, χ (x + y) = χ x + χ y) →
          ∀ O : Finset ℝ, (∀ o ∈ O, 0 < o ∧ o ∈ G ∧ χ o = 1) →
            (∀ B ⊆ O, AddDissociated (B : Set ℝ) → B.card ≤ k + 1) → O.card ≤ N) →
        A.card ≤ M + N := fun M N hM hN ↦ card_le_of_parity_split hM hN A hA hdk
    have hg := fun A hA hd ↦ ih (by omega) A hA hd
    have ho := fun (G : AddSubgroup ℝ) (χ : ℝ → ZMod 2) hχ (O : Finset ℝ) hO hd ↦
      odd_card_le_small (G := G) (χ := χ) hχ (O := O) hO hk hd
    have hk4 : k ≤ 4 := by omega
    interval_cases k
    · have := step 0 1 (fun A hA hd ↦ by have := hg A hA hd; omega)
        (fun G χ hχ O hO hd ↦ by have := ho G χ hχ O hO hd; omega)
      omega
    · have := step 1 2 (fun A hA hd ↦ by have := hg A hA hd; omega)
        (fun G χ hχ O hO hd ↦ by have := ho G χ hχ O hO hd; omega)
      omega
    · have := step 3 5 (fun A hA hd ↦ by have := hg A hA hd; omega)
        (fun G χ hχ O hO hd ↦ by have := ho G χ hχ O hO hd; omega)
      omega
    · have := step 8 12 (fun A hA hd ↦ by have := hg A hA hd; omega)
        (fun G χ hχ O hO hd ↦ by have := ho G χ hχ O hO hd; omega)
      omega
    · have := step 20 41 (fun A hA hd ↦ by have := hg A hA hd; omega)
        (fun G χ hχ O hO hd ↦ by have := ho G χ hχ O hO hd; omega)
      omega

end GreedyChain

-- A modular obstruction to a counterexample.

/-- A bonus generator on an interval of ratio 21/5 when q ≥ 4. -/
theorem four_interval (A : Finset ℝ) {q : ℕ} (hq : 4 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    {a : ℝ} (ha : 0 < a) (hw : ∀ x ∈ A, a ≤ x ∧ x ≤ 21*a/5)
    (m : ℕ) (h : 2^m ≤ A.card) :
    ∃ B ⊆ A, B.card = m+1 ∧ AddDissociated (B : Set ℝ) := by
  obtain ⟨g,hg,hf⟩ := projection A
  obtain ⟨z,hz,T,hT,hc,hi,hs⟩ := weighted_four A hg ha hw m h
  have hz' := ha.trans_le (hw z hz).1
  have hs' : (∑ x ∈ T, |x-z|) < q*z :=
    hs.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hz'.le)
  refine ⟨insert z T,insert_subset hz (hT.trans (erase_subset _ _)),?_,
    modular_independent hg hf hz hT hi hz' hmod hs'⟩
  rw [card_insert_of_notMem (fun he => (mem_erase.mp (hT he)).1 rfl),hc]

private lemma four_start {A : Finset ℝ} {m q : ℕ} (hq : 4 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x)
    (hn : ∀ B ⊆ A, B.card = m+1 → ¬ AddDissociated (B : Set ℝ))
    (hc : 2^(m+1) ≤ A.card) (n : ℕ) (hn' : n < A.card) :
    ∃ b ∈ A, n < (A.filter (· ≤ b)).card ∧
      2^m ≤ n + (A.filter (21*b/5 ≤ ·)).card := by
  obtain ⟨b,hb,h1,h2⟩ := threshold_point A (n+1) (by omega) hn'
  have hb' := hp b hb
  refine ⟨b,hb,h1,?_⟩
  let X := A.filter (fun x => b ≤ x ∧ x < 21*b/5)
  have hX : X ⊆ A := filter_subset _ _
  have hmid : X.card < 2^m := by
    by_contra! h
    obtain ⟨B,hB,hbc,hbd⟩ := four_interval X hq
      (fun _ ht _ hu => hmod _ (ht.trans hX) _ (hu.trans hX)) hb' (fun x hx => by
        obtain ⟨_,h3,h4⟩ := mem_filter.mp hx
        exact ⟨h3,h4.le⟩) m h
    exact hn B (hB.trans hX) hbc hbd
  have hsub : A ⊆ A.filter (· < b) ∪ X ∪ A.filter (21*b/5 ≤ ·) := by
    intro x hx
    rcases lt_or_ge x b with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    rcases lt_or_ge x (21*b/5) with he | he
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h,he⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
  have hj := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [pow_succ'] at hc
  omega

private lemma translated_density {A L : Finset ℝ} {b : ℝ} {k q : ℕ} (hq : 1 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b)
    (hL : L ⊆ A) (hl : ∀ x ∈ L, x ≤ b)
    (hn : ∀ B ⊆ A, B.card = k → ¬ AddDissociated (B : Set ℝ))
    (s t h : ℕ) (he : k = s+t+2) (ht : t+1 < q*2^h) (hc : 2^(k+h-3) < L.card)
    (Y : Finset ℝ) (hY : Y ⊆ A) (a : ℝ) (ha : 0 < a)
    (hw : ∀ x ∈ Y, ((t:ℝ)+1)*b+a ≤ x ∧ x ≤ ((t:ℝ)+1)*b+8/5*a) :
    Y.card ≤ 2^(s+h) := by
  by_contra! hgt
  have hsize : 2^(s+t+h) < 2*L.card := calc
    _ ≤ 2^(k+h-3+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < _ := by rw [pow_succ']; omega
  have hne := card_pos.mp ((show 0 < 2^(s+h) by positivity).trans hgt)
  obtain ⟨B,hB,hbc,hbd⟩ := shifted_group (q:=q) (by omega) hmod ha hb hL
    (fun x hx => ⟨hp _ (hL hx),hl _ hx⟩) hY s t h ht hsize hw hne (Or.inr hgt.le)
  exact hn B hB (hbc.trans he.symm) hbd

private lemma four_ceiling {A L : Finset ℝ} {b : ℝ} {k q : ℕ} (hq : 4 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b)
    (hL : L ⊆ A) (hl : ∀ x ∈ L, x ≤ b) (hc : 2^(k-2) < L.card)
    (hn : ∀ B ⊆ A, B.card = k → ¬ AddDissociated (B : Set ℝ))
    (hk : 2 ≤ k) (hk' : k ≤ 8) : ∀ x ∈ A, x ≤ (((k-2:ℕ):ℝ)+1)*b := by
  intro x hx
  by_contra! h
  let c := (((k-2:ℕ):ℝ)+1)*b
  have hsize : 2^(0+(k-2)+1) < 2*L.card := by rw [Nat.zero_add,pow_succ']; omega
  obtain ⟨B,hB,hbc,hbd⟩ := shifted_group (q:=q) (by omega) hmod
    (show 0 < x-c from sub_pos.mpr h) hb hL (fun y hy => ⟨hp _ (hL hy),hl _ hy⟩)
    (singleton_subset_iff.mpr hx) 0 (k-2) 1 (by norm_num; omega) hsize
    (fun y hy => by rw [mem_singleton.mp hy]; unfold c; constructor <;> linarith)
    (singleton_nonempty _) (Or.inl rfl)
  exact hn B hB (by omega) hbd

private lemma shifted_skip {A : Finset ℝ} {c : ℝ} {q : ℕ}
    (hs : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a → (∀ x ∈ Y, c+a ≤ x ∧ x ≤ c+8/5*a) → Y.card ≤ q)
    {x y : ℝ} (hx : c < x) (n : ℕ) (h : y ≤ c+(8/5)^n*(x-c)) :
    (A.filter (x ≤ ·)).card ≤ n*q + (A.filter (y ≤ ·)).card := by
  let X := A.filter (fun z => x ≤ z ∧ z < y)
  have hsmall : X.card ≤ n*q := geometric_count (by norm_num : (0:ℝ) < 8/5) hs
    (sub_pos.mpr hx) n (filter_subset _ _) (fun z hz => by
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
      exact ⟨by linarith,h2.trans_le h⟩)
  have hsub : A.filter (x ≤ ·) ⊆ X ∪ A.filter (y ≤ ·) := by
    intro z hz
    obtain ⟨hz,h1⟩ := mem_filter.mp hz
    rcases lt_or_ge z y with h2 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h1,h2⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,h2⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hsmall _))

-- Use two different low cutoffs. The earlier one pays for two stages
-- each using three low points and no reserved level.
private lemma four_tail {A : Finset ℝ} {m q : ℕ} (hq : 4 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x)
    (hn : ∀ B ⊆ A, B.card = m+4 → ¬ AddDissociated (B : Set ℝ))
    (hc : 2^(m+4) ≤ A.card) :
    ∃ b ∈ A, 2^(m+2) < (A.filter (· ≤ b)).card ∧
      2^(m+1) ≤ (A.filter (15*b/2 ≤ ·)).card := by
  have hs := four_start (m:=m+3) hq hmod hp hn hc
  have h0 : 0 < 2^m := by positivity
  rw [pow_add] at hc
  obtain ⟨a,ha,hla,hta⟩ := hs (2^(m+1)) (by rw [pow_add]; omega)
  obtain ⟨b,hb,hlb,htb⟩ := hs (2^(m+2)) (by rw [pow_add]; omega)
  have ha' := hp a ha
  have hb' := hp b hb
  refine ⟨b,hb,hlb,?_⟩
  have ht := translated_density (q:=q) (by omega) hmod hp ha' (filter_subset (· ≤ a) A)
    (fun x hx => (mem_filter.mp hx).2) hn m 2 0 rfl (by simp; omega)
    (by rw [show m+4+0-3=m+1 by omega]; exact hla)
  have h1 := shifted_skip ht (x:=21*a/5) (y:=759*a/125) (by norm_num; linarith)
    2 (by norm_num; linarith)
  let w := max (21*b/5) (759*a/125)
  have hx : 4*2^m ≤ (A.filter (w ≤ ·)).card := by
    rw [pow_add,pow_add] at hta htb
    rw [Nat.add_zero] at h1
    unfold w
    rcases le_total (21*b/5) (759*a/125) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hwa : 759*a/125 ≤ w := le_max_right _ _
  have hwb : 21*b/5 ≤ w := le_max_left _ _
  have h2 := shifted_skip ht (x:=w) (y:=15*b/2) (by norm_num; linarith)
    2 (by norm_num; linarith)
  rw [Nat.add_zero] at h2
  rw [pow_succ']
  omega

private lemma sharp_small (A : Finset ℝ) (hp : ∀ x ∈ A, 0 < x)
    (k : ℕ) (hk : k ≤ 6) (hc : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  cases k with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k =>
    by_contra! hn
    have hd : ∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ k := by
      intro B hB hdis
      by_contra! h
      obtain ⟨C,hC,he⟩ := exists_subset_card_eq (show k+1 ≤ B.card from h)
      exact hn C (hC.trans hB) he (hdis.subset (coe_subset.2 hC))
    have h5 : k ≤ 5 := by omega
    have := card_le_small k h5 A hp hd
    interval_cases k <;> norm_num at hc <;> omega

/-- The sharp threshold when every subset-sum equality preserves
cardinality modulo the same integer q of size at least four. -/
theorem four_sharp (A : Finset ℝ) {q : ℕ} (hq : 4 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (k : ℕ) (hc : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  by_cases hk : k ≤ 6
  · exact sharp_small A hp k hk hc
  by_contra! hn
  obtain ⟨m,he⟩ : ∃ m, k = m+4 := ⟨k-4,by omega⟩
  obtain ⟨b,hb,hlo,hhi⟩ := four_tail (m:=m) hq hmod hp (he ▸ hn) (he ▸ hc)
  have hb' := hp b hb
  let L := A.filter (· ≤ b)
  have hLA : L ⊆ A := filter_subset _ _
  have hl : ∀ x ∈ L, x ≤ b := fun x hx => (mem_filter.mp hx).2
  have hlc : 2^(k-2) < L.card := by rw [show k-2=m+2 by omega]; exact hlo
  let S := A.filter (15*b/2 ≤ ·)
  have hs : 2^(m+1) ≤ S.card := hhi
  by_cases hsmall : k < 8
  · obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2^(m+1) by positivity).trans_le hs)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have hu := four_ceiling hq hmod hp hb' hLA hl hlc hn (by omega) (by omega) x hx
    have ht : ((k-2:ℕ):ℝ) ≤ 6 := by exact_mod_cast (show k-2 ≤ 6 by omega)
    linarith [mul_le_mul_of_nonneg_right ht hb'.le]
  obtain ⟨s,he'⟩ : ∃ s, k = s+8 := ⟨k-8,by omega⟩
  have htest := translated_density (q:=q) (by omega) hmod hp hb' hLA hl hn s 6 1 he'
    (by norm_num; omega) (by rwa [show k+1-3=k-2 by omega])
  have hcount : 14*2^(s+1)+2^(s+2) ≤ S.card := by
    rw [show m+1=s+5 by omega,pow_add] at hs
    simp only [pow_add]
    omega
  obtain ⟨P,hP,Y,hY,hpc,hy,hmin,hpp,hpy⟩ := start_pair (u:=15*b/2) hb' (by norm_num : (0:ℝ)<8/5)
    (by norm_num; linarith) (by positivity) (by positivity : 0 < 2^(s+2))
    (fun x hx => by norm_num; linarith) (fun y hy => by norm_num; linarith)
    htest (filter_subset (15*b/2 ≤ ·) A) (fun x hx => (mem_filter.mp hx).2) hcount
  have hl' : 2^(k+1-0-2) < 2*L.card := by
    rw [show k+1-0-2=k-2+1 by omega,pow_succ']
    omega
  have hcount' : 2^(k+1+0-2-5*1) ≤ Y.card := by
    rw [show k+1+0-2-5*1=s+2 by omega]
    exact hy
  obtain ⟨B,hB,hbc,hbd⟩ := modular_prefix (k:=k) (d:=0) (v:=2) (q:=q)
    (by decide) (by omega) hmod hp hb' hLA hl hl' (k-3) 1 (by omega) hY
    (fun y hy' => by linarith [hmin y hy']) hcount' hP
    (fun i hi => by rw [hpc,show i=0 by omega]; decide)
    (fun x hx y hy' h => by linarith [hpp x hx y hy' h])
    (fun x hx y hy' => by linarith [hpy x hx y hy'])
  exact hn B hB hbc hbd

-- The modulus-three argument.

-- Linear constraints for ranks in units of 1/32. Each disjunction
-- records the two possible bounds for the width of the next interval.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
private lemma three_linear (x : ℕ → ℝ) (hpos : 0 < x 16)
    (hR : ∀ i : ℕ, i = 4 ∨ i = 8 → 14*x i ≤ 5*x (i+16))
    (h2 : ∀ i : ℕ, i+4 ≤ 31 → 8*x i-3*x 4 ≤ 5*x (i+4))
    (h5 : ∀ i : ℕ, i+1 ≤ 31 → 8*x i-12*x 8 ≤ 5*x (i+1))
    (h3 : ∀ p i : ℕ, 1 ≤ p → p ≤ 3 → i+2 ≤ 31 →
      8*x i-3*(2*x (4*p+4)-x (4*p)) ≤ 5*x (i+2) ∨ 8*x i+9*x (4*p) ≤ 8*x (i+2))
    (h6 : ∀ p i : ℕ, 1 ≤ p → p ≤ 3 → i+1 ≤ 31 →
      17*x i-12*(5*x (4*p+4)-x (4*p)) ≤ 5*x (i+1) ∨
      2*x i+3*(4*x (4*p)-x (4*p+4)) ≤ 2*x (i+1))
    (h8 : ∀ p i : ℕ, 1 ≤ p → p ≤ 3 → i+1 ≤ 31 →
      53*x i-336*x (4*p+4) ≤ 5*x (i+1) ∨
      x i+6*(5*x (4*p)-2*x (4*p+4)) ≤ x (i+1)) :
    23*x 16 ≤ 2*x 31 := by
  by_contra! hfail
  rcases h6 1 29 (by decide) (by decide) (by decide) with d59 | d59
  · rcases h3 1 24 (by decide) (by decide) (by decide) with d24 | d24
    · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
      · rcases h8 1 30 (by decide) (by decide) (by decide) with d91 | d91
        · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
          · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d59,d24,d210,d91,d58]
          · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d59,d24,d210,d91,d58]
        · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
          · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d59,d24,d210,d91,d58]
          · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 30 (by decide),d59,d24,d210,d91,d58]
      · rcases h8 1 30 (by decide) (by decide) (by decide) with d91 | d91
        · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d24,d210,d91]
        · rcases h8 3 30 (by decide) (by decide) (by decide) with d275 | d275
          · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
            · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
              · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d59,d24,d210,d183,d58]
              · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),d59,d24,d210,d183,d58]
            · linarith only [hpos,hfail,hR 4 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d24,d210,d275,d183]
          · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d24,d210,d91,d275]
    · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
      · rcases h3 1 20 (by decide) (by decide) (by decide) with d20 | d20
        · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
          · rcases h8 1 30 (by decide) (by decide) (by decide) with d91 | d91
            · rcases h3 1 22 (by decide) (by decide) (by decide) with d22 | d22
              · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),d59,d24,d210,d20,d58,d91,d22]
              · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),d59,d24,d210,d20,d58,d91,d22]
            · rcases h3 1 22 (by decide) (by decide) (by decide) with d22 | d22
              · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),d59,d24,d210,d20,d58,d91,d22]
              · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 22 (by decide),h5 30 (by decide),d59,d24,d210,d20,d58,d22]
          · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 22 (by decide),h5 30 (by decide),d59,d24,d210,d20,d58]
        · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
          · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 22 (by decide),h5 28 (by decide),d59,d210,d20,d183]
          · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 22 (by decide),h2 24 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d59,d210,d20,d183]
      · rcases h8 1 30 (by decide) (by decide) (by decide) with d91 | d91
        · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d24,d210,d91]
        · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
          · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
            · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d59,d24,d210,d183,d58]
            · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),d59,d24,d210,d183,d58]
          · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d59,d24,d210,d91,d183]
  · rcases h8 1 29 (by decide) (by decide) (by decide) with d90 | d90
    · rcases h8 1 30 (by decide) (by decide) (by decide) with d91 | d91
      · rcases h3 2 24 (by decide) (by decide) (by decide) with d116 | d116
        · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
          · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
            · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d59,d91,d116,d210,d58]
            · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d90,d91,d116,d210,d58]
          · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d91,d116,d210]
        · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
          · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d91,d116,d210]
          · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d59,d91,d116,d210]
      · rcases h3 2 24 (by decide) (by decide) (by decide) with d116 | d116
        · rcases h6 2 29 (by decide) (by decide) (by decide) with d151 | d151
          · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
            · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
              · rcases h3 1 20 (by decide) (by decide) (by decide) with d20 | d20
                · rcases h3 1 22 (by decide) (by decide) (by decide) with d22 | d22
                  · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),d91,d116,d151,d58,d210,d20,d22]
                  · linarith only [hpos,hfail,hR 4 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h5 30 (by decide),d90,d116,d58,d210,d20,d22]
                · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 22 (by decide),d90,d91,d151,d58,d210,d20]
              · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d91,d116,d151,d58,d210]
            · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
              · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),h5 26 (by decide),h5 27 (by decide),d116,d151,d58,d183]
              · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),h5 26 (by decide),h5 27 (by decide),d90,d116,d151,d58,d183]
          · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
            · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
              · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
                · linarith only [hpos,hfail,hR 4 (by decide),hR 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d116,d151,d183,d210,d58]
                · linarith only [hpos,hfail,hR 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d90,d116,d151,d183,d210,d58]
              · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d90,d91,d116,d151,d183,d210]
            · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d90,d91,d116,d151,d183]
        · rcases h6 2 29 (by decide) (by decide) (by decide) with d151 | d151
          · rcases h6 1 28 (by decide) (by decide) (by decide) with d58 | d58
            · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
              · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d91,d116,d151,d58,d210]
              · linarith only [hpos,hfail,hR 8 (by decide),h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),d91,d116,d151,d58,d210]
            · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
              · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),h5 26 (by decide),h5 27 (by decide),d116,d151,d58,d183]
              · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),d90,d116,d151,d58,d183]
          · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
            · rcases h3 3 26 (by decide) (by decide) (by decide) with d210 | d210
              · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d90,d91,d116,d151,d183,d210]
              · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 28 (by decide),d90,d91,d116,d151,d183,d210]
            · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d90,d91,d116,d151,d183]
    · rcases h6 2 29 (by decide) (by decide) (by decide) with d151 | d151
      · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
        · rcases h3 2 24 (by decide) (by decide) (by decide) with d116 | d116
          · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d90,d151,d183,d116]
          · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d90,d151,d183,d116]
        · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),h5 24 (by decide),h5 25 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d90,d151,d183]
      · rcases h8 2 30 (by decide) (by decide) (by decide) with d183 | d183
        · linarith only [hpos,hfail,h2 8 (by decide),h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),h5 28 (by decide),d90,d151,d183]
        · linarith only [hpos,hfail,h2 12 (by decide),h2 16 (by decide),h2 20 (by decide),h2 24 (by decide),h5 24 (by decide),h5 25 (by decide),h5 26 (by decide),h5 27 (by decide),h5 28 (by decide),d90,d151,d183]

-- If the high group contributes j extra positive terms, the low group
-- has n negative and m positive terms with n-m congruent to j.
private lemma three_prices {r h : ℕ} {a b C M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hcase :
      (r = 2 ∧ h = 0 ∧ C = b) ∨ (r = 5 ∧ h = 1 ∧ C = 4*b) ∨
      (r = 3 ∧ h = 0 ∧ C = 2*b-a ∧ M = 3*a) ∨
      (r = 6 ∧ h = 0 ∧ C = 5*b-a ∧ M = 4*a-b) ∨
      (r = 8 ∧ h = 0 ∧ C = 7*b ∧ M = 5*a-2*b)) :
    b ≤ C ∧
    (∀ n m j : ℕ, n+m ≤ r → 0 < j → (3:ℤ) ∣ (n:ℤ)-m-j →
      (n:ℝ)*b-m*a ≤ j*C) ∧
    (∀ n m : ℕ, n+m ≤ r → m+3*2^h ≤ n → M ≤ (n:ℝ)*a-m*b) := by
  have hh : 0 ≤ b := ha.trans hab
  have hi {n m : ℕ} {N D : ℕ} (h1 : n ≤ N) (h2 : n ≤ m+D) :
      (n:ℝ)*b-m*a ≤ (N:ℝ)*(b-a)+D*a := by
    have h1' : (n:ℝ) ≤ N := by exact_mod_cast h1
    have h2' : (n:ℝ) ≤ (m:ℝ)+D := by exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_right h1' (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right h2' ha]
  have hlo {n m : ℕ} {d : ℕ} (h1 : m ≤ d) (h2 : m+3 ≤ n) :
      3*a-(d:ℝ)*(b-a) ≤ (n:ℝ)*a-m*b := by
    have h1' : (m:ℝ) ≤ d := by exact_mod_cast h1
    have h2' : (m:ℝ)+3 ≤ n := by exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_right h1' (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right h2' ha]
  refine ⟨?_,?_,?_⟩
  · rcases hcase with h | h | h | h | h <;> obtain ⟨_,_,h⟩ := h
    · linarith
    · linarith
    · linarith [h.1]
    · linarith [h.1]
    · linarith [h.1]
  · intro n m j hnm hj hd
    by_cases hj1 : j = 1
    · subst j
      rw [Nat.cast_one,one_mul]
      rcases hcase with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl,_⟩ |
          ⟨rfl,_,rfl,_⟩ | ⟨rfl,_,rfl,_⟩
      · have := hi (n:=n) (m:=m) (N:=1) (D:=1) (by omega) (by omega)
        norm_num at this; linarith
      · have := hi (n:=n) (m:=m) (N:=4) (D:=4) (by omega) (by omega)
        norm_num at this; linarith
      · have := hi (n:=n) (m:=m) (N:=2) (D:=1) (by omega) (by omega)
        norm_num at this; linarith
      · have := hi (n:=n) (m:=m) (N:=5) (D:=4) (by omega) (by omega)
        norm_num at this; linarith
      · have := hi (n:=n) (m:=m) (N:=7) (D:=7) (by omega) (by omega)
        norm_num at this; linarith
    have aux (d : ℕ) (h1 : n ≤ j*d) (h2 : (d:ℝ)*b ≤ C) : (n:ℝ)*b-m*a ≤ j*C := by
      have h1' : (n:ℝ) ≤ j*(d:ℝ) := by exact_mod_cast h1
      have hm : 0 ≤ (m:ℝ)*a := by positivity
      linarith only [mul_le_mul_of_nonneg_right h1' hh,
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j),hm]
    rcases hcase with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl,_⟩ |
        ⟨rfl,_,rfl,_⟩ | ⟨rfl,_,rfl,_⟩
    · exact aux 1 (by omega) (by simp)
    · exact aux 4 (by omega) (by norm_num)
    · exact aux 1 (by omega) (by norm_num; linarith)
    · exact aux 4 (by omega) (by norm_num; linarith)
    · exact aux 7 (by omega) (by norm_num)
  · intro n m hnm hd
    rcases hcase with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_,rfl⟩ |
        ⟨rfl,rfl,_,rfl⟩ | ⟨rfl,rfl,_,rfl⟩
    · omega
    · omega
    · have := hlo (n:=n) (m:=m) (d:=0) (by omega) (by omega)
      norm_num at this; linarith
    · have := hlo (n:=n) (m:=m) (d:=1) (by omega) (by omega)
      norm_num at this; linarith
    · have := hlo (n:=n) (m:=m) (d:=2) (by omega) (by omega)
      norm_num at this; linarith

private lemma signed_prices {q r h : ℕ} {a b C M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hcase :
      (q = 3 ∧ ((r = 2 ∧ h = 0 ∧ C = b) ∨ (r = 5 ∧ h = 1 ∧ C = 4*b) ∨
      (r = 3 ∧ h = 0 ∧ C = 2*b-a ∧ M = 3*a) ∨
      (r = 6 ∧ h = 0 ∧ C = 5*b-a ∧ M = 4*a-b) ∨
      (r = 8 ∧ h = 0 ∧ C = 7*b ∧ M = 5*a-2*b))) ∨
      (q = 1 ∧ h = 0 ∧ ((r = 6 ∧ C = 6*b ∧ M = 3*a-2*b) ∨
        (r = 8 ∧ C = 8*b ∧ M = 4*a-3*b)))) :
    b ≤ C ∧
    (∀ n m j : ℕ, n+m ≤ r → 0 < j → (q:ℤ) ∣ (n:ℤ)-m-j →
      (n:ℝ)*b-m*a ≤ j*C) ∧
    (∀ n m : ℕ, n+m ≤ r → m+q*2^h ≤ n → M ≤ (n:ℝ)*a-m*b) := by
  rcases hcase with ⟨rfl,hc⟩ | ⟨rfl,rfl,hc⟩
  · exact three_prices ha hab hc
  have hb := ha.trans hab
  have aux {n m j d : ℕ} (hs : n+m ≤ d) (hj : 0 < j) :
      (n:ℝ)*b-m*a ≤ j*(d*b : ℝ) := by
    have hn : (n:ℝ) ≤ d := by exact_mod_cast (show n ≤ d by omega)
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_right hn hb,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ha,
      mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hb)]
  have gap {n m d : ℕ} (hs : n+m ≤ 2*(d+1)) (hd : m+1*2^0 ≤ n) :
      a-(d:ℝ)*(b-a) ≤ (n:ℝ)*a-m*b := by
    have h1 : (m:ℝ) ≤ d := by exact_mod_cast (show m ≤ d by omega)
    have h2 : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right h2 ha]
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · refine ⟨by linarith,fun n m j hs hj _ => ?_,fun n m hs hd => ?_⟩
    · simpa using aux hs hj
    · have := gap (d:=2) hs hd
      norm_num at this; linarith
  · refine ⟨by linarith,fun n m j hs hj _ => ?_,fun n m hs hd => ?_⟩
    · simpa using aux hs hj
    · have := gap (d:=3) hs hd
      norm_num at this; linarith

private lemma signed_force {H L : Finset ℝ} {z a b C M : ℝ} {q r h : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hcase :
      (q = 3 ∧ ((r = 2 ∧ h = 0 ∧ C = b) ∨ (r = 5 ∧ h = 1 ∧ C = 4*b) ∨
      (r = 3 ∧ h = 0 ∧ C = 2*b-a ∧ M = 3*a) ∨
      (r = 6 ∧ h = 0 ∧ C = 5*b-a ∧ M = 4*a-b) ∨
      (r = 8 ∧ h = 0 ∧ C = 7*b ∧ M = 5*a-2*b))) ∨
      (q = 1 ∧ h = 0 ∧ ((r = 6 ∧ C = 6*b ∧ M = 3*a-2*b) ∨
        (r = 8 ∧ C = 8*b ∧ M = 4*a-3*b))))
    (hd : Disjoint H L) (hl : ∀ x ∈ L, a ≤ x ∧ x ≤ b) (hlc : L.card ≤ r)
    (hs : (∑ x ∈ H, |x-z|) < z-C) (hm : (∑ x ∈ H, |x-z|) < M)
    (hmod : ∀ t ⊆ H ∪ L, ∀ u ⊆ H ∪ L, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (t : Finset ℝ) (ht : t ⊆ H ∪ L) (u : Finset ℝ) (hu : u ⊆ H ∪ L)
    (hdis : Disjoint t u) (he : (∑ x ∈ t, x) = ∑ x ∈ u, x) :
    (t ∩ H).card = (u ∩ H).card ∧
      |((u ∩ L).card:ℤ)-(t ∩ L).card| < (q:ℤ)*2^h := by
  obtain ⟨hC,hhigh,hlow⟩ := signed_prices ha hab hcase
  have hq : q = 1 ∨ q = 3 := by rcases hcase with h | h <;> simp [h.1]
  have hc (S : Finset ℝ) (hS : S ⊆ H ∪ L) :
      (S.card:ℤ) = ((S ∩ H).card:ℤ) + (S ∩ L).card := by
    simpa using split_sum (fun _ => (1:ℤ)) hd hS
  have hlim (S : Finset ℝ) :
      (S ∩ L).card*a ≤ ∑ x ∈ S ∩ L, x := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=S ∩ L) (fun x hx => (hl x (mem_inter.mp hx).2).1))
  have hmax (S : Finset ℝ) : (∑ x ∈ S ∩ L, x) ≤ (S ∩ L).card*b := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=S ∩ L) (fun x hx => (hl x (mem_inter.mp hx).2).2))
  have hnum {S T : Finset ℝ} (h : Disjoint S T) : (S ∩ L).card+(T ∩ L).card ≤ r := by
    rw [← card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]
    exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hlc
  have hclose : |(∑ x ∈ t ∩ L, x) - (∑ x ∈ u ∩ L, x) +
      (((t ∩ H).card:ℝ)-(u ∩ H).card)*z| ≤ ∑ x ∈ H, |x-z| := by
    have h1 : |(∑ x ∈ t ∩ H, (x-z)) - ∑ x ∈ u ∩ H, (x-z)| ≤ ∑ x ∈ H, |x-z| := by
      apply le_trans (abs_sub _ _)
      apply le_trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
      rw [← sum_union (hdis.mono inter_subset_left inter_subset_left)]
      exact sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right inter_subset_right)
        (fun _ _ _ => abs_nonneg _)
    rw [split_sum _ hd ht,split_sum _ hd hu] at he
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at h1
    rw [← abs_neg,show -((∑ x ∈ t ∩ L, x) - (∑ x ∈ u ∩ L, x) +
        (((t ∩ H).card:ℝ)-(u ∩ H).card)*z) =
        ((∑ x ∈ t ∩ H, x)-(t ∩ H).card*z)-((∑ x ∈ u ∩ H, x)-(u ∩ H).card*z) by
      linarith only [he]]
    exact h1
  have high (S T : Finset ℝ) (hd' : Disjoint S T)
      (hv : (q:ℤ) ∣ ((T ∩ H).card:ℤ)+(T ∩ L).card-((S ∩ H).card+(S ∩ L).card))
      (hb : (∑ x ∈ S ∩ L, x)-(∑ x ∈ T ∩ L, x) +
        (((S ∩ H).card:ℝ)-(T ∩ H).card)*z < z-C) :
      (S ∩ H).card ≤ (T ∩ H).card := by
    by_contra! hgt
    let j := (S ∩ H).card - (T ∩ H).card
    have hj : 0 < j := by unfold j; rcases hq with rfl | rfl <;> omega
    have hv' : (q:ℤ) ∣ ((T ∩ L).card:ℤ)-(S ∩ L).card-j := by unfold j; rcases hq with rfl | rfl <;> omega
    have hi := hhigh _ _ _ (hnum hd'.symm) hj hv'
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hmul := mul_le_mul_of_nonneg_right hj'
      ((sum_nonneg (fun x (_ : x ∈ H) => abs_nonneg (x-z))).trans hs.le)
    rw [show ((S ∩ H).card:ℝ)-(T ∩ H).card = j from (Nat.cast_sub hgt.le).symm] at hb
    linarith only [hi,hmul,hb,hlim S,hmax T]
  have hv := hmod _ ht _ hu he
  rw [hc t ht,hc u hu] at hv
  obtain ⟨h1,h2⟩ := abs_lt.mp (hclose.trans_lt hs)
  have hh : (t ∩ H).card = (u ∩ H).card := le_antisymm
    (high t u hdis hv h2) (high u t hdis.symm (by rcases hq with rfl | rfl <;> omega) (by linarith only [h1]))
  refine ⟨hh,?_⟩
  rw [hh,sub_self,zero_mul,add_zero] at hclose
  obtain ⟨h1,h2⟩ := abs_lt.mp (hclose.trans_lt hm)
  have h3 : (t ∩ L).card < (u ∩ L).card+q*2^h := by
    by_contra! hd'
    linarith only [hlow _ _ (hnum hdis) hd',hlim t,hmax u,h2]
  have h4 : (u ∩ L).card < (t ∩ L).card+q*2^h := by
    by_contra! hd'
    linarith only [hlow _ _ (hnum hdis.symm) hd',hlim u,hmax t,h1]
  rw [abs_lt]
  have h3' : ((t ∩ L).card:ℤ) < (u ∩ L).card+q*2^h := by exact_mod_cast h3
  have h4' : ((u ∩ L).card:ℤ) < (t ∩ L).card+q*2^h := by exact_mod_cast h4
  omega

private lemma signed_attach {A L H : Finset ℝ} {a b C M : ℝ} {q r h : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hcase :
      (q = 3 ∧ ((r = 2 ∧ h = 0 ∧ C = b) ∨ (r = 5 ∧ h = 1 ∧ C = 4*b) ∨
      (r = 3 ∧ h = 0 ∧ C = 2*b-a ∧ M = 3*a) ∨
      (r = 6 ∧ h = 0 ∧ C = 5*b-a ∧ M = 4*a-b) ∨
      (r = 8 ∧ h = 0 ∧ C = 7*b ∧ M = 5*a-2*b))) ∨
      (q = 1 ∧ h = 0 ∧ ((r = 6 ∧ C = 6*b ∧ M = 3*a-2*b) ∨
        (r = 8 ∧ C = 8*b ∧ M = 4*a-3*b))))
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (hLA : L ⊆ A) (hHA : H ⊆ A)
    (hl : ∀ x ∈ L, a ≤ x ∧ x ≤ b) (hh : ∀ x ∈ H, C < x)
    (s t : ℕ) (ht : t+1 ≤ r) (hL : 2^(s+t+h) < 2*L.card)
    (hchoose : ∀ g : ℝ → ℤ, Set.InjOn g H → ∀ F : Finset ℕ, F.card = h →
      ∃ z ∈ H, ∃ T ⊆ H.erase z, T.card = s ∧
        Set.InjOn (fun x => padicValInt 2 (g x-g z)) T ∧
        (∀ x ∈ T, padicValInt 2 (g x-g z) ∉ F) ∧
        (∑ x ∈ T, |x-z|) < z-C ∧ (∑ x ∈ T, |x-z|) < M) :
    ∃ B ⊆ A, B.card = s+t+2 ∧ AddDissociated (B : Set ℝ) := by
  classical
  obtain ⟨g,hg,hf⟩ := projection (insert 0 (H ∪ L))
  have h0 : g 0 = 0 := by
    simpa using hf {0} (singleton_subset_iff.2 (mem_insert_self _ _)) ∅ (empty_subset _) (by simp)
  have hh' : H ⊆ insert 0 (H ∪ L) := fun _ hx => mem_insert_of_mem (mem_union_left _ hx)
  have hl' : L ⊆ insert 0 (H ∪ L) := fun _ hx => mem_insert_of_mem (mem_union_right _ hx)
  obtain ⟨w,hw,V,hV,hv,hi⟩ := deep_center L (hg.mono (coe_subset.2 hl'))
    (fun x hx => ⟨hp _ (hLA hx),(hl _ hx).2⟩) _ hL
  have hw0 : g w ≠ 0 := fun e => (hp _ (hLA hw)).ne' (hg (hl' hw) (mem_insert_self _ _) (e.trans h0.symm))
  let F := Ico (padicValInt 2 (g w*q)) (padicValInt 2 (g w*q)+h)
  have hF : F.card = h := by simp [F]
  obtain ⟨z,hz,T,hT,htc,hti,htr,hs,hm⟩ :=
    hchoose g (hg.mono (coe_subset.2 hh')) F hF
  let D := T.image (fun x => padicValInt 2 (g x-g z))
  have hD : D.card = s := (card_image_of_injOn hti).trans htc
  obtain ⟨U,hUV,huc,hui,hur⟩ := choose_levels hi (F ∪ D) t (by
    have := card_union_le F D
    omega)
  have hU := hUV.trans hV
  have ht' : insert z T ⊆ H := insert_subset hz (hT.trans (erase_subset _ _))
  have hu' : insert w U ⊆ L := insert_subset hw (hU.trans (erase_subset _ _))
  have hd : Disjoint (insert z T) (insert w U) := by
    exact disjoint_left.2 fun x h1 h2 => (hh x (ht' h1)).not_ge
      ((hl x (hu' h2)).2.trans (signed_prices ha hab hcase).1)
  have htz : z ∉ T := fun h => (mem_erase.1 (hT h)).1 rfl
  have huw : w ∉ U := fun h => (mem_erase.1 (hU h)).1 rfl
  have hc : (insert w U).card = t+1 := by rw [card_insert_of_notMem huw,huc]
  have hsub : insert z T ∪ insert w U ⊆ H ∪ L := union_subset_union ht' hu'
  have he : (insert z T ∪ insert w U).card = s+t+2 := by
    rw [card_union_of_disjoint hd,card_insert_of_notMem htz,htc,hc]
    omega
  have hsub' := hsub.trans (union_subset hHA hLA)
  have hmod' := fun t (ht : t ⊆ insert z T ∪ insert w U) u (hu : u ⊆ insert z T ∪ insert w U) =>
    hmod _ (ht.trans hsub') _ (hu.trans hsub')
  refine ⟨_,hsub',he,?_⟩
  apply flex_centers (g:=g) (h:=h) (q:=q) (by rcases hcase with h|h <;> simp [h.1]) hmod' hw0 hd _ _ _
  · apply signed_force (z:=z) ha hab hcase hd (fun x hx => hl _ (hu' hx)) (hc.trans_le ht) _ _ hmod'
    · simpa only [sum_insert htz,sub_self,abs_zero,zero_add] using hs
    · simpa only [sum_insert htz,sub_self,abs_zero,zero_add] using hm
  · intro p hp q hq heq
    have hsub' : insert z T ∪ insert w U ⊆ insert 0 (H ∪ L) :=
      hsub.trans (subset_insert _ _)
    exact hf _ (hp.trans hsub') _ (hq.trans hsub') heq
  · apply joint_levels (F := F) hd hti hui _ _ htr hur
    · exact fun x hx e => (mem_erase.1 (hT hx)).1 (hg (hh' (mem_of_mem_erase (hT hx))) (hh' hz) e)
    · exact fun x hx e => (mem_erase.1 (hU hx)).1 (hg (hl' (mem_of_mem_erase (hU hx))) (hl' hw) e)

private lemma signed_window {A L H : Finset ℝ} {a b C M W y : ℝ} {q r h k : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hcase :
      (q = 3 ∧ ((r = 2 ∧ h = 0 ∧ C = b) ∨ (r = 5 ∧ h = 1 ∧ C = 4*b) ∨
      (r = 3 ∧ h = 0 ∧ C = 2*b-a ∧ M = 3*a) ∨
      (r = 6 ∧ h = 0 ∧ C = 5*b-a ∧ M = 4*a-b) ∨
      (r = 8 ∧ h = 0 ∧ C = 7*b ∧ M = 5*a-2*b))) ∨
      (q = 1 ∧ h = 0 ∧ ((r = 6 ∧ C = 6*b ∧ M = 3*a-2*b) ∨
        (r = 8 ∧ C = 8*b ∧ M = 4*a-3*b))))
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (hLA : L ⊆ A) (hHA : H ⊆ A)
    (hl : ∀ x ∈ L, a ≤ x ∧ x ≤ b)
    (hw : 0 < W) (hy : C+5*W/3 ≤ y) (hm : 8*W/3 ≤ M)
    (hh : ∀ x ∈ H, y ≤ x ∧ x ≤ y+W)
    (hk : 2 ≤ k) (hL : 2^(k-2+h) < 2*L.card)
    (hne : H.Nonempty) (hH : k ≤ r+1 ∨ 2^(k-1-r+h) ≤ H.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  let t := min (k-2) (r-1)
  let s := k-2-t
  have hr : 0 < r := by
    rcases hcase with ⟨_,h⟩ | ⟨_,_,h⟩
    · rcases h with h|h|h|h|h <;> omega
    · rcases h with h|h <;> omega
  have ht : t+1 ≤ r := by unfold t; omega
  have he : k = s+t+2 := by unfold s t; omega
  have hc : ∀ x ∈ H, C < x := fun x hx => by linarith [(hh x hx).1]
  rw [he]
  apply signed_attach ha hab hcase hmod hp hLA hHA hl hc s t ht
    (by rwa [show s+t+h=k-2+h by omega])
  intro g hg F hF
  by_cases hs : k ≤ r+1
  · obtain ⟨z,hz⟩ := hne
    have hs' : s = 0 := by unfold s t; omega
    exact ⟨z,hz,∅,empty_subset _,hs'.symm,by simp,by simp,
      by rw [sum_empty]; exact sub_pos.mpr (hc z hz),by rw [sum_empty]; linarith⟩
  have hsize : 2^(s+h) ≤ H.card := by
    rw [show s=k-1-r by unfold s t; omega]
    exact hH.resolve_left hs
  obtain ⟨z,hz,Q,hQ,hqc,hqi,hdist⟩ := shifted_radius H hg
    (a:=5*W/3) (c:=5*W/3-y) (by positivity) (fun x hx => by
      obtain ⟨h1,h2⟩ := hh x hx
      constructor <;> linarith) _ hsize
  obtain ⟨T,hTQ,htc,hti,htr⟩ := choose_levels hqi F s (by omega)
  have hi := (sum_le_sum_of_subset_of_nonneg hTQ (fun x _ _ => abs_nonneg _)).trans_lt hdist
  exact ⟨z,hz,T,hTQ.trans hQ,htc,hti,htr,by linarith only [hi,hy],
    by linarith only [hi,hm,(hh z hz).2]⟩

private lemma signed_count {A L S : Finset ℝ} {a b C M y Y : ℝ} {q r h k : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hcase :
      (q = 3 ∧ ((r = 2 ∧ h = 0 ∧ C = b) ∨ (r = 5 ∧ h = 1 ∧ C = 4*b) ∨
      (r = 3 ∧ h = 0 ∧ C = 2*b-a ∧ M = 3*a) ∨
      (r = 6 ∧ h = 0 ∧ C = 5*b-a ∧ M = 4*a-b) ∨
      (r = 8 ∧ h = 0 ∧ C = 7*b ∧ M = 5*a-2*b))) ∨
      (q = 1 ∧ h = 0 ∧ ((r = 6 ∧ C = 6*b ∧ M = 3*a-2*b) ∨
        (r = 8 ∧ C = 8*b ∧ M = 4*a-3*b))))
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x)
    (hn : ∀ B ⊆ A, B.card = k → ¬ AddDissociated (B : Set ℝ))
    (hLA : L ⊆ A) (hl : ∀ x ∈ L, a ≤ x ∧ x ≤ b)
    (hk : 2 ≤ k) (hL : 2^(k-2+h) < 2*L.card)
    (hSA : S ⊆ A) (hw : ∀ x ∈ S, y ≤ x ∧ x ≤ Y)
    (hY : y ≤ Y) (hne : S.Nonempty) (n : ℕ)
    (hN : k ≤ r+1 ∨ n*2^(k-1-r+h) < S.card) :
    y+n*(3*(y-C)/5) ≤ Y ∨ y+n*(3*M/8) ≤ Y := by
  by_contra! hbad
  let W := min (3*(y-C)/5) (3*M/8)
  have hlt : Y < y+n*W := by
    unfold W
    rcases le_total (3*(y-C)/5) (3*M/8) with h | h
    · rw [min_eq_left h]; exact hbad.1
    · rw [min_eq_right h]; exact hbad.2
  have hW : 0 < W := by
    by_contra! hh
    linarith only [hlt,hY,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) hh]
  have h1 : C+5*W/3 ≤ y := by linarith only [show W ≤ 3*(y-C)/5 from min_le_left _ _]
  have h2 : 8*W/3 ≤ M := by linarith only [show W ≤ 3*M/8 from min_le_right _ _]
  have hno : ∀ H ⊆ S, ∀ z : ℝ, (∀ x ∈ H, z ≤ x ∧ x ≤ z+W) → H.Nonempty →
      k ≤ r+1 ∨ 2^(k-1-r+h) ≤ H.card → False := by
    intro H hH z hz hh hs
    obtain ⟨B,hB,hbc,hbd⟩ := signed_window ha hab hcase hmod hp hLA (hH.trans hSA)
      hl hW (h1.trans (le_max_left y z)) h2 (fun x hx => by
        obtain ⟨hx1,hx2⟩ := hz x hx
        exact ⟨max_le (hw x (hH hx)).1 hx1,hx2.trans (add_le_add_left (le_max_right y z) _)⟩)
      hk hL hh hs
    exact hn B hB hbc hbd
  rcases hN with hN | hN
  · obtain ⟨x,hx⟩ := hne
    exact hno {x} (singleton_subset_iff.mpr hx) x (fun z hz => by
      rw [mem_singleton.mp hz]; exact ⟨le_rfl,le_add_of_nonneg_right hW.le⟩)
      (singleton_nonempty _) (Or.inl hN)
  apply hN.not_ge
  refine interval_budget (S:=S) (W:=W) ?_ n (Subset.refl _) y
    (fun x hx => ⟨(hw x hx).1,(hw x hx).2.trans_lt hlt⟩)
  intro H hH z hz
  by_contra! hh
  exact hno H hH z hz (card_pos.mp ((show 0 < 2^(k-1-r+h) by positivity).trans hh)) (Or.inr hh.le)

private lemma rank_grid {A : Finset ℝ} {m n : ℕ} (hc : (n+1)*2^m ≤ A.card) :
    ∃ x : ℕ → ℝ, (∀ i ≤ n, x i ∈ A) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ n → x i ≤ x j) ∧
      (∀ i d : ℕ, i+d ≤ n → ∃ S ⊆ A, d*2^m < S.card ∧
        ∀ z ∈ S, x i ≤ z ∧ z ≤ x (i+d)) ∧
      ∀ i ≤ n, i*2^m < (A.filter (· ≤ x i)).card ∧
        (n+1-i)*2^m ≤ (A.filter (x i ≤ ·)).card := by
  rw [Nat.add_mul,one_mul] at hc
  have hm : 0 < 2^m := by positivity
  have he (i : ℕ) : ∃ b ∈ A, min i n*2^m < (A.filter (· ≤ b)).card ∧
      (A.filter (· < b)).card ≤ min i n*2^m := by
    have hl : min i n*2^m ≤ n*2^m := Nat.mul_le_mul_right _ (min_le_right _ _)
    obtain ⟨b,hb,h1,h2⟩ := threshold_point A (min i n*2^m+1) (by omega) (by omega)
    exact ⟨b,hb,h1,by omega⟩
  choose x hx hh hl using he
  have upper (i : ℕ) (hi : i ≤ n) : i*2^m < (A.filter (· ≤ x i)).card := by
    simpa only [min_eq_left hi] using hh i
  have lower (i : ℕ) (hi : i ≤ n) : (A.filter (· < x i)).card ≤ i*2^m := by
    simpa only [min_eq_left hi] using hl i
  refine ⟨x,fun i _ => hx i,?_,?_,?_⟩
  · intro i j hij hj
    by_contra! h
    have hu := upper j hj
    have hu' := lower i (hij.trans hj)
    have hsub : A.filter (· ≤ x j) ⊆ A.filter (· < x i) :=
      fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans_lt h⟩
    have := card_le_card hsub
    have := Nat.mul_le_mul_right (2^m) hij
    omega
  · intro i d hid
    let S := A.filter (fun z => x i ≤ z ∧ z ≤ x (i+d))
    refine ⟨S,filter_subset _ _,?_,fun z hz => (mem_filter.mp hz).2⟩
    have hsub : A.filter (· ≤ x (i+d)) ⊆ A.filter (· < x i) ∪ S := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      rcases lt_or_ge z (x i) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h,hz'⟩)
    have hu := (upper _ hid).trans_le ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.add_mul] at hu
    have := lower i (by omega)
    omega
  · intro i hi
    refine ⟨upper i hi,?_⟩
    have hc' := card_filter_add_card_filter_not (s:=A) (fun z => z < x i)
    simp only [not_lt] at hc'
    rw [Nat.sub_mul,Nat.add_mul,one_mul]
    have := lower i hi
    omega

private lemma first_four {A S : Finset ℝ} {b : ℝ} {Q : ℕ} (hb : 0 < b) (hQ : 0 < Q)
    (hs : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a →
      (∀ x ∈ Y, 11*b+a ≤ x ∧ x ≤ 11*b+8/5*a) → Y.card ≤ Q)
    (hS : S ⊆ A) (hlo : ∀ x ∈ S, 23*b/2 ≤ x) (hc : 32*Q ≤ S.card) :
    ∃ P ⊆ A, ∃ Y ⊆ A, P.card = 4 ∧ Q ≤ Y.card ∧
      (∀ y ∈ Y, 64*b ≤ y) ∧ (∀ x ∈ P, ∀ y ∈ P, x < y → x+128*b ≤ y) ∧
      ∀ x ∈ P, ∀ y ∈ Y, x+128*b ≤ y := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image S id (card_pos.mp (by omega))
  have hx' := hlo x hx
  let X := S.filter (x+128*b ≤ ·)
  have h1 : S.card ≤ 12*Q+X.card := by
    have := skip_bound (b:=2*b) (by norm_num : (0:ℝ)<8/5) hs hS (by linarith : 11*b < x)
      hmin 12 (by norm_num; linarith)
    rw [show (64:ℝ)*(2*b)=128*b by ring] at this
    exact this
  have hX : X ⊆ A := (filter_subset _ _).trans hS
  have hsep : ∀ z ∈ X, x+128*b ≤ z := fun z hz => (mem_filter.mp hz).2
  have hcost : ∀ U ⊆ X, ∀ c : ℝ, (∀ z ∈ U, c ≤ z ∧ z < c+128*b) → U.card ≤ 2*Q := by
    intro U hU c hh
    let a := max c (x+128*b)
    have ha : x+128*b ≤ a := le_max_right _ _
    have ha' : c ≤ a := le_max_left _ _
    refine geometric_count (by norm_num : (0:ℝ)<8/5) hs
      (show 0 < a-11*b by linarith) 2 (hU.trans hX) ?_
    intro z hz
    have hz' : a ≤ z := max_le (hh z hz).1 (hsep z (hU hz))
    constructor
    · linarith
    · linarith [(hh z hz).2]
  obtain ⟨P,hP,Y,hY,hpc,hy,hpp,hpy⟩ :=
    peel_prefix (by positivity : 0 < 128*b) hQ hcost 3 (by omega)
  have hlt : ∀ z ∈ P, x < z := fun z hz => by linarith [hsep z (hP hz)]
  have hnot : x ∉ P := fun hx => (hlt x hx).false
  refine ⟨insert x P,insert_subset (hS hx) (hP.trans hX),Y,hY.trans hX,
    by rw [card_insert_of_notMem hnot,hpc],hy,?_,?_,?_⟩
  · intro z hz
    linarith [hsep z (hY hz)]
  · intro u hu v hv h
    rcases mem_insert.mp hv with rfl | hvP
    · rcases mem_insert.mp hu with rfl | hu
      · exact h.false.elim
      exact ((hlt u hu).not_ge h.le).elim
    rcases mem_insert.mp hu with rfl | hu
    · exact hsep _ (hP hvP)
    exact hpp u hu v hvP h
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu
    · exact hsep _ (hY hv)
    exact hpy u hu v hv

-- The rank at 31/32 is at least 11.5 times the rank at 1/2.
set_option maxHeartbeats 1000000 in
private lemma three_tail {A : Finset ℝ} {m : ℕ}
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (3:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x)
    (hn : ∀ B ⊆ A, B.card = m+5 → ¬ AddDissociated (B : Set ℝ))
    (hc : 2^(m+5) ≤ A.card) :
    ∃ b ∈ A, 2^(m+4) < (A.filter (· ≤ b)).card ∧
      2^m ≤ (A.filter (23*b/2 ≤ ·)).card := by
  obtain ⟨x,hx,hmono,hblock,hcuts⟩ :=
    rank_grid (n:=31) (m:=m) (by rw [pow_add,mul_comm] at hc; exact hc)
  have cut (p l i d r h n : ℕ) (C M : ℝ) (hp' : p+l ≤ 31) (hi : i+d ≤ 31)
      (hcase :
        (r = 2 ∧ h = 0 ∧ C = x (p+l)) ∨ (r = 5 ∧ h = 1 ∧ C = 4*x (p+l)) ∨
        (r = 3 ∧ h = 0 ∧ C = 2*x (p+l)-x p ∧ M = 3*x p) ∨
        (r = 6 ∧ h = 0 ∧ C = 5*x (p+l)-x p ∧ M = 4*x p-x (p+l)) ∨
        (r = 8 ∧ h = 0 ∧ C = 7*x (p+l) ∧ M = 5*x p-2*x (p+l)))
      (hlo : 2^(3+h) ≤ 2*l)
      (hhi : m+5 ≤ r+1 ∨ n*2^(m+5-1-r+h) ≤ d*2^m) :
      x i+n*(3*(x i-C)/5) ≤ x (i+d) ∨ x i+n*(3*M/8) ≤ x (i+d) := by
    obtain ⟨L,hL,hLc,hl⟩ := hblock p l hp'
    obtain ⟨S,hS,hSc,hs⟩ := hblock i d hi
    have hsize : 2^(m+5-2+h) < 2*L.card := calc
      _ = 2^(3+h)*2^m := by rw [← pow_add,show m+5-2+h=3+h+m by omega]
      _ ≤ 2*l*2^m := Nat.mul_le_mul_right _ hlo
      _ < _ := by rw [mul_assoc]; omega
    exact signed_count (q:=3) (hp _ (hx _ (by omega : p ≤ 31))).le (hmono p (p+l) (by omega) hp')
      (Or.inl ⟨rfl,hcase⟩) hmod hp hn hL hl (by omega) hsize hS hs (hmono _ _ (by omega) hi)
      (card_pos.mp (by omega)) n (hhi.imp_right (fun h => h.trans_lt hSc))
  have hm : 23*x 16 ≤ 2*x 31 := by
    apply three_linear x (hp _ (hx 16 (by decide)))
    · intro i hi
      by_contra! h
      obtain ⟨S,hS,hSc,hs⟩ := hblock i 16 (by omega)
      have hsize : 2^(m+4) ≤ S.card := by rw [pow_add,mul_comm]; exact hSc.le
      obtain ⟨B,hB,hbc,hbd⟩ := modular_interval S (q:=3) (by decide)
        (fun _ ht _ hu => hmod _ (ht.trans hS) _ (hu.trans hS))
        (hp _ (hx i (by omega))) (fun z hz => by
          have hh := hs z hz
          exact ⟨hh.1,by norm_num; linarith [hh.2]⟩) _ hsize
      exact hn B (hB.trans hS) hbc hbd
    · intro i hi
      have h := cut 0 4 i 4 2 0 1 (x 4) (8*(x (i+4)-x i+1)) (by decide) hi
        (Or.inl ⟨rfl,rfl,rfl⟩) (by decide) (Or.inr (by
          rw [show m+5-1-2+0=m+2 by omega,pow_add]; omega))
      rcases h with h | h <;> norm_num at h <;> linarith [hmono i (i+4) (by omega) hi]
    · intro i hi
      have h := cut 0 8 i 1 5 1 1 (4*x 8) (8*(x (i+1)-x i+1)) (by decide) hi
        (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) (by decide) (by
          by_cases hm : m=0
          · exact Or.inl (by omega)
          exact Or.inr (by rw [show m+5-1-5+1=m by omega]))
      rcases h with h | h <;> norm_num at h <;> linarith [hmono i (i+1) (by omega) hi]
    · intro p i hp1 hp3 hi
      have h := cut (4*p) 4 i 2 3 0 1 (2*x (4*p+4)-x (4*p)) (3*x (4*p)) (by omega) hi
        (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))) (by decide)
        (Or.inr (by rw [show m+5-1-3+0=m+1 by omega,pow_succ']; omega))
      norm_num at h
      exact h.imp (fun h => by linarith) (fun h => by linarith)
    · intro p i hp1 hp3 hi
      have h := cut (4*p) 4 i 1 6 0 4 (5*x (4*p+4)-x (4*p)) (4*x (4*p)-x (4*p+4))
        (by omega) hi (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))) (by decide) (by
          by_cases hm : m≤2
          · exact Or.inl (by omega)
          right
          rw [show 4=(2:ℕ)^2 by decide,← pow_add,show 2+(m+5-1-6+0)=m by omega,one_mul])
      norm_num at h
      exact h.imp (fun h => by linarith) (fun h => by linarith)
    · intro p i hp1 hp3 hi
      have h := cut (4*p) 4 i 1 8 0 16 (7*x (4*p+4)) (5*x (4*p)-2*x (4*p+4))
        (by omega) hi (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)))) (by decide) (by
          by_cases hm : m≤4
          · exact Or.inl (by omega)
          right
          rw [show 16=(2:ℕ)^4 by decide,← pow_add,show 4+(m+5-1-8+0)=m by omega,one_mul])
      norm_num at h
      exact h.imp (fun h => by linarith) (fun h => by linarith)
  refine ⟨x 16,hx _ (by decide),?_,?_⟩
  · rw [pow_add,mul_comm]
    exact (hcuts 16 (by decide)).1
  have ht : 2^m ≤ (A.filter (x 31 ≤ ·)).card := by
    simpa using (hcuts 31 (by decide)).2
  apply ht.trans
  apply card_le_card
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,by linarith⟩

/-- Sharp threshold for positive sets with the ternary cardinality condition. -/
theorem ternary_sharp (A : Finset ℝ)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (3:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (k : ℕ) (hc : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  by_cases hk : k ≤ 6
  · exact sharp_small A hp k hk hc
  by_contra! hn
  obtain ⟨m,he⟩ : ∃ m, k = m+5 := ⟨k-5,by omega⟩
  obtain ⟨b,hb,hlo,hhi⟩ := three_tail (m:=m) hmod hp (he ▸ hn) (he ▸ hc)
  have hb' := hp b hb
  let L := A.filter (· ≤ b)
  have hLA : L ⊆ A := filter_subset _ _
  have hl : ∀ x ∈ L, x ≤ b := fun x hx => (mem_filter.mp hx).2
  have hlc : 2^k < 2*L.card := by
    rw [show k=m+4+1 by omega,pow_succ']
    change 2^(m+4) < L.card at hlo
    omega
  have hl' : ∀ x ∈ L, 0 < x ∧ x ≤ b := fun x hx => ⟨hp _ (hLA hx),hl x hx⟩
  let S := A.filter (23*b/2 ≤ ·)
  have hs : 2^m ≤ S.card := hhi
  by_cases hsmall : k < 12
  · obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2^m by positivity).trans_le hs)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    let c := (((k-2:ℕ):ℝ)+1)*b
    have ht : ((k-2:ℕ):ℝ) ≤ 9 := by exact_mod_cast (show k-2 ≤ 9 by omega)
    have hd : 0 < x-c := by unfold c; linarith [mul_le_mul_of_nonneg_right ht hb'.le]
    obtain ⟨B,hB,hbc,hbd⟩ := shifted_group (q:=3) (by decide) hmod hd hb' hLA hl'
      (singleton_subset_iff.mpr hx) 0 (k-2) 2 (by omega)
      (by rwa [show 0+(k-2)+2=k by omega])
      (fun y hy => by rw [mem_singleton.mp hy]; unfold c at *; constructor <;> linarith)
      (singleton_nonempty _) (Or.inl rfl)
    exact hn B hB (by omega) hbd
  obtain ⟨s,he'⟩ : ∃ s, k = s+12 := ⟨k-12,by omega⟩
  have htest : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a →
      (∀ x ∈ Y, 11*b+a ≤ x ∧ x ≤ 11*b+8/5*a) → Y.card ≤ 2^(s+2) := by
    intro Y hY a ha hw
    by_contra! h
    obtain ⟨B,hB,hbc,hbd⟩ := shifted_group (q:=3) (by decide) hmod ha hb' hLA hl' hY
      s 10 2 (by decide) (by rwa [show s+10+2=k by omega]) (by norm_num; exact hw)
      (card_pos.mp ((show 0 < 2^(s+2) by positivity).trans h)) (Or.inr h.le)
    exact hn B hB (by omega) hbd
  have hcount : 32*2^(s+2) ≤ S.card := by
    rw [show m=5+(s+2) by omega,pow_add] at hs
    exact hs
  obtain ⟨P,hP,Y,hY,hpc,hy,hmin,hpp,hpy⟩ := first_four hb' (by positivity) htest
    (filter_subset (23*b/2 ≤ ·) A) (fun x hx => (mem_filter.mp hx).2) hcount
  have hcount' : 2^(k+1+0-1-5*2) ≤ Y.card := by
    rw [show k+1+0-1-5*2=s+2 by omega]
    exact hy
  obtain ⟨B,hB,hbc,hbd⟩ := modular_prefix (k:=k) (d:=0) (v:=1) (q:=3)
    (by decide) (by decide) hmod hp hb' hLA hl (by simpa using hlc) (k-4) 2 (by omega) hY
    (fun y hy' => by linarith [hmin y hy']) hcount' hP
    (fun i hi => by rw [hpc]; interval_cases i <;> decide)
    (fun x hx y hy' h => by linarith [hpp x hx y hy' h])
    (fun x hx y hy' => by linarith [hpy x hx y hy'])
  exact hn B hB hbc hbd

/-- The sharp threshold when every subset-sum equality preserves
cardinality modulo the same integer q of size at least three. -/
theorem modular_sharp (A : Finset ℝ) {q : ℕ} (hq : 3 ≤ q)
    (hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (q:ℤ) ∣ (u.card:ℤ) - t.card)
    (hp : ∀ x ∈ A, 0 < x) (k : ℕ) (hc : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  rcases eq_or_ne q 3 with rfl | h
  · exact ternary_sharp A hmod hp k hc
  exact four_sharp A (q:=q) (by omega) hmod hp k hc

-- Improved general bound. Here q = 1 imposes no restriction on the set.

private lemma rank_growth {A S : Finset ℝ} {a b c : ℝ} {n q : ℕ}
    (hs : ∀ Y ⊆ A, ∀ u : ℝ, 0 < u → (∀ x ∈ Y, c+u ≤ x ∧ x ≤ c+8/5*u) → Y.card ≤ q)
    (hS : S ⊆ A) (hw : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hab : a ≤ b)
    (hc : n*q < S.card) :
    c+(8/5)^n*(a-c) ≤ b := by
  by_cases h : a ≤ c
  · have hpow : (1:ℝ) ≤ (8/5)^n := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr h)]
  by_contra! hf
  apply hc.not_ge
  exact geometric_count (by norm_num : (0:ℝ) < 8/5) hs
    (sub_pos.mpr (not_le.mp h)) n hS (fun x hx => by
      have hx' := hw x hx
      exact ⟨by linarith, by linarith⟩)

-- Rank steps have size N/16, with N = 2^k.
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
private lemma global_linear (x : ℕ → ℝ) (hpos : 0 < x 16)
    (hmono : ∀ i : ℕ, i+1 ≤ 46 → x i ≤ x (i+1))
    (hR : ∀ i : ℕ, i+8 ≤ 46 → 8*x i ≤ 5*x (i+8))
    (h3 : ∀ i : ℕ, i+4 ≤ 46 → 8*x i-9*x 8 ≤ 5*x (i+4))
    (h7 : ∀ i : ℕ, i+1 ≤ 46 → 64*x i-273*x 16 ≤ 25*x (i+1))
    (h6 : ∀ p i : ℕ, p+2 ≤ 46 → i+1 ≤ 46 →
      29*x i-144*x (p+2) ≤ 5*x (i+1) ∨ x i+3*(3*x p-2*x (p+2)) ≤ x (i+1))
    (h8 : ∀ p i : ℕ, p+2 ≤ 46 → i+1 ≤ 46 →
      101*x i-768*x (p+2) ≤ 5*x (i+1) ∨ x i+12*(4*x p-3*x (p+2)) ≤ x (i+1)) :
    9*x 16 ≤ x 46 := by
  by_contra! hfail
  rcases h8 8 44 (by decide) (by decide) with d75 | d75
  · rcases h8 10 45 (by decide) (by decide) with d83 | d83
    · rcases h6 10 44 (by decide) (by decide) with d33 | d33
      · linarith only [hpos,hfail,hR 8 (by decide),hR 12 (by decide),hR 16 (by decide),hR 20 (by decide),hR 24 (by decide),hR 28 (by decide),hR 32 (by decide),h3 36 (by decide),h3 40 (by decide),d83,d33]
      · linarith only [hpos,hfail,hR 8 (by decide),hR 12 (by decide),hR 16 (by decide),hR 20 (by decide),hR 24 (by decide),hR 28 (by decide),hR 32 (by decide),h3 36 (by decide),h3 40 (by decide),d75,d83,d33]
    · linarith only [hpos,hfail,hmono 44 (by decide),hR 8 (by decide),hR 12 (by decide),hR 16 (by decide),hR 20 (by decide),hR 24 (by decide),hR 28 (by decide),hR 32 (by decide),h3 36 (by decide),h3 40 (by decide),d75,d83]
  · rcases h8 10 44 (by decide) (by decide) with d82 | d82
    · rcases h6 12 44 (by decide) (by decide) with d40 | d40
      · rcases h8 10 45 (by decide) (by decide) with d83 | d83
        · rcases h6 10 42 (by decide) (by decide) with d31 | d31
          · linarith only [hpos,hfail,hmono 43 (by decide),hR 10 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 18 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 26 (by decide),hR 28 (by decide),hR 30 (by decide),hR 32 (by decide),h3 34 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d40,d83,d31]
          · linarith only [hpos,hfail,hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),hR 30 (by decide),h3 30 (by decide),h3 32 (by decide),h3 34 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d40,d83,d31]
        · rcases h6 14 45 (by decide) (by decide) with d48 | d48
          · rcases h6 10 42 (by decide) (by decide) with d31 | d31
            · linarith only [hpos,hfail,hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),hR 30 (by decide),hR 32 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d40,d83,d48,d31]
            · linarith only [hpos,hfail,hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),hR 30 (by decide),h3 30 (by decide),h3 32 (by decide),h3 34 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d40,d48,d31]
          · rcases h6 10 42 (by decide) (by decide) with d31 | d31
            · linarith only [hpos,hfail,hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),hR 30 (by decide),h3 32 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d40,d83,d48,d31]
            · linarith only [hpos,hfail,hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),hR 30 (by decide),h3 32 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d40,d83,d48,d31]
      · rcases h8 10 45 (by decide) (by decide) with d83 | d83
        · linarith only [hpos,hfail,hmono 10 (by decide),hmono 11 (by decide),hmono 14 (by decide),hmono 15 (by decide),hR 12 (by decide),hR 16 (by decide),hR 20 (by decide),hR 24 (by decide),hR 28 (by decide),hR 32 (by decide),h3 36 (by decide),h3 40 (by decide),d75,d40,d83]
        · rcases h6 14 45 (by decide) (by decide) with d48 | d48
          · linarith only [hpos,hfail,hmono 34 (by decide),hmono 35 (by decide),hR 14 (by decide),hR 16 (by decide),hR 22 (by decide),hR 24 (by decide),h3 30 (by decide),h3 32 (by decide),h3 36 (by decide),h3 40 (by decide),d75,d82,d40,d83,d48]
          · linarith only [hpos,hfail,hR 16 (by decide),hR 24 (by decide),h3 32 (by decide),h3 36 (by decide),h3 40 (by decide),h7 45 (by decide),d75,d82,d40,d83,d48]
    · rcases h6 12 44 (by decide) (by decide) with d40 | d40
      · rcases h6 14 45 (by decide) (by decide) with d48 | d48
        · linarith only [hpos,hfail,hmono 38 (by decide),hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),h3 30 (by decide),h3 32 (by decide),h3 34 (by decide),h3 36 (by decide),h3 39 (by decide),h3 40 (by decide),d75,d82,d40,d48]
        · linarith only [hpos,hfail,hmono 42 (by decide),hmono 43 (by decide),hR 12 (by decide),hR 14 (by decide),hR 16 (by decide),hR 20 (by decide),hR 22 (by decide),hR 24 (by decide),hR 28 (by decide),h3 30 (by decide),h3 32 (by decide),h3 34 (by decide),h3 36 (by decide),h3 38 (by decide),h3 40 (by decide),d75,d82,d40,d48]
      · rcases h6 14 45 (by decide) (by decide) with d48 | d48
        · linarith only [hpos,hfail,hmono 14 (by decide),hmono 15 (by decide),hR 15 (by decide),hR 16 (by decide),hR 23 (by decide),hR 24 (by decide),h3 31 (by decide),h3 32 (by decide),h3 35 (by decide),h3 36 (by decide),h3 39 (by decide),h3 40 (by decide),h7 43 (by decide),d75,d82,d40,d48]
        · rcases h6 14 44 (by decide) (by decide) with d47 | d47
          · linarith only [hpos,hfail,hR 16 (by decide),hR 24 (by decide),h3 32 (by decide),h3 36 (by decide),h3 40 (by decide),h7 45 (by decide),d75,d82,d40,d48,d47]
          · linarith only [hpos,hfail,hR 16 (by decide),hR 24 (by decide),h3 32 (by decide),h3 36 (by decide),h3 40 (by decide),h7 45 (by decide),d75,d82,d40,d48,d47]

set_option maxHeartbeats 1400000 in
private lemma global_tail {A : Finset ℝ} {m : ℕ} (hm : 3 ≤ m)
    (hp : ∀ x ∈ A, 0 < x)
    (hn : ∀ B ⊆ A, B.card = m+4 → ¬ AddDissociated (B : Set ℝ))
    (hc : 50*2^m ≤ A.card) :
    ∃ b ∈ A, 2^(m+4) < (A.filter (· ≤ b)).card ∧
      4*2^m ≤ (A.filter (9*b ≤ ·)).card := by
  obtain ⟨x,hx,hmono,hblock,hcuts⟩ := rank_grid (n:=49) (m:=m) hc
  have hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (1:ℤ) ∣ (u.card:ℤ) - t.card := by simp
  have hcut (p i r n : ℕ) (C M : ℝ) (hp' : p+2 ≤ 46) (hi : i+1 ≤ 46)
      (hcase : (r = 6 ∧ C = 6*x (p+2) ∧ M = 3*x p-2*x (p+2)) ∨
        (r = 8 ∧ C = 8*x (p+2) ∧ M = 4*x p-3*x (p+2)))
      (hhi : m+4 ≤ r+1 ∨ n*2^(m+4-1-r+0) ≤ 2^m) :
      x i+n*(3*(x i-C)/5) ≤ x (i+1) ∨ x i+n*(3*M/8) ≤ x (i+1) := by
    obtain ⟨L,hL,hLc,hl⟩ := hblock p 2 (by omega)
    obtain ⟨S,hS,hSc,hs⟩ := hblock i 1 (by omega)
    have hsize : 2^(m+4-2+0) < 2*L.card := by
      rw [show m+4-2+0=2+m by omega,pow_add]
      omega
    rw [one_mul] at hSc
    exact signed_count (q:=1) (h:=0) (r:=r) (C:=C) (M:=M)
      (hp _ (hx p (by omega))).le (hmono p (p+2) (by omega) (by omega))
      (Or.inr ⟨rfl,rfl,hcase⟩) hmod hp hn hL hl (by omega) hsize hS hs
      (hmono _ _ (by omega) (by omega)) (card_pos.mp (by omega)) n
      (hhi.imp_right (fun h => h.trans_lt hSc))
  have h16 := (hcuts 16 (by decide)).1
  have hlc : 2^(m+4) < (A.filter (· ≤ x 16)).card := by
    rw [pow_add,mul_comm]; exact h16
  have hresult : 9*x 16 ≤ x 46 := by
    apply global_linear x (hp _ (hx 16 (by decide)))
    · exact fun i hi => hmono _ _ (by omega) (by omega)
    · intro i hi
      obtain ⟨S,hS,hSc,hs⟩ := hblock i 8 (by omega)
      by_contra! hf
      have hsize : 2^(m+3) ≤ S.card := by rw [pow_add,mul_comm]; exact hSc.le
      obtain ⟨B,hB,hbc,hbd⟩ := short_interval S (hp _ (hx i (by omega))) (fun y hy => by
        have := hs y hy
        exact ⟨this.1,by linarith⟩) _ hsize
      exact hn B (hB.trans hS) hbc hbd
    · intro i hi
      obtain ⟨S,hS,hSc,hs⟩ := hblock i 4 (by omega)
      have hd := translated_density (q:=1) le_rfl hmod hp (hp _ (hx 8 (by decide)))
        (filter_subset (· ≤ x 8) A) (fun y hy => (mem_filter.mp hy).2) hn m 2 2
        (by omega) (by decide) (by
          rw [show m+4+2-3=3+m by omega,pow_add]
          exact (hcuts 8 (by decide)).1)
      have h := rank_growth (c:=3*x 8) (n:=1) (q:=2^(m+2)) (by norm_num at hd; exact hd)
        hS hs (hmono _ _ (by omega) (by omega)) (by rw [one_mul,pow_add,mul_comm]; exact hSc)
      norm_num at h; linarith
    · intro i hi
      obtain ⟨S,hS,hSc,hs⟩ := hblock i 1 (by omega)
      by_cases hsmall : m = 3
      · have hle : x i ≤ 7*x 16 := by
          by_contra! hgt
          have hb := hp _ (hx 16 (by decide))
          obtain ⟨B,hB,hbc,hbd⟩ := shifted_group (q:=1) (by decide) hmod
            (show 0 < x i-6*x 16 by linarith) hb (filter_subset (· ≤ x 16) A)
            (fun y hy => ⟨hp _ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩)
            (singleton_subset_iff.mpr (hx i (by omega))) 0 5 3 (by decide) (by
              rw [show 0+5+3=m+4+1 by omega,pow_succ']; omega)
            (fun y hy => by rw [mem_singleton.mp hy]; norm_num; linarith)
            (singleton_nonempty _) (Or.inl rfl)
          exact hn B hB (by omega) hbd
        linarith [hmono i (i+1) (by omega) (by omega)]
      have hd := translated_density (q:=1) le_rfl hmod hp (hp _ (hx 16 (by decide)))
        (filter_subset (· ≤ x 16) A) (fun y hy => (mem_filter.mp hy).2) hn (m-4) 6 3
        (by omega) (by decide) (by rwa [show m+4+3-3=m+4 by omega])
      have h := rank_growth (c:=7*x 16) (n:=2) (q:=2^(m-4+3)) (by norm_num at hd; exact hd)
        hS hs (hmono _ _ (by omega) (by omega)) (by
          rw [one_mul] at hSc
          rwa [← pow_succ',show m-4+3+1=m by omega])
      norm_num at h; linarith
    · intro p i hp' hi
      have h := hcut p i 6 8 (6*x (p+2)) (3*x p-2*x (p+2)) hp' hi
        (Or.inl ⟨rfl,rfl,rfl⟩) (Or.inr (by
          rw [show 8=(2:ℕ)^3 by decide,← pow_add,show 3+(m+4-1-6+0)=m by omega]))
      norm_num at h
      exact h.imp (fun h => by linarith) (fun h => by linarith)
    · intro p i hp' hi
      have h := hcut p i 8 32 (8*x (p+2)) (4*x p-3*x (p+2)) hp' hi
        (Or.inr ⟨rfl,rfl,rfl⟩) (by
          by_cases hh : m ≤ 5
          · exact Or.inl (by omega)
          right
          rw [show 32=(2:ℕ)^5 by decide,← pow_add,show 5+(m+4-1-8+0)=m by omega])
      norm_num at h
      exact h.imp (fun h => by linarith) (fun h => by linarith)
  refine ⟨x 16,hx 16 (by decide),hlc,?_⟩
  have ht : 4*2^m ≤ (A.filter (x 46 ≤ ·)).card := (hcuts 46 (by decide)).2
  apply ht.trans
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hresult.trans (mem_filter.mp hy).2⟩

-- Supply one point directly, then continue at stage two if the tail is sparse.
private lemma middle_finish {A L S : Finset ℝ} {p b : ℝ} {k : ℕ}
    (hp : ∀ x ∈ A, 0 < x) (hb : 0 < b) (hL : L ⊆ A)
    (hl : ∀ x ∈ L, x ≤ b) (hlc : 2^k < L.card) (hk : 3 ≤ k)
    (hpa : p ∈ A) (hpo : 24*b ≤ p)
    (hS : S ⊆ A) (hs : ∀ x ∈ S, p+24*b ≤ x) (hc : 2^(k-5) ≤ S.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  have place (s t : ℕ) (he : k = s+t+3) (ht : t ≤ 14) {H : Finset ℝ}
      (hH : H ⊆ S) (hne : H.Nonempty) (hsize : s = 0 ∨ 2^(s+4) ≤ H.card)
      (hw : ∀ x ∈ H, ∀ y ∈ H, x ≤ y+3*b) :
      ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
    obtain ⟨a,ha,hmin⟩ := exists_min_image H id hne
    have ht' : (t:ℝ) ≤ 14 := by exact_mod_cast ht
    obtain ⟨B,hB,hbc,hbd⟩ := middle_extension L H (a:=a) (W:=3*b) (R:=24*b) hb
      (by positivity) (fun x hx => ⟨hp _ (hL hx),hl _ hx⟩)
      (fun x hx => ⟨hmin _ hx,hw _ hx _ ha⟩) s t 4 (by omega)
      (by linarith [mul_le_mul_of_nonneg_right ht' hb.le])
      (by rw [show s+t+4=k+1 by omega,pow_succ']; omega) hne hsize hpo (hs _ (hH ha))
    exact ⟨B,hB.trans (union_subset (union_subset (hH.trans hS) hL)
      (singleton_subset_iff.mpr hpa)),by omega,hbd⟩
  by_cases hsmall : k ≤ 17
  · obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 2^(k-5) by positivity).trans_le hc)
    apply place 0 (k-3) (by omega) (by omega) (singleton_subset_iff.mpr hx)
      (singleton_nonempty _) (Or.inl rfl)
    intro y hy z hz
    rw [mem_singleton.mp hy,mem_singleton.mp hz]
    linarith
  by_contra! hn
  let s := k-17
  have hd : ∀ X ⊆ S, ∀ a : ℝ, (∀ x ∈ X, a ≤ x ∧ x ≤ a+3*b) → X.card ≤ 2^(s+4) := by
    intro X hX a hw
    by_contra! h
    obtain ⟨B,hB,hbc,hbd⟩ := place s 14 (by unfold s; omega) le_rfl hX
      (card_pos.mp ((show 0 < 2^(s+4) by positivity).trans h)) (Or.inr h.le)
      (fun x hx y hy => by linarith [(hw x hx).2,(hw y hy).1])
    exact hn B hB hbc hbd
  have hcost : ∀ X ⊆ S, ∀ a : ℝ, (∀ x ∈ X, a ≤ x ∧ x < a+128*b) →
      X.card ≤ 43*2^(s+4) := by
    intro X hX a hw
    exact interval_budget hd 43 hX a (fun x hx => by
      have hh := hw x hx
      exact ⟨hh.1,by norm_num; linarith⟩)
  have hlarge : 2^(k+1+0-5*2)+4*(43*2^(s+4)) ≤ S.card := by
    apply le_trans _ hc
    rw [show k+1+0-5*2=4+(s+4) by unfold s; omega,
      show k-5=8+(s+4) by unfold s; omega,pow_add 2 4,pow_add 2 8]
    omega
  obtain ⟨P,hP,Y,hY,hpc,hy,hpp,hpy⟩ := peel_prefix (by positivity : 0 < 128*b)
    (by positivity : 0 < 2^(k+1+0-5*2)) hcost 4 hlarge
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨B,hB,hbc,hbd⟩ := modular_prefix (k:=k) (d:=0) (v:=0) (q:=1) (by decide) (by decide) (by simp) hp hb hL hl
    (by rw [Nat.sub_zero,Nat.sub_zero,pow_succ']; omega) (k-4) 2 (by omega) (hY.trans hS)
    (fun y hy => by norm_num; linarith [hpy _ hx _ hy, hp _ (hS (hP hx))]) hy (hP.trans hS)
    (fun i hi => by rw [hpc]; interval_cases i <;> decide)
    (fun x hx y hy h => by norm_num; linarith [hpp x hx y hy h])
    (fun x hx y hy => by norm_num; linarith [hpy x hx y hy])
  exact hn B hB hbc hbd

/-- An unconditional threshold of (25/8) · 2^k for positive reals. -/
theorem positive_threshold (A : Finset ℝ) (hp : ∀ x ∈ A, 0 < x)
    (k : ℕ) (hc : 25*2^k ≤ 8*A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  by_cases hsmall : k ≤ 6
  · exact sharp_small A hp k hsmall (by omega)
  by_contra! hn
  obtain ⟨m,he⟩ : ∃ m, k = m+4 := ⟨k-4,by omega⟩
  have hsize : 50*2^m ≤ A.card := by rw [he,pow_add] at hc; omega
  obtain ⟨b,hb,hlo,hhi⟩ := global_tail (m:=m) (by omega) hp (he ▸ hn) hsize
  have hb' := hp _ hb
  let L := A.filter (· ≤ b)
  have hL : L ⊆ A := filter_subset _ _
  have hl : ∀ y ∈ L, y ≤ b := fun y hy => (mem_filter.mp hy).2
  have hlc : 2^k < L.card := by rw [he]; exact hlo
  have hmod : ∀ t ⊆ A, ∀ u ⊆ A, (∑ x ∈ t, x) = ∑ x ∈ u, x →
      (1:ℤ) ∣ (u.card:ℤ) - t.card := by simp
  by_cases hs : k = 7
  · obtain ⟨x,hx⟩ := card_pos.mp ((show 0 < 4*2^m by positivity).trans_le hhi)
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨B,hB,hbc,hbd⟩ := shifted_group (q:=1) (by decide) hmod
      (show 0 < x-6*b by linarith) hb' hL (fun _ h => ⟨hp _ (hL h),hl _ h⟩)
      (singleton_subset_iff.mpr hx) 0 5 3 (by decide)
      (by rw [show 0+5+3=k+1 by omega,pow_succ']; omega)
      (fun y hy => by rw [mem_singleton.mp hy]; norm_num; linarith)
      (singleton_nonempty _) (Or.inl rfl)
    exact hn B hB (by omega) hbd
  have htest : ∀ Y ⊆ A, ∀ a : ℝ, 0 < a →
      (∀ y ∈ Y, 7*b+a ≤ y ∧ y ≤ 7*b+8/5*a) → Y.card ≤ 2^(k-5) := by
    have h := translated_density (q:=1) le_rfl hmod hp hb' hL hl hn (k-8) 6 3
      (by omega) (by decide) (by rwa [show k+3-3=k by omega])
    rw [show k-8+3=k-5 by omega] at h
    norm_num at h
    exact h
  have hcount : 8*2^(k-5) ≤ (A.filter (9*b ≤ ·)).card := by
    rw [show m=k-5+1 by omega,pow_succ'] at hhi
    omega
  have hfirst := shifted_skip htest (x:=9*b) (y:=24*b) (by linarith) 5 (by norm_num; linarith)
  have hy : 3*2^(k-5) ≤ (A.filter (24*b ≤ ·)).card := by omega
  obtain ⟨p,hp',hmin⟩ := exists_min_image (A.filter (24*b ≤ ·)) id
    (card_pos.mp ((show 0 < 3*2^(k-5) by positivity).trans_le hy))
  obtain ⟨hpa,hpo⟩ := mem_filter.mp hp'
  have hsub : A.filter (24*b ≤ ·) ⊆ A.filter (p ≤ ·) := fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1,hmin _ hz⟩
  have hsecond := shifted_skip htest (x:=p) (y:=p+24*b) (by linarith) 2 (by norm_num; linarith)
  have hsize' : 2^(k-5) ≤ (A.filter (p+24*b ≤ ·)).card := by
    have := card_le_card hsub
    omega
  obtain ⟨B,hB,hbc,hbd⟩ := middle_finish hp hb' hL hl hlc (by omega) hpa hpo
    (filter_subset (p+24*b ≤ ·) A) (fun _ hz => (mem_filter.mp hz).2) hsize'
  exact hn B hB hbc hbd

/-- The corresponding threshold for arbitrary reals, including both signs and zero. -/
theorem real_threshold (n k : ℕ) (hc : 25*2^k ≤ 4*n) : k ≤ Erdos963.f n := by
  by_cases h : k ≤ 2
  · interval_cases k
    · exact Nat.zero_le _
    · exact signs n 2 1 (by norm_num at hc; omega)
        (fun A hp hA => sharp_small A hp 1 (by decide) hA)
    · exact signs n 4 2 (by norm_num at hc; omega)
        (fun A hp hA => sharp_small A hp 2 (by decide) hA)
  obtain ⟨m,he⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
  rw [he,pow_add] at hc
  exact signs n (25*2^m) k (by omega)
    (fun A hp hA => positive_threshold A hp k (by rw [he,pow_add]; omega))

/-- One reduced residue class, with arbitrary common positive scaling. -/
theorem residue_sharp (A : Finset ℝ) {q : ℕ} (hq : 3 ≤ q)
    {r : ℤ} (hr : IsCoprime (q:ℤ) r) {d : ℝ} (hd : 0 < d)
    (hres : ∀ x ∈ A, ∃ z : ℤ, x = d*z ∧ (q:ℤ) ∣ z-r)
    (hp : ∀ x ∈ A, 0 < x) (k : ℕ) (hc : 2^k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  have hs : ∀ T ⊆ A, ∃ n : ℤ, (∑ x ∈ T, x) = d*n ∧ (q:ℤ) ∣ n-(T.card:ℤ)*r := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0,by simp,by simp⟩
    | @insert x T hx ih =>
      intro ht
      obtain ⟨hz,hT⟩ := insert_subset_iff.mp ht
      obtain ⟨z,hxz,hzr⟩ := hres x hz
      obtain ⟨n,hn,hnr⟩ := ih hT
      refine ⟨z+n,?_,?_⟩
      · rw [sum_insert hx,hn,hxz,Int.cast_add,mul_add]
      · rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,
          show z+n-((T.card:ℤ)+1)*r=z-r+(n-(T.card:ℤ)*r) by ring]
        exact dvd_add hzr hnr
  apply modular_sharp A hq _ hp k hc
  intro t ht u hu he
  obtain ⟨a,ha,hat⟩ := hs t ht
  obtain ⟨b,hb,hbu⟩ := hs u hu
  rw [ha,hb] at he
  have hab : a = b := by exact_mod_cast mul_left_cancel₀ hd.ne' he
  subst b
  apply hr.dvd_of_dvd_mul_right
  rw [show ((u.card:ℤ)-t.card)*r=(a-t.card*r)-(a-u.card*r) by ring]
  exact dvd_sub hat hbu

/- Rational rank and the dimension of the short relations

The first estimate uses the two diagonals and sides of a random
parallelogram. Iteration bounds the concentrations of independent sums.
The second argument extends a dissociated subset in any heavy parity
class. Together these give the sharp threshold away from low dimension.
-/

-- The joint distribution r of the two sides of a parallelogram has
-- marginals h². Three applications of Cauchy-Schwarz keep constant one.
private lemma sides_holder {ι : Type*} (D : Finset ι) (h : ι → ℝ) (r : ι × ι → ℝ)
    (hp : ∀ d ∈ D, 0 < h d) (hr : ∀ z, 0 ≤ r z)
    (hl : ∀ d ∈ D, ∑ t ∈ D, r (d,t) = h d ^ 2)
    (ht : ∀ t ∈ D, ∑ d ∈ D, r (d,t) = h t ^ 2) :
    (∑ z ∈ D ×ˢ D, r z) ^ 4 ≤ (∑ z ∈ D ×ˢ D, r z ^ 2) * (∑ d ∈ D, h d) ^ 4 := by
  let S := D ×ˢ D
  let a := fun z : ι × ι => h z.1 * h z.2
  have ha : ∀ z ∈ S, 0 < a z := fun z hz =>
    mul_pos (hp _ (mem_product.mp hz).1) (hp _ (mem_product.mp hz).2)
  have h₁ : (∑ z ∈ S, r z) ^ 2 ≤
      (∑ z ∈ S, r z * √(a z)) * (∑ z ∈ S, r z / √(a z)) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun z _ => mul_nonneg (hr z) (Real.sqrt_nonneg _))
      (fun z _ => div_nonneg (hr z) (Real.sqrt_nonneg _)) ?_
    intro z hz
    have hz' := Real.sqrt_pos.2 (ha z hz)
    exact le_of_eq (by field_simp)
  have h₂ : (∑ z ∈ S, r z * √(a z)) ^ 2 ≤
      (∑ z ∈ S, r z ^ 2) * (∑ d ∈ D, h d) ^ 2 := by
    refine (sum_mul_sq_le_sq_mul_sq S r (fun z => √(a z))).trans_eq ?_
    congr 1
    rw [sq, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun z hz => Real.sq_sqrt (ha z hz).le
  have h₃ : (∑ z ∈ S, r z / √(a z)) ^ 2 ≤ (∑ d ∈ D, h d) ^ 2 := by
    have q : (∑ z ∈ S, r z / √(a z)) ^ 2 ≤
        (∑ z ∈ S, r z / h z.1) * (∑ z ∈ S, r z / h z.2) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun z hz => div_nonneg (hr z) (hp _ (mem_product.mp hz).1).le)
        (fun z hz => div_nonneg (hr z) (hp _ (mem_product.mp hz).2).le) ?_
      intro z hz
      rw [div_pow, Real.sq_sqrt (ha z hz).le, div_mul_div_comm, sq]
    refine q.trans_eq ?_
    rw [sq]
    congr 1
    · rw [sum_product]
      exact sum_congr rfl fun d hd => by
        dsimp only
        rw [← sum_div, hl d hd, sq, mul_div_cancel_right₀ _ (hp d hd).ne']
    · rw [sum_product, sum_comm]
      exact sum_congr rfl fun d hd => by
        dsimp only
        rw [← sum_div, ht d hd, sq, mul_div_cancel_right₀ _ (hp d hd).ne']
  calc
    _ = ((∑ z ∈ S, r z) ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ _ := by
      rw [mul_pow]
      exact (mul_le_mul h₂ h₃ (sq_nonneg _) (by positivity)).trans_eq (by ring)

private lemma fibre_sum {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (T : Finset β) (hm : ∀ x ∈ S, f x ∈ T) :
    ∑ y ∈ T, ((S.filter fun x => f x = y).card : ℝ) = S.card := by
  norm_cast
  exact (card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) hm).symm

private lemma fibre_sum_sub {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (T : Finset β) (p : β → Prop) [DecidablePred p] (hm : ∀ y ∈ T, p y) :
    ∑ y ∈ T, ((S.filter fun x => f x = y).card : ℝ) ≤
      (S.filter fun x => p (f x)).card := by
  classical
  let U := S.filter fun x => f x ∈ T
  have h : U ⊆ S.filter fun x => p (f x) := fun x hx =>
    mem_filter.2 ⟨(mem_filter.1 hx).1, hm _ (mem_filter.1 hx).2⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card h))
  rw [← fibre_sum U f T (fun _ hx => (mem_filter.1 hx).2)]
  apply sum_le_sum
  intro y hy
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hs,he⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨mem_filter.2 ⟨hs, he.symm ▸ hy⟩,he⟩

private lemma filter_grid {α β : Type*} (S : Finset α) (T : Finset β) (p : α × β → Prop)
    [DecidablePred p] :
    (((S ×ˢ T).filter p).card : ℝ) =
      ∑ x ∈ S, ((T.filter fun y => p (x,y)).card : ℝ) := by
  simp only [← sum_boole, sum_product]

-- Count diagonal pairs using parity. The two diagonal values determine
-- both side lengths, and their difference belongs to twice G.
open scoped Classical in
private lemma diagonals {α : Type*} (S : Finset α) (f : α → ℝ) (G : AddSubgroup ℝ)
    (D : Finset ℝ) (hD : ∀ d ∈ D, d ∈ G) (L : ℝ)
    (hL : ∀ a : ℝ, ((S.filter fun x => (a - f x) / 2 ∈ G).card : ℝ) ≤ L) :
    let h := fun d => (((S ×ˢ S).filter fun p => f p.1 - f p.2 = d).card : ℝ)
    (∑ z ∈ D ×ˢ D, h (z.1 + z.2) * h (z.1 - z.2)) ≤ (S.card : ℝ)^3 * L := by
  classical
  intro h
  let j := fun z : ℝ × ℝ => (z.1 + z.2, z.1 - z.2)
  let U := (D ×ˢ D).image fun z => z.1 + z.2
  let V := (D ×ˢ D).image fun z => z.1 - z.2
  let W := (U ×ˢ V).filter fun z => (z.1 - z.2) / 2 ∈ G
  have hj : Set.InjOn j ↑(D ×ˢ D) := by
    intro z _ w _ he
    have he' := Prod.mk.inj he
    exact Prod.ext (by linarith) (by linarith)
  have hsub : (D ×ˢ D).image j ⊆ W := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hp
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,?_⟩
    change (z.1 + z.2 - (z.1 - z.2)) / 2 ∈ G
    rw [show (z.1 + z.2 - (z.1 - z.2)) / 2 = z.2 by ring]
    exact hD _ (mem_product.1 hz).2
  have hw (u : ℝ) : ∑ v ∈ V with (u - v) / 2 ∈ G, h v ≤ (S.card : ℝ) * L := by
    refine (fibre_sum_sub (S ×ˢ S) (fun z => f z.1 - f z.2) _
      (fun v => (u - v) / 2 ∈ G) (fun _ hv => (mem_filter.1 hv).2)).trans ?_
    rw [filter_grid]
    refine (sum_le_sum (g := fun _ => L) ?_).trans_eq (by simp)
    intro x _
    refine le_trans ?_ (hL (f x - u))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨hy,hm⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨hy,?_⟩
    rw [show (f x - u - f y) / 2 = -((u - (f x - f y)) / 2) by ring]
    exact G.neg_mem hm
  have hu : ∑ u ∈ U, h u ≤ (S.card : ℝ)^2 := by
    refine (fibre_sum_sub (S ×ˢ S) (fun z => f z.1 - f z.2) U
      (fun _ => True) (fun _ _ => trivial)).trans_eq ?_
    simp [sq]
  have h0 (x : ℝ) : 0 ≤ h x := by unfold h; positivity
  have hL0 := le_trans (Nat.cast_nonneg _) (hL 0)
  calc
    _ = ∑ p ∈ (D ×ˢ D).image j, h p.1 * h p.2 := by rw [sum_image hj]
    _ ≤ ∑ p ∈ W, h p.1 * h p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (h0 _) (h0 _))
    _ ≤ (∑ u ∈ U, h u) * ((S.card : ℝ) * L) := by
      unfold W
      rw [sum_filter, sum_product, sum_mul]
      apply sum_le_sum
      intro u _
      simpa only [sum_filter, mul_sum, mul_ite, mul_zero] using
        mul_le_mul_of_nonneg_left (hw u) (h0 u)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (S.card:ℝ) * L)).trans_eq
      (by ring)

private lemma corner_bound {α : Type*} (S : Finset α) (f : α → ℝ)
    (K : ℝ) (hK : ∀ a : ℝ, ((S.filter fun x => f x = a).card : ℝ) ≤ K)
    (d t : ℝ) :
    let P := fun a => (S ×ˢ S).filter fun z => f z.1 - f z.2 = a
    let R := fun a b => (P a ×ˢ P a).filter fun z => f z.1.1 - f z.2.1 = b
    ((R d t).card : ℝ) ≤ (P (d + t)).card * K ^ 2 := by
  classical
  intro P R
  let T := ((P (d+t)) ×ˢ (S ×ˢ S)).filter fun z =>
    f z.2.1 = f z.1.1 - d ∧ f z.2.2 = f z.1.1 - t
  have he : (R d t).card ≤ T.card := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1,z.2.2),(z.1.2,z.2.1))) ?_ ?_
    · rintro ⟨⟨x,y⟩,z,w⟩ h
      simp only [R,P,T,mem_coe,mem_filter,mem_product] at h ⊢
      obtain ⟨⟨⟨⟨hx,hy⟩,hd⟩,⟨⟨hz,hw⟩,he⟩⟩,ht⟩ := h
      exact ⟨⟨⟨⟨hx,hw⟩,by linarith⟩,hy,hz⟩,by linarith,by linarith⟩
    · rintro ⟨⟨x,y⟩,z,w⟩ _ ⟨⟨x',y'⟩,z',w'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  refine (Nat.cast_le.mpr he).trans ?_
  unfold T
  rw [filter_grid]
  refine (sum_le_sum (g := fun _ => K^2) ?_).trans_eq (by simp)
  intro z _
  rw [filter_product (s := S) (t := S) (fun x => f x = f z.1 - d) (fun x => f x = f z.1 - t),
    card_product, Nat.cast_mul, sq]
  exact mul_le_mul (hK _) (hK _) (by positivity) (le_trans (Nat.cast_nonneg _) (hK 0))

private lemma corner_symmetry {α : Type*} (S : Finset α) (f : α → ℝ) (d t : ℝ) :
    let P := fun a => (S ×ˢ S).filter fun z => f z.1 - f z.2 = a
    let R := fun a b => (P a ×ˢ P a).filter fun z => f z.1.1 - f z.2.1 = b
    (R d t).card = (R t d).card ∧ (R d t).card = (R d (-t)).card := by
  classical
  intro P R
  constructor
  · let j := fun z : (α × α) × α × α => ((z.1.1,z.2.1),(z.1.2,z.2.2))
    have hj (a b : ℝ) {z} (h : z ∈ R a b) : j z ∈ R b a := by
      simp only [j,R,P,mem_filter,mem_product] at h ⊢
      obtain ⟨⟨⟨⟨hx,hy⟩,hd⟩,⟨⟨hz,hw⟩,he⟩⟩,ht⟩ := h
      exact ⟨⟨⟨⟨hx,hz⟩,ht⟩,⟨⟨hy,hw⟩,by linarith⟩⟩,hd⟩
    have hi : Function.Involutive j := fun _ => rfl
    exact le_antisymm
      (card_le_card_of_injOn j (fun _ => hj d t) hi.injective.injOn)
      (card_le_card_of_injOn j (fun _ => hj t d) hi.injective.injOn)
  · have hj (a b : ℝ) {z} (h : z ∈ R a b) : z.swap ∈ R a (-b) := by
      obtain ⟨hp,he⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨mem_product.2 (mem_product.1 hp).symm, by
        simp only [Prod.snd_swap, Prod.fst_swap]
        rw [← he,neg_sub]⟩
    have hc (b : ℝ) : (R d b).card ≤ (R d (-b)).card :=
      card_le_card_of_injOn Prod.swap (fun _ => hj d b) Prod.swap_injective.injOn
    exact le_antisymm (hc _) (by simpa using hc (-t))

private lemma fibre_overlap {α : Type*} (S : Finset α) (f g : α → ℝ)
    (T : Finset ℝ) (hm : ∀ x ∈ S, f x ∈ T) :
    (((S ×ˢ S).filter fun z => f z.1 = g z.2).card : ℝ) =
      ∑ y ∈ T, ((S.filter fun x => f x = y).card : ℝ) * (S.filter fun x => g x = y).card := by
  classical
  let U := (S ×ˢ S).filter fun z => f z.1 = g z.2
  have h (z) (hz : z ∈ U) : f z.1 ∈ T := hm _ (mem_product.1 (mem_filter.1 hz).1).1
  rw [← fibre_sum U (fun z => f z.1) T h]
  apply sum_congr rfl
  intro y _
  have he : U.filter (fun z => f z.1 = y) =
      (S.filter fun x => f x = y) ×ˢ (S.filter fun x => g x = y) := by
    ext z
    simp only [U,mem_filter,mem_product]
    grind
  rw [he, card_product, Nat.cast_mul]

private lemma overlap_bound {α : Type*} (S : Finset α) (f : α → ℝ) (a : ℝ) :
    ((S ×ˢ S).filter fun z => f z.1 + f z.2 = a).card ≤
      ((S ×ˢ S).filter fun z => f z.1 = f z.2).card := by
  classical
  let g := fun x => a - f x
  let T := S.image f ∪ S.image g
  have hf (x) (hx : x ∈ S) : f x ∈ T := mem_union_left _ (mem_image_of_mem _ hx)
  have hg (x) (hx : x ∈ S) : g x ∈ T := mem_union_right _ (mem_image_of_mem _ hx)
  have hh : ((S ×ˢ S).filter fun z => g z.1 = g z.2) =
      ((S ×ˢ S).filter fun z => f z.1 = f z.2) := by
    simp [g]
  have he : ((S ×ˢ S).filter fun z => f z.1 + f z.2 = a) =
      ((S ×ˢ S).filter fun z => f z.1 = g z.2) := by
    simp only [g,eq_sub_iff_add_eq]
  rw [he]
  suffices (↑(((S ×ˢ S).filter fun z => f z.1 = g z.2).card) : ℝ) +
      ((S ×ˢ S).filter fun z => f z.1 = g z.2).card ≤
      ((S ×ˢ S).filter fun z => f z.1 = f z.2).card +
      (↑(((S ×ˢ S).filter fun z => g z.1 = g z.2).card) : ℝ) by
    rw [hh] at this
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)
  rw [fibre_overlap S f g T hf,fibre_overlap S f f T hf,fibre_overlap S g g T hg,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  nlinarith [sq_nonneg (((S.filter fun x => f x = y).card : ℝ) -
    (S.filter fun x => g x = y).card)]

-- Constant-one estimate for additive energy of a multiset.
set_option maxHeartbeats 950000 in
open scoped Classical in
theorem energy_parity {α : Type*} (S : Finset α) (f : α → ℝ) (G : AddSubgroup ℝ)
    (hf : ∀ x ∈ S, f x ∈ G) (K L : ℝ)
    (hK : ∀ a : ℝ, ((S.filter fun x => f x = a).card : ℝ) ≤ K)
    (hL : ∀ a : ℝ, ((S.filter fun x => (a - f x) / 2 ∈ G).card : ℝ) ≤ L) :
    let V := S ×ˢ S
    ((((V ×ˢ V).filter fun z =>
        f z.1.1 - f z.1.2 = f z.2.1 - f z.2.2).card : ℝ)) ^ 4 ≤
      K ^ 4 * L * (S.card : ℝ) ^ 11 := by
  classical
  intro V
  let g := fun z : α × α => f z.1 - f z.2
  let D := V.image g
  let P := fun a => V.filter fun z => g z = a
  let r := fun z : ℝ × ℝ =>
    (((P z.1 ×ˢ P z.1).filter fun q => f q.1.1 - f q.2.1 = z.2).card : ℝ)
  let h := fun a => ((P a).card : ℝ)
  have hr (z) : 0 ≤ r z := by unfold r; positivity
  have hD (d) (hd : d ∈ D) : d ∈ G := by
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hd
    exact G.sub_mem (hf _ (mem_product.1 hz).1) (hf _ (mem_product.1 hz).2)
  have hp (d) (hd : d ∈ D) : 0 < h d := by
    obtain ⟨z,hz,rfl⟩ := mem_image.1 hd
    exact Nat.cast_pos.mpr (card_pos.2 ⟨z,mem_filter.2 ⟨hz,rfl⟩⟩)
  have hl (d) (_ : d ∈ D) : ∑ t ∈ D, r (d,t) = h d ^ 2 := by
    have hm (q) (hq : q ∈ P d ×ˢ P d) : f q.1.1 - f q.2.1 ∈ D := by
      obtain ⟨h₁,h₂⟩ := mem_product.1 hq
      exact mem_image.2 ⟨(q.1.1,q.2.1),mem_product.2
        ⟨(mem_product.1 (mem_filter.1 h₁).1).1,(mem_product.1 (mem_filter.1 h₂).1).1⟩,rfl⟩
    refine (fibre_sum (P d ×ˢ P d) (fun q => f q.1.1 - f q.2.1) D hm).trans ?_
    rw [card_product, Nat.cast_mul, sq]
  have ht (t) (ht : t ∈ D) : ∑ d ∈ D, r (d,t) = h t ^ 2 := by
    rw [← hl t ht]
    exact sum_congr rfl fun d _ => congrArg (Nat.cast : ℕ → ℝ) (corner_symmetry S f d t).1
  have hs : ∑ d ∈ D, h d = (S.card : ℝ)^2 := by
    refine (fibre_sum V g D (fun _ hz => mem_image_of_mem _ hz)).trans ?_
    simp [V,sq]
  have hu : (∑ z ∈ D ×ˢ D, r z ^ 2) ≤ K ^ 4 * ((S.card : ℝ)^3 * L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (diagonals S f G D hD L hL) (by positivity : 0 ≤ K ^ 4))
    rw [mul_sum]
    apply sum_le_sum
    rintro ⟨d,t⟩ _
    have h₁ : r (d,t) ≤ h (d+t) * K^2 := corner_bound S f K hK d t
    have h₂ : r (d,t) ≤ h (d-t) * K^2 := by
      rw [show r (d,t) = r (d,-t) from
        congrArg (Nat.cast : ℕ → ℝ) (corner_symmetry S f d t).2, sub_eq_add_neg]
      exact corner_bound S f K hK d (-t)
    rw [sq]
    refine (mul_le_mul h₁ h₂ (hr _) ((hr _).trans h₁)).trans_eq ?_
    change _ = K ^ 4 * (h (d+t) * h (d-t))
    ring
  have he : (((V ×ˢ V).filter fun z => g z.1 = g z.2).card : ℝ) =
      ∑ z ∈ D ×ˢ D, r z := by
    rw [fibre_overlap V g g D (fun _ hz => mem_image_of_mem _ hz),sum_product]
    exact sum_congr rfl fun d hd => by rw [hl d hd,sq]
  change (((V ×ˢ V).filter fun z => g z.1 = g z.2).card : ℝ) ^ 4 ≤ _
  rw [he]
  refine (sides_holder D h r hp hr hl ht).trans ?_
  rw [hs]
  exact (mul_le_mul_of_nonneg_right hu (by positivity :
    0 ≤ ((S.card : ℝ)^2)^4)).trans_eq (by ring)

-- Four independent samples gain a factor of ρ whenever no parity class
-- contains more than a fraction ρ⁴ of the original samples.
open scoped Classical in
private lemma quadruple_bound {α : Type*} (S : Finset α) (f : α → ℝ) (G : AddSubgroup ℝ)
    (hf : ∀ x ∈ S, f x ∈ G) {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ)
    (hK : ∀ a : ℝ, ((S.filter fun x => f x = a).card : ℝ) ≤ p * S.card)
    (hL : ∀ a : ℝ, ((S.filter fun x => (a - f x) / 2 ∈ G).card : ℝ) ≤ ρ^4 * S.card)
    (a : ℝ) :
    let V := S ×ˢ S
    (((V ×ˢ V).filter fun z =>
      (f z.1.1 + f z.1.2) + (f z.2.1 + f z.2.2) = a).card : ℝ) ≤ p * ρ * (S.card : ℝ)^4 := by
  classical
  intro V
  let g := fun z : α × α => f z.1 + f z.2
  let Q := (V ×ˢ V).filter fun z => f z.1.1 - f z.1.2 = f z.2.1 - f z.2.2
  have hc : ((V ×ˢ V).filter fun z => g z.1 = g z.2).card ≤ Q.card := by
    let i := fun z : (α × α) × α × α => ((z.1.1,z.2.1),(z.2.2,z.1.2))
    refine card_le_card_of_injOn i ?_ ?_
    · intro z hz
      simp only [mem_coe,i,Q,V,g,mem_filter,mem_product] at hz ⊢
      obtain ⟨⟨⟨hx,hy⟩,hz,hw⟩,he⟩ := hz
      exact ⟨⟨⟨hx,hz⟩,hw,hy⟩,by linarith⟩
    · intro x _ y _ h
      have hi : Function.LeftInverse
          (fun z : (α × α) × α × α => ((z.1.1,z.2.2),(z.1.2,z.2.1))) i := fun _ => rfl
      exact hi.injective h
  refine (Nat.cast_le.mpr ((overlap_bound V g a).trans hc)).trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  exact (energy_parity S f G hf _ _ hK hL).trans_eq (by ring)

private lemma filter_transfer {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (he : ∀ x, p x ↔ q (e x)) :
    (univ.filter p).card = (univ.filter q).card := by
  refine card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · exact fun x hx => mem_filter.2 ⟨mem_univ _,(he x).1 (mem_filter.1 hx).2⟩
  · intro y hy
    refine ⟨e.symm y,mem_filter.2 ⟨mem_univ _,(he _).2 ?_⟩,e.apply_symm_apply _⟩
    simpa using (mem_filter.1 hy).2

private lemma filter_sections {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : (α × β) ≃ γ) (p : γ → Prop) [DecidablePred p] (c : ℝ)
    (hc : ∀ x, ((univ.filter fun y => p (e (x,y))).card : ℝ) ≤ c * Fintype.card β) :
    ((univ.filter p).card : ℝ) ≤ c * Fintype.card γ := by
  rw [← filter_transfer e (fun z => p (e z)) p (fun _ => Iff.rfl),
    ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← univ_product_univ, filter_grid]
  exact (sum_le_sum (s := univ) (fun x _ => hc x)).trans_eq (by simp; ring)

private lemma sum_append_sample {α : Type*} (f : α → ℝ) {m n : ℕ}
    (x : (Fin m → α) × (Fin n → α)) :
    ∑ i, f (Fin.appendEquiv m n x i) = (∑ i, f (x.1 i)) + ∑ i, f (x.2 i) := by
  rw [Fin.sum_univ_add]
  simp [Fin.appendEquiv]

open scoped Classical in
private lemma parity_samples {α : Type*} [Fintype α] (f : α → ℝ) (G : AddSubgroup ℝ)
    {b : ℝ} (h : ∀ a : ℝ,
      ((univ.filter fun x => (a - f x) / 2 ∈ G).card : ℝ) ≤ b * Fintype.card α)
    (n : ℕ) (hn : 0 < n) (a : ℝ) :
    ((univ.filter fun x : Fin n → α => (a - ∑ i, f (x i)) / 2 ∈ G).card : ℝ) ≤
      b * Fintype.card (Fin n → α) := by
  classical
  obtain _ | n := n
  · omega
  apply filter_sections (Fin.appendEquiv n 1)
  intro x
  let e := (Equiv.funUnique (Fin 1) α).symm
  rw [← filter_transfer e
    (fun y => (a - (∑ i, f (x i)) - f y) / 2 ∈ G) _ ?_,← Fintype.card_congr e]
  · exact h _
  · intro y
    rw [sum_append_sample]
    simp [e,Equiv.funUnique,sub_sub]

private lemma quad_samples {α : Type*} [Fintype α] (f : α → ℝ) (n : ℕ) (a : ℝ) :
    let S := (univ : Finset (Fin n → α))
    let V := S ×ˢ S
    let g := fun x : Fin n → α => ∑ i, f (x i)
    (univ.filter fun x : Fin (n+n+(n+n)) → α => (∑ i, f (x i)) = a).card =
      ((V ×ˢ V).filter fun z =>
        (g z.1.1 + g z.1.2) + (g z.2.1 + g z.2.2) = a).card := by
  classical
  intro S V g
  let e := Fin.appendEquiv (α := α) n n
  let E := (Equiv.prodCongr e e).trans (Fin.appendEquiv (n+n) (n+n))
  unfold V S
  rw [univ_product_univ,univ_product_univ]
  symm
  apply filter_transfer E
  intro x
  cases x
  simp only [E,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,e,sum_append_sample,g]

set_option maxHeartbeats 650000 in
open scoped Classical in
/-- Concentration of 4^j independent samples. The cardinalities are
unscaled, p bounds the starting point probabilities, and ρ⁴ bounds the
starting parity probabilities in G / 2G. -/
theorem parity_concentration {α : Type*} [Fintype α] (f : α → ℝ) (G : AddSubgroup ℝ)
    (hf : ∀ x, f x ∈ G) {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ)
    (hK : ∀ a : ℝ, ((univ.filter fun x => f x = a).card : ℝ) ≤ p * Fintype.card α)
    (hL : ∀ a : ℝ, ((univ.filter fun x => (a - f x) / 2 ∈ G).card : ℝ) ≤
      ρ^4 * Fintype.card α) (j : ℕ) (a : ℝ) :
    ((univ.filter fun x : Fin (4^j) → α => (∑ i, f (x i)) = a).card : ℝ) ≤
      p * ρ^j * Fintype.card (Fin (4^j) → α) := by
  classical
  induction j generalizing a with
  | zero =>
    rw [pow_zero,pow_zero,mul_one]
    let e := (Equiv.funUnique (Fin 1) α).symm
    rw [← filter_transfer e (fun y => f y = a) _ ?_,← Fintype.card_congr e]
    · exact hK a
    · intro y
      simp [e,Equiv.funUnique]
  | succ j ih =>
    let n := 4^j
    let g := fun x : Fin n → α => ∑ i, f (x i)
    let S := (univ : Finset (Fin n → α))
    have h : 4^(j+1) = n+n+(n+n) := by rw [pow_succ]; unfold n; ring
    rw [h, quad_samples]
    have h₁ (x) (_ : x ∈ S) : g x ∈ G := G.sum_mem (fun i _ => hf (x i))
    have h₂ (b) : ((S.filter fun x => g x = b).card : ℝ) ≤ p * ρ^j * S.card := by
      rw [show S.card = _ from card_univ]
      exact ih b
    have h₃ (b) : ((S.filter fun x => (b - g x) / 2 ∈ G).card : ℝ) ≤ ρ^4 * S.card := by
      rw [show S.card = _ from card_univ]
      exact parity_samples f G hL n (by unfold n; positivity) b
    refine (quadruple_bound S g G h₁ (by positivity : 0 ≤ p * ρ^j) hρ h₂ h₃ a).trans_eq ?_
    simp only [S,card_univ,Fintype.card_fun,Fintype.card_fin,pow_add,Nat.cast_mul,Nat.cast_pow,
      pow_succ]
    ring

-- Conditioning on every coordinate outside an arbitrary block.
set_option maxHeartbeats 700000 in
private lemma relation_block {α : Type*} [Fintype α] (f : α → ℝ) {k n : ℕ}
    {B C : Finset (Fin k)} (hd : Disjoint B C) (hc : n ≤ B.card)
    (c : ℝ) (h : ∀ a : ℝ,
      ((univ.filter fun x : Fin n → α => (∑ i, f (x i)) = a).card : ℝ) ≤
        c * Fintype.card (Fin n → α)) :
    ((univ.filter fun x : Fin k → α => (∑ i ∈ B, f (x i)) = ∑ i ∈ C, f (x i)).card : ℝ) ≤
      c * Fintype.card (Fin k → α) := by
  classical
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
  let i : T ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using ht)
  let X := {x : Fin k // x ∉ T} → α
  let e₁ : (Fin n → α) ≃ (T → α) := Equiv.arrowCongr i.symm (Equiv.refl α)
  let e₂ : ((T → α) × X) ≃ (Fin k → α) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ T) (fun _ => α)).symm
  let e := (Equiv.prodComm X (Fin n → α)).trans
    ((Equiv.prodCongr e₁ (Equiv.refl X)).trans e₂)
  apply filter_sections e
  intro x
  let g := fun u : Fin k => if hu : u ∈ T then (0 : ℝ) else f (x ⟨u,hu⟩)
  refine le_trans ?_ (h ((∑ u ∈ C, g u) - ∑ u ∈ B \ T, g u))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  have hom (u) (hu : u ∉ T) : f (e (x,y) u) = g u := by
    change f (e₂ (e₁ y,x) u) = _
    simp [e₂,Equiv.piEquivPiSubtypeProd,hu,g]
  have he : ∑ u ∈ C, f (e (x,y) u) = ∑ u ∈ C, g u :=
    sum_congr rfl fun u hu => hom u (fun ht' => disjoint_left.1 hd (hT ht') hu)
  have he' : ∑ u ∈ B \ T, f (e (x,y) u) = ∑ u ∈ B \ T, g u :=
    sum_congr rfl fun u hu => hom u (mem_sdiff.1 hu).2
  have ht' : ∑ u ∈ T, f (e (x,y) u) = ∑ u, f (y u) := by
    rw [← sum_attach T (fun u => f (e (x,y) u))]
    apply Fintype.sum_equiv i
    rintro ⟨u,hu⟩
    change f (e₂ (e₁ y,x) u) = _
    simp [e₂,Equiv.piEquivPiSubtypeProd,hu,e₁,Equiv.arrowCongr]
  have H := (mem_filter.1 hy).2
  rw [← sum_sdiff hT,he,he',ht'] at H
  exact mem_filter.2 ⟨mem_univ _,by linarith⟩

-- A weighted count of signed relations. A pair of disjoint subsets
-- records the positive and the negative coefficients.
private lemma weight_pairs (k : ℕ) (u : ℝ) :
    let U := (univ : Finset (Fin k))
    let P := (U.powerset ×ˢ U.powerset).filter fun z => Disjoint z.1 z.2
    ∑ z ∈ P, u ^ (z.1.card + z.2.card) = (1 + 2*u)^k := by
  classical
  intro U P
  have hs (B : Finset (Fin k)) :
      U.powerset.filter (fun C => Disjoint B C) = (U \ B).powerset := by
    ext C
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm]
  calc
    _ = ∑ B ∈ U.powerset, u^B.card * (1+u)^(U \ B).card := by
      unfold P
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro B _
      change (∑ C ∈ U.powerset, if Disjoint B C then u^(B.card+C.card) else 0) = _
      rw [← sum_filter,hs]
      simp_rw [pow_add]
      rw [← mul_sum]
      have h := prod_one_add (f := fun _ => u) (U \ B)
      rw [show (∑ C ∈ (U \ B).powerset, u ^ C.card) = (1+u)^(U \ B).card by
        simpa only [prod_const] using h.symm]
    _ = _ := by
      have h := prod_add (fun _ => u) (fun _ => 1+u) U
      simp only [prod_const] at h
      rw [← h, show u+(1+u) = 1+2*u by ring]
      simp [U]

private lemma weight_event {α : Type*} [Fintype α] (f : α → ℝ) {k n : ℕ}
    {B C : Finset (Fin k)} (hd : Disjoint B C)
    {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h₀ : ∀ a : ℝ,
      ((univ.filter fun x : Fin 1 → α => (∑ i, f (x i)) = a).card : ℝ) ≤
        p * Fintype.card (Fin 1 → α))
    (h₁ : ∀ a : ℝ,
      ((univ.filter fun x : Fin n → α => (∑ i, f (x i)) = a).card : ℝ) ≤
        p * b * Fintype.card (Fin n → α)) :
    ((univ.filter fun x : Fin k → α =>
      B ≠ C ∧ (∑ i ∈ B, f (x i)) = ∑ i ∈ C, f (x i)).card : ℝ) ≤
      (b + 16^(n-1) * (1/4 : ℝ)^(B.card+C.card)) * (p * Fintype.card (Fin k → α)) := by
  have main (m : ℕ) (hm : m ≤ B.card ∨ m ≤ C.card) (c : ℝ)
      (hc : ∀ a : ℝ,
        ((univ.filter fun x : Fin m → α => (∑ i, f (x i)) = a).card : ℝ) ≤
          p * c * Fintype.card (Fin m → α))
      (ht : c ≤ b + 16^(n-1) * (1/4 : ℝ)^(B.card+C.card)) :
      ((univ.filter fun x : Fin k → α =>
        B ≠ C ∧ (∑ i ∈ B, f (x i)) = ∑ i ∈ C, f (x i)).card : ℝ) ≤
        (b + 16^(n-1) * (1/4 : ℝ)^(B.card+C.card)) * (p * Fintype.card (Fin k → α)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity :
      0 ≤ p * Fintype.card (Fin k → α)))
    rw [← mul_assoc,mul_comm c p]
    rcases hm with hm | hm
    · refine le_trans ?_ (relation_block f hd hm _ hc)
      exact Nat.cast_le.mpr (card_le_card fun x hx =>
        mem_filter.2 ⟨mem_univ _,(mem_filter.1 hx).2.2⟩)
    · refine le_trans ?_ (relation_block f hd.symm hm _ hc)
      exact Nat.cast_le.mpr (card_le_card fun x hx =>
        mem_filter.2 ⟨mem_univ _,(mem_filter.1 hx).2.2.symm⟩)
  by_cases ht : n ≤ B.card ∨ n ≤ C.card
  · exact main n ht b h₁ (le_add_of_nonneg_right (by positivity))
  by_cases he : B = C
  · simp [he]
    positivity
  have hs : 1 ≤ B.card ∨ 1 ≤ C.card := by
    by_contra! h
    exact he ((card_eq_zero.mp (by omega : B.card = 0)).trans
      (card_eq_zero.mp (by omega : C.card = 0)).symm)
  apply main 1 hs 1 (by simpa using h₀)
  refine le_trans ?_ (le_add_of_nonneg_left hb)
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma choose_samples {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) {k n : ℕ} {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h₀ : ∀ a : ℝ,
      ((univ.filter fun x : Fin 1 → α => (∑ i, f (x i)) = a).card : ℝ) ≤
        p * Fintype.card (Fin 1 → α))
    (h₁ : ∀ a : ℝ,
      ((univ.filter fun x : Fin n → α => (∑ i, f (x i)) = a).card : ℝ) ≤
        p * b * Fintype.card (Fin n → α))
    (hs : (b * 3^k + 16^(n-1) * (3/2 : ℝ)^k) * p < 1) :
    ∃ x : Fin k → α, ∀ B C : Finset (Fin k), Disjoint B C →
      (∑ i ∈ B, f (x i)) = (∑ i ∈ C, f (x i)) → B = C := by
  classical
  let U := (univ : Finset (Fin k))
  let P := (U.powerset ×ˢ U.powerset).filter fun z => Disjoint z.1 z.2
  let F := fun z : Finset (Fin k) × Finset (Fin k) =>
    univ.filter fun x : Fin k → α =>
      z.1 ≠ z.2 ∧ (∑ i ∈ z.1, f (x i)) = ∑ i ∈ z.2, f (x i)
  let N : ℝ := Fintype.card (Fin k → α)
  have hN : 0 < N := by unfold N; positivity
  have hw (u : ℝ) : ∑ z ∈ P, u ^ (z.1.card + z.2.card) = (1 + 2*u)^k :=
    weight_pairs k u
  have hP : (P.card : ℝ) = 3^k := by
    have h := hw 1
    rw [show (1:ℝ)+2*1 = 3 by norm_num] at h
    simpa using h
  have hc : ((P.biUnion F).card : ℝ) < N := by
    calc
      _ ≤ ∑ z ∈ P, ((F z).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ z ∈ P, (b + 16^(n-1) * (1/4 : ℝ)^(z.1.card+z.2.card)) * (p*N) := by
        apply sum_le_sum
        exact fun z hz => weight_event f (mem_filter.1 hz).2 hp hb h₀ h₁
      _ = (b * 3^k + 16^(n-1) * (3/2 : ℝ)^k) * p * N := by
        rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,hP,← mul_sum,hw,
          show (1:ℝ) + 2*(1/4) = 3/2 by norm_num]
        ring
      _ < N := (mul_lt_mul_of_pos_right hs hN).trans_eq (one_mul N)
  by_contra! hn
  have hsub : univ ⊆ P.biUnion F := by
    intro x _
    obtain ⟨B,C,hd,he,hne⟩ := hn x
    exact mem_biUnion.2 ⟨(B,C),mem_filter.2 ⟨mem_product.2
      ⟨mem_powerset.2 (subset_univ _),mem_powerset.2 (subset_univ _)⟩,hd⟩,
      mem_filter.2 ⟨mem_univ _,hne,he⟩⟩
  exact hc.not_ge (by simpa only [card_univ,N] using
    (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub))

private lemma sample_image (A : Finset ℝ) {k : ℕ} (g : Fin k → ℝ) (hA : ∀ i, g i ∈ A)
    (h : ∀ B C : Finset (Fin k), Disjoint B C →
      (∑ i ∈ B, g i) = (∑ i ∈ C, g i) → B = C) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  have hi : Function.Injective g := by
    intro i j he
    by_contra hne
    have := h {i} {j} (by simpa using hne) (by simpa using he)
    exact hne (by simpa using this)
  let D := univ.image g
  refine ⟨D,image_subset_iff.2 (fun i _ => hA i),?_,?_⟩
  · simp [D,card_image_of_injective _ hi]
  by_contra hn
  obtain ⟨B,C,hB,hC,hd,hne,he⟩ := not_addDissociated_iff_exists_disjoint.1 hn
  let L := fun X : Finset ℝ => univ.filter fun i => g i ∈ X
  have hL (X : Finset ℝ) (hx : (X : Set ℝ) ⊆ D) : (L X).image g = X := by
    ext x
    constructor
    · intro hx'
      obtain ⟨i,hi',rfl⟩ := mem_image.1 hx'
      exact (mem_filter.1 hi').2
    · intro hx'
      obtain ⟨i,hi',rfl⟩ := mem_image.1 (hx hx')
      exact mem_image.2 ⟨i,mem_filter.2 ⟨hi',hx'⟩,rfl⟩
  have hd' : Disjoint (L B) (L C) := disjoint_left.2 fun i h₁ h₂ =>
    disjoint_left.1 hd (mem_filter.1 h₁).2 (mem_filter.1 h₂).2
  have eq : L B = L C := by
    apply h _ _ hd'
    rw [← hL B hB,← hL C hC,sum_image hi.injOn,sum_image hi.injOn] at he
    exact he
  exact hne ((hL B hB).symm.trans (eq ▸ hL C hC))

open scoped Classical in
/-- A dissociated set from a parity bound on A. No positivity, lattice
basis, or restriction on the ratio of the numbers is needed. -/
theorem parity_selection (A : Finset ℝ) (G : AddSubgroup ℝ)
    (hg : ∀ x ∈ A, x ∈ G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : ∀ a : ℝ, ((A.filter fun x => (a - x) / 2 ∈ G).card : ℝ) ≤ ρ^4 * A.card)
    (k j : ℕ) (h : ρ^j * 3^k + 16^(4^j-1) * (3/2 : ℝ)^k < A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  have hn : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) h
  let : Nonempty A := (card_pos.mp (Nat.cast_pos.mp hn)).to_subtype
  let f : A → ℝ := Subtype.val
  let p := (A.card : ℝ)⁻¹
  have hp : 0 ≤ p := by unfold p; positivity
  have hK (a : ℝ) : ((univ.filter fun x => f x = a).card : ℝ) ≤ p * Fintype.card A := by
    rw [Fintype.card_coe, show p * A.card = 1 from inv_mul_cancel₀ hn.ne']
    norm_cast
    exact card_le_one.mpr fun x hx y hy => Subtype.ext
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  have hL' (a : ℝ) :
      ((univ.filter fun x => (a - f x) / 2 ∈ G).card : ℝ) ≤ ρ^4 * Fintype.card A := by
    rw [Fintype.card_coe]
    refine le_trans ?_ (hL a)
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn f ?_ Subtype.val_injective.injOn
    exact fun x hx => mem_filter.2 ⟨x.property,(mem_filter.1 hx).2⟩
  have hc := parity_concentration f G (fun x => hg _ x.property) hp hρ hK hL'
  have h₀ (a : ℝ) : ((univ.filter fun x : Fin 1 → A => (∑ i, f (x i)) = a).card : ℝ) ≤
      p * Fintype.card (Fin 1 → A) := by
    have hbase := hc 0 a
    rw [pow_zero ρ,mul_one] at hbase
    exact hbase
  have hs : (ρ^j * 3^k + 16^(4^j-1) * (3/2 : ℝ)^k) * p < 1 := by
    unfold p
    rw [← div_eq_mul_inv,div_lt_iff₀ hn,one_mul]
    exact h
  obtain ⟨x,hx⟩ := choose_samples f hp (pow_nonneg hρ j) h₀ (hc j) hs
  exact sample_image A (fun i => f (x i)) (fun i => (x i).property) hx

-- A nonzero rational functional on the generated group cannot take
-- only values in twice its image on that group.
private lemma primitive_value (A : Finset ℝ) (f : ℝ →ₗ[ℚ] ℚ)
    {v : ℝ} (hv : v ∈ A) (hn : f v ≠ 0) :
    let G := AddSubgroup.closure (A : Set ℝ)
    ∃ x ∈ A, ¬ ∃ z ∈ G, f x = f z + f z := by
  classical
  intro G
  let D := ∏ x ∈ A, (f x).den
  have hd : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := prod_ne_zero_iff.2 fun x _ => (f x).den_nz
    exact_mod_cast this
  have hZ (x : ℝ) (hx : x ∈ G) : ∃ a : ℤ, f x * D = (a : ℚ) := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c,hc⟩ := dvd_prod_of_mem (fun x => (f x).den) (show x ∈ A from hx)
      refine ⟨(f x).num * c,?_⟩
      unfold D
      rw [hc]
      push_cast
      rw [← mul_assoc,Rat.mul_den_eq_num]
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨a,ha⟩ := ix
      obtain ⟨b,hb⟩ := iy
      exact ⟨a+b,by rw [map_add,add_mul,ha,hb,Int.cast_add]⟩
    | neg x _ ix =>
      obtain ⟨a,ha⟩ := ix
      exact ⟨-a,by rw [map_neg,neg_mul,ha,Int.cast_neg]⟩
  by_contra! hh
  have hall (x : ℝ) (hx : x ∈ G) : ∃ z ∈ G, f x = f z + f z := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hh x hx
    | zero => exact ⟨0,G.zero_mem,by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨a,ha,ea⟩ := ix
      obtain ⟨b,hb,eb⟩ := iy
      exact ⟨a+b,G.add_mem ha hb,by rw [map_add,map_add,ea,eb]; ring⟩
    | neg x _ ix =>
      obtain ⟨a,ha,ea⟩ := ix
      exact ⟨-a,G.neg_mem ha,by rw [map_neg,map_neg,ea]; ring⟩
  let P := fun n : ℕ => ∃ x ∈ G, ∃ a : ℤ, f x * D = (a : ℚ) ∧ a ≠ 0 ∧ a.natAbs = n
  have hp : ∃ n, P n := by
    have h : v ∈ G := AddSubgroup.subset_closure hv
    obtain ⟨a,ha⟩ := hZ v h
    refine ⟨_,v,h,a,ha,?_,rfl⟩
    intro he
    exact mul_ne_zero hn hd (by rw [ha,he,Int.cast_zero])
  obtain ⟨x,hx,a,ha,ha0,he⟩ := Nat.find_spec hp
  obtain ⟨y,hy,hxy⟩ := hall x hx
  obtain ⟨b,hb⟩ := hZ y hy
  have hab : a = b+b := by
    apply Int.cast_injective (α := ℚ)
    rw [← ha,hxy,add_mul,hb,Int.cast_add]
  have hmin := Nat.find_min' hp (show P b.natAbs from ⟨y,hy,b,hb,by omega,rfl⟩)
  omega

private lemma rank_value {A T : Finset ℝ} (hT : T.card < (A : Set ℝ).finrank ℚ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, (∀ y ∈ T, f y = 0) ∧
      ∃ x ∈ A, ¬ ∃ z ∈ AddSubgroup.closure (A : Set ℝ), f x = f z + f z := by
  have h : ∃ v ∈ A, v ∉ Submodule.span ℚ (T : Set ℝ) := by
    by_contra! hh
    have hs : Submodule.span ℚ (A : Set ℝ) ≤ Submodule.span ℚ (T : Set ℝ) :=
      Submodule.span_le.mpr hh
    exact hT.not_ge ((Submodule.finrank_mono hs).trans (finrank_span_finset_le_card T))
  obtain ⟨v,hv,hv'⟩ := h
  obtain ⟨f,hn,hf⟩ := Submodule.exists_le_ker_of_notMem hv'
  exact ⟨f,fun _ hy => hf (Submodule.subset_span hy),primitive_value A f hv hn⟩

-- For a fixed parity class, all but one of the rational dimensions can
-- be used to extend a dissociated set in the class.
theorem rank_extension (A B : Finset ℝ) (hB : B ⊆ A)
    (hd : AddDissociated (B : Set ℝ)) (a : ℝ)
    (he : ∀ x ∈ B, (a - x) / 2 ∈ AddSubgroup.closure (A : Set ℝ))
    (r : ℕ) (hr : r < (A : Set ℝ).finrank ℚ) :
    ∃ D ⊆ A, D.card = B.card + r ∧ AddDissociated (D : Set ℝ) := by
  classical
  let G := AddSubgroup.closure (A : Set ℝ)
  suffices ∃ T ⊆ A, T.card ≤ r ∧ (B ∪ T).card = B.card + r ∧
      AddDissociated (↑(B ∪ T) : Set ℝ) by
    obtain ⟨T,hT,_,hc,h⟩ := this
    exact ⟨_,union_subset hB hT,hc,h⟩
  induction r with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp,by simpa using hd⟩
  | succ r ih =>
    obtain ⟨T,hT,hc,hs,ht⟩ := ih (by omega)
    have hlt : (insert a T).card < (A : Set ℝ).finrank ℚ := by
      have h := card_insert_le a T
      omega
    obtain ⟨f,hf,x,hx,hout⟩ := rank_value hlt
    let H := G.map f.toAddMonoidHom
    have hhalf (y : ℝ) (hy : y ∈ B ∪ T) : f y / 2 ∈ H := by
      rcases mem_union.1 hy with hy | hy
      · refine ⟨-((a-y)/2),G.neg_mem (he y hy),?_⟩
        change f (-((a-y)/2)) = f y / 2
        rw [map_neg]
        have e : f (a-y) = f ((a-y)/2) + f ((a-y)/2) := by
          rw [← map_add, show (a-y)/2 + (a-y)/2 = a-y by ring]
        rw [map_sub,hf _ (mem_insert_self _ _)] at e
        linarith
      · rw [hf _ (mem_insert_of_mem hy),zero_div]
        exact H.zero_mem
    have hnot : f x / 2 ∉ H := by
      rintro ⟨z,hz,hz'⟩
      change f z = f x / 2 at hz'
      exact hout ⟨z,hz,by linarith⟩
    have hn : x ∉ B ∪ T := fun h => hnot (hhalf x h)
    refine ⟨insert x T,insert_subset hx hT,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · rw [union_insert,card_insert_of_notMem hn,hs,add_assoc]
    · rw [union_insert]
      apply dissociated_insert ht
      rintro ⟨U,hU,V,hV,_,h⟩
      apply hnot
      rw [h,map_sub,map_sum,map_sum,sub_div,sum_div,sum_div]
      exact H.sub_mem (H.sum_mem fun y hy => hhalf y (hU hy))
        (H.sum_mem fun y hy => hhalf y (hV hy))

private lemma real_pick (A : Finset ℝ) (k : ℕ) (hc : 25 * 2^k ≤ 4 * A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  by_contra! hn
  have h : k ≤ Erdos963.f A.card := real_threshold _ _ hc
  have hk : k ≠ 0 := by
    rintro rfl
    exact hn ∅ (empty_subset _) rfl (by simp)
  have hu : Erdos963.f A.card ≤ k-1 := by
    apply Erdos963.f_le A rfl
    intro B hB hd
    by_contra! hb
    obtain ⟨C,hC,he⟩ := exists_subset_card_eq (by omega : k ≤ B.card)
    exact hn C (hC.trans hB) he (AddDissociated.subset (coe_subset.2 hC) hd)
  omega

/-- A rank-sensitive lower bound on dissociativity for arbitrary reals.
If random selection is obstructed by a large parity class, start with a
dissociated subset in that class and extend it in the ambient group. -/
theorem rank_selection (A : Finset ℝ) (k j r : ℕ)
    (hr : r < (A : Set ℝ).finrank ℚ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ht : 25 * (2:ℝ)^(k-r) ≤ 4 * (ρ^4 * A.card))
    (h : ρ^j * 3^k + 16^(4^j-1) * (3/2 : ℝ)^k < A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  let G := AddSubgroup.closure (A : Set ℝ)
  by_cases hk : k < r
  · obtain ⟨B,hB,hc,hd⟩ := rank_extension A ∅ (empty_subset _) (by simp) 0
      (by simp) k (hk.trans hr)
    exact ⟨B,hB,by simpa using hc,hd⟩
  by_cases hL : ∀ a : ℝ, ((A.filter fun x => (a - x) / 2 ∈ G).card : ℝ) ≤ ρ^4 * A.card
  · exact parity_selection A G (fun _ hx => AddSubgroup.subset_closure hx) hρ hL k j h
  push Not at hL
  obtain ⟨a,ha⟩ := hL
  let C := A.filter fun x => (a - x) / 2 ∈ G
  have hc : 25 * 2^(k-r) ≤ 4 * C.card := by
    exact_mod_cast ht.trans (mul_le_mul_of_nonneg_left ha.le (by norm_num : (0:ℝ) ≤ 4))
  obtain ⟨B,hB,hb,hd⟩ := real_pick C (k-r) hc
  obtain ⟨D,hD,hd',he⟩ := rank_extension A B (hB.trans (filter_subset _ _)) hd a
    (fun _ hx => (mem_filter.1 (hB hx)).2) r hr
  exact ⟨D,hD,by omega,he⟩

private lemma parity_long (k j s h : ℕ) {ρ : ℝ}
    (he : ρ^4 = ((2:ℝ)^s)⁻¹) (hl : 32*k + 20 ≤ 5*s*j + 20*h) :
    2 * (ρ^j * 3^k) ≤ (2:ℝ)^h := by
  apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0) (by positivity)
  have h₁ : (ρ^j)^20 = ((2:ℝ)^(5*s*j))⁻¹ := by
    rw [← pow_mul,show j*20 = 4*(j*5) by ring,pow_mul,he,inv_pow,← pow_mul]
    ring
  have h₂ : ((3:ℝ)^k)^20 ≤ 2^(32*k) := by
    rw [← pow_mul,mul_comm k 20,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)^20 ≤ 2^32) k
  rw [mul_pow,mul_pow,h₁,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2:ℝ)^20 * 2^(32*k) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := by
      rw [← pow_add,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma parity_short (k n h : ℕ) (hk : 0 < k) (hs : 20*(n-1) + 3*k + 5 ≤ 5*h) :
    2 * (16^(n-1) * (3/2 : ℝ)^k) < (2:ℝ)^h := by
  apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
  have h₁ : ((16:ℝ)^(n-1))^5 = 2^(20*(n-1)) := by
    rw [← pow_mul,mul_comm (n-1) 5,pow_mul,pow_mul]
    norm_num
  have h₂ : (((3/2:ℝ)^k)^5) < 2^(3*k) := by
    rw [← pow_mul,mul_comm k 5,pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne'
  rw [mul_pow,mul_pow,h₁]
  calc
    _ < (2:ℝ)^5 * (2^(20*(n-1)) * 2^(3*k)) := by gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Rank bound for arbitrary real sets. Take k = h and j just below
log₄(h/10). The excluded rank is O(h / log h). With k > h the result
gives an additional generator per extra dimension above the threshold. -/
theorem high_rank (A : Finset ℝ) (k h j s : ℕ) (hk : 0 < k) (hc : 2^h ≤ A.card)
    (hs : 20*(4^j-1) + 3*k + 5 ≤ 5*h) (hl : 32*k + 20 ≤ 5*s*j + 20*h)
    (hr : k-h+s+3 < (A : Set ℝ).finrank ℚ) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  let r := k-h+s+3
  by_cases ht : k < r
  · obtain ⟨B,hB,hb,hd⟩ := rank_extension A ∅ (empty_subset _) (by simp) 0
      (by simp) k (ht.trans hr)
    exact ⟨B,hB,by simpa using hb,hd⟩
  let ρ := √(√(((2:ℝ)^s)⁻¹))
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have he : ρ^4 = ((2:ℝ)^s)⁻¹ := by
    unfold ρ
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hn : (2:ℝ)^h ≤ A.card := by exact_mod_cast hc
  apply rank_selection A k j r hr hρ
  · have hpow : (2:ℝ)^(k-r) * 2^s * 2^3 ≤ A.card := by
      rw [← pow_add,← pow_add]
      exact le_trans (pow_le_pow_right₀ (by norm_num) (by unfold r at *; omega)) hn
    rw [he,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hpow,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(k-r))
      (by positivity : 0 ≤ (2:ℝ)^s)]
  · refine lt_of_lt_of_le ?_ hn
    linarith only [parity_short k (4^j) h hk hs, parity_long k j s h he hl]

-- Choose a realization of the short relations of largest rational rank.
-- If a labelling vanishes on a basis but not everywhere, an independent
-- rational direction raises this rank without identifying any points.
set_option maxHeartbeats 650000 in
private lemma determining_set (A : Finset ℝ) (m : ℕ) (P : (ℝ → ℝ) → Prop) (hi : P id)
    (hadd : ∀ g, P g → ∀ f, P f → ∀ L : ℝ →ₗ[ℚ] ℝ, P (fun x => g x + L (f x)))
    (hs : ∀ g, P g → Set.InjOn g A → (A.image g : Set ℝ).finrank ℚ ≤ m) :
    ∃ T ⊆ A, T.card ≤ m ∧ ∀ f, P f → (∀ x ∈ T, f x = 0) → ∀ x ∈ A, f x = 0 := by
  classical
  let R := (range (m+1)).filter fun n => ∃ g, P g ∧ Set.InjOn g A ∧
    (A.image g : Set ℝ).finrank ℚ = n
  have hR (g) (hg : P g) (hi' : Set.InjOn g A) : (A.image g : Set ℝ).finrank ℚ ∈ R :=
    mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hs g hg hi')),g,hg,hi',rfl⟩
  have hne : R.Nonempty := ⟨_,hR id hi (Set.injOn_id _)⟩
  obtain ⟨g,hg,hin,hc⟩ := (mem_filter.1 (max'_mem R hne)).2
  let V := Submodule.span ℚ (A.image g : Set ℝ)
  obtain ⟨U,hU,hu,hv,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ (A.image g : Set ℝ)
  obtain ⟨T,hT,ht⟩ := subset_image_iff.1 (coe_subset.1 hU)
  refine ⟨T,hT,?_,?_⟩
  · rw [← card_image_of_injOn (hin.mono (coe_subset.2 hT)),ht,hu]
    exact hs g hg hin
  intro f hf hz x hx
  by_contra hn
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem
    (show f x ∉ (⊥ : Submodule ℚ ℝ) by simpa using hn)
  have hcount : (V : Set ℝ).Countable :=
    Set.countable_coe_iff.1 (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := V))
  have hex : ∃ t : ℝ, t ∉ V := by
    by_contra! h
    exact Set.not_countable_univ (hcount.mono (fun y _ => h y))
  obtain ⟨t,ht'⟩ := hex
  let w := fun y => g y + φ (f y) • t
  have hw : P w := hadd g hg f hf (φ.smulRight t)
  have hgV (y) (hy : y ∈ A) : g y ∈ V :=
    Submodule.subset_span (mem_image_of_mem _ hy)
  have hiw : Set.InjOn w A := by
    intro y hy z hzy he
    have he' : (φ (f y) - φ (f z)) • t ∈ V := by
      rw [sub_smul, show φ (f y) • t - φ (f z) • t = g z - g y by unfold w at he; linarith]
      exact V.sub_mem (hgV z hzy) (hgV y hy)
    have heq : φ (f y) = φ (f z) := by
      by_contra h
      exact ht' ((V.smul_mem_iff (sub_ne_zero.mpr h)).1 he')
    exact hin hy hzy (add_right_cancel (by simpa only [w,heq] using he :
      g y + φ (f z) • t = g z + φ (f z) • t))
  have hlt : V < Submodule.span ℚ (A.image w : Set ℝ) := by
    refine lt_of_le_not_ge ?_ ?_
    · change Submodule.span ℚ (A.image g : Set ℝ) ≤ _
      rw [← hv,← ht]
      apply Submodule.span_mono
      intro y hy
      obtain ⟨z,hz',rfl⟩ := mem_image.1 hy
      exact mem_image.2 ⟨z,hT hz',by simp [w,hz z hz']⟩
    · intro h
      have hm : w x ∈ V := h (Submodule.subset_span (mem_image_of_mem _ hx))
      exact ht' ((V.smul_mem_iff hφ).1 ((V.add_mem_iff_right (hgV x hx)).1 hm))
  have he : (A.image g : Set ℝ).finrank ℚ < (A.image w : Set ℝ).finrank ℚ :=
    Submodule.finrank_lt_finrank_of_lt hlt
  rw [hc] at he
  exact he.not_ge (le_max' R _ (hR w hw hiw))

-- Only equalities supported on at most k distinct elements have to be
-- preserved. This makes the conclusion meaningful for integer sets too.
private lemma transfer_selection (A : Finset ℝ) (k : ℕ) (f : ℝ → ℝ) (hi : Set.InjOn f A)
    (hf : ∀ t ⊆ A, ∀ u ⊆ A, (t ∪ u).card ≤ k →
      (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, f x) = ∑ x ∈ u, f x)
    (h : ∃ B ⊆ A.image f, B.card = k ∧ AddDissociated (B : Set ℝ)) :
    ∃ D ⊆ A, D.card = k ∧ AddDissociated (D : Set ℝ) := by
  obtain ⟨B,hB,hb,hd⟩ := h
  obtain ⟨D,hD,rfl⟩ := subset_image_iff.1 hB
  rw [card_image_of_injOn (hi.mono (coe_subset.2 hD))] at hb
  refine ⟨D,hD,hb,?_⟩
  intro t ht u hu he
  have ht' : t ⊆ D := coe_subset.mp ht
  have hu' : u ⊆ D := coe_subset.mp hu
  have hs := hf t (ht'.trans hD) u (hu'.trans hD)
    ((card_le_card (union_subset ht' hu')).trans_eq hb) he
  apply (image_eq_image_iff_of_injOn hi (ht'.trans hD) (hu'.trans hD)).1
  apply hd (coe_subset.2 (image_subset_image ht')) (coe_subset.2 (image_subset_image hu'))
  change (∑ x ∈ t.image f, x) = ∑ x ∈ u.image f, x
  rw [sum_image (hi.mono (coe_subset.2 (ht'.trans hD))),
    sum_image (hi.mono (coe_subset.2 (hu'.trans hD)))]
  exact hs

/-- A quantitative obstruction expressed in terms of the short relations
themselves. Values on the small set T determine every real labelling of
the points preserving those relations, by applying this to differences. -/
theorem short_rigidity (A : Finset ℝ) (k h j s : ℕ) (hk : 0 < k) (hc : 2^h ≤ A.card)
    (hs : 20*(4^j-1) + 3*k + 5 ≤ 5*h) (hl : 32*k + 20 ≤ 5*s*j + 20*h)
    (hn : ∀ B ⊆ A, B.card = k → ¬ AddDissociated (B : Set ℝ)) :
    ∃ T ⊆ A, T.card ≤ k-h+s+3 ∧ ∀ f : ℝ → ℝ,
      (∀ t ⊆ A, ∀ u ⊆ A, (t ∪ u).card ≤ k →
        (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, f x) = ∑ x ∈ u, f x) →
      (∀ x ∈ T, f x = 0) → ∀ x ∈ A, f x = 0 := by
  refine determining_set A _ _ ?_ ?_ ?_
  · exact fun _ _ _ _ _ he => he
  · intro g hg f hf L t ht u hu hu' he
    rw [sum_add_distrib,sum_add_distrib,← map_sum,← map_sum,
      hg t ht u hu hu' he,hf t ht u hu hu' he]
  · intro f hf hi
    by_contra! hr
    have hsize := (card_image_of_injOn hi)
    obtain ⟨B,hB,hb,hd⟩ := transfer_selection A k f hi hf
      (high_rank (A.image f) k h j s hk (hc.trans_eq hsize.symm) hs hl hr)
    exact hn B hB hb hd

-- The induction and the half-set obstruction.

/-- A short interval of 2^j points supports j + 1 generators. -/
def H1 : Prop :=
  ∀ j : ℕ, ∀ a : ℝ, 0 < a → ∀ X : Finset ℝ, 2 ^ j ≤ X.card →
    (∀ x ∈ X, a ≤ x ∧ x ≤ 8 * a / 5) →
    ∃ B ⊆ X, B.card = j + 1 ∧ AddDissociated (B : Set ℝ)

/-- The induction starts at 64. -/
def H2 : Prop :=
  ∀ A : Finset ℝ, (∀ x ∈ A, 0 < x) → 64 ≤ A.card →
    ∃ B ⊆ A, B.card = 6 ∧ AddDissociated (B : Set ℝ)

/-- The remaining case spans a ratio greater than 64/25. Every half must contain a dissociated set of k elements
whose signed sums cover the entire ambient set. Also, every short interval
and the bottom portion up to M/(k+1) contain strictly fewer than half.
The middle portion between any pair of ranks satisfies a packing bound.
For every q ≥ 3 there is an equality of sums violating cardinality modulo q.
The short equalities also determine all but O(k / log k) labels. -/
def H3 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ A : Finset ℝ, (∀ x ∈ A, 0 < x) → A.card = 2 ^ (k + 1) →
    ∀ M ∈ A, (∀ x ∈ A, x ≤ M) →
    (∃ x ∈ A, 64*x < 25*M) →
    (A.filter (· ≤ M / (k + 1 : ℝ))).card < 2 ^ k →
    (∀ a : ℝ, 0 < a → (A.filter (fun x => a ≤ x ∧ x ≤ 8 * a / 5)).card < 2 ^ k) →
    (∀ q : ℕ, 3 ≤ q → ∃ t ⊆ A, ∃ u ⊆ A, (∑ x ∈ t, x) = (∑ x ∈ u, x) ∧
      ¬ (q:ℤ) ∣ (u.card:ℤ) - t.card) →
    (∀ j s : ℕ, 20*(4^j-1) + 5 ≤ 2*(k+1) → 12*(k+1) + 20 ≤ 5*s*j →
      ∃ T ⊆ A, T.card ≤ s+3 ∧ ∀ f : ℝ → ℝ,
        (∀ t ⊆ A, ∀ u ⊆ A, (t ∪ u).card ≤ k+1 →
          (∑ x ∈ t, x) = ∑ x ∈ u, x → (∑ x ∈ t, f x) = ∑ x ∈ u, f x) →
        (∀ x ∈ T, f x = 0) → ∀ x ∈ A, f x = 0) →
    (∀ j d : ℕ, 0 < j+d → j+d+2 ≤ k+1 → ∀ b c : ℝ, 0 < b →
      2^(k+1+1-d) < 2*(A.filter (· ≤ b)).card →
      2^(k+1+1+d-5*j) ≤ (A.filter (c ≤ ·)).card →
      ∀ P ⊆ A, (∀ x ∈ P, x+32*(2^j*b) ≤ c) →
        (∀ x ∈ P, ∀ y ∈ P, x < y → x+32*(2^j*b) ≤ y) → P.card ≤ 3^(j+d-1)) →
    (∀ Y ⊆ A, Y.card = 2 ^ k →
      ∃ D ⊆ Y, D.card = k ∧ AddDissociated (D : Set ℝ) ∧
        ∀ x ∈ A, ∃ t ⊆ D, ∃ u ⊆ D, Disjoint t u ∧ x = ∑ y ∈ t, y - ∑ y ∈ u, y) →
    ∃ B ⊆ A, B.card = k + 1 ∧ AddDissociated (B : Set ℝ)

theorem local_case : H1 := by
  intro j a ha X hc hw
  exact short_interval X ha hw j hc

theorem base_case : H2 := by
  intro A hp hc
  exact sharp_small A hp 6 le_rfl hc

private lemma cover {A D : Finset ℝ} {k : ℕ}
    (hn : ∀ B ⊆ A, B.card = k + 1 → ¬AddDissociated (B : Set ℝ))
    (hD : D ⊆ A) (hc : D.card = k) (hd : AddDissociated (D : Set ℝ))
    (x : ℝ) (hx : x ∈ A) :
    ∃ t ⊆ D, ∃ u ⊆ D, Disjoint t u ∧ x = ∑ y ∈ t, y - ∑ y ∈ u, y := by
  by_cases h : x ∈ D
  · exact ⟨{x}, singleton_subset_iff.2 h, ∅, empty_subset _, by simp, by simp⟩
  by_contra he
  exact hn (insert x D) (insert_subset hx hD)
    (by rw [card_insert_of_notMem h, hc]) (dissociated_insert hd he)

private theorem sharp (h1 : H1) (h2 : H2) (h3 : H3)
    (k : ℕ) (hk : 6 ≤ k) (A : Finset ℝ) (hp : ∀ x ∈ A, 0 < x) (hc : 2 ^ k ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  induction k, hk using Nat.le_induction generalizing A with
  | base => exact h2 A hp hc
  | succ k hk ih =>
    obtain ⟨X, hXA, hX⟩ := exists_subset_card_eq hc
    have hx : ∀ x ∈ X, 0 < x := fun x h => hp x (hXA h)
    obtain ⟨M, hm, hmax⟩ := exists_max_image X id (card_pos.1 (by rw [hX]; positivity))
    suffices ∃ B ⊆ X, B.card = k + 1 ∧ AddDissociated (B : Set ℝ) by
      obtain ⟨B, hB, hb, hd⟩ := this
      exact ⟨B, hB.trans hXA, hb, hd⟩
    by_contra! hn
    have hlo : (X.filter (· ≤ M / (k + 1 : ℝ))).card < 2 ^ k := by
      by_contra! he
      have ht : (k : ℝ) * (M / (k + 1 : ℝ)) < M := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith [hx M hm]
      obtain ⟨B, hB, hb, hd⟩ := extend_from_lower hx hm ht
        (ih _ (fun x h => hx x (mem_filter.1 h).1) he)
      exact hn B hB hb hd
    have hs : ∀ a : ℝ, 0 < a → (X.filter (fun x => a ≤ x ∧ x ≤ 8 * a / 5)).card < 2 ^ k := by
      intro a ha
      by_contra! he
      obtain ⟨B, hB, hb, hd⟩ := h1 k a ha _ he (fun _ h => (mem_filter.1 h).2)
      exact hn B (hB.trans (filter_subset _ _)) hb hd
    apply (show ¬ ∃ B ⊆ X, B.card = k + 1 ∧ AddDissociated (B : Set ℝ) from by
      rintro ⟨B, hB, hb, hd⟩
      exact hn B hB hb hd)
    have hspread : ∃ x ∈ X, 64*x < 25*M := by
      by_contra! h
      obtain ⟨B,hB,hb,hd⟩ := wide_interval X (show 0 < 25*M/64 by have := hx M hm; positivity)
        (fun x hxm => ⟨by linarith [h x hxm], by linarith [show x ≤ M from hmax x hxm]⟩)
        (k+1) hX.ge
      exact hn B hB hb hd
    have hfail : ∀ q : ℕ, 3 ≤ q → ∃ t ⊆ X, ∃ u ⊆ X, (∑ x ∈ t, x) = (∑ x ∈ u, x) ∧
        ¬ (q:ℤ) ∣ (u.card:ℤ) - t.card := by
      intro q hq
      by_contra! hmod
      obtain ⟨B,hB,hb,hd⟩ := modular_sharp X hq hmod hx (k+1) hX.ge
      exact hn B hB hb hd
    refine h3 k hk X hx hX M hm hmax hspread hlo hs hfail ?_ (packing_obstruction hx hn) ?_
    · intro j s hj hs'
      simpa only [Nat.sub_self,zero_add] using
        short_rigidity X (k+1) (k+1) j s (by omega) hX.ge (by omega) (by omega) hn
    intro Y hY hy
    obtain ⟨D, hD, hd, he⟩ := ih Y (fun x h => hx x (hY h)) hy.ge
    exact ⟨D, hD, hd, he, cover hn (hD.trans hY) hd he⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos963_erdos_963_variants_positive_R2.H2 := by
  intro h1 h2 h3 A hp hc
  have hk : 6 ≤ Nat.log 2 A.card := Nat.le_log_of_pow_le (by decide) hc
  obtain ⟨B, hB, hb, hd⟩ := sharp h1 h2 h3 _ hk A hp (Nat.pow_log_le_self _ (by omega))
  exact ⟨B, hB, hb.ge, hd⟩

end OMA.R_Erdos963_erdos_963_variants_positive_R2_H2_R1
