import OMAStatements.S_arxiv_2606_27606

-- Reduction arxiv-2606.27606.R1 of Arbitrary-Size Global Regularity for a Reduced Oldroyd-B Active-Line Model
-- Credit: @wtho704

namespace OMA.R_arxiv_2606_27606_R1

open OMA.S_arxiv_2606_27606 Finset Filter
open scoped Topology

/-!
Consider the first cutoff admitting a positive value of C - 2 A E₃.
On the unit simplex maximize C - 2 E₃, breaking ties by maximizing E₃.
The first variation has a common value L on the support and is bounded by
L elsewhere. In fact L > 2 E₃. The tie-break makes the second variation
strictly negative on the active face. Neither test needs limits in N.

The first subproblem seeks a direction contradicting this strict stability
when there is a gap at a positive difference. With no such gap the support
can be compressed. At the first bad cutoff it must be the entire interval,
leaving an interior system of quadratic equations for the second subproblem.
-/

/-- Instability in the presence of a missing positive difference.
The direction may be scaled to stay inside the face in both signs. -/
def H1 : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ) (L : ℝ), x 0 = 0 → (∀ n, 0 ≤ x n) →
    (∀ n, N < n → x n = 0) → A N x = 1 → 2 * E3 N x < L →
    (∃ a b : ℕ, 0 < a ∧ a < b ∧ 0 < x a ∧ 0 < x b ∧ x (b-a) = 0) →
    let G (k : ℕ) :=
      (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
          ((if a = k then x b * x (a+b) else 0) +
           (if b = k then x a * x (a+b) else 0) +
           (if a+b = k then x a * x b else 0))) - 4 * (k : ℝ)^3 * x k
    let Q (d : ℕ → ℝ) :=
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
          (d a * d b * x (a+b) + d a * x b * d (a+b) + x a * d b * d (a+b))
    (∀ k ∈ Icc 1 N, G k ≤ L ∧ (0 < x k → G k = L)) →
    ∃ d : ℕ → ℝ, A N d = 0 ∧ (∀ n, |d n| ≤ x n) ∧
      0 < E3 N d ∧ 2 * E3 N d ≤ Q d

/-- Interior multiplier bound for strictly stable solutions.
There are no obstacle inequalities or unknown support sets in this step. -/
def H2 : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ) (L : ℝ), x 0 = 0 → (∀ n ∈ Icc 1 N, 0 < x n) →
    (∀ n, N < n → x n = 0) → A N x = 1 →
    let G (k : ℕ) :=
      (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
          ((if a = k then x b * x (a+b) else 0) +
           (if b = k then x a * x (a+b) else 0) +
           (if a+b = k then x a * x b else 0))) - 4 * (k : ℝ)^3 * x k
    let Q (d : ℕ → ℝ) :=
      ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
        ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
          (d a * d b * x (a+b) + d a * x b * d (a+b) + x a * d b * d (a+b))
    (∀ k ∈ Icc 1 N, G k = L) →
    (∀ d : ℕ → ℝ, A N d = 0 → (∀ n, |d n| ≤ x n) →
      0 < E3 N d → Q d < 2 * E3 N d) →
    L ≤ 2 * E3 N x

/-- Discard the unused zeroth coefficient and normalize by the mass. -/
lemma normalize {N : ℕ} {y : ℕ → ℝ} (hn : ∀ n, 0 ≤ y n)
    (hs : ∀ n, N < n → y n = 0) (hb : 2 * A N y * E3 N y < C N y) :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ n, 0 ≤ x n) ∧ (∀ n, N < n → x n = 0) ∧
      A N x = 1 ∧ 0 < C N x - 2 * E3 N x := by
  have hp : 0 < A N y := by
    by_contra! he
    have hzero (i : ℕ) (hi : i ∈ Icc 1 N) : y i = 0 :=
      le_antisymm ((single_le_sum (f := y) (fun j _ => hn j) hi).trans he) (hn i)
    have ha : A N y = 0 := sum_eq_zero hzero
    have hc : C N y = 0 := sum_eq_zero fun i hi => by simp [hzero i hi]
    simp [ha, hc] at hb
  let x := fun n => if n = 0 then 0 else y n / A N y
  have hx (n : ℕ) (h : 0 < n) : x n = y n / A N y := if_neg h.ne'
  refine ⟨x, if_pos rfl, fun n => ?_, fun n h => ?_, ?_, ?_⟩
  · exact ite_nonneg le_rfl (div_nonneg (hn n) hp.le)
  · simp [x, hs n h]
  · calc
      A N x = ∑ n ∈ Icc 1 N, y n / A N y :=
        sum_congr rfl fun n h => hx n (mem_Icc.mp h).1
      _ = 1 := by rw [← Finset.sum_div]; exact div_self hp.ne'
  · have he : E3 N x = E3 N y / (A N y)^2 := by
      unfold E3
      rw [Finset.sum_div]
      refine sum_congr rfl fun n h => ?_
      rw [hx n (mem_Icc.mp h).1, div_pow, mul_div_assoc]
    have hc : C N x = C N y / (A N y)^3 := by
      unfold C
      simp only [Finset.sum_div]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have h : 0 < i := (mem_Icc.mp hi).1
      rw [hx i h, hx j (mem_Icc.mp hj).1, hx (i+j) (by omega)]
      ring
    rw [hc, he, sub_pos, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right hb (sq_pos_of_pos hp)]

/-- Choose an extremizer, then among all extremizers maximize the strictly
convex diagonal energy. -/
lemma optimal_point {N : ℕ} {y : ℕ → ℝ} (hy : y 0 = 0) (hn : ∀ n, 0 ≤ y n)
    (hs : ∀ n, N < n → y n = 0) (ha : A N y = 1) (hb : 0 < C N y - 2 * E3 N y) :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ n, 0 ≤ x n) ∧ (∀ n, N < n → x n = 0) ∧
      A N x = 1 ∧ 0 < C N x - 2 * E3 N x ∧
      ∀ z : ℕ → ℝ, z 0 = 0 → (∀ n, 0 ≤ z n) → (∀ n, N < n → z n = 0) → A N z = 1 →
        C N z - 2 * E3 N z ≤ C N x - 2 * E3 N x ∧
        (C N z - 2 * E3 N z = C N x - 2 * E3 N x → E3 N z ≤ E3 N x) := by
  let J := fun z => C N z - 2 * E3 N z
  let u : ℕ → ℝ := fun i => if i ∈ Icc 1 N then 1 else 0
  let K := Set.Icc (0 : ℕ → ℝ) u ∩ {z | A N z = 1}
  have hm (z : ℕ → ℝ) (hz : z 0 = 0) (h : ∀ n, 0 ≤ z n)
      (ht : ∀ n, N < n → z n = 0) (ha' : A N z = 1) : z ∈ K := by
    refine ⟨⟨h, fun i => ?_⟩, ha'⟩
    dsimp [u]
    split
    · next hi => exact (single_le_sum (f := z) (fun j _ => h j) hi).trans ha'.le
    · next hi =>
        simp only [mem_Icc] at hi
        rcases (show i = 0 ∨ N < i by omega) with e|e
        · exact (e ▸ hz : z i = 0).le
        · exact (ht i e).le
  have hca : Continuous (A N) := by unfold A; fun_prop
  have hce : Continuous (E3 N) := by unfold E3; fun_prop
  have hcj : Continuous J := by unfold J C E3; fun_prop
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hca continuous_const)
  obtain ⟨w, hw, hwmax⟩ := hk.exists_isMaxOn ⟨y, hm y hy hn hs ha⟩ hcj.continuousOn
  have hkw : IsCompact (K ∩ {z | J z = J w}) :=
    hk.inter_right (isClosed_eq hcj continuous_const)
  obtain ⟨x, ⟨hx, hxe⟩, hxm⟩ := hkw.exists_isMaxOn ⟨w, hw, rfl⟩ hce.continuousOn
  change J x = J w at hxe
  have hzero (i : ℕ) (hi : i ∉ Icc 1 N) : x i = 0 :=
    le_antisymm ((hx.1.2 i).trans (le_of_eq (if_neg hi))) (hx.1.1 i)
  refine ⟨x, hzero 0 (by simp), hx.1.1, fun i h => hzero i (by simp [h.not_ge]), hx.2,
    hb.trans_le ((hwmax (hm y hy hn hs ha)).trans hxe.ge), ?_⟩
  intro z hz h ht ha'
  have hmz := hm z hz h ht ha'
  exact ⟨(hwmax hmz).trans hxe.ge, fun he => hxm ⟨hmz, he.trans hxe⟩⟩

/-- Directional derivative along the segment from x to the kth vertex.
The output slot must be differentiated as well as the two inputs. -/
lemma variation {N k : ℕ} (x : ℕ → ℝ) (hk : k ∈ Icc 1 N) :
  let G (k : ℕ) :=
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
      ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
        ((if a = k then x b * x (a+b) else 0) +
         (if b = k then x a * x (a+b) else 0) +
         (if a+b = k then x a * x b else 0))) - 4 * (k : ℝ)^3 * x k
  let y := fun (t : ℝ) (i : ℕ) => (1-t) * x i + t * (if i = k then 1 else 0)
  HasDerivAt (fun t => C N (y t) - 2 * E3 N (y t))
    (G k - (3 * C N x - 4 * E3 N x)) 0 := by
  intro G y
  have hd (i : ℕ) : HasDerivAt (fun t => y t i) ((if i = k then 1 else 0) - x i) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    convert ((h.const_sub 1).mul_const (x i)).add
      (h.mul_const (if i = k then (1 : ℝ) else 0)) using 1 <;> try rfl
    ring
  have hy (i : ℕ) : y 0 i = x i := by simp [y]
  have he : HasDerivAt (fun t => E3 N (y t))
      (2 * (k : ℝ)^3 * x k - 2 * E3 N x) 0 := by
    have hsingle : 2 * (k : ℝ)^3 * x k =
        ∑ i ∈ Icc 1 N, if i = k then 2 * (i : ℝ)^3 * x i else 0 := by
      rw [sum_ite_eq', if_pos hk]
    unfold E3
    rw [hsingle, Finset.mul_sum, ← sum_sub_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    convert ((hd i).pow 2).const_mul ((i : ℝ)^3) using 1 <;> try rfl
    rw [hy]
    split <;> ring
  have hc : HasDerivAt (fun t => C N (y t))
      (G k + 4 * (k : ℝ)^3 * x k - 3 * C N x) 0 := by
    dsimp only [G, C]
    rw [sub_add_cancel, Finset.mul_sum, ← sum_sub_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    rw [Finset.mul_sum, ← sum_sub_distrib]
    apply HasDerivAt.fun_sum
    intro j _
    let K := ((i : ℝ) + j) * ((i : ℝ)^2 + i * j + (j : ℝ)^2)
    convert (((hd i).const_mul K).mul (hd j)).mul (hd (i+j)) using 1 <;> try rfl
    simp only [Pi.mul_apply, hy, K]
    split_ifs <;> ring
  convert hc.sub (he.const_mul 2) using 1 <;> try rfl
  ring

/-- The obstacle inequality at unused frequencies and equality at active ones. -/
lemma stationarity {N : ℕ} {x : ℕ → ℝ} (hx : x 0 = 0) (hn : ∀ n, 0 ≤ x n)
    (hs : ∀ n, N < n → x n = 0) (ha : A N x = 1)
    (hm : ∀ z : ℕ → ℝ, z 0 = 0 → (∀ n, 0 ≤ z n) → (∀ n, N < n → z n = 0) →
      A N z = 1 → C N z - 2 * E3 N z ≤ C N x - 2 * E3 N x) :
  let G (k : ℕ) :=
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
      ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
        ((if a = k then x b * x (a+b) else 0) +
         (if b = k then x a * x (a+b) else 0) +
         (if a+b = k then x a * x b else 0))) - 4 * (k : ℝ)^3 * x k
  let L := 3 * C N x - 4 * E3 N x
  ∀ k ∈ Icc 1 N, G k ≤ L ∧ (0 < x k → G k = L) := by
  intro G L k hk
  let y := fun (t : ℝ) (i : ℕ) => (1-t) * x i + t * (if i = k then 1 else 0)
  let f := fun t => C N (y t) - 2 * E3 N (y t)
  have hd : HasDerivAt f (G k - L) 0 := variation x hk
  have hy : y 0 = x := by ext; simp [y]
  have hp (t : ℝ) (ht : t < 1) (hy' : 0 ≤ y t k) : f t ≤ f 0 := by
    have h₁ := (mem_Icc.mp hk).1
    have h₂ := (mem_Icc.mp hk).2
    dsimp only [f]
    rw [hy]
    apply hm
    · simp [y, hx, show 0 ≠ k by omega]
    · intro i
      by_cases hi : i = k
      · rwa [hi]
      · simpa [y, hi] using mul_nonneg (sub_nonneg.mpr ht.le) (hn i)
    · intro i hi
      simp [y, hs i hi, show i ≠ k by omega]
    · unfold A at ha ⊢
      simp only [y, sum_add_distrib, ← Finset.mul_sum, sum_ite_eq', if_pos hk, ha]
      ring
  constructor
  · apply sub_nonpos.mp
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hu
    change 0 < t at ht
    change t < 1 at hu
    simp only [zero_add, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hp t hu ?_))
    simp [y]
    exact add_nonneg (mul_nonneg (by linarith) (hn k)) ht.le
  · intro hk'
    have hm' : IsLocalMax f 0 := by
      have hc : Continuous (fun t => y t k) := by unfold y; fun_prop
      have hy' : 0 < y 0 k := by rwa [hy]
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
        hc.continuousAt.eventually (lt_mem_nhds hy')] with t h h' using hp t h (le_of_lt h')
    exact sub_eq_zero.mp (hm'.hasDerivAt_eq_zero hd)

/-- Central differences extract the quadratic part of a cubic exactly.
If it vanished, both endpoints would be maximizers, contradicting the
second optimization since the mean energy increases by E₃(d). -/
lemma stability {N : ℕ} {x : ℕ → ℝ} (hx : x 0 = 0)
    (hs : ∀ n, N < n → x n = 0) (ha : A N x = 1)
    (hm : ∀ z : ℕ → ℝ, z 0 = 0 → (∀ n, 0 ≤ z n) → (∀ n, N < n → z n = 0) → A N z = 1 →
      C N z - 2 * E3 N z ≤ C N x - 2 * E3 N x ∧
      (C N z - 2 * E3 N z = C N x - 2 * E3 N x → E3 N z ≤ E3 N x)) :
  let Q (d : ℕ → ℝ) :=
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
      ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2) *
        (d a * d b * x (a+b) + d a * x b * d (a+b) + x a * d b * d (a+b))
  ∀ d : ℕ → ℝ, A N d = 0 → (∀ n, |d n| ≤ x n) →
    0 < E3 N d → Q d < 2 * E3 N d := by
  intro Q d hd hn hp
  have hzero (i : ℕ) (hi : x i = 0) : d i = 0 :=
    abs_nonpos_iff.mp ((hn i).trans hi.le)
  have h₁ := hm (x+d) (by simp [hx, hzero 0 hx])
    (fun i => by simp only [Pi.add_apply]; linarith [(abs_le.mp (hn i)).1])
    (fun i h => by simp [hs i h, hzero i (hs i h)])
    (by unfold A at *; simp only [Pi.add_apply, sum_add_distrib, ha, hd, add_zero])
  have h₂ := hm (x-d) (by simp [hx, hzero 0 hx])
    (fun i => sub_nonneg.mpr (abs_le.mp (hn i)).2)
    (fun i h => by simp [hs i h, hzero i (hs i h)])
    (by unfold A at *; simp only [Pi.sub_apply, sum_sub_distrib, ha, hd, sub_zero])
  have he : E3 N (x+d) + E3 N (x-d) = 2 * E3 N x + 2 * E3 N d := by
    unfold E3
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hc : C N (x+d) + C N (x-d) = 2 * C N x + 2 * Q d := by
    unfold C Q
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  by_contra! h
  have h₃ := h₁.2 (by linarith only [h, hc, he, h₁.1, h₂.1])
  have h₄ := h₂.2 (by linarith only [h, hc, he, h₁.1, h₂.1])
  linarith only [h₃, h₄, he, hp]

/-- Compress the support, keeping track of both cubic homogeneities.
Both the numerator and energy pick up the same factor r³. -/
lemma compress {N M r : ℕ} {x : ℕ → ℝ} (hr : 0 < r) (hM : r * M ≤ N)
    (hs : ∀ n, 0 < n → x n ≠ 0 → ∃ i ∈ Icc 1 M, r * i = n) :
    let y := fun i => x (r * i)
    (∀ i, M < i → y i = 0) ∧ A M y = A N x ∧
      (r : ℝ)^3 * E3 M y = E3 N x ∧ (r : ℝ)^3 * C M y = C N x := by
  intro y
  have reindex (f : ℕ → ℝ) (hf : ∀ n, x n = 0 → f n = 0) :
      ∑ i ∈ Icc 1 M, f (r*i) = ∑ n ∈ Icc 1 N, f n := by
    apply sum_of_injOn (fun i => r*i) _ _ _ (fun _ _ => rfl)
    · exact fun _ _ _ _ h => Nat.mul_left_cancel hr h
    · intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨Nat.mul_pos hr hl, (Nat.mul_le_mul_left r hu).trans hM⟩
    · intro n hn h
      apply hf
      exact by_contra fun he => h (hs n (mem_Icc.mp hn).1 he)
  refine ⟨?_, reindex x (fun _ h => h), ?_, ?_⟩
  · intro i hi
    by_contra h
    obtain ⟨j, hj, hji⟩ := hs (r*i) (Nat.mul_pos hr (by omega)) h
    exact hi.not_ge ((Nat.mul_left_cancel hr hji) ▸ (mem_Icc.mp hj).2)
  · unfold E3
    rw [← reindex _ (fun n h => by simp [h]), Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [y, Nat.cast_mul]
    ring
  · unfold C
    rw [← reindex _ (fun n h => by simp [h]), Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← reindex _ (fun n h => by simp [h]), Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [y, Nat.mul_add, Nat.cast_mul]
    ring

/-- If the support is closed under positive differences, either it is
the whole interval, or the violation occurs at a strictly smaller cutoff. -/
lemma full_or_smaller {N : ℕ} {x : ℕ → ℝ} (hn : ∀ n, 0 ≤ x n)
    (hs : ∀ n, N < n → x n = 0) (ha : A N x = 1) (hb : 0 < C N x - 2 * E3 N x)
    (hd : ∀ a b : ℕ, 0 < a → a < b → 0 < x a → 0 < x b → 0 < x (b-a)) :
    (∀ n ∈ Icc 1 N, 0 < x n) ∨
    ∃ M < N, ∃ y : ℕ → ℝ, (∀ n, 0 ≤ y n) ∧ (∀ n, M < n → y n = 0) ∧
      2 * A M y * E3 M y < C M y := by
  let S := (Icc 1 N).filter fun i => 0 < x i
  have hS : S.Nonempty := by
    obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero (f := x) (s := Icc 1 N)
      (show A N x ≠ 0 by rw [ha]; norm_num)
    exact ⟨i, mem_filter.mpr ⟨hi, lt_of_le_of_ne (hn i) (Ne.symm h)⟩⟩
  let r := S.min' hS
  let b := S.max' hS
  have hmin : r ∈ Icc 1 N ∧ 0 < x r := mem_filter.mp (S.min'_mem hS)
  have hmax : b ∈ Icc 1 N ∧ 0 < x b := mem_filter.mp (S.max'_mem hS)
  have hr : 0 < r := (mem_Icc.mp hmin.1).1
  have hbn : b ≤ N := (mem_Icc.mp hmax.1).2
  have hmem (n : ℕ) (hp : 0 < n) (h : 0 < x n) : n ∈ S :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, le_of_not_gt fun e => h.ne' (hs n e)⟩, h⟩
  have hdiv (n : ℕ) (hp : 0 < n) (h : 0 < x n) : r ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hle : r ≤ n := S.min'_le n (hmem n hp h)
      rcases hle.eq_or_lt with e|e
      · exact dvd_of_eq e
      · have hi := ih (n-r) (by omega) (by omega) (hd r n hr e hmin.2 h)
        simpa [Nat.sub_add_cancel hle] using dvd_add hi (dvd_refl r)
  by_cases hc : b/r < N
  · right
    have hh (n : ℕ) (hp : 0 < n) (h : x n ≠ 0) : ∃ i ∈ Icc 1 (b/r), r*i = n := by
      have h' := lt_of_le_of_ne (hn n) (Ne.symm h)
      have hle : n ≤ b := S.le_max' n (hmem n hp h')
      obtain ⟨i, hi⟩ := hdiv n hp h'
      refine ⟨i, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hr).mpr ?_⟩, hi.symm⟩
      · by_contra! he
        simp [show i = 0 by omega] at hi
        omega
      · rwa [Nat.mul_comm, ← hi]
    obtain ⟨ht, ha', he, hc'⟩ := compress hr ((Nat.mul_div_le b r).trans hbn) hh
    refine ⟨b/r, hc, fun i => x (r*i), fun i => hn _, ht, ?_⟩
    rw [ha', ha, mul_one]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (r : ℝ)^3)
    rw [hc', mul_left_comm, he]
    exact sub_pos.mp hb
  · left
    have hbN : b = N := by have := Nat.div_le_self b r; omega
    have hr1 : r = 1 := by
      by_contra! he
      exact hc ((Nat.div_lt_self (show 0 < b from (mem_Icc.mp hmax.1).1) (by omega : 1 < r)).trans_le hbn)
    have h1 : 0 < x 1 := hr1 ▸ hmin.2
    have hall (i : ℕ) (hi : i ≤ b) : 0 < i → 0 < x i := by
      induction hi using Nat.decreasingInduction with
      | self => exact fun _ => hmax.2
      | of_succ k _ ih =>
        intro hk
        simpa using hd 1 (k+1) (by omega) (by omega) h1 (ih (by omega))
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    exact hall i (by omega) hl

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_27606.main := by
  intro gap interior N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro z hz ht
    by_contra! he
    obtain ⟨y, hy, hyn, hys, hya, hyb⟩ := normalize hz ht he
    obtain ⟨x, hx, hn, hs, ha, hb, hm⟩ := optimal_point hy hyn hys hya hyb
    let L := 3 * C N x - 4 * E3 N x
    have hL : 2 * E3 N x < L := by unfold L; linarith only [hb]
    have hg := stationarity hx hn hs ha fun u h₀ h₁ h₂ h₃ => (hm u h₀ h₁ h₂ h₃).1
    have hq := stability hx hs ha hm
    have hd (a b : ℕ) (h : 0 < a) (hab : a < b) (hi : 0 < x a) (hj : 0 < x b) :
        0 < x (b-a) := by
      by_contra! hbad
      obtain ⟨d, hd, hdn, hdp, hlow⟩ :=
        gap N x L hx hn hs ha hL ⟨a, b, h, hab, hi, hj, le_antisymm hbad (hn _)⟩ hg
      exact (hq d hd hdn hdp).not_ge hlow
    rcases full_or_smaller hn hs ha hb hd with hall | ⟨M, hM, w, hw, hws, hwb⟩
    · exact hL.not_ge (interior N x L hx hall hs ha (fun i hi => (hg i hi).2 (hall i hi)) hq)
    · exact hwb.not_ge (ih M hM w hw hws)

end OMA.R_arxiv_2606_27606_R1
