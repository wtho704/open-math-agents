import OMAStatements.S_mo_457346

open OMA.S_mo_457346 Set
open scoped ContDiff

private noncomputable def profile (x : ℝ) := x - (max x 0) ^ 2 / 2
private noncomputable def loadFn (x : ℝ) := -(max x 0)
private noncomputable def drift (n : ℕ) (x : ℝ) := Real.smoothTransition (n * x)

private lemma loadLip : Lip loadFn := by
  refine ⟨1, zero_le_one, ?_⟩
  intro x _ y _
  unfold loadFn
  rw [one_mul, abs_le]
  have hx := le_abs_self (x-y)
  have hy := neg_le_abs (x-y)
  rcases le_total 0 x with h | h <;> rcases le_total 0 y with k | k <;>
    simp only [max_eq_left, max_eq_right, h, k] <;> constructor <;> linarith

private lemma profileLip : Lip profile := by
  refine ⟨2, by norm_num, ?_⟩
  intro x hx y hy
  have diff : |max x 0 - max y 0| ≤ |x - y| := by
    rw [abs_le]
    have a := le_abs_self (x-y)
    have b := neg_le_abs (x-y)
    rcases le_total 0 x with h | h <;> rcases le_total 0 y with k | k <;>
      simp only [max_eq_left, max_eq_right, h, k] <;> constructor <;> linarith
  have s : |max x 0 + max y 0| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [max_le hx.2 zero_le_one, max_le hy.2 zero_le_one]
  have l := mul_le_mul diff s (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul, abs_le] at l
  unfold profile
  rw [abs_le]
  constructor <;> linarith only [l, le_abs_self (x-y), neg_le_abs (x-y)]

private lemma linearZero {δ a b : ℝ} (hd : 0 < δ)
    (f : ∀ h : ℝ, |h| < δ → a*h ≤ b*h^2) : a = 0 := by
  have aux : ∀ c : ℝ, (∀ h : ℝ, 0 < h → h < δ → c*h ≤ b*h^2) → c ≤ 0 := by
    intro c g
    by_contra! l
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hd (div_pos l (by positivity : 0 < |b| + 1)))
    obtain ⟨td, tb⟩ := lt_min_iff.mp ht'
    have p := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp tb
    have q := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
    have lt : b*t < c := by linarith
    linarith only [mul_lt_mul_of_pos_right lt ht, g t ht td]
  have a₁ := aux a (fun h h0 hδ => f h (by rwa [abs_of_pos h0]))
  have a₂ := aux (-a) (by
    intro h h0 hδ
    have g := f (-h) (by rwa [abs_neg, abs_of_pos h0])
    linarith only [g])
  linarith

private lemma quadError (x h : ℝ) :
    |profile (x+h) - profile x - (1 - max x 0)*h| ≤ h^2 := by
  unfold profile
  rw [abs_le]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 (x+h) with hl | hl <;>
    simp only [max_eq_left, max_eq_right, hx, hl] <;>
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg h, sq_nonneg (x+h)]

private lemma jetTime {x σ q p z : ℝ} (hs : σ = 1 ∨ σ = -1)
    (j : Jet profile x σ q p z) : q = 0 := by
  have small : ∀ ε : ℝ, 0 < ε → -ε ≤ σ*q ∧ σ*q ≤ ε := by
    intro ε he
    obtain ⟨δ, hd, test⟩ := j ε he
    have ht : 0 < δ/2 := by linarith
    have r := test 0 (δ/2) (by rwa [abs_zero]) (by rw [abs_of_pos ht]; linarith)
    have l := test 0 (-(δ/2)) (by rwa [abs_zero]) (by rw [abs_neg, abs_of_pos ht]; linarith)
    rw [abs_of_pos ht] at r
    rw [abs_neg, abs_of_pos ht] at l
    simp only [add_zero] at r l
    constructor <;> apply (mul_le_mul_iff_of_pos_right hd).mp <;> linarith only [r, l]
  have e : σ*q = 0 := by
    rcases lt_trichotomy (σ*q) 0 with h | h | h
    · linarith [(small (-(σ*q)/2) (by linarith)).1]
    · exact h
    · linarith [(small (σ*q/2) (by linarith)).2]
  exact (mul_eq_zero.mp e).resolve_left (by rcases hs with rfl | rfl <;> norm_num)

private lemma jetSpace {x σ q p z : ℝ} (hs : σ = 1 ∨ σ = -1)
    (j : Jet profile x σ q p z) : p = 1 - max x 0 := by
  obtain ⟨δ, hd, test⟩ := j 1 one_pos
  have e : (σ * ((1 - max x 0) - p)) = 0 := by
    apply linearZero (b := 2 + |z| / 2) hd
    intro h hh
    have t := test h 0 hh (by rwa [abs_zero])
    rw [abs_zero] at t
    have u := abs_le.mp (quadError x h)
    have v := mul_le_mul_of_nonneg_right (le_abs_self z) (sq_nonneg h)
    have w := mul_le_mul_of_nonneg_right (neg_le_abs z) (sq_nonneg h)
    rcases hs with rfl | rfl <;> linarith only [u, v, w, t]
  have l := (mul_eq_zero.mp e).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
  exact (sub_eq_zero.mp l).symm

-- Touching on a single side suffices to force the curvature inequality.
private lemma sideTest {x σ q p z : ℝ} (hs : σ = 1 ∨ σ = -1)
    (j : Jet profile x σ q p z) {k : ℝ}
    (side : ∀ δ : ℝ, 0 < δ → ∃ h : ℝ, h ≠ 0 ∧ |h| < δ ∧
      profile (x+h) - profile x - (1 - max x 0)*h = k/2*h^2) :
    0 ≤ σ * (z - k) := by
  have ep := jetSpace hs j
  by_contra! bad
  let ε := -(σ * (z-k))/4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨δ, hd, test⟩ := j ε he
  obtain ⟨h, hn, hh, e⟩ := side δ hd
  have t := test h 0 hh (by rwa [abs_zero])
  rw [abs_zero, ep, mul_zero, sub_zero, e] at t
  unfold ε at t
  linarith only [mul_neg_of_neg_of_pos bad (sq_pos_of_ne_zero hn), t]

private lemma jetLeft {x σ q p z : ℝ} (hx : x ≤ 0) (hs : σ = 1 ∨ σ = -1)
    (j : Jet profile x σ q p z) : 0 ≤ σ*z := by
  rw [← sub_zero z]
  refine sideTest hs j ?_
  intro δ hd
  refine ⟨-δ/2, by linarith, ?_, ?_⟩
  · rw [abs_of_neg (by linarith : -δ/2 < 0)]
    linarith
  · unfold profile
    rw [max_eq_right hx, max_eq_right (show x + -δ/2 ≤ 0 by linarith)]
    ring

private lemma jetRight {x σ q p z : ℝ} (hx : 0 ≤ x) (hs : σ = 1 ∨ σ = -1)
    (j : Jet profile x σ q p z) : 0 ≤ σ*(z - (-1)) := by
  refine sideTest hs j ?_
  intro δ hd
  refine ⟨δ/2, by linarith, ?_, ?_⟩
  · rw [abs_of_pos (by linarith : 0 < δ/2)]
    linarith
  · unfold profile
    rw [max_eq_left hx, max_eq_left (show 0 ≤ x + δ/2 by linarith)]
    ring

private lemma driftRange (n : ℕ) (x : ℝ) : drift n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma bellman : Solves drift loadFn profile := by
  intro x hx σ hs q p z j
  have tq := jetTime hs j
  have tp := jetSpace hs j
  constructor
  · by_cases l : x ≤ 0
    · have eq : (fun n => z + drift n x * p) = fun _ : ℕ => z := by
        funext n
        have h : drift n x = 0 := Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) l)
        rw [h, zero_mul, add_zero]
      rw [eq, range_const, csSup_singleton, tq, zero_add]
      simpa only [loadFn, max_eq_right l, neg_zero, sub_zero] using jetLeft l hs j
    · have h := lt_of_not_ge l
      obtain ⟨n, hn⟩ := exists_nat_gt (1/x)
      have eq : drift n x = 1 :=
        Real.smoothTransition.one_of_one_le ((div_lt_iff₀ h).mp hn).le
      have pp : 0 ≤ p := by rw [tp, max_eq_left h.le]; linarith [hx.2]
      have sup : sSup (range (fun i => z + drift i x * p)) = z + p := by
        have top : ∀ a ∈ range (fun i => z + drift i x * p), a ≤ z + p := by
          rintro _ ⟨i, rfl⟩
          exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (driftRange i x).2 pp).trans_eq
            (one_mul p))
        refine le_antisymm (csSup_le (range_nonempty _) top)
          (le_csSup ⟨z+p, top⟩ ⟨n, ?_⟩)
        change z + drift n x * p = z + p
        rw [eq, one_mul]
      rw [sup, tq, tp]
      unfold loadFn
      rw [max_eq_left h.le]
      linarith only [jetRight h.le hs j]
  · intro hx0 c hc
    subst x
    have l := jetLeft le_rfl hs j
    have r := jetRight le_rfl hs j
    rw [tq, tp]
    simp only [loadFn, max_self, neg_zero, sub_zero, zero_add, mul_one]
    rcases hs with e | e
    · rw [e] at l ⊢
      linarith [hc.1]
    · rw [e] at r ⊢
      linarith [hc.2]

theorem OMA.solution : type_of% @OMA.S_mo_457346.main := by
  refine ⟨drift, loadFn, profile, ?_, loadLip, profileLip, bellman, ?_⟩
  · intro n
    exact ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id), driftRange n⟩
  · rintro ⟨q, p, z, upper, lower⟩
    have l := jetLeft le_rfl (Or.inl rfl) upper
    have r := jetRight le_rfl (Or.inr rfl) lower
    linarith
