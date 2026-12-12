import OMAReductions.R_arxiv_2304_14167_R2

-- Reduction arxiv-2304.14167.R2.H2.R1 of step arxiv-2304.14167.R2.H2
-- Credit: @wtho704
-- Based on Berger and Mani, arXiv:2304.14167, Lemmas 2.2 and 2.4.
-- The uniform density bound is 2/7. The stronger inequality in H1
-- retains slack on all pairs. It is exact for the principal family
-- above a doubling pair. The sharp 1/4 bound is proved for n ≤ 27.
--
-- For a set T of frequencies, hit x at j when floor(xj/N) is 1 mod 3.
-- Score the hit set by its size and the number of points of least
-- dyadic valuation. The signed average has floor -1000. For |T| ≥ 14
-- use a quadratic majorant. Smaller levels couple the two inverse
-- images of doubling and three translated columns. A thickening
-- argument on the cyclic grid controls simultaneous hits.
--
-- The finite inequalities and the separate n ≤ 27 argument are
-- checked with exact arithmetic in the kernel.

namespace OMA.R_arxiv_2304_14167_R2_H2_R1

open Finset OMA.S_arxiv_2304_14167
open scoped BigOperators

private lemma blocks (a b : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (a*b), f j = ∑ i ∈ range a, ∑ r ∈ range b, f (b*i+r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm a b]

private lemma independent_residues {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (f g : ℕ → ℝ) :
    ∑ i ∈ range (u*v), f (i%u) * g (i%v) =
      (∑ a ∈ range u, f a) * ∑ b ∈ range v, g b := by
  rw [sum_mul_sum, ← sum_product']
  let p (i : ℕ) := (i%u, i%v)
  have hm : Set.MapsTo p ↑(range (u*v)) ↑(range u ×ˢ range v) := by
    intro i _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hu), mem_range.mpr (Nat.mod_lt _ hv)⟩
  have hi : Set.InjOn p ↑(range (u*v)) := by
    intro i hi j hj he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have hs := surjOn_of_injOn_of_card_le p hm hi (by simp)
  exact sum_bij (fun i _ => p i) (fun _ h => hm h) (fun _ h _ k e => hi h k e)
    (fun b hb => by obtain ⟨i, hi, he⟩ := hs hb; exact ⟨i, hi, he⟩) (fun _ _ => rfl)

private lemma residue_count (u r : ℕ) (hu : 0 < u) (hr : r < 3) :
    3 * (∑ i ∈ range u, if (3*i+r)/u%3 = 1 then (1:ℝ) else 0) =
      u + (if u%3 = 0 then (0:ℝ) else if u%3 = 1 then 1 else -1) *
        (if r = 1 then 2 else -1) := by
  have he : (range u).filter (fun i => (3*i+r)/u%3 = 1) =
      Ico ((u+2-r)/3) ((2*u+2-r)/3) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    have ha := Nat.div_lt_iff_lt_mul (x := 3*i+r) (y := 1) hu
    have hb := Nat.div_lt_iff_lt_mul (x := 3*i+r) (y := 2) hu
    have hd := Nat.div_lt_iff_lt_mul (x := 3*i+r) (y := 3) hu
    by_cases hi : i < u
    · rw [Nat.mod_eq_of_lt (hd.mpr (by omega))]
      omega
    · omega
  rw [sum_boole, he, Nat.card_Ico]
  have hm : u%3 < 3 := Nat.mod_lt _ (by decide)
  split_ifs <;> norm_num <;> norm_cast <;> omega

private lemma periodic_index (u i r k : ℕ) (hu : 0 < u) :
    (3*u*k + (3*i+r))/u%3 = (3*(i%u)+r)/u%3 := by
  have h : 3*u*k + (3*i+r) = 3*(i%u)+r + u*(3*(k+i/u)) := by
    nlinarith [Nat.div_add_mod i u]
  rw [h, Nat.add_mul_div_left _ _ hu, Nat.add_mul_mod_self_left]

private lemma pair_sum (u v g L : ℕ) (hu : 0 < u) (hv : 0 < v) (hL : 0 < L)
    (hc : u.Coprime v) :
    ∑ j ∈ range (3*(g*u*v*L)),
      (if j/(L*u)%3 = 1 then (1:ℝ) else 0) * (if j/(L*v)%3 = 1 then (1:ℝ) else 0) =
    g * ((L:ℝ) * (u*v + 2 *
      (if u%3 = 0 then (0:ℝ) else if u%3 = 1 then 1 else -1) *
      (if v%3 = 0 then (0:ℝ) else if v%3 = 1 then 1 else -1)) / 3) := by
  let w (t i r : ℕ) : ℝ := if (3*i+r)/t%3 = 1 then 1 else 0
  have hw (t k i r : ℕ) (ht : 0 < t) :
      (if (3*t*k+(3*i+r))/t%3 = 1 then (1:ℝ) else 0) = w t (i%t) r := by
    rw [periodic_index t i r k ht]
  rw [show 3*(g*u*v*L) = (g * (u*v*3))*L by ring, blocks]
  simp only [← Nat.div_div_eq_div_mul, Nat.mul_add_div hL]
  have hstep (i : ℕ) :
      (∑ r ∈ range L, (if (i+r/L)/u%3 = 1 then (1:ℝ) else 0) *
        (if (i+r/L)/v%3 = 1 then (1:ℝ) else 0)) =
      L * ((if i/u%3 = 1 then (1:ℝ) else 0) * (if i/v%3 = 1 then (1:ℝ) else 0)) := by
    trans ∑ _ ∈ range L, ((if i/u%3 = 1 then (1:ℝ) else 0) * (if i/v%3 = 1 then (1:ℝ) else 0))
    · exact sum_congr rfl fun _ hr => by rw [Nat.div_eq_of_lt (mem_range.mp hr), add_zero]
    · simp
  simp_rw [hstep]
  rw [blocks]
  have hg (k : ℕ) :
      (∑ i ∈ range (u*v*3), L * ((if (u*v*3*k+i)/u%3 = 1 then (1:ℝ) else 0) *
        (if (u*v*3*k+i)/v%3 = 1 then (1:ℝ) else 0))) =
      L * (u*v + 2 *
      (if u%3 = 0 then (0:ℝ) else if u%3 = 1 then 1 else -1) *
      (if v%3 = 0 then (0:ℝ) else if v%3 = 1 then 1 else -1)) / 3 := by
    rw [← mul_sum, blocks, sum_comm]
    have hr (r : ℕ) :
        (∑ i ∈ range (u*v), (if (u*v*3*k+(3*i+r))/u%3 = 1 then (1:ℝ) else 0) *
          (if (u*v*3*k+(3*i+r))/v%3 = 1 then (1:ℝ) else 0)) =
        (∑ a ∈ range u, w u a r) * ∑ b ∈ range v, w v b r := by
      rw [← independent_residues hu hv hc (fun a => w u a r) (fun b => w v b r)]
      refine sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ ?_
      · rw [show u*v*3*k = 3*u*(v*k) by ring, hw u _ i r hu]
      · rw [show u*v*3*k = 3*v*(u*k) by ring, hw v _ i r hv]
    simp_rw [hr]
    have hw' (t r : ℕ) (ht : 0 < t) (hr : r < 3) :
        ∑ a ∈ range t, w t a r =
          (t + (if t%3 = 0 then (0:ℝ) else if t%3 = 1 then 1 else -1) *
            (if r = 1 then 2 else -1)) / 3 :=
      by linarith only [show 3 * (∑ a ∈ range t, w t a r) = _ from residue_count t r ht hr]
    simp only [sum_range_succ, sum_range_zero, hw' u 0 hu (by decide), hw' u 1 hu (by decide),
      hw' u 2 hu (by decide), hw' v 0 hv (by decide), hw' v 1 hv (by decide), hw' v 2 hv (by decide)]
    simp only [↓reduceIte, show (0:ℕ) ≠ 1 by decide, show (2:ℕ) ≠ 1 by decide]
    ring
  simp_rw [hg]
  simp

private lemma pair_formula {N x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y)
    (hd : x*y ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    ∃ g u v : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧ x = g*u ∧ y = g*v ∧ u.Coprime v ∧
    (9 * (𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j) - 1) * (↑(u*v) : ℝ) =
      2 * (if u%3 = 0 then (0:ℝ) else if u%3 = 1 then 1 else -1) *
      (if v%3 = 0 then (0:ℝ) else if v%3 = 1 then 1 else -1) := by
  let g := x.gcd y
  let u := x/g
  let v := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hxu : x = g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hyv : y = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hxu; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hyv; omega)
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨g, u, v, hg, hu, hv, hxu, hyv, hc, ?_⟩
  have hd' : g*u*v ∣ N := dvd_trans ⟨g, by rw [hxu, hyv]; ring⟩ hd
  obtain ⟨L, he⟩ := hd'
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at he; omega)
  have hdx : N/x = L*v := by
    calc N/x = (x*(L*v))/x := by rw [he, hxu]; congr 1; ring
      _ = L*v := Nat.mul_div_cancel_left _ hx
  have hdy : N/y = L*u := by
    calc N/y = (y*(L*u))/y := by rw [he, hyv]; congr 1; ring
      _ = L*u := Nat.mul_div_cancel_left _ hy
  rw [expect_eq_sum_div_card]
  simp only [hH, hdx, hdy, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, card_range]
  rw [he]
  rw [sum_congr rfl (fun j _ => mul_comm (if j/(L*v)%3 = 1 then (1:ℝ) else 0)
    (if j/(L*u)%3 = 1 then (1:ℝ) else 0)), pair_sum u v g L hu hv hL hc]
  push_cast
  field_simp
  ring

private lemma pair_code {N x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y)
    (hd : x*y ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (p : ℝ) (hp : p = 𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j) :
    ∃ g u v : ℕ, 0 < g ∧ 0 < u ∧ 0 < v ∧ x = g*u ∧ y = g*v ∧ u.Coprime v ∧
      (9*p-1) * (↑(u*v):ℝ) =
        (if u*v%3 = 0 then (0:ℝ) else if u*v%3 = 1 then 2 else -2) := by
  obtain ⟨g,u,v,hg,hu,hv,he,hf,hc,h⟩ := pair_formula hN hx hy hd H hH
  refine ⟨g,u,v,hg,hu,hv,he,hf,hc,?_⟩
  rw [hp, h, Nat.mul_mod]
  have hu3 := Nat.mod_lt u (show 0 < 3 by decide)
  have hv3 := Nat.mod_lt v (show 0 < 3 by decide)
  interval_cases (u%3) <;> interval_cases (v%3) <;> norm_num

set_option maxHeartbeats 900000 in
private lemma pair_bounds {N x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hxy : x < y)
    (hd : x*y ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (p : ℝ) (hp : p = 𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j) :
    p ≤ 1/6 ∧ (y ≠ 4*x → p ≤ 1/7) ∧ (y = 16*x → p = 1/8) ∧
    (y = 4*x → p = 1/6) ∧ (y = 2*x → p = 0) ∧ (y ≠ 2*x → 1/15 ≤ p) ∧
    ∀ a b : ℕ, a%3 ≠ 0 → a%3 = b%3 → a*y = b*x → 1/9 ≤ p := by
  obtain ⟨g,u,v,hg,hu,hv,he,hf,hc,h⟩ := pair_code hN hx (hx.trans hxy) hd H hH p hp
  have huv : u < v := by rw [he, hf] at hxy; exact Nat.lt_of_mul_lt_mul_left hxy
  have hprod : v ≤ u*v := Nat.le_mul_of_pos_left _ hu
  have ratio (k : ℕ) (hk : y = k*x) : u*v = k := by
    have hvk : v = k*u := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [← hf, hk, he]; ring
    have hu1 : u = 1 := by
      have hdv : u ∣ v := ⟨k, by rw [hvk, mul_comm]⟩
      simpa only [Nat.Coprime, Nat.gcd_eq_left hdv] using hc
    rw [hvk,hu1,mul_one,one_mul]
  have small (hlt : u*v ≤ 4) : y = (u*v)*x := by
    have hu1 : u = 1 := by nlinarith
    rw [he, hf, hu1, one_mul, mul_one, mul_comm]
  have hpos : (0:ℝ) < ↑(u*v) := by positivity
  have hmin : 2 ≤ u*v := by omega
  have hupper (k : ℕ) (hk : ∀ (_ : u*v%3 = 1), k ≤ u*v) :
      (9*p-1) * k ≤ 2 := by
    by_cases hn : 9*p-1 ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg k)) (by norm_num)
    have hp' := mul_pos (lt_of_not_ge hn) hpos
    rw [h] at hp'
    split_ifs at hp' h with h0 h1
    · linarith
    · rw [← h]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk h1) (by linarith)
    · linarith
  refine ⟨by have hh := hupper 4 (by intro; omega); norm_num at hh; linarith only [hh], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hy
    have h4 : u*v ≠ 4 := fun h4 => hy (by rw [small (by omega), h4])
    have hh := hupper 7 (by intro; omega); norm_num at hh; linarith only [hh]
  · intro hy; rw [ratio 16 hy] at h; norm_num at h; linarith
  · intro hy; rw [ratio 4 hy] at h; norm_num at h; linarith
  · intro hy; rw [ratio 2 hy] at h; norm_num at h; linarith
  · intro hy
    have h2 : u*v ≠ 2 := fun h2 => hy (by rw [small (by omega), h2])
    by_contra! ha
    have ht := mul_neg_of_neg_of_pos (show 9*p-1 < 0 by linarith) hpos
    rw [h] at ht
    split_ifs at ht h with h0 h1
    · linarith
    · linarith
    · have hm : (5:ℝ) ≤ ↑(u*v) := by exact_mod_cast (show 5 ≤ u*v by omega)
      linarith [mul_le_mul_of_nonpos_left hm (show 9*p-1 ≤ 0 by linarith)]
  · intro a b ha hab hab'
    have hae : a*v = b*u := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [he,hf] at hab'
      nlinarith
    have hp' : a%3 * (v%3) % 3 = a%3 * (u%3) % 3 := by
      rw [← Nat.mul_mod, hae, Nat.mul_mod b, hab]
    have hal := Nat.mod_lt a (show 0 < 3 by decide)
    have hm : u*v%3 ≠ 2 := by
      rw [Nat.mul_mod]
      have hul := Nat.mod_lt u (show 0 < 3 by decide)
      have hvl := Nat.mod_lt v (show 0 < 3 by decide)
      have hvu : u%3 = v%3 := by
        rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with h|h <;> rw [h] at hp' <;> omega
      rw [hvu]
      interval_cases (v%3) <;> decide
    by_contra! hl
    have ht := mul_neg_of_neg_of_pos (show 9*p-1 < 0 by linarith) hpos
    rw [h] at ht
    split_ifs at ht <;> first | linarith | omega

private lemma mean_hit {N x : ℕ} (hN : 0 < N) (hx : 0 < x) (hd : x*x ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    (𝔼 j ∈ range (3*N), (H x j:ℝ)) = 1/3 := by
  obtain ⟨g,u,v,hg,hu,hv,he,hf,hc,h⟩ := pair_code hN hx hx hd H hH _ rfl
  have huv : u = v := Nat.eq_of_mul_eq_mul_left hg (he.symm.trans hf)
  subst v
  have hu1 : u = 1 := by simpa [Nat.Coprime] using hc
  have hb (j : ℕ) : (H x j:ℝ) * H x j = (H x j:ℝ) := by rw [hH]; split <;> simp
  simp_rw [hb, hu1] at h
  norm_num at h
  linarith

private lemma ordered_three (T : Finset ℕ) (ht : T.card = 3) :
    ∃ x y z, x < y ∧ y < z ∧ T = {x,y,z} := by
  have hn := card_pos.mp (show 0 < T.card by omega)
  let x := T.min' hn
  have hx : x ∈ T := min'_mem _ _
  have hk : (T.erase x).card = 2 := by rw [card_erase_of_mem hx, ht]
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp hk
  have hlt (w : ℕ) (hw : w ∈ ({y,z} : Finset ℕ)) : x < w := by
    rw [← he] at hw
    exact lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hw).2) (mem_erase.mp hw).1.symm
  have he' : T = {x,y,z} := by rw [show ({y,z} : Finset ℕ) = T.erase x from he.symm, insert_erase hx]
  rcases lt_or_gt_of_ne hyz with h | h
  · exact ⟨x,y,z,hlt y (by simp),h,he'⟩
  · exact ⟨x,z,y,hlt z (by simp),h,by rw [he']; ext; simp; tauto⟩

private lemma three_pairs (x y z : ℕ) (hxy : x < y) (hyz : y < z)
    (p q r : ℝ)
    (hp : p ≤ 1/6 ∧ (y ≠ 4*x → p ≤ 1/7) ∧ (y = 16*x → p = 1/8))
    (hq : q ≤ 1/6 ∧ (z ≠ 4*x → q ≤ 1/7) ∧ (z = 16*x → q = 1/8))
    (hr : r ≤ 1/6 ∧ (z ≠ 4*y → r ≤ 1/7) ∧ (z = 16*y → r = 1/8)) :
    p + q + r ≤ 11/24 := by
  by_cases h : z = 4*x
  · linarith [hp.2.1 (by omega), hq.1, hr.2.1 (by omega)]
  by_cases a : y = 4*x
  · by_cases b : z = 4*y
    · linarith [hp.1,hq.2.2 (by omega),hr.1]
    · linarith [hp.1,hq.2.1 h,hr.2.1 b]
  · linarith [hp.2.1 a,hq.2.1 h,hr.1]

private lemma mixed_moment (Ω T : Finset ℕ) (H : ℕ → ℕ → ℕ) (x : ℕ)
    (h : ∀ y ∈ T, (𝔼 j ∈ Ω, (H x j:ℝ) * H y j) ≤ 1/6 ∧
      (y ≠ 4*x → (𝔼 j ∈ Ω, (H x j:ℝ) * H y j) ≤ 1/7)) :
    (𝔼 j ∈ Ω, (H x j:ℝ) * ∑ y ∈ T, (H y j:ℝ)) ≤ T.card / (7:ℝ) + 1/42 := by
  simp_rw [mul_sum]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ y ∈ T, ((1:ℝ)/7 + if y = 4*x then 1/42 else 0) := by
      apply sum_le_sum
      intro y hy
      split
      · linarith [(h y hy).1]
      · simpa using (h y hy).2 (by assumption)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
      split <;> linarith

private lemma second_moment (Ω T : Finset ℕ) (H : ℕ → ℕ → ℕ)
    (h1 : ∀ x ∈ T, (𝔼 j ∈ Ω, (H x j:ℝ)^2) = 1/3)
    (h2 : ∀ x ∈ T, ∀ y ∈ T, x < y →
      (𝔼 j ∈ Ω, (H x j:ℝ) * H y j) ≤ 1/6 ∧
      (y ≠ 4*x → (𝔼 j ∈ Ω, (H x j:ℝ) * H y j) ≤ 1/7))
    (ht : T.Nonempty) :
    21 * (𝔼 j ∈ Ω, (∑ x ∈ T, (H x j:ℝ))^2) ≤ 3*(T.card:ℝ)^2 + 5*T.card - 1 := by
  induction T using induction_on_min with
  | empty => simp at ht
  | insert x T hlt ih =>
    have hx : x ∉ T := fun hm => (hlt x hm).false
    have h0 := h1 x (mem_insert_self _ _)
    have hs : T ⊆ insert x T := subset_insert _ _
    rcases T.eq_empty_or_nonempty with he|hne
    · subst T; simp [h0]; norm_num
    have hi := ih (fun y hy => h1 y (hs hy)) (fun y hy z hz => h2 y (hs hy) z (hs hz)) hne
    have hm := mixed_moment Ω T H x fun y hy => h2 x (mem_insert_self _ _) y (hs hy) (hlt y hy)
    simp_rw [sum_insert hx, add_sq, mul_assoc, expect_add_distrib, ← mul_expect, h0,
      card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    linarith

private lemma moments {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (ht : T.Nonempty)
    (hpos : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (X : ℕ → ℕ) (hX : ∀ j, X j = ∑ x ∈ T, H x j) :
    (𝔼 j ∈ range (3*N), (X j:ℝ)) = T.card / (3:ℝ) ∧
    21 * (𝔼 j ∈ range (3*N), (X j:ℝ)^2) ≤ 3*(T.card:ℝ)^2 + 5*T.card - 1 ∧
    (T.card = 3 → (𝔼 j ∈ range (3*N), (X j:ℝ)^2) ≤ 23/12) := by
  have h1 (x : ℕ) (hx : x ∈ T) := mean_hit hN (hpos x hx) (hd x hx x hx) H hH
  have hsq (x : ℕ) (hx : x ∈ T) : (𝔼 j ∈ range (3*N), (H x j:ℝ)^2) = 1/3 := by
    refine Eq.trans (expect_congr rfl ?_) (h1 x hx)
    intro j _; rw [hH]; split <;> norm_num
  have hp (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) (hxy : x < y) :=
    pair_bounds hN (hpos x hx) hxy (hd x hx y hy) H hH _ rfl
  simp_rw [hX, Nat.cast_sum]
  refine ⟨?_, second_moment _ _ H hsq (fun x hx y hy hxy =>
    ⟨(hp x hx y hy hxy).1,(hp x hx y hy hxy).2.1⟩) ht, ?_⟩
  · rw [expect_sum_comm, sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
  · intro h3
    obtain ⟨x,y,z,hxy,hyz,he⟩ := ordered_three T h3
    have hx : x ∈ T := by simp [he]
    have hy : y ∈ T := by simp [he]
    have hz : z ∈ T := by simp [he]
    have hxz := hxy.trans hyz
    have hab := hp x hx y hy hxy
    have hac := hp x hx z hz hxz
    have hbc := hp y hy z hz hyz
    have ha := three_pairs x y z hxy hyz _ _ _
      ⟨hab.1,hab.2.1,hab.2.2.1⟩ ⟨hac.1,hac.2.1,hac.2.2.1⟩ ⟨hbc.1,hbc.2.1,hbc.2.2.1⟩
    have alg (a b c : ℝ) :
        (a+(b+c))^2 = a^2 + b^2 + c^2 + 2*(a*b + a*c + b*c) := by ring
    simp only [he, sum_insert (show x ∉ ({y,z} : Finset ℕ) by simp [hxy.ne, hxz.ne]),
      sum_insert (show y ∉ ({z} : Finset ℕ) by simp [hyz.ne]), sum_singleton, alg,
      expect_add_distrib, ← mul_expect, hsq _ hx, hsq _ hy, hsq _ hz]
    linarith only [ha]

-- Translations and dilation on the finite grid.
private lemma shift_average {m : ℕ} (f : ℕ → ℝ) (hf : ∀ j, f (j+m) = f j) (s : ℕ) :
    (𝔼 j ∈ range m, f (j+s)) = 𝔼 j ∈ range m, f j := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
  have h := sum_range_add f s m
  rw [add_comm s m, sum_range_add] at h
  simp_rw [add_comm m, hf, add_comm s] at h
  congr 1
  linarith

private lemma double_average {m : ℕ} (hm : 2 ∣ m) (f : ℕ → ℝ)
    (hf : ∀ j, f (j+m) = f j) (hc : ∀ i, f (2*i+1) = f (2*i)) :
    (𝔼 j ∈ range m, f (2*j)) = 𝔼 j ∈ range m, f j := by
  obtain ⟨k, rfl⟩ := hm
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
  congr 1
  conv_lhs => rw [two_mul, sum_range_add]
  conv_rhs => rw [mul_comm 2 k, blocks]
  have he (i : ℕ) : f (2*(k+i)) = f (2*i) := by
    rw [mul_add, add_comm, hf]
  simp only [he, sum_range_succ, sum_range_zero, add_zero, zero_add, hc, sum_add_distrib]

private lemma offset {N x d : ℕ} (_hN : 0 < N) (hx : 0 < x) (hd : d ∣ x) (hxN : x ∣ N) :
    N/d = N/x * (x/d) := by
  have hp := Nat.pos_of_dvd_of_pos hd hx
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [Nat.div_mul_cancel (hd.trans hxN), mul_assoc, Nat.div_mul_cancel hd, Nat.div_mul_cancel hxN]

private lemma scale_index {N x : ℕ} (hx : 0 < x) (hxN : x ∣ N) (j : ℕ) :
    j / (N/x) = x*j/N := by
  conv_rhs =>
    arg 2
    rw [← Nat.mul_div_cancel' hxN]
  rw [Nat.mul_div_mul_left _ _ hx]

private lemma carry {u v n : ℕ} (hn : 0 < n) (hu : u/n%3 = 1) (hv : v/n%3 = 1) :
    (u+v)/n%3 ≠ 1 := by
  have hlo : u/n + v/n ≤ (u+v)/n := by
    rw [Nat.le_div_iff_mul_le hn, add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have hhi : (u+v)/n < u/n + v/n + 2 := by
    rw [Nat.div_lt_iff_lt_mul hn]
    nlinarith [Nat.div_add_mod u n, Nat.div_add_mod v n, Nat.mod_lt u hn, Nat.mod_lt v hn]
  omega

private lemma grid_sum_free {N x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y)
    (hxN : x ∣ N) (hyN : y ∣ N) (hzN : x+y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (j : ℕ) (ha : H x j = 1) (hb : H y j = 1) : H (x+y) j = 0 := by
  simp only [hH, scale_index hx hxN, scale_index hy hyN,
    scale_index (Nat.add_pos_left hx y) hzN, add_mul] at ha hb ⊢
  split_ifs at ha hb ⊢ <;> first | rfl | contradiction | exact (carry (u := x*j) (v := y*j) hN (by assumption) (by assumption) (by assumption)).elim

private lemma shift_index {N x d : ℕ} (hN : 0 < N) (hx : 0 < x) (hd : d ∣ x)
    (hxN : x ∣ N) (j k : ℕ) :
    (j+k*(N/d))/(N/x) = j/(N/x) + k*(x/d) := by
  rw [offset hN hx hd hxN, show k*(N/x*(x/d)) = N/x*(k*(x/d)) by ring,
    Nat.add_mul_div_left _ _ (Nat.div_pos (Nat.le_of_dvd hN hxN) hx)]

private lemma grid_shift {N x d : ℕ} (hN : 0 < N) (hx : 0 < x)
    (hd : d ∣ x) (hxN : x ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) (j : ℕ) :
    H x (j+3*(N/d)) = H x j ∧
    (x/d%3 = 0 → H x (j+N/d) = H x j ∧ H x (j+2*(N/d)) = H x j) ∧
    (x/d%3 ≠ 0 → H x j + H x (j+N/d) + H x (j+2*(N/d)) = 1) := by
  have hf := shift_index hN hx hd hxN j 1
  rw [one_mul, one_mul] at hf
  simp only [hH, hf, shift_index hN hx hd hxN, Nat.add_mul_mod_self_left]
  generalize j/(N/x) = a
  generalize x/d = b
  rw [Nat.add_mod a b, Nat.add_mod a (2*b), Nat.mul_mod 2 b]
  have ha := Nat.mod_lt a (show 0 < 3 by decide)
  have hb := Nat.mod_lt b (show 0 < 3 by decide)
  interval_cases (a%3) <;> interval_cases (b%3) <;> decide

private lemma grid_even {N x : ℕ} (h : 2*x ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) (j : ℕ) :
    H x (2*j+1) = H x (2*j) := by
  have he : 2 ∣ N/x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [mul_comm] at h
    obtain ⟨k, rfl⟩ := h
    rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hx)]
    exact dvd_mul_right _ _
  obtain ⟨k,hk⟩ := he
  rw [hH, hH, hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    show (2*j+1)/2 = (2*j)/2 by omega]

-- The exceptional positive correlations for normalized odd frequencies
-- occur when the reduced ratio has product 7 or 13.
set_option maxHeartbeats 1000000 in
private lemma odd_pair {N d x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hxy : x < y)
    (hd : x*y ∣ N) (hdx : d ∣ x) (hdy : d ∣ y) (hox : x/d%2 ≠ 0) (hoy : y/d%2 ≠ 0)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (p : ℝ) (hp : p = 𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j) :
    1/15 ≤ p ∧ 10374*p ≤ 1482 ∧
      10374*p ≤ 1274 + (if y = 7*x then 208 else 0) + (if y = 13*x then 56 else 0) := by
  obtain ⟨g,u,v,hg,hu,hv,he,hf,hc,h⟩ := pair_code hN hx (hx.trans hxy) hd H hH p hp
  have hgd : d ∣ g := by
    have hdg := Nat.dvd_gcd hdx hdy
    rwa [he,hf,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hdg
  have hxu : x/d = g/d*u := by
    rw [he,mul_comm g,Nat.mul_div_assoc _ hgd,mul_comm]
  have hyv : y/d = g/d*v := by
    rw [hf,mul_comm g,Nat.mul_div_assoc _ hgd,mul_comm]
  have odd : u*v%2 = 1 := by
    rw [hxu,Nat.mul_mod] at hox
    rw [hyv,Nat.mul_mod] at hoy
    rw [Nat.mul_mod]
    have h₁ : u%2 = 1 := by
      by_contra! he
      rw [show u%2=0 by omega,mul_zero] at hox
      exact hox rfl
    have h₂ : v%2 = 1 := by
      by_contra! he
      rw [show v%2=0 by omega,mul_zero] at hoy
      exact hoy rfl
    rw [h₁,h₂]
  have nd : y ≠ 2*x := by
    intro eq
    rw [eq,Nat.mul_div_assoc _ hdx] at hoy
    omega
  have hu' : u < v := Nat.lt_of_mul_lt_mul_left (show g*u < g*v by rwa [← he,← hf])
  have lower : 1/15 ≤ p := (pair_bounds hN hx hxy hd H hH p hp).2.2.2.2.2.1 nd
  have few (hq : u*v = 7 ∨ u*v = 13) : y = (u*v)*x := by
    have le : u ≤ 3 := by nlinarith [show u*v ≤ 13 by omega]
    have hu1 : u = 1 := by interval_cases u <;> omega
    rw [he,hf,hu1,one_mul,mul_one,mul_comm]
  have up (k : ℕ) (hk : u*v%3 = 1 → k ≤ u*v) : (9*p-1)*k ≤ 2 := by
    by_cases hl : 9*p-1 ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hl (Nat.cast_nonneg k)).trans (by norm_num)
    have ht := mul_pos (lt_of_not_ge hl) (show (0:ℝ) < ↑(u*v) by positivity)
    rw [h] at ht
    split_ifs at ht h with h0 h1
    · linarith
    · rw [← h]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk h1) (by linarith)
    · linarith
  have hl : v ≤ u*v := Nat.le_mul_of_pos_left _ hu
  have h7 := up 7 (by intro; omega)
  norm_num at h7
  refine ⟨lower,by linarith only [h7],?_⟩
  split
  · split <;> linarith only [h7]
  next ne =>
    have n7 : u*v ≠ 7 := fun eq => ne (by rw [few (Or.inl eq),eq])
    split
    · have h13 := up 13 (by intro; omega)
      norm_num at h13
      linarith only [h13]
    next ne' =>
      have n13 : u*v ≠ 13 := fun eq => ne' (by rw [few (Or.inr eq),eq])
      have h19 := up 19 (by intro; omega)
      norm_num at h19
      linarith only [h19]

-- In each pair of inverse images of doubling, an odd normalized
-- frequency hits exactly once between the two preimages and the image.
private lemma grid_half {N x d : ℕ} (hN : 0 < N) (hx : 0 < x) (hd : d ∣ x)
    (he : 2*x ∣ N) (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (j : ℕ) :
    (x/d%2 ≠ 0 → H x j + H x (j+3*(N/d/2)) + H x (2*j) = 1) ∧
    (x/d%2 = 0 → H x (j+3*(N/d/2)) = H x j ∧ H x j + H x (2*j) ≤ 1) := by
  have hxN := dvd_trans (dvd_mul_left _ _) he
  have he' : 2 ∣ N/x := by
    rw [mul_comm] at he
    obtain ⟨k,rfl⟩ := he
    rw [mul_assoc,Nat.mul_div_cancel_left _ hx]
    exact dvd_mul_right _ _
  obtain ⟨b,hb⟩ := he'
  have hb0 : 0 < 2*b := hb ▸ Nat.div_pos (Nat.le_of_dvd hN hxN) hx
  have hb' : 0 < b := by omega
  have hs : 3*(N/d/2) = b*(3*(x/d)) := by
    rw [offset hN hx hd hxN, hb, mul_assoc 2 b, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring
  have hidx : (j+3*(N/d/2))/(2*b) = (j/b+3*(x/d))/2 := by
    rw [hs,mul_comm 2 b, ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb']
  have htwo : 2*j/(2*b) = j/b := Nat.mul_div_mul_left _ _ (by decide : 0 < 2)
  have hj : j/(2*b) = j/b/2 := by rw [Nat.div_div_eq_div_mul,mul_comm b]
  simp only [hH,hb,hidx,htwo,hj]
  split_ifs <;> omega

private lemma hit_moment {N : ℕ} (hN : 0 < N) (T : Finset ℕ)
    (hpos : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (X : ℕ → ℕ) (hX : ∀ j, X j = ∑ x ∈ T, H x j) :
    (𝔼 j ∈ range (3*N), (X j:ℝ)) = T.card / (3:ℝ) ∧
    21 * (𝔼 j ∈ range (3*N), ((X j:ℝ)^2 - X j)) ≤ ↑((T.card-1)*(3*T.card+1)) := by
  rcases T.eq_empty_or_nonempty with h|h
  · subst T; simp [hX]
  obtain ⟨h1,h2,_⟩ := moments hN T h hpos hd H hH X hX
  refine ⟨h1,?_⟩
  rw [expect_sub_distrib,h1,Nat.cast_mul,Nat.cast_sub (card_pos.mpr h)]
  push_cast
  linarith


open scoped Pointwise

-- A one-cell thickening suffices for sharp Cauchy-Davenport on any cyclic grid.
private lemma thickened_sum {m : ℕ} [NeZero m] (A B D : Finset (ZMod m))
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : ∀ z ∈ A+B, z ∈ D ∧ z-1 ∈ D) :
    min m (A.card+B.card) ≤ D.card := by
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    obtain ⟨b,hb⟩ := hb
    by_cases bd : ∃ a ∈ A, a-1 ∉ A
    · obtain ⟨a,ha',hnot⟩ := bd
      let e := a-1-b
      let T := addDysonETransform e (A,B)
      have sub : T.2 ⊆ B := inter_subset_left
      have ht (y : ZMod m) (hy : y ∈ B) : y ∈ T.2 ↔ e+y ∈ A := by
        change y ∈ B ∩ (-e +ᵥ A) ↔ _
        rw [mem_inter, and_iff_right hy, mem_vadd_finset]
        simp only [vadd_eq_add]
        constructor
        · rintro ⟨x,hx,rfl⟩
          simpa using hx
        · intro h
          exact ⟨_,h,by simp⟩
      by_cases h : T.2.Nonempty
      · have hlt : T.2 ⊂ B := (ssubset_iff_of_subset sub).mpr
          ⟨b,hb,fun h => hnot (by simpa [e] using (ht b hb).mp h)⟩
        have hh := ih T.2 hlt T.1 ⟨a,mem_union_left _ ha'⟩ h
          (fun z hz => hd z (addDysonETransform.subset e (A,B) hz))
        simpa only [T,addDysonETransform.card] using hh
      have disj : Disjoint (b +ᵥ A) ((a-1) +ᵥ B) := by
        refine disjoint_left.mpr ?_
        intro z hz hz'
        obtain ⟨x,hx,hx'⟩ := mem_vadd_finset.mp hz
        obtain ⟨y,hy,hy'⟩ := mem_vadd_finset.mp hz'
        have he : e+y = x := by
          simp only [vadd_eq_add] at hx' hy'
          dsimp [e]
          rw [show a-1-b+y = a-1+y-b by abel,hy',← hx']
          abel
        exact h ⟨y,(ht y hy).mpr (he.symm ▸ hx)⟩
      have inc : (b +ᵥ A) ∪ ((a-1) +ᵥ B) ⊆ D := by
        refine union_subset ?_ ?_
        · intro z hz
          obtain ⟨x,hx,rfl⟩ := mem_vadd_finset.mp hz
          exact (hd _ (mem_add.mpr ⟨x,hx,b,hb,add_comm _ _⟩)).1
        · intro z hz
          obtain ⟨y,hy,rfl⟩ := mem_vadd_finset.mp hz
          rw [vadd_eq_add,show a-1+y = a+y-1 by abel]
          exact (hd _ (mem_add.mpr ⟨a,ha',y,hy,rfl⟩)).2
      have hc := card_le_card inc
      rw [card_union_of_disjoint disj, card_vadd_finset, card_vadd_finset] at hc
      exact (min_le_right _ _).trans hc
    push Not at bd
    obtain ⟨a,ha⟩ := ha
    have step (k : ℕ) : a - (k : ZMod m) ∈ A := by
      induction k with
      | zero => simpa
      | succ k ih => simpa [sub_add_eq_sub_sub] using bd _ ih
    have all (x : ZMod m) : x ∈ A := by simpa using step (a-x).val
    have inc : univ ⊆ D := fun z _ => (hd z
      (mem_add.mpr ⟨z-b,all _,b,hb,sub_add_cancel _ _⟩)).1
    have hc := card_le_card inc
    rw [card_univ,ZMod.card] at hc
    exact (min_le_left _ _).trans hc

private lemma grid_card {m : ℕ} [NeZero m] (P : ℕ → Prop) [DecidablePred P] :
    (𝔼 j ∈ range m, if P j then (1:ℝ) else 0) =
      (↑((univ.filter fun z : ZMod m => P z.val).card):ℝ) / m := by
  rw [expect_eq_sum_div_card, sum_boole, card_range]
  congr 2
  refine card_bij' (fun j _ => (j : ZMod m)) (fun z _ => z.val) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_filter, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)]
    exact ⟨mem_univ _,(mem_filter.mp hj).2⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_range.mpr z.val_lt,(mem_filter.mp hz).2⟩
  · intro j hj
    exact (ZMod.val_natCast m j).trans (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1))
  · exact fun z _ => ZMod.natCast_zmod_val z

private lemma difference_average {m : ℕ} (hm : 0 < m)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : (𝔼 j ∈ range m, if P j then (1:ℝ) else 0) ≤ 1/2)
    (hd : ∀ j k z r : ℕ, P j → P k → r ≤ 1 → z+k+r ≡ j [MOD m] → Q z) :
    2 * (𝔼 j ∈ range m, if P j then (1:ℝ) else 0) ≤
      (𝔼 j ∈ range m, if Q j then (1:ℝ) else 0) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let A := univ.filter fun z : ZMod m => P z.val
  let D := univ.filter fun z : ZMod m => Q z.val
  rw [grid_card] at hP
  rw [grid_card,grid_card, ← mul_div_assoc]
  change 2*A.card / (m:ℝ) ≤ ↑D.card/m
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have bound : A.card + A.card ≤ m := by
    have aux : (↑A.card:ℝ) ≤ 1/2 * m := (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp hP
    exact_mod_cast (show (↑A.card:ℝ) + A.card ≤ m by linarith)
  by_cases h : A.Nonempty
  · obtain ⟨a,ha⟩ := h
    have hh := thickened_sum A (-A) D ⟨a,ha⟩ ⟨-a,mem_neg.mpr ⟨a,ha,rfl⟩⟩ (by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      obtain ⟨w,hw,rfl⟩ := mem_neg.mp hy
      have H (t : ZMod m) (r : ℕ) (hr : r ≤ 1) (he : t+w+r=x) : t ∈ D := by
        refine mem_filter.mpr ⟨mem_univ _,hd x.val w.val t.val r
          (mem_filter.mp hx).2 (mem_filter.mp hw).2 hr ?_⟩
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using he
      exact ⟨H _ 0 (by decide) (by simp),H _ 1 (by decide) (by push_cast; abel)⟩)
    rw [card_neg, min_eq_right bound,← two_mul] at hh
    exact_mod_cast hh
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

private lemma same_periodic {m : ℕ} {X : ℕ → ℕ} (hp : ∀ j, X (j+m)=X j)
    {u v : ℕ} (he : u ≡ v [MOD m]) : X u = X v := by
  have each (z : ℕ) : X z = X (z%m) := by
    have h : Function.Periodic X m := hp
    simpa only [Nat.cast_id, mul_comm (z/m) m, Nat.mod_add_div] using (h.nat_mul (z/m)) (z%m)
  exact (each u).trans ((congrArg X (show u%m=v%m from he)).trans (each v).symm)

set_option maxHeartbeats 650000 in
private lemma full_empty {m : ℕ} (hm : 0 < m) (l n : ℕ) (X : ℕ → ℕ)
    (hp : ∀ j, X (j+m) = X j) (hl : ∀ j, X (j+3*l) = X j)
    (hd : ∀ j k r, X j = n → X (k+j+r) = n → r ≤ 1 → X k = 0)
    (hpair : (𝔼 j ∈ range m, if X j = n then (1:ℝ) else 0) ≤ 1/6)
    (huniq : ∀ j, (X j = n → X (j+l) ≠ n ∧ X (j+2*l) ≠ n) ∧
      (X (j+l) = n → X (j+2*l) ≠ n)) :
    2 * (𝔼 j ∈ range m, ((if X j = n then (1:ℝ) else 0) +
      (if X (j+l) = n then 1 else 0) + (if X (j+2*l) = n then 1 else 0))) ≤
    (𝔼 j ∈ range m, if X j = 0 ∨ X (j+l) = 0 ∨ X (j+2*l) = 0 then (1:ℝ) else 0) := by
  let P (j : ℕ) := X j = n ∨ X (j+l) = n ∨ X (j+2*l) = n
  let Q (j : ℕ) := X j = 0 ∨ X (j+l) = 0 ∨ X (j+2*l) = 0
  have he (j : ℕ) :
      (if X j = n then (1:ℝ) else 0) + (if X (j+l) = n then 1 else 0) +
        (if X (j+2*l) = n then 1 else 0) = if P j then 1 else 0 := by
    obtain ⟨a,b⟩ := huniq j
    dsimp only [P]
    split_ifs <;> first | norm_num; done | tauto
  have hph : (𝔼 j ∈ range m, if P j then (1:ℝ) else 0) ≤ 1/2 := by
    simp_rw [← he, expect_add_distrib]
    have eq := shift_average (m:=m) (fun j => if X j = n then (1:ℝ) else 0)
      (by intro j; rw [hp])
    rw [eq l,eq (2*l)]
    linarith only [hpair]
  simp_rw [he]
  refine difference_average hm P Q hph ?_
  intro j k z r hj hk hr hmod
  have h0 : P (z+k+r) := by
    have es (s : ℕ) : X (z+k+r+s) = X (j+s) := same_periodic hp (hmod.add_right s)
    simpa only [P,es l,es (2*l),same_periodic hp hmod] using hj
  have step (a : ℕ) (ha : P a) : P (a+l) := by
    simp only [P, show a+l+l = a+2*l by omega, show a+l+2*l=a+3*l by omega, hl] at *
    tauto
  have go (t : ℕ) (ht : X t = n) (h : P (z+t+r)) : Q z := by
    rcases h with h|h|h
    · exact Or.inl (hd _ _ _ ht h hr)
    · exact Or.inr (Or.inl (hd t (z+l) r ht (by rwa [show z+l+t+r=z+t+r+l by omega]) hr))
    · exact Or.inr (Or.inr (hd t (z+2*l) r ht (by rwa [show z+2*l+t+r=z+t+r+2*l by omega]) hr))
  rcases hk with hk|hk|hk
  · exact go _ hk h0
  · exact go _ hk (by rw [show z+(k+l)+r=z+k+r+l by omega]; exact step _ h0)
  · exact go _ hk (by rw [show z+(k+2*l)+r=z+k+r+l+l by omega]; exact step _ (step _ h0))

private lemma thick_carry {u v n r : ℕ} (hn : 0 < n) (hu : u/n%3 = 1) (hv : v/n%3 = 1)
    (hr : r ≤ 1) : (u+v+r)/n%3 ≠ 1 := by
  have hlo : u/n + v/n ≤ (u+v+r)/n := by
    rw [Nat.le_div_iff_mul_le hn, add_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)).trans
      (Nat.le_add_right _ _)
  have hhi : (u+v+r)/n < u/n + v/n + 2 := by
    rw [Nat.div_lt_iff_lt_mul hn]
    nlinarith [Nat.div_add_mod u n, Nat.div_add_mod v n, Nat.mod_lt u hn, Nat.mod_lt v hn]
  omega

set_option maxHeartbeats 900000 in
private lemma grid_full_empty {N d : ℕ} (hN : 0 < N) (U : Finset ℕ) (hu : 2 ≤ U.card)
    (hpos : ∀ x ∈ U, 0 < x) (hd : ∀ x ∈ U, ∀ y ∈ U, x*y ∣ N)
    (hdiv : ∀ x ∈ U, d ∣ x) (hm : ∃ x ∈ U, x/d%3 ≠ 0)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (X : ℕ → ℕ) (hX : ∀ j, X j = ∑ x ∈ U, H x j) :
    let l := N/d
    let n := U.card
    2 * (𝔼 j ∈ range (3*N), ((if X j = n then (1:ℝ) else 0) +
      (if X (j+l) = n then 1 else 0) + (if X (j+2*l) = n then 1 else 0))) ≤
    (𝔼 j ∈ range (3*N), if X j = 0 ∨ X (j+l) = 0 ∨ X (j+2*l) = 0 then (1:ℝ) else 0) := by
  have hxN (x : ℕ) (hx : x ∈ U) : x ∣ N := dvd_trans (dvd_mul_right _ x) (hd x hx x hx)
  have full (j : ℕ) (hj : X j = U.card) (x : ℕ) (hx : x ∈ U) : H x j = 1 := by
    have hs : ∑ x ∈ U, H x j = ∑ _x ∈ U, 1 := by rw [← hX,hj]; simp
    exact (sum_eq_sum_iff_of_le (fun y _ => show H y j ≤ 1 by rw [hH]; split <;> decide)).mp hs x hx
  refine full_empty (m:=3*N) (by omega) (N/d) U.card X ?_ ?_ ?_ ?_ ?_
  · intro j
    rw [hX,hX]
    refine sum_congr rfl fun x hx => ?_
    simpa only [Nat.div_one] using (grid_shift hN (hpos x hx) (one_dvd x) (hxN x hx) H hH j).1
  · intro j
    rw [hX,hX]
    exact sum_congr rfl fun x hx => (grid_shift hN (hpos x hx) (hdiv x hx) (hxN x hx) H hH j).1
  · intro j k r hj ha hr
    rw [hX]
    refine sum_eq_zero fun x hx => ?_
    have hf := full j hj x hx
    have hg := full _ ha x hx
    have hn := Nat.div_pos (Nat.le_of_dvd hN (hxN x hx)) (hpos x hx)
    simp only [hH,ite_eq_left_iff,zero_ne_one,imp_false, not_not] at hf hg
    rw [hH,if_neg (fun hk => thick_carry hn hk hf hr hg)]
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < U.card by omega)
    have h (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U) (hlt : x < y) :
        (𝔼 j ∈ range (3*N), if X j = U.card then (1:ℝ) else 0) ≤ 1/6 := by
      refine le_trans ?_ (pair_bounds hN (hpos x hx) hlt (hd x hx y hy) H hH _ rfl).1
      refine expect_le_expect fun j _ => ?_
      split
      next he => simp [full j he x hx, full j he y hy]
      · positivity
    rcases lt_or_gt_of_ne hxy with e|e
    · exact h x y hx hy e
    · exact h y x hy hx e
  · intro j
    obtain ⟨x,hx,ho⟩ := hm
    have hs := (grid_shift hN (hpos x hx) (hdiv x hx) (hxN x hx) H hH j).2.2 ho
    constructor
    · intro hj
      rw [full _ hj x hx] at hs
      constructor <;> intro h <;> have := full _ h x hx <;> omega
    · intro h₁ h₂
      rw [full _ h₁ x hx,full _ h₂ x hx] at hs
      omega

-- For a mixed pair only reduced products 4 or 10 can exceed 1/8.
set_option maxHeartbeats 850000 in
private lemma cross_pair {N d x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y)
    (hd : x*y ∣ N) (hdx : d ∣ x) (hdy : d ∣ y) (hox : x/d%2 ≠ 0) (hey : y/d%2 = 0)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    120*(𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j) ≤ 15 +
      (if y = 4*x then 5 else 0) + (if y = 10*x then 1 else 0) +
      (if 5*y = 2*x then 1 else 0) := by
  let p := 𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j
  obtain ⟨g,u,v,hg,hu,hv,he,hf,hc,h⟩ := pair_code hN hx hy hd H hH p rfl
  have hgd : d ∣ g := by
    have hdg := Nat.dvd_gcd hdx hdy
    rwa [he,hf,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hdg
  rw [he,mul_comm g,Nat.mul_div_assoc _ hgd,Nat.mul_mod] at hox
  rw [hf,mul_comm g,Nat.mul_div_assoc _ hgd,Nat.mul_mod] at hey
  have odd : u%2 = 1 ∧ g/d%2 = 1 := by
    have hl := Nat.mod_lt u (show 0 < 2 by decide)
    have hr := Nat.mod_lt (g/d) (show 0 < 2 by decide)
    interval_cases (u%2) <;> interval_cases (g/d%2) <;> omega
  rw [odd.2,mul_one,Nat.mod_mod] at hey
  have ev : u*v%2=0 := by rw [Nat.mul_mod,hey,mul_zero,Nat.zero_mod]
  have hp : (0:ℝ) < ↑(u*v) := by positivity
  by_cases hl : 120*p ≤ 15
  · change 120*p ≤ _
    split_ifs <;> linarith only [hl]
  have hn := mul_pos (show 9*p-1>0 by linarith only [hl]) hp
  rw [h] at hn
  have hmod : u*v%3 = 1 := by split_ifs at hn <;> linarith
  rw [if_neg (show u*v%3 ≠ 0 by omega),if_pos hmod] at h
  have lt : u*v < 16 := by
    by_contra! hle
    have hp' : (16:ℝ) ≤ ↑(u*v) := by exact_mod_cast hle
    nlinarith only [hl,h,hp']
  have lim : u ≤ 5 := by nlinarith [show u*v ≤ 10 by omega,show 2 ≤ v by omega]
  have cases : (u=1 ∧ v=4) ∨ (u=1 ∧ v=10) ∨ (u=5 ∧ v=2) := by
    interval_cases u <;> omega
  change 120*p ≤ _
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [if_pos (show y=4*x by rw [he,hf]; ring)]
    norm_num at h
    split_ifs <;> linarith only [h]
  · rw [if_pos (show y=10*x by rw [he,hf]; ring)]
    norm_num at h
    split_ifs <;> linarith only [h]
  · rw [if_pos (show 5*y=2*x by rw [he,hf]; ring)]
    norm_num at h
    split_ifs <;> linarith only [h]

private lemma unique_mass (U : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (w : ℝ)
    (hw : 0 ≤ w) (h : ∀ x y, P x → P y → x = y) :
    (∑ x ∈ U, if P x then w else 0) ≤ w := by
  by_cases ex : ∃ x ∈ U, P x
  · obtain ⟨x,hx,he⟩ := ex
    rw [sum_eq_single_of_mem x hx (by
      intro y _ hy
      exact if_neg (fun hp => hy (h y x hp he))),if_pos he]
  · rw [sum_eq_zero fun x hx => if_neg (fun he => ex ⟨x,hx,he⟩)]
    exact hw

set_option maxHeartbeats 820000 in
private lemma mixed_upper {N d : ℕ} (hN : 0 < N) (U V : Finset ℕ)
    (hu : ∀ x ∈ U, 0 < x ∧ d ∣ x ∧ x/d%2 ≠ 0)
    (hv : ∀ y ∈ V, 0 < y ∧ d ∣ y ∧ y/d%2 = 0)
    (hd : ∀ x ∈ U, ∀ y ∈ V, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    120*(𝔼 j ∈ range (3*N), (∑ x ∈ U, (H x j:ℝ)) * (∑ y ∈ V, (H y j:ℝ))) ≤
      ↑(min (U.card * (15*V.card+7)) (V.card * (15*U.card+5))) := by
  have bound (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ V) :=
    cross_pair hN (hu x hx).1 (hv y hy).1 (hd x hx y hy)
      (hu x hx).2.1 (hv y hy).2.1 (hu x hx).2.2 (hv y hy).2.2 H hH
  simp_rw [sum_mul_sum,expect_sum_comm,mul_sum]
  rw [Nat.cast_min]
  refine le_min ?_ ?_
  · push_cast
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => (sum_le_sum (bound x hx)).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    have a := unique_mass V (fun y => y=4*x) 5 (by norm_num) (by intros; omega)
    have b := unique_mass V (fun y => y=10*x) 1 (by norm_num) (by intros; omega)
    have c := unique_mass V (fun y => 5*y=2*x) 1 (by norm_num) (by intros; omega)
    linarith only [a,b,c]
  · rw [sum_comm]
    push_cast
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun y hy => (sum_le_sum (s:=U) fun x hx => bound x hx y hy).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    by_cases h : ∃ z ∈ U, y=4*z
    · obtain ⟨z,hz,he⟩ := h
      have hy' : y/d=4*(z/d) := by rw [he,Nat.mul_div_assoc _ (hu z hz).2.1]
      have a := unique_mass U (fun x => y=4*x) 5 (by norm_num) (by intros; omega)
      have b (x : ℕ) (hx : x ∈ U) : y ≠ 10*x := by
        intro hh
        have e := (hu x hx).2.2
        rw [hh,Nat.mul_div_assoc _ (hu x hx).2.1] at hy'
        omega
      have c (x : ℕ) (hx : x ∈ U) : 5*y ≠ 2*x := by
        intro hh
        have e := (hu x hx).2.2
        have hl : 5*(y/d) = 2*(x/d) := by
          rw [← Nat.mul_div_assoc _ (hv y hy).2.1,hh,Nat.mul_div_assoc _ (hu x hx).2.1]
        omega
      rw [sum_eq_zero (s:=U) (fun x hx => if_neg (b x hx)),
          sum_eq_zero (s:=U) (fun x hx => if_neg (c x hx))]
      linarith only [a]
    · have b := unique_mass U (fun x => y=10*x) 1 (by norm_num) (by intros; omega)
      have c := unique_mass U (fun x => 5*y=2*x) 1 (by norm_num) (by intros; omega)
      rw [sum_eq_zero (s:=U) (fun x hx => if_neg (fun he : y=4*x => h ⟨x,hx,he⟩))]
      linarith only [b,c]

-- The colour is the first nonzero ternary digit. It detects all
-- negative pair correlations, even when both frequencies are divisible by 3.
private lemma exists_ternary :
    ∃ c : ℕ → ℕ, ∀ x, c x = if 0 < x ∧ x%3=0 then c (x/3) else x%3 := by
  let F (x : ℕ) (f : ∀ y : ℕ, y < x → ℕ) :=
    if h : 0 < x ∧ x%3=0 then f (x/3) (by omega) else x%3
  refine ⟨Nat.lt_wfRel.wf.fix (C:=fun _ => ℕ) F,fun x => ?_⟩
  rw [WellFounded.fix_eq]
  dsimp only [F]
  split <;> simp_all

private lemma ternary_mul (ternary : ℕ → ℕ)
    (ht : ∀ x, ternary x = if 0 < x ∧ x%3=0 then ternary (x/3) else x%3)
    {g u : ℕ} (hg : 0 < g) (hu : u%3 ≠ 0) :
    ternary (g*u) = (ternary g * (u%3))%3 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases h : g%3 = 0
    · have he : 3 ∣ g := Nat.dvd_of_mod_eq_zero h
      have hm : 0 < g*u := Nat.mul_pos hg (by omega)
      have hn : g*u%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left he _)
      rw [ht, if_pos ⟨hm,hn⟩, Nat.mul_div_right_comm he,
        ih _ (show g/3 < g by omega) (by omega)]
      conv_rhs => rw [ht, if_pos ⟨hg,h⟩]
    · have hn : g*u%3 ≠ 0 := by
        rw [Nat.mul_mod]
        have a := Nat.mod_lt g (by decide : 0 < 3)
        have b := Nat.mod_lt u (by decide : 0 < 3)
        interval_cases g%3 <;> interval_cases u%3 <;> omega
      rw [ht, if_neg (by tauto), ht, if_neg (by tauto), Nat.mul_mod]

private lemma ternary_not_zero (ternary : ℕ → ℕ)
    (ht : ∀ x, ternary x = if 0 < x ∧ x%3=0 then ternary (x/3) else x%3)
    {g : ℕ} (hg : 0 < g) : ternary g ≠ 0 ∧ ternary g < 3 := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rw [ht]
    split
    · exact ih _ (by omega) (by omega)
    · omega

private lemma color_lower (ternary : ℕ → ℕ)
    (ht : ∀ x, ternary x = if 0 < x ∧ x%3=0 then ternary (x/3) else x%3)
    {N x y : ℕ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y)
    (hd : x*y ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (hc : ternary x = 1 ↔ ternary y = 1) :
    1/9 ≤ 𝔼 j ∈ range (3*N), (H x j:ℝ)*H y j := by
  obtain ⟨g,u,v,hg,hu,hv,he,hf,_,h⟩ := pair_code hN hx hy hd H hH _ rfl
  have hpos : (0:ℝ) < ↑(u*v) := by positivity
  by_contra! hp
  have hneg := mul_neg_of_neg_of_pos
    (show 9*(𝔼 j ∈ range (3*N), (H x j:ℝ)*H y j)-1 < 0 by linarith) hpos
  rw [h] at hneg
  have heq : u*v%3 = 2 := by
    split_ifs at hneg <;> first | norm_num at hneg; done | omega
  rw [Nat.mul_mod] at heq
  have hu' : u%3 ≠ 0 := by intro hz; simp [hz] at heq
  have hv' : v%3 ≠ 0 := by intro hz; simp [hz] at heq
  rw [he,hf,ternary_mul ternary ht hg hu',ternary_mul ternary ht hg hv'] at hc
  obtain ⟨h₁,h₂⟩ := ternary_not_zero ternary ht hg
  have a := Nat.mod_lt u (by decide : 0 < 3)
  have b := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases (ternary g) <;> interval_cases (u%3) <;> interval_cases (v%3) <;>
    contradiction

private lemma sign_square (ternary : ℕ → ℕ) (U : Finset ℕ) :
    (↑(U.card%2):ℝ) ≤ (∑ x ∈ U, if ternary x = 1 then (1:ℝ) else -1)^2 := by
  have h (x : ℕ) : (if ternary x = 1 then (1:ℝ) else -1) =
      2*(if ternary x = 1 then 1 else 0)-1 := by split <;> norm_num
  simp_rw [h,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one]
  generalize (U.filter fun x => ternary x = 1).card = b
  by_cases he : U.card%2 = 0
  · rw [he,Nat.cast_zero]; exact sq_nonneg _
  rw [show U.card%2=1 by omega,Nat.cast_one]
  rcases (show 2*b+1 ≤ U.card ∨ U.card+1 ≤ 2*b by omega) with h|h
  · have h' : 2*(b:ℝ)+1 ≤ U.card := by exact_mod_cast h
    nlinarith [sq_nonneg (2*(b:ℝ)+1-U.card)]
  · have h' : (U.card:ℝ)+1 ≤ 2*b := by exact_mod_cast h
    nlinarith [sq_nonneg ((U.card:ℝ)+1-2*b)]

set_option maxHeartbeats 900000 in
private lemma odd_lower {N d : ℕ} (hN : 0 < N) (U : Finset ℕ)
    (hpos : ∀ x ∈ U, 0 < x) (hd : ∀ x ∈ U, ∀ y ∈ U, x*y ∣ N)
    (hdx : ∀ x ∈ U, d ∣ x) (ho : ∀ x ∈ U, x/d%2 ≠ 0)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let m := 𝔼 j ∈ range (3*N), ((∑ x ∈ U, (H x j:ℝ))^2 - ∑ x ∈ U, (H x j:ℝ))
    4*(U.card:ℝ)^2 + ↑(U.card%2) ≤ 45*m + 5*U.card := by
  obtain ⟨ternary,ht⟩ := exists_ternary
  let c (x : ℕ) := if ternary x = 1 then (1:ℝ) else -1
  have aux : 4*(U.card:ℝ)^2 + (∑ x ∈ U, c x)^2 ≤
      45*(𝔼 j ∈ range (3*N), ((∑ x ∈ U, (H x j:ℝ))^2 - ∑ x ∈ U, (H x j:ℝ))) + 5*U.card := by
    induction U using induction_on_min with
    | empty => simp
    | insert x U hlt ih =>
      have hx : x ∉ U := fun hm => (hlt x hm).false
      have hx' := mem_insert_self x U
      have hs : U ⊆ insert x U := subset_insert _ _
      have hi := ih (fun y hy => hpos y (hs hy)) (fun y hy z hz => hd y (hs hy) z (hs hz))
        (fun y hy => hdx y (hs hy)) (fun y hy => ho y (hs hy))
      have local_bound (y : ℕ) (hy : y ∈ U) :
          4+c x*c y ≤ 45*(𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j) := by
        by_cases h : ternary x = 1 ↔ ternary y = 1
        · have hp := color_lower ternary ht hN (hpos x hx') (hpos y (hs hy)) (hd x hx' y (hs hy)) H hH h
          simp only [c,h]
          split <;> linarith
        have hp := (odd_pair hN (hpos x hx') (hlt y hy) (hd x hx' y (hs hy)) (hdx x hx')
          (hdx y (hs hy)) (ho x hx') (ho y (hs hy)) H hH _ rfl).1
        dsimp [c]
        split_ifs <;> first | linarith | tauto
      have hb := sum_le_sum local_bound
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, ← expect_sum_comm] at hb
      simp_rw [← mul_sum] at hb
      have alg (j : ℕ) (s : ℝ) :
          ((H x j:ℝ)+s)^2 - ((H x j:ℝ)+s) = s^2-s + 2*((H x j:ℝ)*s) := by
        rw [hH]; split <;> push_cast <;> ring
      have cs : c x ^ 2 = 1 := by dsimp [c]; split <;> norm_num
      simp_rw [sum_insert hx,alg,expect_add_distrib,← mul_expect,card_insert_of_notMem hx,
        Nat.cast_add,Nat.cast_one]
      linarith only [cs,hb,hi]
  exact le_trans (add_le_add_right (sign_square ternary U) _) aux

private lemma triple_arithmetic (x y z : ℕ) (hxy : x < y) (hyz : y < z)
    (p q r : ℝ)
    (hp : (y = 2*x → p = 0) ∧ (y ≠ 2*x → 1/15 ≤ p))
    (hq : (z = 2*x → q = 0) ∧ (z ≠ 2*x → 1/15 ≤ q) ∧ (z = 4*x → q = 1/6))
    (hr : (z = 2*y → r = 0) ∧ (z ≠ 2*y → 1/15 ≤ r))
    (hc : 1/9 ≤ p ∨ 1/9 ≤ q ∨ 1/9 ≤ r) :
    1/6 ≤ p+q+r := by
  by_cases h : z = 2*x
  · have a := hp.2 (by omega)
    have b := hr.2 (by omega)
    rcases hc with h'|h'|h' <;> linarith [hq.1 h]
  have b := hq.2.1 h
  by_cases h₁ : y = 2*x
  · by_cases h₂ : z = 2*y
    · linarith [hp.1 h₁,hr.1 h₂,hq.2.2 (by omega)]
    · rcases hc with h'|h'|h' <;> linarith [hp.1 h₁,hr.2 h₂]
  by_cases h₂ : z = 2*y
  · rcases hc with h'|h'|h' <;> linarith [hp.2 h₁,hr.1 h₂]
  · linarith [hp.2 h₁, hr.2 h₂]

set_option maxHeartbeats 800000 in
private lemma triple_lower {N : ℕ} (hN : 0 < N) (U : Finset ℕ) (hu : U.card = 3)
    (hpos : ∀ x ∈ U, 0 < x) (hd : ∀ x ∈ U, ∀ y ∈ U, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    1/3 ≤ (𝔼 j ∈ range (3*N), ((∑ x ∈ U, (H x j:ℝ))^2 - ∑ x ∈ U, (H x j:ℝ))) := by
  obtain ⟨ternary,ht⟩ := exists_ternary
  obtain ⟨x,y,z,hxy,hyz,he⟩ := ordered_three U hu
  have hx : x ∈ U := by simp [he]
  have hy : y ∈ U := by simp [he]
  have hz : z ∈ U := by simp [he]
  have hxz := hxy.trans hyz
  have hp := (pair_bounds hN (hpos x hx) hxy (hd x hx y hy) H hH _ rfl).2.2.2.2
  have hq := (pair_bounds hN (hpos x hx) hxz (hd x hx z hz) H hH _ rfl).2.2.2
  have hr := (pair_bounds hN (hpos y hy) hyz (hd y hy z hz) H hH _ rfl).2.2.2.2
  have ht := triple_arithmetic x y z hxy hyz _ _ _
    ⟨hp.1,hp.2.1⟩ ⟨hq.2.1,hq.2.2.1,hq.1⟩ ⟨hr.1,hr.2.1⟩ (by
      by_cases a : ternary x = 1 ↔ ternary y = 1
      · exact Or.inl (color_lower ternary ht hN (hpos x hx) (hpos y hy) (hd x hx y hy) H hH a)
      by_cases b : ternary x = 1 ↔ ternary z = 1
      · exact Or.inr (Or.inl (color_lower ternary ht hN (hpos x hx) (hpos z hz) (hd x hx z hz) H hH b))
      exact Or.inr (Or.inr (color_lower ternary ht hN (hpos y hy) (hpos z hz) (hd y hy z hz) H hH (by tauto))))
  have alg (a b c : ℝ) (ha : a*a = a) (hb : b*b = b) (hc : c*c = c) :
      (a+(b+c))^2 - (a+(b+c)) = 2*(a*b+a*c+b*c) := by nlinarith
  have sq (a j : ℕ) : (H a j:ℝ)*H a j = H a j := by rw [hH]; split <;> simp
  simp only [he, sum_insert (show x ∉ ({y,z} : Finset ℕ) by simp [hxy.ne, hxz.ne]),
    sum_insert (show y ∉ ({z} : Finset ℕ) by simp [hyz.ne]), sum_singleton,
    alg _ _ _ (sq x _) (sq y _) (sq z _), ← mul_expect,expect_add_distrib]
  linarith only [ht]

private lemma few_links (U : Finset ℕ) (r : ℕ) (hr : 1 < r) (hp : ∀ x ∈ U, 0 < x) :
    (U.filter (fun x => r*x ∈ U)).card ≤ U.card-1 := by
  rcases U.eq_empty_or_nonempty with h|h
  · simp [h]
  have hlt : U.filter (fun x => r*x ∈ U) ⊂ U := by
    refine (ssubset_iff_of_subset (filter_subset _ U)).mpr ⟨U.max' h,max'_mem _ h,?_⟩
    intro he
    have hh := le_max' U _ (mem_filter.mp he).2
    exact (not_lt_of_ge hh) (by nlinarith [hp _ (max'_mem U h)])
  exact Nat.le_sub_one_of_lt (card_lt_card hlt)

private lemma fewer_links (U : Finset ℕ) (r : ℕ) (hr : 1 < r) (hp : ∀ x ∈ U, 0 < x)
    (P : ℕ → Prop) [DecidablePred P] (hs : ∀ x ∈ U, P x ↔ P (r*x))
    (ha : ∃ x ∈ U, P x) (hb : ∃ x ∈ U, ¬P x) :
    (U.filter (fun x => r*x ∈ U)).card ≤ U.card-2 := by
  have last (R : ℕ → Prop) [DecidablePred R] (ht : ∀ x ∈ U, R x ↔ R (r*x))
      (h : ∃ x ∈ U, R x) : ∃ x ∈ U, R x ∧ x ∉ U.filter (fun x => r*x ∈ U) := by
    let V := U.filter R
    have hv : V.Nonempty := filter_nonempty_iff.mpr h
    let x := V.max' hv
    obtain ⟨hx,hR⟩ := mem_filter.mp (show x ∈ U.filter R from max'_mem V hv)
    refine ⟨x,hx,hR,fun he => ?_⟩
    have he' : r*x ∈ V := mem_filter.mpr ⟨(mem_filter.mp he).2,(ht x hx).mp hR⟩
    have lt : x < r*x := by nlinarith [hp _ hx]
    exact (not_lt_of_ge (le_max' V _ he')) lt
  obtain ⟨a,ha,pa,na⟩ := last P hs ha
  obtain ⟨b,hb,pb,nb⟩ := last (fun x => ¬P x) (fun x hx => not_congr (hs x hx)) hb
  have hsub : insert a (insert b (U.filter (fun x => r*x ∈ U))) ⊆ U :=
    insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,filter_subset _ _⟩⟩
  have ne : a ≠ b := fun e => pb (e ▸ pa)
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (by simp [ne,na]),card_insert_of_notMem nb] at hc
  omega

private lemma opposed_links (U : Finset ℕ) (r s : ℕ) (hr : 1 < r) (hp : ∀ x ∈ U, 0 < x)
    (P : ℕ → Prop) [DecidablePred P] (hs : ∀ x ∈ U, P x ↔ P (r*x))
    (ht : ∀ x ∈ U, P x ↔ ¬ P (s*x)) (ha : (U.filter (fun x => s*x ∈ U)).Nonempty) :
    (U.filter (fun x => r*x ∈ U)).card ≤ U.card-2 := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  by_cases he : P x
  · exact fewer_links U r hr hp P hs ⟨x,h,he⟩ ⟨s*x,h',(ht x h).mp he⟩
  · exact fewer_links U r hr hp P hs ⟨s*x,h',by have := ht x h; tauto⟩ ⟨x,h,he⟩

private lemma link_weights (U : Finset ℕ) (d : ℕ) (hp : ∀ x ∈ U, 0 < x)
    (hd : ∀ x ∈ U, d ∣ x) (ho : ∀ x ∈ U, x/d%2 ≠ 0) :
    416*(U.filter (fun x => 7*x ∈ U)).card + 112*(U.filter (fun x => 13*x ∈ U)).card ≤
      max (416*(U.card-1)) (528*(U.card-2)) := by
  rcases (U.filter (fun x => 7*x ∈ U)).eq_empty_or_nonempty with h|h
  · have := few_links U 13 (by decide) hp
    rw [h,card_empty]
    omega
  rcases (U.filter (fun x => 13*x ∈ U)).eq_empty_or_nonempty with k|k
  · have := few_links U 7 (by decide) hp
    rw [k,card_empty]
    omega
  let P (x : ℕ) := x/d%8 = 1 ∨ x/d%8 = 7
  let Q (x : ℕ) := x/d%4 = 1
  have h₇ := opposed_links U 7 13 (by decide) hp P (by
    intro x hx
    have := ho x hx
    dsimp [P]; rw [Nat.mul_div_assoc _ (hd x hx)]; omega) (by
    intro x hx
    have := ho x hx
    dsimp [P]; rw [Nat.mul_div_assoc _ (hd x hx),Nat.mul_mod]
    have he : x/d%8%2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (show 2 ∣ 8 by decide)]
    have h8 := Nat.mod_lt (x/d) (by decide : 0 < 8)
    generalize x/d%8 = w at he h8 ⊢
    interval_cases w <;> first | contradiction | decide) k
  have h₁₃ := opposed_links U 13 7 (by decide) hp Q (by
    intro x hx
    have := ho x hx
    dsimp [Q]; rw [Nat.mul_div_assoc _ (hd x hx)]; omega) (by
    intro x hx
    have := ho x hx
    dsimp [Q]; rw [Nat.mul_div_assoc _ (hd x hx)]; omega) h
  omega

private lemma link_sum (U : Finset ℕ) (r : ℕ) (c : ℝ) :
    (∑ x ∈ U, ∑ y ∈ U, if y=r*x then c else 0) = c*(U.filter (fun x => r*x ∈ U)).card := by
  simp_rw [sum_ite_eq']
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

-- Improved bound on the second factorial moment of the odd subgroup.
set_option maxHeartbeats 1000000 in
private lemma odd_upper {N d : ℕ} (hN : 0 < N) (U : Finset ℕ)
    (hp : ∀ x ∈ U, 0 < x) (hd : ∀ x ∈ U, ∀ y ∈ U, x*y ∣ N)
    (hdx : ∀ x ∈ U, d ∣ x) (ho : ∀ x ∈ U, x/d%2 ≠ 0)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    10374 * (𝔼 j ∈ range (3*N), ((∑ x ∈ U, (H x j:ℝ))^2 - ∑ x ∈ U, (H x j:ℝ))) ≤
      ↑(1274*U.card*(U.card-1)+max (416*(U.card-1)) (528*(U.card-2))) := by
  rcases U.eq_empty_or_nonempty with h|h
  · subst U; simp 
  let w (x y : ℕ) := (if y=7*x then (208:ℝ) else 0) + (if y=13*x then 56 else 0)
  have wn (x y : ℕ) : 0 ≤ w x y := by dsimp [w]; split_ifs <;> norm_num
  have order (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) (hlt : x < y) :
      10374*(𝔼 j ∈ range (3*N), (H x j:ℝ)*H y j) ≤ 1274+w x y := by
    have ha := (odd_pair hN (hp x hx) hlt (hd x hx y hy) (hdx x hx) (hdx y hy)
      (ho x hx) (ho y hy) H hH _ rfl).2.2
    simpa only [add_assoc,w] using ha
  have cmp (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) :
      10374*(𝔼 j ∈ range (3*N), (H x j:ℝ)*H y j) ≤
        1274+(if y=x then 2184 else 0)+w x y+w y x := by
    rcases lt_trichotomy x y with hlt|rfl|hlt
    · rw [if_neg hlt.ne']
      linarith only [order x hx y hy hlt,wn y x]
    · have sq (j : ℕ) : (H x j:ℝ)*H x j = H x j := by rw [hH]; split <;> simp
      simp only [sq,mean_hit hN (hp x hx) (hd x hx x hx) H hH,↓reduceIte]
      linarith only [wn x x]
    · rw [if_neg hlt.ne]
      simp_rw [mul_comm (H x _:ℝ) (H y _:ℝ)]
      linarith only [order y hy x hx hlt,wn x y]
  have b := sum_le_sum (s:=U) fun x hx => sum_le_sum (cmp x hx)
  have hw : (∑ x ∈ U, ∑ y ∈ U, w x y) =
      208*(U.filter (fun x => 7*x ∈ U)).card + 56*(U.filter (fun x => 13*x ∈ U)).card := by
    simp only [w,sum_add_distrib,link_sum]
  have hw' : (∑ x ∈ U, ∑ y ∈ U, w y x) =
      208*(U.filter (fun x => 7*x ∈ U)).card + 56*(U.filter (fun x => 13*x ∈ U)).card := by rw [sum_comm,hw]
  have hdiag : (∑ x ∈ U, ∑ y ∈ U, if y=x then (2184:ℝ) else 0) = U.card*2184 := by
    rw [sum_congr rfl (g:=fun _ => (2184:ℝ)) (fun x hx => by simp [hx]),sum_const,nsmul_eq_mul]
  simp only [sum_add_distrib] at b
  rw [hdiag,hw,hw'] at b
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← expect_sum_comm,← sum_mul] at b
  have hm : (𝔼 j ∈ range (3*N), ∑ x ∈ U, (H x j:ℝ)) = U.card*(1/3:ℝ) := by
    rw [expect_sum_comm,sum_congr rfl (g:=fun _ => (1/3:ℝ))
      (fun x hx => mean_hit hN (hp x hx) (hd x hx x hx) H hH),sum_const,nsmul_eq_mul]
  have hl : (416:ℝ)*(U.filter (fun x => 7*x ∈ U)).card + 112*(U.filter (fun x => 13*x ∈ U)).card ≤
      ↑(max (416*(U.card-1)) (528*(U.card-2))) := by exact_mod_cast link_weights U d hp hdx ho
  rw [expect_sub_distrib,hm,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (card_pos.mpr h),Nat.cast_one]
  simp_rw [sq]
  norm_num only [Nat.cast_ofNat]
  linarith only [hl,b]

-- A row for each case at levels 3 to 13. The seven entries of each
-- coefficient vector correspond to the means of odd and even hits,
-- the upper bounds on both factorial moments, their lower bounds,
-- and the mixed moment bound. The last five coefficients are natural.
-- The second branch separates moving and stationary points mod 3.
-- All potential arrays use row-major order, indexed by the two counts.
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma frequency_table (k o : ℕ) (hk : 3 ≤ k) (hh : k ≤ 13) (ho : 1 ≤ o) (he : o ≤ k) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let gain (k x y : ℕ) : ℤ :=
      let j := if x ≠ 0 then x else if k%2=0 then
          (if y=4 then 1 else y) else (if y=3 then 2 else if y=4 then 4 else 1)
      1000 + (-1)^k*raw (x+y) j
    let pay (o e : ℕ) (q : (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) (x y : ℕ) : ℤ :=
      let U := 1274*o*(o-1)+max (416*(o-1)) (528*(o-2))
      let L : ℕ := 4*o^2+o%2-5*o
      let V := (e-1)*(3*e+1)
      let W : ℕ := if e=3 then 1 else 0
      let M := min (o*(15*e+7)) (e*(15*o+5))
      let m (a : ℕ) := (a:ℤ)^2-a
      q.1*(3*(x:ℤ)-o) + q.2.1*(3*(y:ℤ)-e) + q.2.2.1*(U-10374*m x) +
        q.2.2.2.1*(V-21*m y) + q.2.2.2.2.1*(45*m x-L) +
        q.2.2.2.2.2.1*(3*m y-W) + q.2.2.2.2.2.2*((M:ℤ)-120*x*y)
    let bonus (n a i j k : ℕ) : ℤ :=
      if 3 ≤ n ∧ 0 < a then
        (if i=0 ∨ j=0 ∨ k=0 then 1 else 0) -
          2*((if i=n then 1 else 0)+(if j=n then 1 else 0)+(if k=n then 1 else 0))
      else 0
    let step (o e : ℕ) (g h : ℕ → ℕ → ℤ) : Prop :=
      ∀ (i : Fin (o+1)) (j : Fin (o-i.val+1)) (v : Fin (e+1)) (w : Fin (e-v.val+1)),
        let c := o-i.val-j.val
        2*g c w.val-g i.val v.val-g j.val v.val ≤ h c w.val
    let e := k-o
    (∃ (s : ℕ) (q : (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) (g : ℕ → ℕ → ℤ),
      0 < s ∧ step o e g (fun x y => s*gain k x y-pay o e q x y)) ∨
    (∀ a b : ℕ, a ≤ o → b ≤ e → 0 < a+b →
      ∃ (s : ℕ) (q r t : (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) (D E : ℕ) (g h : ℕ → ℕ → ℤ),
        0 < s ∧ step o e g h ∧
        ∀ (u : Fin (o-a+1)) (v : Fin (e-b+1))
          (i : Fin (a+1)) (j : Fin (a-i.val+1)) (l : Fin (b+1)) (m : Fin (b-l.val+1)),
          let x := a-i.val-j.val
          let y := b-l.val-m.val
          let z := fun x y => s*gain k (x+u.val) (y+v.val)-h (x+u.val) (y+v.val)-
            pay o e q (x+u.val) (y+v.val)-pay a b r x y-pay (o-a) (e-b) t u.val v.val
          D*bonus o a (i.val+u.val) (j.val+u.val) (x+u.val)+
            E*bonus e b (l.val+v.val) (m.val+v.val) (y+v.val) ≤
              z i.val l.val + z j.val m.val + z x y) := by
  interval_cases k <;> interval_cases o
  · left; refine ⟨50,⟨0,4147,0,291,0,0,168⟩,
      fun x y => ([-37500,27333,0,37500,-27333,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨0,716105,203,0,0,0,0⟩,
      fun x y => ([-1443158,0,2971789,0,1443158,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨1000,⟨0,0,41,0,0,0,0⟩,
      fun x y => ([-923975,0,0,923975] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨1,⟨0,-5,0,0,0,85,0⟩,
      fun x y => ([1061,-320,275,-320,-786,595,0,0] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨10,⟨0,-426,0,0,161,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([942,0,-942,-2,939,1881,-947,-5,937] : List ℤ).getD (x*3+y) 0,
        fun x y => ([1899,15,-1869,-934,949,2833,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨0,0,0,91,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([3,3,3,2,2,2,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([537,-86,0,0,0,0,-537,86,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([1076,-170,0,87,87,0,-902,344,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,19⟩,⟨0,-131,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([2,2,2,2,2,2,2,2,2] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨3,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([2115,-3308,0,-2114,3308,0,-3308,-921,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([8459,-2386,4230,-4228,6617,1,0,4775,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([20,20,20,20,20,20,20,20,20] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨0,156,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([1328,-1442,0,-1003,1768,325,-1443,-564,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([4665,-877,2008,-2329,3212,327,0,1759,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨0,0,0,0,714,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([43950,-50,-50,-25,11850,11850,-44000,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([88000,0,0,-11800,11950,0,-87850,150,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨100,⟨0,0,0,0,389,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨-189,0,0,0,0,0,0⟩,0,0,
        fun x y => ([17,17,0,0,-17,-17,-33,-33] : List ℤ).getD (x*2+y) 0,
        fun x y => ([150,150,100,100,50,50,0,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5,⟨0,22,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,78,0,0⟩,0,0,
        fun x y => ([1462,-733,0,0,-1462,733,-736,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([4390,0,5,5,-2185,10,0,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨20,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,121⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([20,20,20,20,20,20,20,20] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨500,⟨0,0,14,0,0,0,0⟩,⟨0,0,21,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([83,83,0,0,-83,-83,-167,-167] : List ℤ).getD (x*2+y) 0,
        fun x y => ([750,750,500,500,250,250,0,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,664,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([71383,-78651,-19055,0,0,40540,-90438,43776] : List ℤ).getD (x*2+y) 0,
        fun x y => ([177691,-138196,50,38160,78701,28803,-23525,-55165] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨20,⟨0,0,0,0,77,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,18313,0,0,0,0,0⟩,0,0,
        fun x y => ([31994,-127,0,0,31994,127,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([64119,-32242,5,5,64119,-31735,259,-63982] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10,⟨0,0,0,0,39,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([4127,-4127,0,0,-4127,4127,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([12392,-4117,10,10,-4117,4137,8265,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
  · left; refine ⟨5,⟨-2163,0,0,0,87,0,0⟩,
      fun x y => ([6335,0,3339,0,-1763] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20,⟨16219,2601,0,0,0,0,155⟩,
      fun x y => ([-6890,15185,2838,0,-6817,6890,-15185,-2838,0,6817] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨1000,⟨247583,127386,101,1127,0,0,0⟩,
      fun x y => ([-518000,455132,0,-90763,927750,-45382,226382,-45382,427237,0,-90763,0] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨2,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([2,2,2,2,2,2,2,2,2,2,2,2] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,59,1142059,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-1675531,5000,-1675531,1685531,164895,1365741,-159895,-1840425,0,0,-1680531,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([-1665531,1695531,-1665531,5216487,2175215,4576907,0,-3680851,0,3361061,0,3361061] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,789512⟩,⟨0,0,153,0,0,0,22644⟩,0,0,
        fun x y => ([-4029466,2366786,4733572,6396252,0,-2366786,4029466,-2366786,0,1662680,-4039466,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([-5672146,7120358,11853930,17546076,20000,-4713572,5712146,-7080358,0,11404292,0,8078932] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨5420,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,408⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-43,3,8783,2,-44,-8824,-46,1,8781,0,-47,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([7,100,17660,17703,50,-17510,0,93,17653,137,43,137] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨1000,⟨0,0,0,0,0,0,0⟩,⟨0,0,213,0,0,0,0⟩,⟨-84048,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-500,69762,0,141357,71095,-667,-833,-71095,667,1500,-1000,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([0,140524,0,285048,144524,1000,0,-282048,0,5000,0,2000] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨112437,0,0,0,0,0,0⟩,⟨0,0,221,0,0,0,7383⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-222517,447033,0,669550,0,447033,222517,-22500,0,1114584,-223517,-22500] : List ℤ).getD (x*3+y) 0,
        fun x y => ([-420533,918567,-890067,1341100,2000,896067,0,-490033,0,2676201,0,402033] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨100,⟨22280,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-21947,11073,0,42167,-10973,42147,0,0,-53120,10973,-21997,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([-32820,33220,11073,137553,100,106340,0,0,-126360,65940,0,43993] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,297,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,4148712,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,0,771,0,0,0,0⟩,⟨0,0,0,0,0,0,52698⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-2854423,6026731,0,4969295,-3911859,0,-4969295,3911859,0,2854423,-6026731,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([-5688846,12073462,20000,17782308,20000,7843718,-9918590,5728846,0,11437692,-6324617,5728846] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,0,91,0,0,0,1549⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-1481560,914397,569663,2395957,0,-2500,1481560,-914397,0,567163,-1484060,-1484060] : List ℤ).getD (x*3+y) 0,
        fun x y => ([-2043723,2748191,2058723,4801914,5000,0,2400957,-2738191,0,4102446,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨2,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([2,2,2,2,2,2,2,2,2,2] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,991205⟩,⟨0,0,141,0,0,0,0⟩,0,0,
        fun x y => ([-10000,908647,913647,-5000,0,0,-913647,5000,10000,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([0,1837293,2770940,933647,30000,30000,-2710940,0,60000,40000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,-775167,0,0,0,0,0⟩,⟨0,0,1196,0,0,0,0⟩,⟨0,0,0,0,0,0,4500⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([5000,5000,5000,5000,5000,5000,5000,5000,5000,5000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨1323447,0,0,0,0,0,0⟩,⟨0,0,891,0,0,0,58866⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,303208,1023078,0,0,0,1023078,0,0,-5000] : List ℤ).getD (x*2+y) 0,
        fun x y => ([10000,616417,2056156,-1013078,10000,10000,1752948,-1013078,10000,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨353333,0,0,0,0,0,0⟩,⟨0,0,403,0,0,0,0⟩,⟨0,-273247,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([10000,10000,10000,10000,10000,10000,10000,10000,10000,10000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨3873211,0,0,0,0,0,0⟩,⟨0,0,353,0,0,0,133775⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,4504067,0,0,0,4504067,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([20000,20000,9028135,-4484067,20000,20000,9028135,-4484067,20000,20000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,0,174,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,550639,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,2011001,0,0,0,2011001,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([5000,5000,4027002,-2006001,5000,5000,4027002,0,5000,5000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,179,0,0,0,124874⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,2328969,2328969,0,0,0,-2328969,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([10000,4667938,6996908,2338969,10000,10000,-6976908,0,10000,10000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
  · left; refine ⟨20000,⟨1737019,0,257,0,0,0,0⟩,
      fun x y => ([-14151760,0,-996936,996936,0,14151760] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2,⟨0,85,0,0,0,0,0⟩,
      fun x y => ([1611,-1008,0,0,508,0,-1796,823,0,0,-693,0] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨2,⟨241,138,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([3,-4,-4,3,0,-1,4,4,-1,0,-5,2,2,-5,-411] : List ℤ).getD (x*5+y) 0,
        fun x y => ([419,-4,-4,10,4,0,10,10,0,0,0,14,14,0,-826] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨3,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,214,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨1751667,0,87,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,2133750,0,0,0,0,0⟩,0,378906,
        fun x y => ([2322031,-2317031,2322031,2322031,0,0,4639063,0,0,2322031,-2322031,2317031,-2322031,-2322031,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([4654063,-4624063,4654063,4654063,10000,-2312031,6966094,0,-2312031,2332031,0,9278125,0,0,-3720312] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨20,⟨2106,0,0,0,109,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,17649,
        fun x y => ([20,-10,0,0,7231,0,10,0,0,-7231,-20,10,0,0,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([14522,0,20,20,14482,20,40,20,20,-14462,0,60,40,40,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨3,⟨0,208,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨49,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,16⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨100,⟨0,25644,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨1965,0,0,927,0,0,9⟩,0,0,
        fun x y => ([50,-40260,50,50,0,0,40310,0,0,50,-50,40260,-50,-50,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([200,-80421,200,200,100,50,80671,50,50,150,80521,161141,80521,80521,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨100,⟨0,17110,0,0,0,0,0⟩,⟨0,0,0,1738,0,0,251⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([2349,-48530,50,0,0,-2349,48530,-50,0,0,-7048,43831,-4749,-4699,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([9498,-92261,4899,4799,4799,-4599,97160,0,100,100,83064,184822,87662,87762,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨80,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([757,-780,314,-885,0,-442,1094,0,1200,314,-886,-106,-780,0,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([2401,-672,1516,-883,887,-1198,1876,-312,2086,316,0,1561,0,1561,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨20,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([20,20,20,20,20,20,20,20,20,20,20,20,20,20,20] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨500,⟨0,143889,3,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,5177,0,0,0⟩,0,0,
        fun x y => ([120504,-151642,89116,0,0,-31388,240759,0,89116,89116,0,88866,-151892,-62776,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([304284,-240009,241509,63276,63276,-151392,392901,0,89616,89616,303784,481517,0,178233,-8767] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨0,0,107,0,0,0,0⟩,⟨0,0,0,12470,0,0,0⟩,⟨0,287722,0,0,0,0,0⟩,0,0,
        fun x y => ([213132,-740636,0,315371,0,-213132,740636,0,-1000,0,-639397,314371,-426265,-741636,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([854530,-1053007,428265,1059007,428265,-424265,1483272,2000,0,2000,204477,2112013,630742,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨0,0,75,0,0,0,0⟩,⟨0,0,0,22701,0,0,0⟩,⟨0,400303,0,0,0,0,0⟩,0,0,
        fun x y => ([484091,-966182,-77636,1000,1000,-483091,967182,78636,0,0,-967182,0,-888545,-967182,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([1936364,-964182,812909,970182,970182,-965182,1935364,158273,1000,1000,0,1934364,157273,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨0,0,0,142,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([7833,-8930,6711,7833,0,-1122,15640,0,-1122,6711,-8955,6686,-8955,-8955,0] : List ℤ).getD (x*5+y) 0,
        fun x y => ([17959,-15565,15715,17959,2294,-8905,24620,0,-8905,6761,0,31280,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
      decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨1,⟨0,43,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨96,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨10,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,541,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,1832,
        fun x y => ([2,2,2,2,0,0,0,0,-2,-2,-2,0,-3,-3,-3,-3] : List ℤ).getD (x*4+y) 0,
        fun x y => ([15,15,15,15,10,10,10,10,5,5,5,8,0,0,0,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨50000,⟨18842459,0,1081,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,62275000,
        fun x y => ([1373811,-1348811,43321434,0,0,0,0,0,0,1348811,0,0,-1373811,1348811,-43321434,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([2797623,-2647623,86692868,50000,50000,50000,50000,50000,1398811,4096434,1398811,0,0,5445245,-83895245,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨43,96,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,16⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨382497,512889,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,11,0,0,0,0⟩,0,0,
        fun x y => ([285941,-567882,0,0,-283941,569882,265000,-283941,283941,0,-265000,-567882,-285941,567882,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([1425706,-1133765,2000,2000,2000,1709647,1099882,2000,853824,0,-530000,-1135765,565882,2273529,1137765,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨200,⟨0,0,0,3785,0,0,0⟩,⟨0,0,0,0,0,0,533⟩,⟨49611,0,0,0,0,0,0⟩,0,0,
        fun x y => ([100,0,0,34010,0,0,0,0,0,0,0,-34010,-100,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([34410,200,200,68220,200,200,200,200,200,200,200,-67920,0,200,200,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨500,⟨0,0,14,0,0,0,0⟩,⟨0,0,21,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([500,500,500,500,500,500,500,500,500,500,500,500,500,500,500,500] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨1255039,4413695,0,0,0,0,0⟩,⟨0,0,291,0,0,0,0⟩,⟨0,0,0,256537,0,0,0⟩,0,0,
        fun x y => ([2085039,-3963450,4002946,515155,-159922,3973450,-159922,-159922,0,3643605,0,-835000,-2244961,3803527,-4162868,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([5175000,-7756977,8175814,1200233,10000,8276744,10000,10000,0,7287209,0,-3585116,3446977,15543953,-388837,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨5,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,89,0,0,0⟩,⟨789,1039,0,0,0,0,0⟩,0,0,
        fun x y => ([8493,-1744,1838,-12,0,1282,0,0,-18,1744,-233,12,-1747,1726,-5092,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([20245,-230,3700,0,5,2570,5,5,430,3955,0,-8465,0,6945,-6690,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨1,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨226,0,0,0,0,0,0⟩,0,0,
        fun x y => ([1433,-136,137,-410,0,0,0,274,0,136,0,410,-960,136,-137,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([3277,-272,274,-820,1,1,1,549,137,410,137,-611,-1098,546,0,-2317] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨0,21380,0,704,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,49622,0,
        fun x y => ([44769,0,0,0,0,50,0,0,44769,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([89589,50,50,-44719,50,150,50,50,89589,50,0,-44719,50,50,50,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,1018056,177,0,0,0,0⟩,⟨0,0,0,0,0,0,10819⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,-2500,604321,0,0,0,0,0,0,2500,0,0,0,2500,-604321,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([5000,0,1213641,5000,5000,5000,5000,5000,7500,12500,7500,5000,10000,15000,-1198641,5000] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨5,⟨0,998,0,0,0,0,0⟩,⟨0,0,0,84,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,2092,0,
        fun x y => ([2239,-1098,1066,0,-549,1616,-549,0,1762,0,515,0,-1027,2311,-1101,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([4517,-2157,926,0,5,4335,5,1103,3528,-512,517,-1685,149,6824,0,-2594] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨0,0,0,479,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,36000,3025,
        fun x y => ([10106,-9883,19142,0,0,19989,19136,0,-6,9883,-19142,0,-9889,9877,-9889,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([20231,-19747,38303,19,12,39991,38284,12,0,9672,-48378,0,0,39531,0,0] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨3,⟨0,49,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨208,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨0,0,0,91,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([3,3,3,2,2,2,2,2,2,1,1,1,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨5,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨341,610,0,0,0,0,0⟩,0,0,
        fun x y => ([528,-8,0,-2,-2,0,2,2,0,8,8,0,-10,12,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([1060,-15,0,0,0,5,15,15,10,30,30,-520,0,45,-1050] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨0,-131,0,0,0,0,0⟩,⟨0,0,0,0,0,0,19⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨5842227,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,357,0,0,0,0⟩,0,0,
        fun x y => ([5345982,-5325982,-2578978,-5325982,5345982,3339018,592014,-2662991,-8072986,0,592014,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([26857935,-5305982,188027,-5897996,15445930,11432004,11855992,5345982,-5474008,0,1184029,0,10671963,10671963,-6584008] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20,⟨0,0,0,0,0,0,0⟩,⟨0,0,3,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([8,8,8,4,4,4,0,0,0,-4,-4,-4,-2,-2,-2] : List ℤ).getD (x*3+y) 0,
        fun x y => ([36,36,36,24,24,24,12,12,12,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,0,0,0,0,0,0⟩,⟨0,0,254,0,0,0,0⟩,⟨6933333,4970667,737,0,0,0,0⟩,0,0,
        fun x y => ([3096000,0,0,-3096000,0,3106000,3096000,0,-3106000,3096000,0,0,-10000,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([12424000,20000,20000,-6172000,20000,6232000,12404000,6212000,0,6212000,20000,20000,0,20000,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨500,⟨109471,0,0,15176,0,0,0⟩,⟨0,0,16,0,0,0,765⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([250,-125,153929,-125,-125,625,375,375,-375,0,375,-153679,-375,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([154054,375,308483,0,0,1500,1500,1500,0,750,1500,-306983,0,750,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨1000,⟨170647,179751,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([376759,-1000,136420,-240339,137420,0,239339,-500,-1000,239339,0,-137420,-1500,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([891939,0,274840,-478678,276840,2000,960356,480678,479678,343258,-135420,-410261,0,3000,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨1125416,1125416,0,0,0,0,0⟩,⟨0,0,198,0,0,0,14440⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨991927,0,0,106856,0,0,0⟩,⟨0,0,137,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([434843,-644764,1046477,-429843,649764,0,864685,-214921,434843,0,1079607,-611635,-647264,214921,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([1486320,-854685,2527797,-1289528,869685,-429843,2594056,434843,1734371,0,2159213,-1223269,0,1724371,-864685] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,4214873,369,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,12794162,0,
        fun x y => ([10000,0,0,0,0,0,0,0,0,0,0,0,-10000,0,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([40000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,10000,0,20000,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨0,0,55,0,0,0,0⟩,⟨0,0,0,0,0,0,34⟩,⟨0,569414,0,0,0,0,0⟩,0,0,
        fun x y => ([61941,-239764,61941,-179823,121882,2000,181823,-119882,0,-59941,241764,-59941,0,0,-301704] : List ℤ).getD (x*3+y) 0,
        fun x y => ([365645,-237764,365645,-359645,243764,4000,725291,121882,361645,0,603409,0,481527,481527,-725291] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,0,2,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([355199,-2500,0,-355199,2500,705397,350199,0,-710397,355199,-2500,-2500,-102103,2500,0] : List ℤ).getD (x*3+y) 0,
        fun x y => ([2136192,0,5000,-700397,15000,1420794,1415794,715397,-705397,715397,0,0,-194206,15000,0] : List ℤ).getD (x*3+y) 0,?_⟩
      decide +kernel
  · left; refine ⟨20000,⟨0,10037531,7,0,0,0,0⟩,
      fun x y => ([31322456,-17185049,-10170039,0,5912534,0,0,-1536296,16082573,7015010,-5403207,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨0,0,401,0,0,0,0⟩,
      fun x y => ([0,-18270355,-350951,0,17919404,0,0] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20,⟨11913,2121,0,0,0,0,131⟩,
      fun x y => ([-9044,13748,2119,0,-6102,0,-3586,9044,-13748,-2119,0,6102,0,3586] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨823767,537268,406,7787,0,0,0⟩,
      fun x y => ([-2626430,47500,0,0,-951430,0,2483608,-190322,0,-190322,761108,0,2245786,0,0,0,570786,0] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨1003715,271667,148,0,0,0,0⟩,
      fun x y => ([-2372119,832881,0,0,-84619,1904025,-282500,0,0,0,1527881,197881,-84619,0,0,2287500,-917500,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨1,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,6109032,367,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨5864427,0,0,0,0,0,83133⟩,0,0,
        fun x y => ([-202783,30000,10000,10000,212783,10000,0,0,222783,-10000,-10000,0,104252,-30000,-5000,-5000,182783,-50000,-30000,-30000] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-365566,100000,60000,60000,544098,138531,118531,118531,465566,0,-20000,0,218504,-50000,0,0,791133,325566,365566,365566] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨3,⟨0,0,0,35,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,3952,
        fun x y => ([-57,53,53,-778,109,-2,-1,0,55,-56,-56,775,0,-110,0,24,167,-59,0,666] : List ℤ).getD (x*4+y) 0,
        fun x y => ([0,221,221,-1663,975,57,58,60,115,-106,-106,1557,781,-270,0,0,1893,0,118,1451] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,6685⟩,⟨92578,280381,7,0,0,0,0⟩,0,0,
        fun x y => ([-691029,400,400,0,691429,0,0,0,691029,-400,-400,0,690629,-800,-800,-400,690229,-1200,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-1379257,3600,3600,2800,1385257,2400,2400,2400,1384057,1200,1200,2000,1383257,0,0,800,2764515,1381657,1384057,1384057] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨50000,⟨10776983,8160316,0,0,0,0,0⟩,⟨0,0,0,417007,0,0,205908⟩,⟨0,0,1273,0,0,0,145010⟩,0,0,
        fun x y => ([-25000,50000,0,0,25000,25000,0,0,75000,0,0,0,50000,-25000,0,0,25000,-50000,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([0,150000,50000,50000,100000,100000,25000,25000,200000,50000,0,0,150000,0,50000,50000,150000,0,100000,100000] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨100000,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,526708⟩,⟨16530991,0,1301,0,0,0,0⟩,0,0,
        fun x y => ([-3974172,5761258,-3466225,0,10806622,1887086,10298675,-100000,7748344,-1987086,7240397,0,3874172,-5861258,3366225,0,0,-4024172,-507947,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-3874172,15596689,-2858278,4074172,21813245,3974172,20797351,0,15796689,-7648344,10806622,0,7948344,-18454967,0,0,8048344,0,7032450,8048344] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨1179697,1199192,0,0,0,0,0⟩,⟨0,0,314,0,0,0,0⟩,⟨0,0,105,0,0,0,0⟩,0,0,
        fun x y => ([-1061364,1636591,10000,0,1071364,1211136,0,0,1061364,-5000,-5000,0,1476818,-1221136,0,0,1071364,-1066364,-20000,-10000] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-2102727,3293182,40000,0,2157727,2437273,-405455,-405455,2132727,0,0,10000,2963636,-2442273,0,0,4275455,0,2092727,2112727] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,1320741,0,0,0,0,0⟩,⟨0,0,1367,0,0,0,0⟩,⟨352148,0,121,0,0,0,0⟩,0,0,
        fun x y => ([-6934333,4000,4000,0,6938333,0,0,0,6934333,-4000,-4000,0,6930333,-8000,-8000,-4000,6926333,-12000,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-13840667,36000,36000,28000,13900667,24000,24000,24000,13888667,12000,12000,20000,13880667,0,0,8000,27741333,13864667,13888667,13888667] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,0,0,0,0,0⟩,⟨0,0,340,0,0,0,13652⟩,⟨1448748,1103928,237,0,0,0,6825⟩,0,0,
        fun x y => ([-2689068,129303,852674,0,2181855,0,723371,0,2689068,-129303,-852674,0,5339765,-258606,-258606,0,983720,-1834652,0,-1705348] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-3662787,1973955,3420697,1715348,4503014,139303,1586045,-2640697,5388136,-248606,-1695348,10000,11196742,0,0,517213,7355575,1718833,5388136,1977439] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,0,0,0,0,0,0⟩,⟨0,0,697,0,0,0,30787⟩,⟨2547141,0,453,0,0,0,0⟩,0,0,
        fun x y => ([-128871,376612,-128871,0,128871,128871,128871,0,386612,-118871,386612,0,138871,-366612,138871,0,0,-138871,-108871,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([0,1010966,0,148871,277741,267741,267741,10000,793224,-475483,535483,-237741,297741,-713224,297741,20000,277741,0,60000,277741] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨64148,39852,0,0,0,0,0⟩,⟨0,0,67,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨0,190377,0,0,0,0,0⟩,⟨0,0,31,0,0,0,8788⟩,⟨106416,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-317848,2348,2348,-2348,320196,0,0,0,317848,-2348,-2348,2348,315500,-4696,0,0,315152,-7044,-7044,-2348] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-629000,11392,11392,0,644740,4348,4348,4348,637696,-2696,-2696,6696,635348,-9740,0,0,1268000,623608,623608,633000] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨1773963,0,0,0,0,0,0⟩,⟨0,0,137,0,0,0,619⟩,⟨0,1841506,0,0,0,0,44835⟩,0,0,
        fun x y => ([-681083,10000,10000,0,681083,5000,5000,0,691083,0,0,0,686083,-5000,-5000,0,681083,-10000,-10000,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-1352165,30000,30000,10000,1372165,15000,15000,5000,1392165,0,0,0,1382165,0,0,10000,2734331,1352165,1352165,1372165] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨1000,⟨107842,0,0,0,0,0,0⟩,⟨0,0,15,0,0,0,539⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-254057,22716,45557,0,254057,0,45057,0,254057,-500,-45557,0,253557,-23216,0,-500,162943,-113830,-136671,-91114] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-416000,137546,183228,92114,509614,1500,91614,1500,509114,0,-90114,1000,508114,-45432,1000,0,835000,281454,235772,326886] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,0,597,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,1103405,0,0,0,0,0⟩,4130432,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨2000,⟨0,179659,29,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,427,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000,2000] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,555455,98,0,0,0,0⟩,⟨0,0,0,45736,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-1922909,85045,85045,0,1587727,0,0,0,1922909,-85045,-85045,0,1837864,-170091,-170091,-85045,1752818,0,-255136,0] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-3670727,345182,345182,175091,3265500,90045,90045,90045,3850818,-165091,-165091,5000,4015909,0,0,170091,7356455,3850818,3340545,3850818] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
    · refine ⟨50,⟨0,0,1,0,0,0,20⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([-6004,15110,15110,-1451,6054,6054,6054,1501,18112,-3002,-3002,4453,9056,-5376,0,0,0,-6029,-6029,-4553] : List ℤ).getD (x*4+y) 0,
        fun x y => ([-5954,36275,36275,3152,13609,9106,9106,0,33272,-18062,-18062,-2147,18112,-10752,0,0,12058,0,0,2952] : List ℤ).getD (x*4+y) 0,?_⟩
      decide +kernel
  · left; refine ⟨10000,⟨804821,786820,91,0,0,0,0⟩,
      fun x y => ([-7594464,1104844,-1189925,6404539,-2294770,0,2137356,-887874,-1818105,4411820,-2421129,0,2129775,0,0,4285461,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · right
    intro a b ha hb hp
    interval_cases a <;> interval_cases b
    · omega
    · refine ⟨3,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨2,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([2,2,2,2,2,2,2,2,2,2,2,2,2,2] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,39275⟩,⟨883695,0,23,0,0,0,0⟩,0,0,
        fun x y => ([-2500,0,1016740,-2500,1019240,0,0,0,-1019240,0,0,2500,2500,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([0,5000,2040980,2500,3065220,1026740,7500,7500,-2028480,0,7500,0,15000,10000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,0,0,0,0,0,0⟩,⟨0,0,517,0,0,0,0⟩,⟨1113610,0,114,0,0,0,12623⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000,5000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,0,0,0,0,0⟩,⟨0,0,969,0,0,0,0⟩,⟨2599147,0,327,0,0,0,0⟩,0,0,
        fun x y => ([0,4000,5000,1000,2000,-2000,7000,-1000,-4000,0,1000,0,0,-5000] : List ℤ).getD (x*2+y) 0,
        fun x y => ([12000,20000,23000,11000,18000,10000,25000,1000,0,8000,7000,5000,10000,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨50000,⟨1125015,-5725044,0,0,0,0,0⟩,⟨0,0,2646,0,0,0,0⟩,⟨0,0,588,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([50000,50000,50000,50000,50000,50000,50000,50000,50000,50000,50000,50000,50000,50000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,0,0,0,0,0⟩,⟨0,0,270,0,0,0,50747⟩,⟨1082627,0,79,0,0,0,0⟩,0,0,
        fun x y => ([0,0,275611,0,0,0,275611,0,0,0,275611,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([10000,10000,561222,-265611,10000,10000,561222,-265611,10000,10000,561222,0,10000,10000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨251667,47306,0,0,0,0,0⟩,⟨0,0,174,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,1772002,0,0,0,1772002,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([5000,5000,3549004,5000,5000,5000,3549004,-1767002,5000,5000,5000,0,5000,5000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨1181425,0,0,0,0,0,0⟩,⟨0,0,145,0,0,0,0⟩,⟨0,0,196,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨200,⟨0,0,0,0,0,0,0⟩,⟨0,0,3,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([200,200,200,200,200,200,200,200,200,200,200,200,200,200] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨10000,⟨0,0,0,0,0,0,0⟩,⟨0,0,133,0,0,0,0⟩,⟨1491253,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,0,1638722,0,0,0,1638722,0,0,0,1638722,0,0,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([10000,10000,3287444,-1628722,10000,10000,3287444,-1628722,10000,10000,3287444,0,10000,10000] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨20000,⟨0,6500986,113,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([1667,4031541,10098484,0,-1667,-4031541,10095150,-3333,-5000,4024875,10091817,0,-8333,0] : List ℤ).getD (x*2+y) 0,
        fun x y => ([30000,8089749,24251842,-10073484,8079749,-8039749,24241842,-10083484,10000,8069749,16172093,0,0,16667] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
    · refine ⟨5000,⟨0,0,107,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,
        fun x y => ([0,1390321,208,321162,417,-1389904,0,0,-417,1389904,-208,0,0,-625] : List ℤ).getD (x*2+y) 0,
        fun x y => ([1250,2781892,1391571,643783,2781892,-2778142,1069992,1250,0,2780642,625,1042,1250,0] : List ℤ).getD (x*2+y) 0,?_⟩
      decide +kernel
  · left; refine ⟨2000,⟨221868,0,15,0,0,0,0⟩,
      fun x y => ([-1145260,0,0,366086,-366086,0,0,1145260] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨3,⟨-863,122,0,0,0,0,0⟩,
      fun x y => ([1898,-1688,0,0,210,0,0,0,-1898,1688,0,0,-210,0,0,0] : List ℤ).getD (x*8+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨500,⟨0,63540,14,1006,0,0,0⟩,
      fun x y => ([128144,-351598,0,-102837,0,-117822,0,-128144,351598,0,102837,0,117822,0,0,95309,0,-153451,-77881,-99936,0] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨1225371,8278409,513,266035,0,0,0⟩,
      fun x y => ([595230,-12238028,3651101,-3316942,0,0,-2587386,10245871,-1315871,0,-2587386,0,3182616,7063255,1911101,-1857831,0,0,0,12833257,-3055871,0,0,0] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨624751,753616,97,22117,0,0,0⟩,
      fun x y => ([0,-4219678,0,-1327178,0,-2302500,642119,0,1337924,0,1530585,0,0,-2109839,-771915,0,3447763,-318212,555263,0,0,0,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨3455623,5620404,209,119062,0,0,0⟩,
      fun x y => ([5760471,-9655286,0,-3975589,-8523030,6892727,0,-870000,9382357,0,4229832,-6376431,498047,5347138,-12752862,-11882862,0,1630303,0,-3880000,0,1132256,-5248047,0] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨9181579,851974,541,0,0,0,0⟩,
      fun x y => ([1588925,-67670395,0,-69259320,0,0,0,0,0,-16476042,0,-13481963,23399890,-43778070,-23556031,1588925,21810965,0,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200000,⟨5165997,79716526,985,0,0,0,0⟩,
      fun x y => ([0,-194955930,-155125211,0,16341419,0,-42966421,0,31831359,-66965998,0,-76574789,143990149,39830719,0,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨4976618,0,1093,0,0,0,0⟩,
      fun x y => ([0,-78312858,0,-15464333,15464333,0,78312858,0,0] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨500,⟨0,71063,0,691,0,0,428⟩,
      fun x y => ([-178677,0,0,8496,-126211,2931,0,0,0,178677,0,0,-8496,126211,-2931,0,0,0] : List ℤ).getD (x*9+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨466488,163318,145,1509,0,0,0⟩,
      fun x y => ([-777259,0,0,0,0,0,0,0,829759,0,0,0,0,0,0,0,777259,0,0,0,0,0,0,0] : List ℤ).getD (x*8+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨10000,⟨1437894,531000,269,786,0,0,0⟩,
      fun x y => ([-4931606,545000,0,0,-183606,0,0,1908359,0,0,0,0,0,0,3171500,0,0,0,0,0,0,4931606,-545000,0,0,183606,0,0] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨3690616,2781177,327,38868,0,0,0⟩,
      fun x y => ([-5361594,0,740672,0,-1481344,0,2875801,0,0,0,0,0,5361594,0,-740672,0,0,0,1968566,-35125,0,0,0,0,3880250,0,0,0,0,0] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨8022987,3658333,521,0,0,0,0⟩,
      fun x y => ([-17225000,0,0,0,0,2851881,0,0,0,0,15396147,2408647,-1828853,0,0,11840734,-2408647,1828853,0,0,-931040,0,0,0,0,17225000,0,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200000,⟨20194465,20299136,1193,0,0,0,0⟩,
      fun x y => ([-95636676,0,0,-1082789,0,5845773,29965433,-11151636,42320983,-25027722,-49147382,0,76454727,-12513861,0,0,0,0,24119660,0,44454656,0,0,0,70608955,0,0,-16237158] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨3379774,1569668,115,0,0,0,0⟩,
      fun x y => ([-5767987,2440780,0,0,-2470693,0,1754537,-2835232,-1876323,3078794,-7746705,0,-4955117,5870382,0,812870,958908,0,0,594370,0,3891664,0,-817339] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨7802234,20451234,279,0,0,0,0⟩,
      fun x y => ([-12965461,0,22287212,-4862048,9429606,-9724096,26934500,-14586144,-6482731,-4209581,28769942,1620683,15912336,-3241365,13317230,0,0,-226851] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨3454808,0,87,0,0,0,0⟩,
      fun x y => ([-6752982,0,0,0,-6516933,236049,0,0,0,472097] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨3,⟨-794,122,0,0,0,0,0⟩,
      fun x y => ([1688,-1531,0,0,0,0,0,0,157,0,-1688,1531,0,0,0,0,0,0,-157,0] : List ℤ).getD (x*10+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨10000,⟨0,1551928,211,16974,0,0,0⟩,
      fun x y => ([595062,-3518017,0,0,0,-1190124,0,0,0,-595062,3518017,0,0,0,1190124,0,0,0,0,2327893,0,0,0,0,-545661,-734876,0] : List ℤ).getD (x*9+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨10000,⟨0,2550721,39,47832,0,0,0⟩,
      fun x y => ([0,-3918919,1118505,-1037649,0,-191829,0,0,-1053968,550829,435144,0,-1655198,0,0,0,1489113,1810982,0,-1070288,267063,0,0,0,435144,4354063,-683360,-350486,-1388135,-1196306,0,0] : List ℤ).getD (x*8+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨8423706,15103111,1011,255548,0,0,0⟩,
      fun x y => ([0,-46729398,0,-739214,0,-2933010,0,-21395834,0,0,14944849,0,3438645,0,20656620,3937729,0,-15684064,-739214,-4177860,0,0,45990183,0,0,0,2193796,0,0,15361270,0,0,-1153697,-2342343,0] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨781474,2670615,91,43402,0,0,0⟩,
      fun x y => ([0,-9019996,0,0,0,0,-6837487,2182509,0,0,-1242487,0,589151,0,455313,-1661661,59916,0,3514165,2771661,-2476232,-359258,-2080835,-2440964,4816568,5696674,0,0,0,0,0,6999077,0,0,0,0] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨156794,100214,9,0,0,0,0⟩,
      fun x y => ([0,-921385,0,0,0,-850633,70752,0,0,136714,0,0,0,-324852,0,0,0,-83877,115925,0,641706,-279679,0,-195321,-345641,330461,712458,0,0,0,0,401213,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨5587953,7613099,216,125744,0,0,0⟩,
      fun x y => ([0,-16790928,0,0,-17759163,0,0,0,2761163,0,826413,-10731390,968235,1792928,-8011905,-3400303,0,0,0,-5292421,1735353,0,-8838319,-14976717,9747258,767118,0,-3281818,0,8779023,0,0] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200000,⟨31353667,18592844,913,0,0,0,0⟩,
      fun x y => ([0,-35982290,0,-47551163,0,12727370,0,0,0,0,0,-20837567,0,-11568873,0,0,0,-10108736,26713596,-5675671,-33564938,11568873,15144722,0,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨2984442,3048878,73,0,0,0,0⟩,
      fun x y => ([0,-3113315,-4573317,0,0,0,0,0,2108530,-1556657,0,0,0,-895695,1460003,-3113315,4573317,0,0,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨5740013,0,224,0,0,0,0⟩,
      fun x y => ([0,-18225736,0,0,0,0,0,0,18225736,0,0] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200,⟨0,21300,0,154,0,0,137⟩,
      fun x y => ([-75776,0,0,0,-27504,0,0,0,1151,0,0,75776,0,0,0,27504,0,0,0,-1151,0,0] : List ℤ).getD (x*11+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨760859,410542,246,3911,0,0,0⟩,
      fun x y => ([-1947000,0,0,0,0,0,0,0,0,0,877578,0,0,0,0,0,0,0,0,0,1947000,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*10+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨151902,287381,81,1956,0,0,0⟩,
      fun x y => ([-2887719,272500,0,0,-448076,0,0,0,0,0,0,0,0,0,0,0,0,0,1216007,0,0,0,0,0,0,0,0,2887719,-272500,0,0,448076,0,0,0,0] : List ℤ).getD (x*9+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨10000,⟨1442262,1265069,121,15767,0,0,0⟩,
      fun x y => ([-2231190,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,681309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2231190,0,0,0,0,0,0,0] : List ℤ).getD (x*8+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨10000,⟨995944,715976,73,5190,0,0,0⟩,
      fun x y => ([-4193072,0,0,0,0,0,344048,0,0,0,0,0,0,0,1449759,360024,-184976,0,0,0,0,1479197,-545000,0,0,0,0,0,0,0,0,0,0,0,0,4008096,0,0,0,0,0,-529024] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨9614687,9669783,517,123207,0,0,0⟩,
      fun x y => ([-36940642,0,0,0,-1085318,0,0,0,0,0,0,0,4064461,0,-9322013,0,0,0,27618630,-542659,0,0,0,0,0,0,8236695,0,0,0,0,0,0,0,0,0,35855325,0,0,0,0,-1085318] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨177565,291180,7,6461,0,0,0⟩,
      fun x y => ([-634000,0,0,0,0,0,0,0,0,0,0,0,-63613,0,0,0,-310686,0,0,0,0,280956,0,0,0,323314,0,33883,0,0,0,0,0,0,0,604271,0,0,0,-29729] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨3858700,9415175,124,268507,0,0,2955⟩,
      fun x y => ([-16550217,0,0,0,0,0,0,0,0,0,-3922738,0,0,-3641143,281595,0,-733861,0,0,-733861,12909074,2173422,0,-488663,9267930,0,2455017,0,0,0,0,0,15082496,0,0,-1427238] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨8799679,-111962,219,0,0,0,0⟩,
      fun x y => ([-11307900,0,0,5653950,0,0,0,0,0,0,-5653950,0,-11307900,0,0,5653950,-1538351,-245408,0,0,0,0,0,0,0,0,0,5653950,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨7356123,3989397,153,0,0,0,0⟩,
      fun x y => ([-9600254,0,0,0,0,0,2128733,-3283206,-6566413,0,0,0,3033841,-1825254,5162574,0,0,0,0,0,6067682,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨8330897,0,174,0,0,0,0⟩,
      fun x y => ([-8574613,0,0,0,-8574613,0,0,0,0,0,0,0] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5,⟨-1339,166,0,0,0,0,0⟩,
      fun x y => ([2757,-2508,0,0,0,0,0,0,0,0,249,0,-2757,2508,0,0,0,0,0,0,0,0,-249,0] : List ℤ).getD (x*12+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨1000,⟨0,134976,19,1109,0,0,0⟩,
      fun x y => ([8083,-218630,0,0,0,0,0,0,0,0,0,-8083,218630,0,0,0,0,0,0,0,0,0,0,202464,0,0,0,0,0,0,0,-16166,0] : List ℤ).getD (x*11+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨0,778647,28,7891,0,0,0⟩,
      fun x y => ([0,-1167970,0,0,0,-145291,0,0,8028,0,-296007,0,0,0,0,0,0,0,0,0,296007,575957,0,0,0,0,0,0,0,0,0,1167970,0,0,0,145291,0,0,-8028,0] : List ℤ).getD (x*10+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨0,245659,6,2589,0,0,0⟩,
      fun x y => ([0,-684241,0,0,0,0,0,0,0,-342120,0,0,0,0,0,0,0,0,247092,0,0,0,0,0,0,-12075,0,299829,589213,0,0,0,0,0,0,0,0,641950,0,0,0,0,0,-42291,0] : List ℤ).getD (x*9+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨0,10441313,181,114681,0,0,0⟩,
      fun x y => ([0,-41000228,0,0,0,0,0,0,-27871634,0,0,0,0,0,0,0,0,0,0,-1163635,0,0,0,0,19184391,0,0,0,0,0,-3620493,-4832692,24251141,32312985,0,0,0,0,0,0,0,37379735,0,0,0,0,-3620493,0] : List ℤ).getD (x*8+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨6183984,10286167,267,151049,0,0,0⟩,
      fun x y => ([0,-29996772,0,0,0,0,0,-23628064,0,0,0,0,430865,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21317771,0,0,0,0,-2741158,-2310293,20886906,27686479,0,0,0,0,0,0,27255614,0,0,0,-2741158,0] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨1556329,2199603,53,38036,0,0,0⟩,
      fun x y => ([0,-5519928,0,0,0,0,-4555019,0,0,0,0,104339,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3651913,0,0,0,-903105,-1007445,3651913,4616823,0,0,0,0,0,4616823,0,0,-488792,0] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨20000,⟨1633663,1253350,51,2922,0,0,0⟩,
      fun x y => ([0,-6799093,0,0,0,-5905966,0,0,0,1695917,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4837760,0,0,-1068207,-2764123,1910567,5730886,0,0,0,0,2803693,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨500000,⟨48604577,35768809,1231,72877,0,0,0⟩,
      fun x y => ([0,-160452818,0,0,-138923846,0,0,17444524,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-9055714,81565250,0,-24210753,-74803120,0,103094221,0,0,0,21528972,0,0] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨5696033,3797355,122,0,0,0,0⟩,
      fun x y => ([0,-11392066,0,-11392066,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-316074,5696033,0,-5696033,0,5696033,0,0,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨500000,⟨68588683,40078315,1221,0,0,0,0⟩,
      fun x y => ([0,-31607103,-60117472,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28510369,-31607103,0,0,0,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨6370864,0,243,0,0,0,0⟩,
      fun x y => ([0,-42426553,0,0,0,0,0,0,0,0,42426553,0,0] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200,⟨0,17144,0,99,0,0,117⟩,
      fun x y => ([-78314,0,0,0,-12032,0,0,0,0,0,3,0,0,78314,0,0,0,12032,0,0,0,0,0,-3,0,0] : List ℤ).getD (x*13+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨169687,147120,75,1168,0,0,0⟩,
      fun x y => ([-831400,0,0,0,0,0,0,0,0,0,0,0,210060,0,0,0,0,0,0,0,0,0,0,0,831400,0,0,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*12+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨10000,⟨610298,474512,173,2826,0,0,0⟩,
      fun x y => ([-5344048,545000,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1756576,0,0,0,0,0,0,0,0,0,0,5344048,-545000,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*11+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨474582,555221,43,5244,0,0,0⟩,
      fun x y => ([-1246877,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,356669,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1246877,0,0,0,0,0,0,0,0,0] : List ℤ).getD (x*10+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨2000,⟨118691,137630,11,1196,0,0,0⟩,
      fun x y => ([-922546,0,0,0,-30598,0,0,0,0,0,0,0,0,0,0,0,0,0,186422,0,-30598,0,0,0,0,0,0,118015,-30598,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,891948,0,0,0,0,0,0,0,-30598] : List ℤ).getD (x*9+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨5000,⟨348732,397958,22,3769,0,0,0⟩,
      fun x y => ([-2004692,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-75951,0,0,0,0,0,760840,0,0,0,0,0,0,0,183767,0,75951,0,0,0,0,0,0,0,0,0,0,0,0,0,2004692,0,0,0,0,0,0,0] : List ℤ).getD (x*8+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨3580980,4675459,159,59537,0,0,0⟩,
      fun x y => ([-18623898,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-761811,0,0,0,0,0,-4649629,0,0,0,0,0,0,3887818,0,0,0,0,0,1885735,0,0,0,0,0,0,0,0,0,0,0,0,0,17862087,0,0,0,0,0,-761811] : List ℤ).getD (x*7+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨8118880,11409823,251,164346,0,0,4128⟩,
      fun x y => ([-30598629,0,0,0,0,0,0,0,0,0,0,0,0,0,-1328447,0,0,0,0,-8141949,0,0,0,0,0,0,0,0,0,0,0,6813502,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29270182,0,0,0,0,-1328447] : List ℤ).getD (x*6+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨50000,⟨4458404,6562809,106,102219,0,0,4625⟩,
      fun x y => ([-12677694,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7390288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12677694,0,0,0,0] : List ℤ).getD (x*5+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨100000,⟨9573249,15312987,177,239897,0,0,18025⟩,
      fun x y => ([-21350637,0,0,0,0,0,0,0,0,0,0,0,0,-73355,0,0,-73355,0,0,0,0,0,0,0,0,0,0,0,14035775,0,0,-73355,0,0,0,0,0,0,0,0,21277282,0,0,-73355] : List ℤ).getD (x*4+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200000,⟨26160816,12474494,473,385591,0,0,0⟩,
      fun x y => ([-29326064,0,0,0,0,0,0,0,0,0,-1317326,0,-9893085,0,0,0,0,0,0,0,0,9893085,0,0,0,1317326,0,0,0,0,0,0,0,29326064,0,0] : List ℤ).getD (x*3+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200000,⟨25355593,16204899,415,0,0,0,0⟩,
      fun x y => ([-26154428,0,0,0,0,0,0,0,-5906873,0,0,0,0,0,0,0,5233443,0,0,-673430,0,0,0,0,25480998,0] : List ℤ).getD (x*2+y) 0,?_⟩
    decide +kernel
  · left; refine ⟨200000,⟨28323396,0,399,0,0,0,0⟩,
      fun x y => ([-6778510,0,0,0,0,0,0,0,0,0,0,0,0,6778510] : List ℤ).getD (x*1+y) 0,?_⟩
    decide +kernel

-- Every vector of seven coefficients evaluates to a valid combination
-- of the two exact means and five inequalities for second moments.
set_option maxHeartbeats 1400000 in
private lemma pay_mean {m o e : ℕ} (hn : (range m).Nonempty) (X Y : ℕ → ℕ)
    (hx : (𝔼 j ∈ range m, (X j:ℝ)) = (o:ℝ)/3)
    (hy : (𝔼 j ∈ range m, (Y j:ℝ)) = (e:ℝ)/3)
    (hu : 10374*(𝔼 j ∈ range m, ((X j:ℝ)^2-X j)) ≤
      ↑(1274*o*(o-1)+max (416*(o-1)) (528*(o-2)):ℕ))
    (hv : 21*(𝔼 j ∈ range m, ((Y j:ℝ)^2-Y j)) ≤ ↑((e-1)*(3*e+1):ℕ))
    (hl : ↑(4*o^2+o%2-5*o:ℕ) ≤ 45*(𝔼 j ∈ range m, ((X j:ℝ)^2-X j)))
    (hw : ↑(if e=3 then (1:ℕ) else 0) ≤ 3*(𝔼 j ∈ range m, ((Y j:ℝ)^2-Y j)))
    (hm : 120*(𝔼 j ∈ range m, (X j:ℝ)*Y j) ≤ ↑(min (o*(15*e+7)) (e*(15*o+5)))) :
    let pay (o e : ℕ) (q : (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) (x y : ℕ) : ℤ :=
      let U := 1274*o*(o-1)+max (416*(o-1)) (528*(o-2))
      let L : ℕ := 4*o^2+o%2-5*o
      let V := (e-1)*(3*e+1)
      let W : ℕ := if e=3 then 1 else 0
      let M := min (o*(15*e+7)) (e*(15*o+5))
      let m (a : ℕ) := (a:ℤ)^2-a
      q.1*(3*(x:ℤ)-o) + q.2.1*(3*(y:ℤ)-e) + q.2.2.1*(U-10374*m x) +
        q.2.2.2.1*(V-21*m y) + q.2.2.2.2.1*(45*m x-L) +
        q.2.2.2.2.2.1*(3*m y-W) + q.2.2.2.2.2.2*((M:ℤ)-120*x*y)
    ∀ q, 0 ≤ 𝔼 j ∈ range m, (pay o e q (X j) (Y j):ℝ) := by
  intro pay q
  rcases q with ⟨B,C,P,Q,R,S,T⟩
  dsimp only [pay]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
    mul_assoc (120:ℝ),expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hn,hx,hy]
  rw [expect_sub_distrib,hx] at hu hl
  rw [expect_sub_distrib,hy] at hv hw
  have po := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) P)
  have qo := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) Q)
  have ro := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) R)
  have so := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) S)
  have to' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) T)
  linarith only [po,qo,ro,so,to']

set_option maxHeartbeats 1100000 in
private lemma good_pay {N d : ℕ} (hN : 0 < N) (U V : Finset ℕ)
    (hu : ∀ x ∈ U, 0 < x ∧ d ∣ x ∧ x/d%2 ≠ 0)
    (hv : ∀ y ∈ V, 0 < y ∧ d ∣ y ∧ y/d%2 = 0)
    (huu : ∀ x ∈ U, ∀ y ∈ U, x*y ∣ N)
    (hvv : ∀ x ∈ V, ∀ y ∈ V, x*y ∣ N)
    (huv : ∀ x ∈ U, ∀ y ∈ V, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (X Y : ℕ → ℕ) (hX : ∀ j, X j = ∑ x ∈ U, H x j) (hY : ∀ j, Y j = ∑ y ∈ V, H y j) :
    let pay (o e : ℕ) (q : (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) (x y : ℕ) : ℤ :=
      let U := 1274*o*(o-1)+max (416*(o-1)) (528*(o-2))
      let L : ℕ := 4*o^2+o%2-5*o
      let V := (e-1)*(3*e+1)
      let W : ℕ := if e=3 then 1 else 0
      let M := min (o*(15*e+7)) (e*(15*o+5))
      let m (a : ℕ) := (a:ℤ)^2-a
      q.1*(3*(x:ℤ)-o) + q.2.1*(3*(y:ℤ)-e) + q.2.2.1*(U-10374*m x) +
        q.2.2.2.1*(V-21*m y) + q.2.2.2.2.1*(45*m x-L) +
        q.2.2.2.2.2.1*(3*m y-W) + q.2.2.2.2.2.2*((M:ℤ)-120*x*y)
    ∀ q, 0 ≤ 𝔼 j ∈ range (3*N), (pay U.card V.card q (X j) (Y j):ℝ) := by
  have hx (x : ℕ) (h : x ∈ U) := (hu x h).1
  have hy (y : ℕ) (h : y ∈ V) := (hv y h).1
  have ho (x : ℕ) (h : x ∈ U) := (hu x h).2.2
  have hd (x : ℕ) (h : x ∈ U) := (hu x h).2.1
  have a := (hit_moment hN U hx huu H hH X hX).1
  obtain ⟨b,c⟩ := hit_moment hN V hy hvv H hH Y hY
  have hn := nonempty_range_iff.mpr (show 3*N ≠ 0 by omega)
  refine pay_mean hn X Y a b ?_ c ?_ ?_ ?_
  · simp_rw [hX,Nat.cast_sum]
    exact odd_upper hN U hx huu hd ho H hH
  · simp_rw [hX,Nat.cast_sum]
    have hh := odd_lower hN U hx huu hd ho H hH
    have he : 5*U.card ≤ 4*U.card^2 + U.card%2 := by
      by_cases h : U.card ≤ 1
      · interval_cases U.card <;> decide
      nlinarith [Nat.zero_le (U.card%2), Nat.mul_le_mul_left U.card (show 2 ≤ U.card by omega)]
    rw [Nat.cast_sub he,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only [hh]
  · by_cases ht : V.card = 3
    · rw [if_pos ht]
      simp_rw [hY,Nat.cast_sum]
      norm_num only [Nat.cast_one]
      linarith only [triple_lower hN V ht hy hvv H hH]
    rw [if_neg ht,Nat.cast_zero]
    refine mul_nonneg (by norm_num) (expect_nonneg fun j _ => ?_)
    have hl : Y j ≤ (Y j)^2 := by nlinarith
    exact sub_nonneg.mpr (by exact_mod_cast hl)
  · simp_rw [hX,hY,Nat.cast_sum]
    exact mixed_upper hN U V hu hv huv H hH

-- The transfer term at the two preimages of doubling has zero mean.
private lemma step_mean {m l o e : ℕ} (hm : 2 ∣ m) (X Y : ℕ → ℕ)
    (hp : ∀ j, X (j+m)=X j ∧ Y (j+m)=Y j)
    (he : ∀ j, X (2*j+1)=X (2*j) ∧ Y (2*j+1)=Y (2*j))
    (hc : ∀ j, X j+X (j+l)+X (2*j)=o ∧ Y (j+l)=Y j ∧ Y j+Y (2*j) ≤ e) :
    let step (o e : ℕ) (g h : ℕ → ℕ → ℤ) : Prop :=
      ∀ (i : Fin (o+1)) (j : Fin (o-i.val+1)) (v : Fin (e+1)) (w : Fin (e-v.val+1)),
        let c := o-i.val-j.val
        2*g c w.val-g i.val v.val-g j.val v.val ≤ h c w.val
    ∀ g h, step o e g h → 0 ≤ 𝔼 j ∈ range m, (h (X j) (Y j):ℝ) := by
  intro step g h hs
  have hd (u : ℕ → ℕ → ℤ) :
      (𝔼 j ∈ range m, (u (X (2*j)) (Y (2*j)):ℝ)) = 𝔼 j ∈ range m, (u (X j) (Y j):ℝ) := by
    exact double_average hm (fun j => (u (X j) (Y j):ℝ))
      (fun j => by rw [(hp j).1,(hp j).2]) (fun j => by rw [(he j).1,(he j).2])
  have hshift := shift_average (m:=m) (fun j => (g (X j) (Y j):ℝ))
    (fun j => by rw [(hp j).1,(hp j).2]) l
  have pos (j : ℕ) :
      2*(g (X (2*j)) (Y (2*j)):ℝ)-g (X j) (Y j)-g (X (j+l)) (Y (j+l)) ≤
        (h (X (2*j)) (Y (2*j)):ℝ) := by
    obtain ⟨ha,hb,hc⟩ := hc j
    rw [hb]
    have q := hs ⟨X j,by omega⟩ ⟨X (j+l),by simp; omega⟩ ⟨Y j,by omega⟩ ⟨Y (2*j),by simp;omega⟩
    dsimp only at q
    rw [show o-X j-X (j+l)=X (2*j) by omega] at q
    exact_mod_cast q
  have hi := expect_le_expect (s:=range m) (fun j _ => pos j)
  rw [expect_sub_distrib,expect_sub_distrib,← mul_expect,hd g,hd h,hshift] at hi
  linarith only [hi]

private lemma bonus_mean {N d : ℕ} (hN : 0 < N) (U : Finset ℕ)
    (hp : ∀ x ∈ U, 0 < x) (hd : ∀ x ∈ U, ∀ y ∈ U, x*y ∣ N)
    (hdiv : ∀ x ∈ U, d ∣ x)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0)
    (X : ℕ → ℕ) (hX : ∀ j, X j = ∑ x ∈ U, H x j) :
    let bonus (n a i j k : ℕ) : ℤ :=
      if 3 ≤ n ∧ 0 < a then
        (if i=0 ∨ j=0 ∨ k=0 then 1 else 0) -
          2*((if i=n then 1 else 0)+(if j=n then 1 else 0)+(if k=n then 1 else 0))
      else 0
    let a := (U.filter fun x => x/d%3 ≠ 0).card
    let L := N/d
    0 ≤ 𝔼 j ∈ range (3*N), (bonus U.card a (X j) (X (j+L)) (X (j+2*L)):ℝ) := by
  intro bonus a L
  by_cases he : 3 ≤ U.card ∧ 0 < a
  · obtain ⟨x,hx⟩ := card_pos.mp he.2
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have hb := grid_full_empty hN U (by omega) hp hd hdiv ⟨x,hx,hc⟩ H hH X hX
    simp only [bonus,if_pos he,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
      apply_ite Int.cast,Int.cast_one,Int.cast_zero,expect_sub_distrib,← mul_expect]
    exact sub_nonneg.mpr hb
  · simp [bonus,he]

private lemma thirds_mean {m : ℕ} (L : ℕ) (f : ℕ → ℝ) (hp : ∀ j, f (j+m) = f j)
    (h : 0 ≤ 𝔼 j ∈ range m, (f j + f (j+L) + f (j+2*L))) :
    0 ≤ 𝔼 j ∈ range m, f j := by
  rw [expect_add_distrib,expect_add_distrib,shift_average f hp L,shift_average f hp (2*L)] at h
  linarith

-- In one orbit of the three shifts, all the moving frequencies
-- contribute once. Stationary hits contribute to each of the three columns.
set_option maxHeartbeats 1200000 in
private lemma columns_mean {m L o e a b : ℕ}
    (X Y A B C D : ℕ → ℕ)
    (hp : ∀ j, X (j+m)=X j ∧ Y (j+m)=Y j ∧ A (j+m)=A j ∧ B (j+m)=B j ∧
      C (j+m)=C j ∧ D (j+m)=D j)
    (hx : ∀ j, X j=A j+C j ∧ Y j=B j+D j)
    (ha : ∀ j, A j+A (j+L)+A (j+2*L)=a ∧ B j+B (j+L)+B (j+2*L)=b)
    (hc : ∀ j, C j ≤ o-a ∧ C (j+L)=C j ∧ C (j+2*L)=C j ∧
      D j ≤ e-b ∧ D (j+L)=D j ∧ D (j+2*L)=D j)
    (u v w : ℕ → ℕ → ℤ) (d r : ℕ → ℕ → ℕ → ℤ)
    (hv : 0 ≤ 𝔼 j ∈ range m, (v (A j) (B j):ℝ))
    (hw : 0 ≤ 𝔼 j ∈ range m, (w (C j) (D j):ℝ))
    (hd : 0 ≤ 𝔼 j ∈ range m, (d (X j) (X (j+L)) (X (j+2*L)):ℝ))
    (hr : 0 ≤ 𝔼 j ∈ range m, (r (Y j) (Y (j+L)) (Y (j+2*L)):ℝ))
    (h : ∀ (p : Fin (o-a+1)) (q : Fin (e-b+1))
          (i : Fin (a+1)) (j : Fin (a-i.val+1)) (l : Fin (b+1)) (n : Fin (b-l.val+1)),
          let x := a-i.val-j.val
          let y := b-l.val-n.val
          let z := fun x y => u (x+p.val) (y+q.val)-v x y-w p.val q.val
          d (i.val+p.val) (j.val+p.val) (x+p.val)+r (l.val+q.val) (n.val+q.val) (y+q.val) ≤
            z i.val l.val + z j.val n.val + z x y) :
    0 ≤ 𝔼 j ∈ range m, (u (X j) (Y j):ℝ) := by
  let f (j : ℕ) := u (X j) (Y j)-v (A j) (B j)-w (C j) (D j)
  have step (j : ℕ) : d (X j) (X (j+L)) (X (j+2*L))+r (Y j) (Y (j+L)) (Y (j+2*L)) ≤
      f j + f (j+L) + f (j+2*L) := by
    obtain ⟨h₁,h₂⟩ := ha j
    obtain ⟨p₀,p₁,p₂,q₀,q₁,q₂⟩ := hc j
    have hh := h ⟨C j,by omega⟩ ⟨D j,by omega⟩ ⟨A j,by omega⟩ ⟨A (j+L),by simp;omega⟩
      ⟨B j,by omega⟩ ⟨B (j+L),by simp;omega⟩
    dsimp only at hh
    rw [show a-A j-A (j+L)=A (j+2*L) by omega,show b-B j-B (j+L)=B (j+2*L) by omega] at hh
    simp only [f,fun i => (hx i).1,fun i => (hx i).2,p₁,p₂,q₁,q₂]
    exact hh
  have pf (j : ℕ) : (f (j+m):ℝ) = f j := by
    obtain ⟨p,q,s,t,y,z⟩ := hp j
    simp only [f,p,q,s,t,y,z]
  have hf : 0 ≤ 𝔼 j ∈ range m, (f j:ℝ) := by
    apply thirds_mean L _ pf
    have h0 := add_nonneg hd hr
    rw [← expect_add_distrib] at h0
    refine h0.trans (expect_le_expect fun j _ => ?_)
    exact_mod_cast step j
  simp only [f,Int.cast_sub,expect_sub_distrib] at hf
  linarith only [hf,hv,hw]

private lemma gain_after_step {m s : ℕ} (hs : 0 < s) (f g : ℕ → ℤ)
    (hg : 0 ≤ 𝔼 j ∈ range m, (g j:ℝ))
    (h : 0 ≤ 𝔼 j ∈ range m, ((s*f j-g j:ℤ):ℝ)) :
    0 ≤ 𝔼 j ∈ range m, (f j:ℝ) := by
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,expect_sub_distrib,← mul_expect] at h
  exact nonneg_of_mul_nonneg_right (hg.trans (sub_nonneg.mp h)) (by positivity)

private lemma gain_after_columns {m s : ℕ} (hs : 0 < s) (f g p : ℕ → ℤ)
    (hg : 0 ≤ 𝔼 j ∈ range m, (g j:ℝ))
    (hp : 0 ≤ 𝔼 j ∈ range m, (p j:ℝ))
    (h : 0 ≤ 𝔼 j ∈ range m, ((s*f j-g j-p j:ℤ):ℝ)) :
    0 ≤ 𝔼 j ∈ range m, (f j:ℝ) := by
  simp only [Int.cast_sub,expect_sub_distrib] at h
  apply gain_after_step hs f g hg
  rw [show (fun j => ((s*f j-g j:ℤ):ℝ)) = fun j => ((s*f j:ℤ):ℝ)-g j from
    funext (fun j => Int.cast_sub _ _),expect_sub_distrib]
  exact hp.trans (sub_nonneg.mp h)

private lemma scale_nonneg {m : ℕ} (s : ℕ) (f : ℕ → ℤ) (h : 0 ≤ 𝔼 j ∈ range m, (f j:ℝ)) :
    0 ≤ 𝔼 j ∈ range m, (((s:ℤ)*f j:ℤ):ℝ) := by
  simp only [Int.cast_mul,Int.cast_natCast,← mul_expect]
  exact mul_nonneg (by positivity) h

set_option maxHeartbeats 1800000 in
private lemma use_certificates {m k o l L a b : ℕ} (hk : 3 ≤ k) (hh : k ≤ 13) (ho : 1 ≤ o) (he : o ≤ k)
    (hao : a ≤ o) (hbe : b ≤ k-o) (hab : 0 < a+b) (hm : 2 ∣ m)
    (X Y A B C D : ℕ → ℕ)
    (hp : ∀ j, X (j+m)=X j ∧ Y (j+m)=Y j ∧ A (j+m)=A j ∧ B (j+m)=B j ∧
      C (j+m)=C j ∧ D (j+m)=D j)
    (hg : ∀ j, X (2*j+1)=X (2*j) ∧ Y (2*j+1)=Y (2*j))
    (ht : ∀ j, X j+X (j+l)+X (2*j)=o ∧ Y (j+l)=Y j ∧ Y j+Y (2*j) ≤ k-o)
    (hx : ∀ j, X j=A j+C j ∧ Y j=B j+D j)
    (ha : ∀ j, A j+A (j+L)+A (j+2*L)=a ∧ B j+B (j+L)+B (j+2*L)=b)
    (hc : ∀ j, C j ≤ o-a ∧ C (j+L)=C j ∧ C (j+2*L)=C j ∧
      D j ≤ k-o-b ∧ D (j+L)=D j ∧ D (j+2*L)=D j) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let gain (k x y : ℕ) : ℤ :=
      let j := if x ≠ 0 then x else if k%2=0 then
          (if y=4 then 1 else y) else (if y=3 then 2 else if y=4 then 4 else 1)
      1000 + (-1)^k*raw (x+y) j
    let pay (o e : ℕ) (q : (ℤ × ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) (x y : ℕ) : ℤ :=
      let U := 1274*o*(o-1)+max (416*(o-1)) (528*(o-2))
      let L : ℕ := 4*o^2+o%2-5*o
      let V := (e-1)*(3*e+1)
      let W : ℕ := if e=3 then 1 else 0
      let M := min (o*(15*e+7)) (e*(15*o+5))
      let m (a : ℕ) := (a:ℤ)^2-a
      q.1*(3*(x:ℤ)-o) + q.2.1*(3*(y:ℤ)-e) + q.2.2.1*(U-10374*m x) +
        q.2.2.2.1*(V-21*m y) + q.2.2.2.2.1*(45*m x-L) +
        q.2.2.2.2.2.1*(3*m y-W) + q.2.2.2.2.2.2*((M:ℤ)-120*x*y)
    let bonus (n a i j k : ℕ) : ℤ :=
      if 3 ≤ n ∧ 0 < a then
        (if i=0 ∨ j=0 ∨ k=0 then 1 else 0) -
          2*((if i=n then 1 else 0)+(if j=n then 1 else 0)+(if k=n then 1 else 0))
      else 0
    (∀ q, 0 ≤ 𝔼 j ∈ range m, (pay o (k-o) q (X j) (Y j):ℝ)) →
    (∀ q, 0 ≤ 𝔼 j ∈ range m, (pay a b q (A j) (B j):ℝ)) →
    (∀ q, 0 ≤ 𝔼 j ∈ range m, (pay (o-a) (k-o-b) q (C j) (D j):ℝ)) →
    0 ≤ (𝔼 j ∈ range m, (bonus o a (X j) (X (j+L)) (X (j+2*L)):ℝ)) →
    0 ≤ (𝔼 j ∈ range m, (bonus (k-o) b (Y j) (Y (j+L)) (Y (j+2*L)):ℝ)) →
    0 ≤ 𝔼 j ∈ range m, (gain k (X j) (Y j):ℝ) := by
  intro raw gain pay bonus pu pm ps bx by'
  have step := step_mean hm X Y (fun j => ⟨(hp j).1,(hp j).2.1⟩) hg ht
  rcases frequency_table k o hk hh ho he with ⟨s,q,g,hs,hg⟩|h
  · exact gain_after_step hs (fun j => gain k (X j) (Y j))
      (fun j => pay o (k-o) q (X j) (Y j)) (pu q) (step g (fun x y => s*gain k x y-pay o (k-o) q x y) hg)
  obtain ⟨s,q,r,t,u,v,g,h,hs,hh',cert⟩ := h a b hao hbe hab
  refine gain_after_columns hs (fun j => gain k (X j) (Y j))
    (fun j => h (X j) (Y j)) (fun j => pay o (k-o) q (X j) (Y j))
    (step g h hh') (pu q) ?_
  refine columns_mean (o:=o) (e:=k-o) X Y A B C D hp hx ha hc
    (fun x y => s*gain k x y-h x y-pay o (k-o) q x y)
    (pay a b r) (pay (o-a) (k-o-b) t)
    (fun x y z => u*bonus o a x y z) (fun x y z => v*bonus (k-o) b x y z)
    (pm r) (ps t) ?_ ?_ cert
  · exact scale_nonneg u (fun j => bonus o a (X j) (X (j+L)) (X (j+2*L))) bx
  · exact scale_nonneg v (fun j => bonus (k-o) b (Y j) (Y (j+L)) (Y (j+2*L))) by'

private lemma gcd_witness (T : Finset ℕ) (ht : T.Nonempty) (hpos : ∀ x ∈ T, 0 < x)
    (r : ℕ) (hr : 1 < r) : ∃ x ∈ T, x / T.gcd id % r ≠ 0 := by
  let d := T.gcd id
  have hd (x : ℕ) (hx : x ∈ T) : d ∣ x := Finset.gcd_dvd hx
  obtain ⟨x,hx⟩ := ht
  have hp := Nat.pos_of_dvd_of_pos (hd x hx) (hpos x hx)
  by_contra! hh
  have hd' : d*r ∣ d := by
    apply Finset.dvd_gcd
    intro y hy
    have hm := Nat.mul_dvd_mul_left d (Nat.dvd_of_mod_eq_zero (hh y hy))
    rw [Nat.mul_div_cancel' (hd y hy)] at hm
    exact hm
  nlinarith [Nat.le_of_dvd hp hd']

private lemma split_thirds {N d : ℕ} (hN : 0 < N) (U : Finset ℕ)
    (hp : ∀ x ∈ U, 0 < x) (hd : ∀ x ∈ U, d ∣ x) (hn : ∀ x ∈ U, x ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let L := N/d
    let M := U.filter (fun x => x/d%3 ≠ 0)
    let S := U \ M
    let g (T : Finset ℕ) (j : ℕ) := ∑ x ∈ T, H x j
    ∀ j, g U j=g M j+g S j ∧
      g M j+g M (j+L)+g M (j+2*L)=M.card ∧
      g S j ≤ U.card-M.card ∧ g S (j+L)=g S j ∧ g S (j+2*L)=g S j := by
  intro L M S g j
  have hm : M ⊆ U := filter_subset _ _
  have hs : S ⊆ U := sdiff_subset
  have eq (x : ℕ) (hx : x ∈ S) : H x (j+L)=H x j ∧ H x (j+2*L)=H x j :=
    (grid_shift hN (hp x (hs hx)) (hd x (hs hx)) (hn x (hs hx)) H hH j).2.1
      (by by_contra h; exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hs hx,h⟩))
  refine ⟨by rw [add_comm]; exact (sum_sdiff hm).symm,?_,?_,
    sum_congr rfl (fun x hx => (eq x hx).1),sum_congr rfl (fun x hx => (eq x hx).2)⟩
  · dsimp only [g]
    rw [← sum_add_distrib,← sum_add_distrib]
    trans ∑ _x ∈ M, 1
    · exact sum_congr rfl fun x hx =>
        (grid_shift hN (hp x (hm hx)) (hd x (hm hx)) (hn x (hm hx)) H hH j).2.2
          (mem_filter.mp hx).2
    · simp
  · rw [← card_sdiff_of_subset hm]
    exact (sum_le_sum (s:=S) (fun x _ => show H x j ≤ 1 by rw [hH];split <;> decide)).trans
      (by simp [S])

-- Apply the verified table after normalizing by the common divisor.
set_option maxHeartbeats 2300000 in
private lemma finite_gain {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (ht : 3 ≤ T.card) (hl : T.card ≤ 13)
    (hpos : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (he : ∀ x ∈ T, 2*x ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let gain (k x y : ℕ) : ℤ :=
      let j := if x ≠ 0 then x else if k%2=0 then
          (if y=4 then 1 else y) else (if y=3 then 2 else if y=4 then 4 else 1)
      1000 + (-1)^k*raw (x+y) j
    let d := T.gcd id
    let U := T.filter (fun x => x/d%2 ≠ 0)
    let V := T \ U
    0 ≤ 𝔼 j ∈ range (3*N), (gain T.card (∑ x ∈ U, H x j) (∑ x ∈ V, H x j):ℝ) := by
  intro raw gain d U V
  let l := 3*(N/d/2)
  let L := N/d
  let g (S : Finset ℕ) (j : ℕ) := ∑ x ∈ S, H x j
  let A := U.filter fun x => x/d%3 ≠ 0
  let B := V.filter fun x => x/d%3 ≠ 0
  let C := U \ A
  let D := V \ B
  have hT := card_pos.mp (show 0 < T.card by omega)
  have hxN (x : ℕ) (hx : x ∈ T) : x ∣ N := dvd_trans (dvd_mul_left _ _) (he x hx)
  have hdiv (x : ℕ) (hx : x ∈ T) : d ∣ x := Finset.gcd_dvd hx
  have hu : U ⊆ T := filter_subset _ _
  have hv : V ⊆ T := sdiff_subset
  have ha : A ⊆ U := filter_subset _ _
  have hb : B ⊆ V := filter_subset _ _
  have hc : C ⊆ U := sdiff_subset
  have hd' : D ⊆ V := sdiff_subset
  have hvc : V.card=T.card-U.card := card_sdiff_of_subset hu
  have hcc : C.card=U.card-A.card := card_sdiff_of_subset ha
  have hdc : D.card=T.card-U.card-B.card := (card_sdiff_of_subset hb).trans (by rw [hvc])
  have hodd (x : ℕ) (hx : x ∈ U) : x/d%2 ≠ 0 := (mem_filter.mp hx).2
  have heven (x : ℕ) (hx : x ∈ V) : x/d%2 = 0 := by
    by_contra h
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hv hx,h⟩)
  have ho : 1 ≤ U.card := card_pos.mpr (filter_nonempty_iff.mpr (gcd_witness T hT hpos 2 (by decide)))
  have hab : 0 < A.card+B.card := by
    obtain ⟨x,hx,hz⟩ := gcd_witness T hT hpos 3 (by decide)
    by_cases h : x ∈ U
    · exact Nat.add_pos_left (card_pos.mpr ⟨x,mem_filter.mpr ⟨h,hz⟩⟩) _
    · exact Nat.add_pos_right A.card (show 0 < B.card from card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,hz⟩⟩)
  have per (S : Finset ℕ) (hs : S ⊆ T) (j : ℕ) : g S (j+3*N)=g S j := by
    refine sum_congr rfl fun x hx => ?_
    simpa only [Nat.div_one] using
      (grid_shift hN (hpos x (hs hx)) (one_dvd x) (hxN x (hs hx)) H hH j).1
  have fix (x : ℕ) (hx : x ∈ V) (j : ℕ) :=
    (grid_half hN (hpos x (hv hx)) (hdiv x (hv hx)) (he x (hv hx)) H hH j).2 (heven x hx)
  have ht3 (j : ℕ) : g U j + g U (j+l) + g U (2*j) = U.card := by
    dsimp only [g]
    rw [← sum_add_distrib, ← sum_add_distrib]
    trans ∑ _x ∈ U, 1
    · exact sum_congr rfl fun x hx =>
        (grid_half hN (hpos x (hu hx)) (hdiv x (hu hx)) (he x (hu hx)) H hH j).1 (hodd x hx)
    · simp
  have ht2 (j : ℕ) : g V j + g V (2*j) ≤ T.card-U.card := by
    dsimp only [g]
    rw [← sum_add_distrib,← hvc]
    exact (sum_le_sum (s:=V) fun x hx => (fix x hx j).2).trans (by simp)
  have thirds (S : Finset ℕ) (hs : S ⊆ T) :=
    split_thirds hN S (fun x hx => hpos x (hs hx)) (fun x hx => hdiv x (hs hx)) (fun x hx => hxN x (hs hx)) H hH
  have bonus (S : Finset ℕ) (hs : S ⊆ T) := bonus_mean hN S (fun x hx => hpos x (hs hx))
    (fun x hx y hy => hd x (hs hx) y (hs hy)) (fun x hx => hdiv x (hs hx)) H hH (g S) (fun _ => rfl)
  have ok (P Q : Finset ℕ) (pu : P ⊆ U) (qv : Q ⊆ V) :=
    good_pay hN P Q (fun x hx => ⟨hpos x (hu (pu hx)),hdiv x (hu (pu hx)),hodd x (pu hx)⟩)
      (fun y hy => ⟨hpos y (hv (qv hy)),hdiv y (hv (qv hy)),heven y (qv hy)⟩)
      (fun x hx y hy => hd x (hu (pu hx)) y (hu (pu hy)))
      (fun x hx y hy => hd x (hv (qv hx)) y (hv (qv hy)))
      (fun x hx y hy => hd x (hu (pu hx)) y (hv (qv hy))) H hH (g P) (g Q) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨z,hz⟩ := hT
  have hm : 2 ∣ 3*N := dvd_mul_of_dvd_right (dvd_trans (dvd_mul_right _ _) (he z hz)) _
  refine use_certificates (l:=l) (L:=L) ht hl ho (card_le_card hu) (card_le_card ha)
    (show B.card ≤ T.card-U.card by rw [← hvc];exact card_le_card hb) hab hm
    (g U) (g V) (g A) (g B) (g C) (g D)
    (fun j => ⟨per U hu j,per V hv j,per A (ha.trans hu) j,per B (hb.trans hv) j,
      per C (hc.trans hu) j,per D (hd'.trans hv) j⟩)
    (fun j => ⟨sum_congr rfl (fun x hx => grid_even (he x (hu hx)) H hH j),
       sum_congr rfl (fun x hx => grid_even (he x (hv hx)) H hH j)⟩)
    (fun j => ⟨ht3 j,sum_congr rfl (fun x hx => (fix x hx j).1),ht2 j⟩)
    (fun j => ⟨(thirds U hu j).1,(thirds V hv j).1⟩)
    (fun j => ⟨(thirds U hu j).2.1,(thirds V hv j).2.1⟩) ?_ ?_ (ok A B ha hb) ?_ (bonus U hu) ?_
  · intro j
    obtain ⟨i,j',k⟩ := (thirds U hu j).2.2
    refine ⟨i,j',k,?_⟩
    rw [← hvc]
    exact (thirds V hv j).2.2
  · rw [← hvc]
    exact ok U V (Subset.refl _) (Subset.refl _)
  · rw [← hcc,← hdc]
    exact ok C D hc hd'
  · rw [← hvc]
    exact bonus V hv

-- If even one element of least dyadic valuation survives, the
-- subfamily of surviving elements of least valuation is unchanged.
private lemma odd_restrict (T S : Finset ℕ) (hs : S ⊆ T) (hp : ∀ x ∈ T, 0 < x) :
    let U := T.filter fun x => x/T.gcd id%2 ≠ 0
    let R := S.filter fun x => x/S.gcd id%2 ≠ 0
    (0 < (S ∩ U).card → R = S ∩ U) ∧ (0 < S.card → 1 ≤ R.card) ∧ R.card ≤ S.card := by
  intro U R
  refine ⟨?_,fun h => card_pos.mpr (filter_nonempty_iff.mpr
    (gcd_witness S (card_pos.mp h) (fun x hx => hp x (hs hx)) 2 (by decide))),card_filter_le _ _⟩
  intro h
  obtain ⟨x,hx⟩ := card_pos.mp h
  have hd : T.gcd id ∣ S.gcd id := Finset.dvd_gcd (fun y hy => Finset.gcd_dvd (hs hy))
  have he (y : ℕ) (hy : y ∈ S) :
      y/T.gcd id = y/S.gcd id * (S.gcd id/T.gcd id) := by
    rw [← Nat.mul_div_assoc _ hd, Nat.div_mul_cancel (show S.gcd id ∣ y from Finset.gcd_dvd hy)]
  have ho := (mem_filter.mp (mem_inter.mp hx).2).2
  rw [he x (mem_inter.mp hx).1,Nat.mul_mod] at ho
  have ho' : S.gcd id/T.gcd id%2 = 1 := by
    by_contra h'
    rw [show S.gcd id/T.gcd id%2=0 by omega,mul_zero] at ho
    exact ho rfl
  ext y
  by_cases hy : y ∈ S
  · simp only [U,R,mem_filter,mem_inter,hy,hs hy,true_and,he y hy,Nat.mul_mod,
      ho',mul_one,Nat.mod_mod]
  · simp [R,hy]

private lemma raw_min (k c w j : ℕ) (hj : 0 < c+w → 1 ≤ j) (hle : j ≤ c+w)
    (he : 0 < c → j=c) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let gain (k x y : ℕ) : ℤ :=
      let j := if x ≠ 0 then x else if k%2=0 then
          (if y=4 then 1 else y) else (if y=3 then 2 else if y=4 then 4 else 1)
      1000 + (-1)^k*raw (x+y) j
    gain k c w ≤ 1000 + (-1:ℤ)^k * raw (c+w) j := by
  intro raw gain
  by_cases h : 0 < c
  · simp [gain,he h,h.ne']
  have hc : c = 0 := by omega
  subst c
  simp only [zero_add] at hj hle ⊢
  by_cases hw : 4 < w
  · simp [gain,raw,show w ≠ 0 by omega,show w ≠ 1 by omega,show w ≠ 2 by omega,
      show w ≠ 3 by omega,show w ≠ 4 by omega]
  rcases Nat.even_or_odd k with h|h
  · have hk := Nat.even_iff.mp h
    have ht : (-1:ℤ)^k=1 := h.neg_one_pow
    interval_cases w <;> interval_cases j <;> first | omega | norm_num [gain,raw,ht,hk]
  · have hk : k%2≠0 := Nat.not_even_iff_odd.mpr h ∘ Nat.even_iff.mpr
    have ht : (-1:ℤ)^k= -1 := h.neg_one_pow
    interval_cases w <;> interval_cases j <;> first | omega | norm_num [gain,raw,ht,hk]

private lemma hit_card (S : Finset ℕ) (I : ℕ → ℕ) (hi : ∀ x, I x ≤ 1) :
    (S.filter fun x => I x = 1).card = ∑ x ∈ S, I x := by
  trans ∑ x ∈ S, if I x = 1 then (1:ℕ) else 0
  · simp only [sum_boole,Nat.cast_id]
  refine sum_congr rfl fun x _ => ?_
  have := hi x
  split <;> omega

set_option maxHeartbeats 1300000 in
private lemma small_score {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (ht : 3 ≤ T.card) (hl : T.card ≤ 13)
    (hp : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (he : ∀ x ∈ T, 2*x ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let score (S : Finset ℕ) : ℝ := raw S.card (S.filter fun x => x/S.gcd id%2 ≠ 0).card
    (-1000:ℝ) ≤ (-1:ℝ)^T.card * (𝔼 j ∈ range (3*N), score (T.filter fun x => H x j = 1)) := by
  intro raw score
  let gain (k x y : ℕ) : ℤ :=
      let j := if x ≠ 0 then x else if k%2=0 then
          (if y=4 then 1 else y) else (if y=3 then 2 else if y=4 then 4 else 1)
      1000 + (-1)^k*raw (x+y) j
  let U := T.filter (fun x => x/T.gcd id%2 ≠ 0)
  let V := T \ U
  let S (j : ℕ) := T.filter fun x => H x j = 1
  let Z (j : ℕ) := ∑ x ∈ U, H x j
  let Y (j : ℕ) := ∑ x ∈ V, H x j
  have hu : U ⊆ T := filter_subset _ _
  have hlb : 0 ≤ 𝔼 j ∈ range (3*N), (gain T.card (Z j) (Y j):ℝ) :=
    finite_gain hN T ht hl hp hd he H hH
  have ub (j : ℕ) : (gain T.card (Z j) (Y j):ℝ) ≤ 1000 + (-1:ℝ)^T.card*score (S j) := by
    have hj (x : ℕ) : H x j ≤ 1 := by rw [hH]; split <;> decide
    have hc : (S j).card = Z j+Y j := by
      rw [show (S j).card = ∑ x ∈ T, H x j from hit_card T (fun x => H x j) hj,add_comm]
      exact (sum_sdiff hu).symm
    have ho : (S j ∩ U).card = Z j := by
      have hw : S j ∩ U = U.filter (fun x => H x j = 1) := by
        ext x
        simp only [S,mem_inter,mem_filter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu h.1,h.2⟩,h.1⟩⟩
      rw [hw]
      exact hit_card U (fun x => H x j) hj
    let R := (S j).filter fun x => x/(S j).gcd id%2 ≠ 0
    obtain ⟨eq,lo,up⟩ := odd_restrict T (S j) (filter_subset _ _) hp
    have h₁ : 0 < Z j + Y j → 1 ≤ R.card := by rw [← hc]; exact lo
    have h₂ : R.card ≤ Z j + Y j := by rw [← hc]; exact up
    have h₃ : 0 < Z j → R.card = Z j := by
      intro hz
      rw [show R = S j ∩ U from eq (show 0 < (S j ∩ U).card by rwa [ho]),ho]
    change _ ≤ 1000 + (-1:ℝ)^T.card * (raw (S j).card R.card:ℝ)
    rw [hc]
    have h := raw_min T.card (Z j) (Y j) R.card h₁ h₂ h₃
    exact_mod_cast (show gain T.card (Z j) (Y j) ≤
      1000+(-1:ℤ)^T.card * raw (Z j+Y j) R.card from h)
  have hb := hlb.trans (expect_le_expect (s:=range (3*N)) fun j _ => ub j)
  rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega)),← mul_expect] at hb
  exact neg_le_iff_add_nonneg'.mpr hb

-- A single quadratic in the hit count handles the entire tail.
private lemma large_point (k z j : ℕ) (hk : 14 ≤ k) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let W := 54*(k:ℝ)^2+125*k-25
    W * (-((-1:ℝ)^k)*(raw z j:ℝ)) ≤ 21000*(5*(z:ℝ)-3*k)^2 := by
  intro raw W
  have k14 : (14:ℝ) ≤ k := by exact_mod_cast hk
  have hw : 0 ≤ W := by dsimp [W]; nlinarith
  have sq := sq_nonneg ((k:ℝ)-14)
  by_cases hz : 6 < z
  · simp only [raw, if_neg (show z ≠ 0 by omega), if_neg (show z ≠ 1 by omega),
      if_neg (show z ≠ 2 by omega), if_neg (show z ≠ 3 by omega),
      if_neg (show z ≠ 4 by omega), if_neg (show z ≠ 5 by omega),if_neg (show z ≠ 6 by omega)]
    norm_num only [Int.cast_zero,mul_zero]
    positivity
  let u : ℕ → ℝ := fun t => if t=0 then 2500 else if t=1 then 2000 else if t=2 then 747
    else if t=3 then 641 else if t=4 then 933 else if t=5 then 385 else 45
  by_cases ex : k=14 ∧ z=4
  · obtain ⟨rfl,rfl⟩ := ex
    dsimp [raw,W]
    split_ifs <;> norm_num
  have hb : -((-1:ℝ)^k)*(raw z j:ℝ) ≤ u z := by
    have ha : -1 ≤ (-1:ℝ)^k ∧ (-1:ℝ)^k ≤ 1 := abs_le.mp (by simp)
    dsimp [raw,u]
    split_ifs <;> norm_num <;> linarith only [ha.1,ha.2]
  refine (mul_le_mul_of_nonneg_left hb hw).trans ?_
  dsimp only [W]
  interval_cases z <;> norm_num [u] <;> first
    | nlinarith only [k14,sq]
    | have k15 : (15:ℝ) ≤ k := by exact_mod_cast (show 15 ≤ k by omega)
      nlinarith only [k15,sq_nonneg ((k:ℝ)-15)]

private lemma tail_score (m k : ℕ) (hn : (range m).Nonempty) (hk : 14 ≤ k) (X Y : ℕ → ℕ)
    (hx : (𝔼 j ∈ range m, (X j:ℝ)) = (k:ℝ)/3)
    (hv : 21*(𝔼 j ∈ range m, (X j:ℝ)^2) ≤ 3*(k:ℝ)^2+5*k-1) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    (-1000:ℝ) ≤ (-1:ℝ)^k * (𝔼 j ∈ range m, (raw (X j) (Y j):ℝ)) := by
  intro raw
  let W := 54*(k:ℝ)^2+125*k-25
  have hW : 0 < W := by
    have h : (14:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [W]; nlinarith
  have h (j : ℕ) : W * (-((-1:ℝ)^k)*(raw (X j) (Y j):ℝ)) ≤
      21000*(25*(X j:ℝ)^2-(30*k)*(X j:ℝ)+9*(k:ℝ)^2) := by
    rw [show 25*(X j:ℝ)^2-(30*k)*(X j:ℝ)+9*(k:ℝ)^2 = (5*(X j:ℝ)-3*k)^2 by ring]
    exact large_point k (X j) (Y j) hk
  have hh := expect_le_expect (s:=range m) fun j _ => h j
  simp only [← mul_expect,expect_add_distrib,expect_sub_distrib,expect_const hn,hx] at hh
  apply le_of_mul_le_mul_left _ hW
  dsimp only [W] at hh ⊢
  linarith only [hh,hv]

private lemma high_score {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (ht : 3 ≤ T.card)
    (hp : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (he : ∀ x ∈ T, 2*x ∣ N) (H : ℕ → ℕ → ℕ)
    (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let score (S : Finset ℕ) : ℝ := raw S.card (S.filter fun x => x/S.gcd id%2 ≠ 0).card
    (-1000:ℝ) ≤ (-1:ℝ)^T.card * (𝔼 j ∈ range (3*N), score (T.filter fun x => H x j = 1)) := by
  by_cases hl : T.card ≤ 13
  · exact small_score hN T ht hl hp hd he H hH
  let S (j : ℕ) := T.filter fun x => H x j = 1
  let X (j : ℕ) := (S j).card
  let Y (j : ℕ) := ((S j).filter fun x => x/(S j).gcd id%2 ≠ 0).card
  have hx (j : ℕ) : X j = ∑ x ∈ T, H x j :=
    hit_card T (fun x => H x j) (fun x => by rw [hH];split <;> decide)
  have hh := moments hN T (card_pos.mp (by omega)) hp hd H hH X hx
  exact tail_score (3*N) T.card (nonempty_range_iff.mpr (by omega)) (by omega) X Y hh.1 hh.2.1

private lemma singleton_score {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (ht : T.card=1)
    (hp : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let score (S : Finset ℕ) : ℝ := raw S.card (S.filter fun x => x/S.gcd id%2 ≠ 0).card
    (-1000:ℝ) ≤ (-1:ℝ)^T.card * (𝔼 j ∈ range (3*N), score (T.filter fun x => H x j = 1)) := by
  intro raw score
  obtain ⟨x,he⟩ := card_eq_one.mp ht
  have hx : x ∈ T := by simp [he]
  have hm := mean_hit hN (hp x hx) (hd x hx x hx) H hH
  have hn := nonempty_range_iff.mpr (show 3*N ≠ 0 by omega)
  have alg (j : ℕ) : score (T.filter fun x => H x j = 1) = 2500-4500*(H x j:ℝ) := by
    have hc : (T.filter fun x => H x j=1).card = H x j := by
      rw [hit_card T (fun x => H x j) (fun x => by rw [hH]; split <;> decide),he,sum_singleton]
    have hh : H x j ≤ 1 := by rw [hH]; split <;> decide
    dsimp only [score]
    rw [hc]
    interval_cases (H x j) <;> norm_num [raw]
  simp only [alg,ht,expect_sub_distrib,expect_const hn,← mul_expect,hm]
  norm_num

private lemma level_two {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (ht : T.card = 2)
    (hpos : ∀ x ∈ T, 0 < x) (hd : ∀ x ∈ T, ∀ y ∈ T, x*y ∣ N)
    (H : ℕ → ℕ → ℕ) (hH : ∀ i j, H i j = if j/(N/i)%3 = 1 then 1 else 0) :
    let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
    let score (S : Finset ℕ) : ℝ := raw S.card (S.filter fun x => x/S.gcd id%2 ≠ 0).card
    4/15 * (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) ≤
      1000 + (-1:ℝ)^T.card * (𝔼 j ∈ range (3*N), score (T.filter fun x => H x j = 1)) := by
  intro raw score
  obtain ⟨x,y,hxy,he⟩ : ∃ x y, x < y ∧ T = {x,y} := by
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp ht
    rcases lt_or_gt_of_ne hxy with h|h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,by rw [he]; ext;simp;tauto⟩
  have hx : x ∈ T := by simp [he]
  have hy : y ∈ T := by simp [he]
  have mx := mean_hit hN (hpos x hx) (hd x hx x hx) H hH
  have my := mean_hit hN (hpos y hy) (hd y hy y hy) H hH
  have hle (a j : ℕ) : H a j ≤ 1 := by rw [hH]; split <;> decide
  have alg (j : ℕ) : 2500 - 4500 * ((H x j:ℝ) + H y j) + 6772 * ((H x j:ℝ) * H y j) ≤
      score (T.filter fun x => H x j = 1) := by
    have hc : (T.filter fun x => H x j=1).card = H x j + H y j := by
      rw [hit_card T (fun x => H x j) (fun x => hle x j), he,sum_pair hxy.ne]
    have h1 := hle x j
    have h2 := hle y j
    dsimp only [score]
    rw [hc]
    interval_cases (H x j) <;> interval_cases (H y j) <;> norm_num [raw]
    split <;> norm_num
  have hn := nonempty_range_iff.mpr (show 3*N ≠ 0 by omega)
  have ha := expect_le_expect (s:=range (3*N)) fun j _ => alg j
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hn,mx,my] at ha
  rw [ht]
  norm_num only [even_two,Even.neg_pow,one_pow,one_mul]
  split
  next =>
    have hp : (0:ℝ) ≤ 𝔼 j ∈ range (3*N), (H x j:ℝ) * H y j :=
      expect_nonneg fun j _ => by positivity
    linarith only [hp,ha]
  next hh =>
    have hne : y ≠ 2*x := fun h => hh ⟨x,hx,h ▸ hy⟩
    have hp := (pair_bounds hN (hpos x hx) hxy (hd x hx y hy) H hH _ rfl).2.2.2.2.2.1 hne
    linarith only [hp,ha]

-- Walsh orthogonality, with the same normalization as the existing bridge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d48c399cc9883237ac978299f5893b1b5478c80b/proofs/arxiv-2304.14167.R3.H1.lean (via LTS Wiki)
-- We use cancellation by pairing subsets before and after inserting one element.
private lemma cancel_at {U : Finset ℕ} {x : ℕ} (hx : x ∈ U) (w : Finset ℕ → ℝ)
    (h : ∀ T : Finset ℕ, x ∉ T → w (insert x T) = -w T) :
    ∑ T ∈ U.powerset, w T = 0 := by
  rw [← insert_erase hx, sum_powerset_insert (notMem_erase x U), ← sum_add_distrib]
  exact sum_eq_zero fun T hT => add_eq_zero_iff_eq_neg.mpr
    (by rw [h T (fun ht => (mem_erase.mp (mem_powerset.mp hT ht)).1 rfl), neg_neg])

private lemma sign_insert (T A : Finset ℕ) (x : ℕ) (hx : x ∉ T) :
    (-1:ℝ)^(insert x T ∩ A).card =
      if x ∈ A then -((-1:ℝ)^(T ∩ A).card) else (-1:ℝ)^(T ∩ A).card := by
  split
  next h =>
    have he : insert x T ∩ A = insert x (T ∩ A) := by ext; simp; grind
    rw [he, card_insert_of_notMem (by simp [hx]), pow_succ, mul_neg_one]
  next h =>
    have he : insert x T ∩ A = T ∩ A := by ext; simp; grind
    rw [he]

private lemma expand_energy (U : Finset ℕ) (F : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    ∑ T ∈ U.powerset, w T * (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2 =
      ∑ A ∈ F, ∑ B ∈ F, ∑ T ∈ U.powerset,
        w T * (-1:ℝ)^(T ∩ A).card * (-1:ℝ)^(T ∩ B).card := by
  simp_rw [sq, sum_mul_sum, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma energy (U : Finset ℕ) (F : Finset (Finset ℕ)) (hF : ∀ A ∈ F, A ⊆ U) :
    ∑ T ∈ U.powerset, (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2 =
      2^U.card * (F.card:ℝ) := by
  have h := expand_energy U F (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  have hp (A : Finset ℕ) (hA : A ∈ F) (B : Finset ℕ) (hB : B ∈ F) :
      (∑ T ∈ U.powerset, (-1:ℝ)^(T ∩ A).card * (-1:ℝ)^(T ∩ B).card) =
        if B = A then (2:ℝ)^U.card else 0 := by
    split
    next he =>
      subst B
      simp_rw [← sq, ← pow_mul, mul_comm _ 2, pow_mul]
      norm_num
    next hne =>
      obtain ⟨x,hx⟩ : ∃ x, ¬(x ∈ B ↔ x ∈ A) := by
        by_contra! he; exact hne (Finset.ext he)
      have hxu : x ∈ U := by
        by_cases hb : x ∈ B
        · exact hF B hB hb
        · exact hF A hA (by tauto)
      apply cancel_at hxu
      intro T ht
      rw [sign_insert _ _ _ ht, sign_insert _ _ _ ht]
      split_ifs <;> first | tauto | ring
  trans ∑ _ ∈ F, (2:ℝ)^U.card
  · refine sum_congr rfl fun A hA => ?_
    rw [sum_congr rfl (hp A hA), sum_ite_eq', if_pos hA]
  · simp [mul_comm]

private lemma zero_weight (U : Finset ℕ) (F : Finset (Finset ℕ)) (hF : ∀ A ∈ F, A ⊆ U)
    (I : ℕ → ℕ) (hI : ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A ∩ B, I x = 0) (f : Finset ℕ → ℝ) :
    ∑ T ∈ U.powerset, (-1:ℝ)^T.card * f (T.filter fun x => I x = 1) *
      (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2 = 0 := by
  rw [expand_energy U F (fun T => (-1:ℝ)^T.card * f (T.filter fun x => I x = 1))]
  refine sum_eq_zero fun A hA => sum_eq_zero fun B hB => ?_
  obtain ⟨x,hx,he⟩ := hI A hA B hB
  obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
  apply cancel_at (hF A hA hxA)
  intro T ht
  rw [sign_insert _ _ _ ht, sign_insert _ _ _ ht, if_pos hxA, if_pos hxB, card_insert_of_notMem ht, pow_succ]
  have hf : (insert x T).filter (fun x => I x=1) = T.filter (fun x => I x=1) := by simp [Finset.filter_insert,he]
  rw [hf]
  ring

private lemma average_zero (U : Finset ℕ) (F : Finset (Finset ℕ)) (hF : ∀ A ∈ F, A ⊆ U)
    (Ω : Finset ℕ) (H : ℕ → ℕ → ℕ)
    (hI : ∀ j, ∀ A ∈ F, ∀ B ∈ F, ∃ x ∈ A ∩ B, H x j = 0)
    (f : Finset ℕ → ℝ) :
    ∑ T ∈ U.powerset, (-1:ℝ)^T.card * (𝔼 j ∈ Ω, f (T.filter fun x => H x j = 1)) *
      (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2 = 0 := by
  simp_rw [mul_expect, expect_mul]
  rw [← expect_sum_comm]
  exact expect_eq_zero fun j _ => zero_weight U F hF (fun x => H x j) (hI j) f

private lemma energy_bound (U : Finset ℕ) (F : Finset (Finset ℕ)) (hF : ∀ A ∈ F, A ⊆ U)
    (L : Finset ℕ → ℝ) (h0 : L ∅ = 2500)
    (hz : ∑ T ∈ U.powerset, L T * (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2 = 0)
    (hl : ∀ T ∈ U.powerset, T.Nonempty → -1000 ≤ L T)
    (h2 : ∀ T ∈ U.powerset, T.card = 2 →
      4/15 * (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) ≤ 1000 + L T) :
    13125*(F.card:ℝ)^2 + (∑ T ∈ U.powersetCard 2,
      (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) * (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2)
      ≤ 3750*2^U.card*(F.card:ℝ) := by
  let W (T : Finset ℕ) := (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2
  let c (T : Finset ℕ) : ℝ := if ∃ x ∈ T, 2*x ∈ T then 1875 else 3568
  have hn : ∅ ∈ U.powerset := mem_powerset.mpr (empty_subset _)
  have hW : W ∅ = (F.card:ℝ)^2 := by simp [W]
  have he : ∑ T ∈ U.powerset, (1000 + L T)*W T = 1000 * (2^U.card * (F.card:ℝ)) := by
    simp only [add_mul,sum_add_distrib,← mul_sum,W,hz,energy U F hF,add_zero]
  have hs : U.powersetCard 2 ⊆ U.powerset.erase ∅ := by
    intro T ht
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp ht
    exact mem_erase.mpr ⟨fun h => by simp [h] at hc,mem_powerset.mpr hsub⟩
  have ha : 4/15 * (∑ T ∈ U.powersetCard 2, c T * W T) ≤
      ∑ T ∈ U.powerset.erase ∅, (1000+L T)*W T := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs ?_)
    · apply sum_le_sum
      intro T ht
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (h2 T (mem_erase.mp (hs ht)).2 (mem_powersetCard.mp ht).2) (sq_nonneg _)
    · intro T ht _
      obtain ⟨hne,hmem⟩ := mem_erase.mp ht
      exact mul_nonneg (by linarith [hl T hmem (nonempty_iff_ne_empty.mpr hne)]) (sq_nonneg _)
  rw [sum_erase_eq_sub hn,h0,hW,he] at ha
  change 13125*(F.card:ℝ)^2 + (∑ T ∈ U.powersetCard 2, c T * W T) ≤ _
  linarith only [ha]

-- An unconditional refinement of the density bound by the pair biases.
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ Icc 1 n) → SumIntersecting F →
    13125*(F.card:ℝ)^2 + (∑ T ∈ (Icc 1 n).powersetCard 2,
      (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) * (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2)
      ≤ 3750*2^n*(F.card:ℝ)

theorem weighted_bound : H1 := by
  intro n F hF hI
  let U := Icc 1 n
  let N := 2 * (n.factorial * n.factorial)
  have hN : 0 < N := by have := Nat.factorial_pos n; unfold N; positivity
  have hpos (x : ℕ) (hx : x ∈ U) : 0 < x := (mem_Icc.mp hx).1
  have hfac (x : ℕ) (hx : x ∈ U) : x ∣ n.factorial :=
    Nat.dvd_factorial (hpos x hx) (mem_Icc.mp hx).2
  have hd (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) : x*y ∣ N :=
    dvd_trans (Nat.mul_dvd_mul (hfac x hx) (hfac y hy)) (dvd_mul_left _ _)
  have he (x : ℕ) (hx : x ∈ U) : 2*x ∣ N :=
    Nat.mul_dvd_mul_left 2 (dvd_trans (hfac x hx) (dvd_mul_right _ _))
  have hxN (x : ℕ) (hx : x ∈ U) : x ∣ N := dvd_trans (dvd_mul_left _ _) (he x hx)
  let H (i j : ℕ) := if j/(N/i)%3 = 1 then 1 else 0
  let raw (i j : ℕ) : ℤ :=
      if i=0 then 2500 else if i=1 then -2000 else
      if i=2 then (if j=1 then 747 else 272) else
      if i=3 then (if j=1 then 52 else if j=2 then 641 else -496) else
      if i=4 then (if j=1 then 308 else if j=2 then 591 else if j=3 then 856 else 933) else
      if i=5 then -385 else if i=6 then 45 else 0
  let f (S : Finset ℕ) : ℝ := raw S.card (S.filter fun x => x/S.gcd id%2 ≠ 0).card
  let Ω := range (3*N)
  let L (T : Finset ℕ) := (-1:ℝ)^T.card * (𝔼 j ∈ Ω, f (T.filter fun x => H x j = 1))
  have hn : Ω.Nonempty := nonempty_range_iff.mpr (by omega)
  have h0 : L ∅ = 2500 := by simp [L, f, raw, expect_const hn]
  have hcard : U.card = n := by simp [U, Nat.card_Icc]
  have can (j : ℕ) (A : Finset ℕ) (ha : A ∈ F) (B : Finset ℕ) (hb : B ∈ F) :
      ∃ x ∈ A ∩ B, H x j = 0 := by
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := hI A ha B hb
    have ht (a : ℕ) (hm : a ∈ A ∩ B) : a ∈ U := hF A ha (mem_inter.mp hm).1
    by_cases h1 : H x j = 1
    · by_cases h2 : H y j = 1
      · exact ⟨_,hz,grid_sum_free hN (hpos x (ht x hx)) (hpos y (ht y hy)) (hxN x (ht x hx))
          (hxN y (ht y hy)) (hxN _ (ht _ hz)) H (fun _ _ => rfl) j h1 h2⟩
      · exact ⟨y,hy,by unfold H at h2 ⊢; split_ifs at h2 ⊢ <;> first | contradiction | rfl⟩
    · exact ⟨x,hx,by unfold H at h1 ⊢; split_ifs at h1 ⊢ <;> first | contradiction | rfl⟩
  have hz := average_zero U F hF Ω H can f
  suffices h : 13125*(F.card:ℝ)^2 + (∑ T ∈ U.powersetCard 2,
      (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) * (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2)
      ≤ 3750*2^U.card*(F.card:ℝ) by rw [hcard] at h; exact h
  apply energy_bound U F hF L h0 hz
  · intro T ht hne
    have hs := mem_powerset.mp ht
    have hpt (x : ℕ) (hx : x ∈ T) := hpos x (hs hx)
    have hdt (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) := hd x (hs hx) y (hs hy)
    rcases (show T.card=1 ∨ T.card=2 ∨ 3 ≤ T.card by have := card_pos.mpr hne;omega) with h|h|h
    · exact singleton_score hN T h hpt hdt H (fun _ _ => rfl)
    · have hl : 4/15 * (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) ≤ 1000+L T :=
        level_two hN T h hpt hdt H (fun _ _ => rfl)
      split at hl <;> linarith only [hl]
    · exact high_score hN T h hpt hdt (fun x hx => he x (hs hx)) H (fun _ _ => rfl)
  · intro T ht ht2
    have hs := mem_powerset.mp ht
    exact level_two hN T ht2 (fun x hx => hpos x (hs hx))
      (fun x hx y hy => hd x (hs hx) y (hs hy)) H (fun _ _ => rfl)

theorem density_bound (n : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Icc 1 n) (hI : SumIntersecting F) :
    7 * F.card ≤ 2 * 2^n := by
  have hw := weighted_bound n F hF hI
  have hp : 0 ≤ ∑ T ∈ (Icc 1 n).powersetCard 2,
      (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) * (∑ A ∈ F, (-1:ℝ)^(T ∩ A).card)^2 := by
    refine sum_nonneg fun T _ => mul_nonneg ?_ (sq_nonneg _)
    split <;> norm_num
  by_cases he : F.card = 0
  · simp [he]
  have hpos : 0 < (F.card:ℝ) := by positivity
  have hr : 7 * (F.card:ℝ) ≤ 2*2^n := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hw,hp]
  exact_mod_cast hr



-- Divide the thirteen even positions into three classes. On the odd
-- positions couple three uniform subsets so that every pairwise overlap
-- together with its assigned even class is sum-free. On nine positions
-- use the weighted table below. On the remaining five use one common
-- subset with flips depending on the row. Finally average the resulting
-- three-set inequality on translates of the cube of even blocks.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/arxiv-2504.08938.R1.H2.lean#L82-L102 (via LTS Wiki)
private lemma sum_powerset_union {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (A : Finset α) {B : Finset α} :
    Disjoint A B → ∀ f : Finset α → β,
      ∑ T ∈ (A ∪ B).powerset, f T =
        ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, f (X ∪ Y) := by
  induction A using Finset.induction_on with
  | empty => intro _ f; simp
  | insert e A he ih =>
    intro hdisj f
    have heB : e ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self e A)
    have hdisj' : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hx => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hx)
    have heAB : e ∉ A ∪ B := by simp [he, heB]
    rw [Finset.insert_union, sum_powerset_insert heAB, sum_powerset_insert he,
      ih hdisj' f, ih hdisj' (fun T => f (insert e T))]
    congr 1
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    rw [Finset.insert_union]

private lemma cube_flip {U S : Finset ℕ} (hS : S ⊆ U) (f : Finset ℕ → ℕ) :
    ∑ X ∈ U.powerset, f ((X \ S) ∪ (S \ X)) = ∑ X ∈ U.powerset, f X := by
  let t := fun X : Finset ℕ => (X \ S) ∪ (S \ X)
  have ht : ∀ X ∈ U.powerset, t X ∈ U.powerset := by
    intro X hx
    exact mem_powerset.mpr (union_subset (sdiff_subset.trans (mem_powerset.mp hx))
      (sdiff_subset.trans hS))
  have he : ∀ X ∈ U.powerset, t (t X) = X := by
    intro X _
    ext i
    simp only [t, mem_union, mem_sdiff]
    tauto
  exact sum_bij' (fun X _ => t X) (fun X _ => t X) ht ht he he (fun _ _ => rfl)

private lemma small_to_large (n M : ℕ) (hn : n ≤ M) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A ⊆ Icc 1 n) (hI : SumIntersecting F)
    (h : ∀ f : Finset ℕ → ℕ, (∀ X, f X ≤ 1) →
      (∀ X Y, 0 < f X → 0 < f Y →
        ∃ x ∈ X ∩ Y, ∃ y ∈ X ∩ Y, x+y ∈ X ∩ Y) →
      4 * ∑ X ∈ (Icc 1 M).powerset, f X ≤ 2^M) :
    4 * F.card ≤ 2^n := by
  let U := Icc 1 n
  let V := Icc 1 M \ U
  have hs : U ⊆ Icc 1 M := Icc_subset_Icc_right hn
  have hV : Disjoint U V := disjoint_sdiff_self_right
  have he : U ∪ V = Icc 1 M := union_sdiff_of_subset hs
  let f := fun X : Finset ℕ => if X ∩ U ∈ F then 1 else (0:ℕ)
  have hsum := h f (by intro X; simp only [f]; split <;> omega) (by
    intro X Y hx hy
    have hX : X ∩ U ∈ F := by by_contra e; simp [f,e] at hx
    have hY : Y ∩ U ∈ F := by by_contra e; simp [f,e] at hy
    obtain ⟨x,hx',y,hy',z,hz',rfl⟩ := hI _ hX _ hY
    have sub : X ∩ U ∩ (Y ∩ U) ⊆ X ∩ Y := by
      intro t ht
      simp only [mem_inter] at *
      exact ⟨ht.1.1, ht.2.1⟩
    exact ⟨x,sub hx',y,sub hy',sub hz'⟩)
  have hcard : U.card = n := by simp [U]
  have hm : M = n + V.card := by
    have hc := card_union_of_disjoint hV
    rw [he, hcard] at hc
    simpa using hc
  have ht : U.powerset.filter (· ∈ F) = F := by
    ext X
    rw [mem_filter, mem_powerset]
    exact ⟨fun h' => h'.2, fun h' => ⟨hF _ h',h'⟩⟩
  have hT : ∑ X ∈ (Icc 1 M).powerset, f X = F.card * 2^V.card := by
    rw [← he, sum_powerset_union U hV]
    calc
      _ = ∑ X ∈ U.powerset, if X ∈ F then 2^V.card else 0 := by
        refine sum_congr rfl fun X hX => ?_
        have hstep : ∀ Y ∈ V.powerset, (X ∪ Y) ∩ U = X := by
          intro Y hY
          have h1 := mem_powerset.mp hX
          have h2 := disjoint_left.mp (hV.mono_right (mem_powerset.mp hY))
          ext i
          simp only [mem_inter, mem_union]
          exact ⟨fun h' => h'.1.resolve_right (h2 h'.2), fun h' => ⟨.inl h',h1 h'⟩⟩
        rw [sum_congr rfl (fun Y hy => show f (X ∪ Y) = (if X ∈ F then 1 else 0)
          by simp [f,hstep Y hy])]
        by_cases hx : X ∈ F <;> simp [hx, card_powerset]
      _ = _ := by rw [← sum_filter, ht]; simp
  rw [hT, hm, pow_add, ← mul_assoc] at hsum
  exact Nat.le_of_mul_le_mul_right hsum (by positivity)

-- The three traces off the fourth color have pairwise intersections
-- inside three different colors. Toggle disjoint pieces of the free
-- coordinates in the three copies of the fourth color.
private lemma couple_edge {E D R : Finset ℕ} {f : Finset ℕ → ℕ} (hi : (∀ X Y, 0 < f X → 0 < f Y → ∃ x ∈ X ∩ Y, ∃ y ∈ X ∩ Y, x+y ∈ X ∩ Y))
    (hd : Disjoint E D) (hr : R ⊆ D)
    {X Y A : Finset ℕ} (hx : X ⊆ E) (hy : Y ⊆ E) (ha : X ∩ Y ⊆ A)
    {J K U V : Finset ℕ} (hj : J ⊆ D) (hk : K ⊆ D)
    (hl : Disjoint J R) (hm : Disjoint K R)
    (hu : U ⊆ R) (hv : V ⊆ R) (hd' : Disjoint U V)
    (hs : (∀ x ∈ (A ∪ (J ∩ K) ∪ (R \ (U ∪ V))), ∀ y ∈ (A ∪ (J ∩ K) ∪ (R \ (U ∪ V))), x+y ∉ (A ∪ (J ∩ K) ∪ (R \ (U ∪ V)))))
    (S : Finset ℕ) (hS : S ⊆ R) :
    f (X ∪ (J ∪ ((S \ U) ∪ (U \ S)))) = 0 ∨
    f (Y ∪ (K ∪ ((S \ V) ∪ (V \ S)))) = 0 := by
  by_contra! h
  have ht : (X ∪ (J ∪ ((S \ U) ∪ (U \ S)))) ∩ (Y ∪ (K ∪ ((S \ V) ∪ (V \ S)))) ⊆
      A ∪ (J ∩ K) ∪ (R \ (U ∪ V)) := by
    intro z hz
    simp only [mem_inter, mem_union] at hz ⊢
    have hrx : (z ∈ S \ U ∨ z ∈ U \ S) → z ∈ R :=
      fun h' => h'.elim (fun p => hS (mem_sdiff.mp p).1) (fun p => hu (mem_sdiff.mp p).1)
    have hry : (z ∈ S \ V ∨ z ∈ V \ S) → z ∈ R :=
      fun h' => h'.elim (fun p => hS (mem_sdiff.mp p).1) (fun p => hv (mem_sdiff.mp p).1)
    rcases hz with ⟨h₁|h₁|h₁,h₂|h₂|h₂⟩
    · exact .inl (.inl (ha (mem_inter.mpr ⟨h₁,h₂⟩)))
    · exact (disjoint_left.mp hd (hx h₁) (hk h₂)).elim
    · exact (disjoint_left.mp hd (hx h₁) (hr (hry h₂))).elim
    · exact (disjoint_left.mp hd (hy h₂) (hj h₁)).elim
    · exact .inl (.inr ⟨h₁,h₂⟩)
    · exact (disjoint_left.mp hl h₁ (hry h₂)).elim
    · exact (disjoint_left.mp hd (hy h₂) (hr (hrx h₁))).elim
    · exact (disjoint_left.mp hm h₂ (hrx h₁)).elim
    · refine .inr (mem_sdiff.mpr ⟨hrx h₁, ?_⟩)
      have ne : z ∈ U → z ∉ V := fun h' => disjoint_left.mp hd' h'
      simp only [mem_sdiff] at h₁ h₂
      rw [mem_union]
      tauto
  obtain ⟨x,ex,y,ey,hxy⟩ := hi _ _ (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
  exact hs x (ht ex) y (ht ey) (ht hxy)

private lemma couple_row {E D R A B C : Finset ℕ} {f : Finset ℕ → ℕ}
    (hi : (∀ X Y, 0 < f X → 0 < f Y → ∃ x ∈ X ∩ Y, ∃ y ∈ X ∩ Y, x+y ∈ X ∩ Y))
    (hf : ∀ T, f T ≤ 1) (hd : Disjoint E D) (hr : R ⊆ D)
    {X Y Z : Finset ℕ} (hx : X ⊆ E) (hy : Y ⊆ E) (hz : Z ⊆ E)
    (ha : Y ∩ Z ⊆ A) (hb : Z ∩ X ⊆ B) (hc : X ∩ Y ⊆ C)
    (J K L U V W : Finset ℕ)
    (hrow : J ⊆ D ∧ K ⊆ D ∧ L ⊆ D ∧
      Disjoint J R ∧ Disjoint K R ∧ Disjoint L R ∧
      U ⊆ R ∧ V ⊆ R ∧ W ⊆ R ∧ Disjoint V W ∧ Disjoint W U ∧ Disjoint U V ∧
      (∀ x ∈ (A ∪ (K ∩ L) ∪ (R \ (V ∪ W))), ∀ y ∈ (A ∪ (K ∩ L) ∪ (R \ (V ∪ W))), x+y ∉ (A ∪ (K ∩ L) ∪ (R \ (V ∪ W)))) ∧
      (∀ x ∈ (B ∪ (L ∩ J) ∪ (R \ (W ∪ U))), ∀ y ∈ (B ∪ (L ∩ J) ∪ (R \ (W ∪ U))), x+y ∉ (B ∪ (L ∩ J) ∪ (R \ (W ∪ U)))) ∧
      (∀ x ∈ (C ∪ (J ∩ K) ∪ (R \ (U ∪ V))), ∀ y ∈ (C ∪ (J ∩ K) ∪ (R \ (U ∪ V))), x+y ∉ (C ∪ (J ∩ K) ∪ (R \ (U ∪ V))))) :
    (∑ S ∈ R.powerset, f (X ∪ (J ∪ S))) +
    (∑ S ∈ R.powerset, f (Y ∪ (K ∪ S))) +
    (∑ S ∈ R.powerset, f (Z ∪ (L ∪ S))) ≤ 2^R.card := by
  obtain ⟨hj,hk,hl,dj,dk,dl,hu,hv,hw,dv,dw,du,sa,sb,sc⟩ := hrow
  rw [← cube_flip hu (fun S => f (X ∪ (J ∪ S))),
    ← cube_flip hv (fun S => f (Y ∪ (K ∪ S))),
    ← cube_flip hw (fun S => f (Z ∪ (L ∪ S))),
    ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ ≤ ∑ _S ∈ R.powerset, (1:ℕ) := by
      apply sum_le_sum
      intro S hS
      have e₁ := couple_edge hi hd hr hy hz ha hk hl dk dl hv hw dv sa S (mem_powerset.mp hS)
      have e₂ := couple_edge hi hd hr hz hx hb hl hj dl dj hw hu dw sb S (mem_powerset.mp hS)
      have e₃ := couple_edge hi hd hr hx hy hc hj hk dj dk hu hv du sc S (mem_powerset.mp hS)
      have f₁ := hf (X ∪ (J ∪ ((S \ U) ∪ (U \ S))))
      have f₂ := hf (Y ∪ (K ∪ ((S \ V) ∪ (V \ S))))
      have f₃ := hf (Z ∪ (L ∪ ((S \ W) ∪ (W \ S))))
      omega
    _ = _ := by simp [card_powerset]

-- A single evaluation in a large base tests all the marginal counts.
private lemma digit_counts {b n t : ℕ} (ht : t < b) (a : ℕ → ℕ)
    (ha : ∀ i < n, a i < b)
    (h : ∑ i ∈ range n, a i * b ^ i = ∑ i ∈ range n, t * b ^ i) :
    ∀ i < n, a i = t := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have aux (c : ℕ → ℕ) :
        ∑ i ∈ range (n+1), c i * b ^ i =
          (∑ i ∈ range n, c (i+1) * b ^ i) * b + c 0 := by
      rw [sum_range_succ', sum_mul]
      simp only [pow_succ, mul_assoc, pow_zero, mul_one]
    rw [aux a, aux (fun _ => t)] at h
    have h0 : a 0 = t := by
      have he := congrArg (fun x => x % b) h
      simpa only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (ha 0 (by omega)), Nat.mod_eq_of_lt ht] using he
    rw [h0] at h
    have hs := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ht) (Nat.add_right_cancel h)
    rintro (_|i) hi
    · exact h0
    · exact ih (fun i => a (i+1)) (fun i h' => ha _ (by omega)) hs i (by omega)

private lemma sum_by_key {α : Type} (l : List α) (k w : α → ℕ) (n : ℕ)
    (hk : ∀ r ∈ l, k r < n) (f : ℕ → ℕ) :
    (l.map (fun r => w r * f (k r))).sum =
    ∑ i ∈ range n, (l.map (fun r => if k r = i then w r else 0)).sum * f i := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr := hk r (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    rw [ih (fun a h => hk a (List.mem_cons_of_mem _ h))]
    simp [ite_mul, hr]

private lemma packed_uniform {α : Type} (l : List α) (k w : α → ℕ) (n b t : ℕ)
    (hk : ∀ r ∈ l, k r < n) (hb : 1 < b) (ht : t < b)
    (hw : (l.map w).sum < b)
    (he : (l.map (fun r => w r * b^(k r))).sum * (b-1) = t * (b^n-1)) (f : ℕ → ℕ) :
    (l.map (fun r => w r * f (k r))).sum = t * ∑ i ∈ range n, f i := by
  let a := fun i => (l.map (fun r => if k r = i then w r else 0)).sum
  have ha : ∀ i < n, a i < b := by
    intro i _
    apply lt_of_le_of_lt _ hw
    unfold a
    clear hk he hw
    induction l with
    | nil => exact le_rfl
    | cons r l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (by split <;> simp) ih
  rw [sum_by_key l k w n hk (fun i => b^i)] at he
  have h : ∑ i ∈ range n, a i * b^i = ∑ i ∈ range n, t * b^i := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < b-1 by omega)
    rw [← mul_sum, mul_assoc, geom_sum_mul_of_one_le hb.le]
    exact he
  have hc := digit_counts ht a ha h
  rw [sum_by_key l k w n hk, mul_sum]
  exact sum_congr rfl fun i hi => congrArg (· * f i) (hc i (mem_range.mp hi))

private lemma even_odd_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (n*2), f i = (∑ i ∈ range n, f (i*2)) +
      ∑ i ∈ range n, f (i*2+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    omega

-- A bit mask on a list of distinct positions. The decoder preserves
-- intersections and lists every subset exactly once.
private lemma decode_masks :
    let d := fun l : List ℕ => l.foldr (fun x rec' t => if t.testBit 0 then insert x (rec' (t/2)) else rec' (t/2))
      (fun _ : ℕ => (∅ : Finset ℕ))
    ∀ l : List ℕ, l.Nodup →
    (∀ j, d l j ⊆ l.toFinset) ∧
    (∀ j k, d l j ∩ d l k = d l (j &&& k)) ∧
    (∀ f : Finset ℕ → ℕ, ∑ i ∈ range (2^l.length), f (d l i) =
        ∑ S ∈ l.toFinset.powerset, f S) := by
  intro d
  have cons (x : ℕ) (l : List ℕ) (j : ℕ) : d (x::l) j =
      if j.testBit 0 then insert x (d l (j/2)) else d l (j/2) := rfl
  intro l
  induction l with
  | nil => simp [d]
  | cons x l ih =>
    intro hl
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hs,ha,hf⟩ := ih hl
    have he : x ∉ l.toFinset := by simpa using hx
    have hx' (j : ℕ) : x ∉ d l j := fun h => he (hs _ h)
    refine ⟨?_,?_,?_⟩
    · intro j
      rw [cons, List.toFinset_cons]
      split
      · exact insert_subset_insert _ (hs _)
      · exact (hs _).trans (subset_insert _ _)
    · intro j k
      rw [cons, cons, cons, Nat.testBit_and, Nat.and_div_two, ← ha]
      ext y
      by_cases h : y = x
      · subst y
        cases hj : j.testBit 0 <;> cases hk : k.testBit 0 <;> simp [hx']
      · cases hj : j.testBit 0 <;> cases hk : k.testBit 0 <;> simp [h]
    · intro f
      rw [List.toFinset_cons, sum_powerset_insert he, List.length_cons,
          pow_succ, even_odd_sum, ← hf f, ← hf (fun S => f (insert x S))]
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [cons, Nat.testBit_zero, if_neg (by simp), Nat.mul_div_cancel _ (by decide : 0 < 2)]
      · apply sum_congr rfl
        intro i _
        rw [cons, Nat.testBit_zero, if_pos (by simp [Nat.add_mod]), show (i*2+1)/2 = i by omega]

-- Nonnegative weighted sums preserve the row inequalities.
private lemma weighted_rows {α : Type} (l : List α) (w f g h : α → ℕ) (m : ℕ)
    (hr : ∀ r ∈ l, f r + g r + h r ≤ m) :
    (l.map (fun r => w r * f r)).sum + (l.map (fun r => w r * g r)).sum +
      (l.map (fun r => w r * h r)).sum ≤ (l.map w).sum * m := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have e := Nat.mul_le_mul_left (w r) (hr r (List.mem_cons_self ..))
    rw [mul_add, mul_add] at e
    have q := ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons, add_mul]
    omega

private lemma uniform_rows (l : List (ℕ × ℕ × ℕ × ℕ)) (n b t : ℕ)
    (hb : 1 < b) (ht : t < b) (hp : 0 < t) (hbn : t * n < b) :
    let w := fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.2
    (l.map w).sum = t * n →
    (l.map (fun r => w r * b^r.1)).sum * (b-1) = t * (b^n-1) →
    (l.map (fun r => w r * b^r.2.1)).sum * (b-1) = t * (b^n-1) →
    (l.map (fun r => w r * b^r.2.2.1)).sum * (b-1) = t * (b^n-1) →
    ∀ (f g h : ℕ → ℕ) (m : ℕ),
    (∀ r ∈ l, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ f r.1 + g r.2.1 + h r.2.2.1 ≤ m) →
    (∑ i ∈ range n, f i) + (∑ i ∈ range n, g i) + (∑ i ∈ range n, h i) ≤ n*m := by
  intro w hw h1 h2 h3 f g h m hr
  have hl : (l.map w).sum < b := hw ▸ hbn
  have H := weighted_rows l w (fun r => f r.1) (fun r => g r.2.1) (fun r => h r.2.2.1)
    m (fun r a => (hr r a).2.2.2)
  have hf := packed_uniform l (fun r => r.1) w n b t (fun r a => (hr r a).1) hb ht hl h1 f
  have hg := packed_uniform l (fun r => r.2.1) w n b t (fun r a => (hr r a).2.1) hb ht hl h2 g
  have hh := packed_uniform l (fun r => r.2.2.1) w n b t (fun r a => (hr r a).2.2.1) hb ht hl h3 h
  rw [hf, hg, hh, hw, ← mul_add, ← mul_add, mul_assoc] at H
  exact Nat.le_of_mul_le_mul_left H hp

-- Each group consists of three upper bounds for overlaps (bit masks),
-- three sets of positions to flip, then rows (J,K,L,weight). Bits in
-- each mask run from 1 to 15 in odd steps followed by 23, low bit first.
-- The three geometric identities check all 1536 marginal totals.
-- No search or specification of the weights is used outside this lemma.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private lemma certified_table :
    ∃ T : List ((ℕ × ℕ × ℕ) × (Finset ℕ × Finset ℕ × Finset ℕ) × List (ℕ × ℕ × ℕ × ℕ)),
    let l := T.flatMap (fun p => p.2.2)
    let w := fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.2
    let b := (2:ℕ)^128
    let t := 1952093163015867504674348422
    (l.map w).sum = t * 512 ∧
    (l.map (fun r => w r * b^r.1)).sum * (b-1) = t * (b^512-1) ∧
    (l.map (fun r => w r * b^r.2.1)).sum * (b-1) = t * (b^512-1) ∧
    (l.map (fun r => w r * b^r.2.2.1)).sum * (b-1) = t * (b^512-1) ∧
    (∀ p ∈ T, ∀ r ∈ p.2.2, r.1 < 512 ∧ r.2.1 < 512 ∧ r.2.2.1 < 512 ∧
      (r.2.1 &&& r.2.2.1) &&& p.1.1 = (r.2.1 &&& r.2.2.1) ∧
      (r.2.2.1 &&& r.1) &&& p.1.2.1 = (r.2.2.1 &&& r.1) ∧
      (r.1 &&& r.2.1) &&& p.1.2.2 = (r.1 &&& r.2.1)) ∧
    (let H : List ℕ := [1,3,5,7,9,11,13,15,23]
     let d := H.foldr (fun x rec' t => if t.testBit 0 then insert x (rec' (t/2)) else rec' (t/2))
       (fun _ : ℕ => (∅ : Finset ℕ))
     let R : Finset ℕ := {17,19,21,25,27}
     let sf := fun S : Finset ℕ => ∀ x ∈ S, ∀ y ∈ S, x+y ∉ S
     ∀ p ∈ T,
       let U := p.2.1.1
       let V := p.2.1.2.1
       let W := p.2.1.2.2
       U ⊆ R ∧ V ⊆ R ∧ W ⊆ R ∧ Disjoint V W ∧ Disjoint W U ∧ Disjoint U V ∧
       sf ({2,8,20,26} ∪ d p.1.1 ∪ (R \ (V ∪ W))) ∧
       sf ({4,6,22,24} ∪ d p.1.2.1 ∪ (R \ (W ∪ U))) ∧
       sf ({10,12,14,16,18} ∪ d p.1.2.2 ∪ (R \ (U ∪ V)))) := by
  let T : List ((ℕ × ℕ × ℕ) × (Finset ℕ × Finset ℕ × Finset ℕ) × List (ℕ × ℕ × ℕ × ℕ)) := [
    ((146,452,224),({21,27},{25},{17,19}),
      [(446,65,384,4969908771497272898238592),(190,449,0,8537866662955899989257789),(190,449,128,71369848965080448386605175),
       (446,1,320,36358681503895823439410207),(254,257,64,45977836421383610249504325),(446,33,320,63075686763402605883866117),
       (414,193,160,119695954021550970549274785),(222,449,160,260238339633069531466526212),(94,1,224,2437046182903515537853534),
       (478,129,224,256685889202842897296494562),(494,209,256,179322296221176085861471946),(238,113,384,109403565779383330855894773),
       (310,73,128,239934682980844344368679639),(246,137,448,238721985603809588174602079),(54,297,192,212586972087042048493973669),
       (214,201,416,188667419516378099831507016),(342,137,480,42040510926004027430947418),(470,137,224,187218690683745009529012367),
       (102,281,64,168994401718917904821419236),(358,185,448,88139233840809956964271626),(38,57,336,358160403974276608517953871),
       (70,473,176,71274651495633634013903542),(506,229,256,551171466419839676122393816),(506,165,320,887009562287559966053815891),
       (250,165,448,470528540185753165432292257),(218,389,224,586054659292916780161345335),(474,133,480,1366038503722950724513003087),
       (234,437,192,1154189704634067608438188426),(234,501,144,227171497772313369325845611),(490,181,80,106143886311747668398958984),
       (234,437,80,570731960609486526910314385),(490,181,464,1594927066170065292345453780),(202,213,432,217414836004666081043229042),
       (458,149,496,1481767585682911401703588735),(498,173,448,1154703403385494794103182460),(466,205,416,409658895192378578846573003),
       (98,509,128,431199893751357547680542624),(354,253,384,1176789999779215090263567231),(226,93,400,193356975925221581204455927),
       (354,189,336,775303163236652414410781191),(226,445,80,380528237754695393861231978),(482,189,336,608285589186039869129042192),
       (194,221,432,114670233604347045186248932),(322,157,496,470325577332956102970759687),(450,157,240,442224939515570562620566863),
       (318,1,324,243247225601424666194043876),(190,385,68,220096302935341530759656162),(510,129,452,524144561179645113752472069),
       (254,481,132,235246217347910742968427215),(510,161,196,845595509406336831110986050),(254,161,452,399485592106908602845641851),
       (478,193,420,33873453250426837995717788),(158,385,228,215448259450435859685466376),(478,129,228,1171262712633379493625381791),
       (238,401,68,55509118151620383727859769),(46,49,324,594859963276424433660742952),(206,81,36,398438389977212509550175352),
       (174,241,148,320836064449825744535363685),(494,113,404,726522849715149677371169366),(238,497,148,675905508770958650408428519),
       (238,433,212,639893425722780815818375763),(494,177,468,872101990145961965717431287),(206,465,180,688551428476633080708084866),
       (462,145,500,710386252406607055692774313),(246,9,452,545214358865990978723340096),(118,489,132,1040921671954978815385724212),
       (502,233,388,1697155315372623106443675383),(310,169,452,483248650863322809352894406),(182,425,196,622285508881474465457589844),
       (502,169,324,254937847643244398230673039),(214,137,484,338136559068507762617046441),(230,89,260,345135992186306144090749840),
       (486,249,132,675925273712977946320196995),(358,217,404,729955402511001844211323450),(166,505,148,679494751401372444205547660),
       (102,505,148,275856838393710665525008558),(486,249,404,495614910789715983091855606),(422,185,468,900066191961585192115955364),
       (230,313,84,105737220951387822511843891),(102,441,212,1258030258609364666002323077),(486,185,212,54169478683722022853649582),
       (454,217,180,279699494749251824294953011),(198,473,180,761444425235260664037041833),(326,153,244,754681973720585368086571507),
       (70,409,244,868467125865691506916618312),(198,153,500,611224335147452522459087744),(140,17,246,512653174530893367309357825),
       (116,425,70,523425165559275502517534274),(20,201,294,495776259364100463366651040),(196,217,422,191062127258678563278685140),
       (452,217,438,474972161998056888427680730),(452,25,118,580257430574770527574329972),(68,153,502,310446276661480331314706245),
       (120,359,130,223883770719709796588678944),(248,487,130,223883770719709796588678944),(248,167,66,797338359341415768110968047),
       (504,167,322,880208118300692132232536608),(472,135,482,1952093163015867504674348422),(488,247,386,559466222917992205955533069),
       (8,23,226,461202159338710973877689121),(488,247,402,957921816805988679546073369),(232,183,466,824814578899841554948900714),
       (200,215,434,801220543282184045864645551),(456,151,370,1643103237457919314280016887),(304,239,386,814479032805698929284521298),
       (368,239,258,1137614130210168575389827124),(240,175,322,926720216811723971353806301),(496,175,450,676996258614073668385158030),
       (208,463,162,392138997210150540165415393),(464,143,354,604277857245366995040651715),(32,511,130,529937049694223971400682881),
       (160,191,322,145164827903451401088005513),(384,95,34,579604022647180755755337181),(320,223,418,830667724900258360930630099),
       (96,511,146,558475920019376004203655209),(480,255,274,1952093163015867504674348422),(288,191,338,1377334757001886217002108867),
       (224,447,210,1676352585529518221860365496),(64,479,178,417820166167914625247400238),(448,223,306,1121425438115609143743718323),
       (320,159,498,540394597637117326817902971),(448,159,242,40456361268578037786650762),(476,131,486,1594927066170065292345453780),
       (428,179,214,530501940066833060110250619),(460,147,502,838498919451599053422144497),(180,491,134,623324500494770420769690650),
       (372,235,390,179457896162985484770499070),(244,235,262,136908584788409554007105835),(500,235,390,1255318210243503165348700065),
       (372,171,454,1538301438363088054737137287),(244,427,70,24751977075931213122289356),(212,459,166,1140676824474449731735112985),
       (468,203,422,997197345978806739649026752),(148,395,230,1133611930617931240292599861),(340,11,358,339328185865632431275899814),
       (164,443,198,831100880963749168417212895),(292,251,406,1434776106406488650119199135),(484,251,150,517317056609378854555149287),
       (356,187,470,1214379331803997935385739307),(228,443,214,653460005095553446606461155),(484,187,470,737713831211869569288609115),
       (132,475,182,1069246931644049978932831213),(324,219,438,1256310873065265492949837243),(452,219,438,220810127952545123296830449),
       (132,155,502,429593578110529886584234042),(452,27,246,247402680503543781800923988),(174,240,385,195578942587654961486058724),
       (78,400,241,31011675372388859983776980),(22,264,97,161660561864340767129395191),(370,12,65,132664933505120341740519198),
       (478,64,165,179769977793952678869639269),(118,488,133,340022090098362835025596567),(214,456,165,709391753118898758918435922),
       (230,152,469,104826068069958736905400127),(38,504,149,1593932759041590896156394551),(422,248,277,269341508976436043957027403),
       (166,504,149,358160403974276608517953871),(294,184,469,794354837961966671728955654),(358,184,469,1052912256983942096039992641),
       (70,472,181,194999968037740787868176080),(320,158,499,207476451686233583572551714),(508,162,455,1059148407389635520115612779),
       (220,450,39,213571628240285339000220749),(52,362,135,1598169224675174707791275416),(180,490,7,939704420593379120979139725),
       (116,490,7,1012388742422488383695208697),(116,170,455,416279255034103618461605451),(20,458,39,556206930343433580128081635),
       (164,378,23,467532276956564889650674372),(164,506,151,653460005095553446606461155),(100,506,23,1298633157920314058067887267),
       (228,378,151,1298633157920314058067887267),(420,58,343,737713831211869569288609115),(36,442,215,1952093163015867504674348422),
       (420,186,471,1214379331803997935385739307),(356,58,471,737713831211869569288609115),(484,186,343,676531688450739354767546972),
       (132,474,183,197283750237659139561773654),(196,346,55,1506149974960402386919278039),(4,154,503,1641646886354387173359642177),
       (68,26,375,1641646886354387173359642177),(324,26,503,310446276661480331314706245),(452,154,119,173769701190164629098198040),
       (196,410,247,254881060796786554476385243)]),
    ((292,24,259),({17,27},{19,21},{25}),
      [(190,321,256,3423601293877960078692939),(142,307,352,390914245171448735495977216),(22,235,288,380408471820969300548043452),
       (262,379,160,554444910878031562179404877),(262,315,224,539288405832490001601599172),(150,43,368,530848738756726639547569858),
       (22,427,368,879175390573830797449339921),(142,307,360,789856200852000733134350538),(286,99,184,688599227418219315128953011),
       (30,419,376,530848738756726639547569858),(286,419,120,490135642996982560634418142),(30,291,504,1421244424259140865126778564),
       (286,291,248,530848738756726639547569858),(418,287,68,753261104039579784372676447),(386,319,100,889161730912851437788075191),
       (434,79,20,1262422878133041731667332424),(434,335,20,370027782088562941251677085),(402,367,52,1709583609171928515310941011),
       (26,39,364,192830679248104509011005167),(24,453,38,470528540185753165432292257),(152,357,294,199151462345326873292567955),
       (176,333,6,639711587707934515298531787),(128,61,102,787900182236283891661979724),(0,445,358,407371944481588497800747746),
       (48,397,86,143151804652270028658602923),(152,37,382,160987722369178322205769887),(31,257,240,867758760824776330822322931),
       (55,329,256,807036978812491937819290228),(39,409,64,639117322601252058059168705),(63,321,392,546242175291748472395793323),
       (47,465,264,651978459586099197855209934),(63,1,472,928039205273332308255421568),(47,403,320,812570794211097389674026675),
       (271,275,224,380408471820969300548043452),(143,51,352,1180770446023449468630327754),(15,435,352,380408471820969300548043452),
       (271,435,96,1571684691194898204126304970),(159,355,304,1952093163015867504674348422),(415,35,112,1952093163015867504674348422),
       (31,419,368,542069033685310067677438643),(439,267,64,974388571882223940096307653),(423,91,0,785816971299010771739697865),
       (167,347,256,240452670019739775658597048),(423,347,0,1157738325053900832945392768),(391,379,32,1397648252137835942494943545),
       (7,507,288,1571684691194898204126304970),(391,315,96,380408471820969300548043452),(439,331,16,977704591133643564578040769),
       (55,267,80,683854024864664592977369073),(407,107,48,1579014534122832133650289003),(279,491,48,373078628893035371024059419),
       (23,363,176,582611404735026341856538934),(431,339,8,1366776676721109656932162095),(303,339,136,585316486294757847742186327),
       (303,19,200,423464907819167349647882484),(399,371,40,1952093163015867504674348422),(15,499,296,1571684691194898204126304970),
       (143,307,360,771322716992418036044020668),(191,67,280,1373945255723691135240054367),(447,323,24,349396796448580440564266472),
       (447,3,88,1602696366567287064110081950),(191,259,344,578147907292176369434294055),(319,387,88,349396796448580440564266472),
       (319,3,216,349396796448580440564266472),(63,259,472,120645685604984511694238889),(319,259,216,1253299570118706623545815478),
       (287,483,56,1230864595924000421303539859),(287,99,184,721228567091867083370808563),(31,99,440,542265368505781106174586848),
       (3,383,416,1088412969713599975604338090),(299,215,4,295184824452459326321392261),(155,103,308,609545129215918814610689278),
       (163,95,260,1372489140368686748919011241),(419,351,4,1360013097740338517129398975),(291,479,4,296895240823069661223557186),
       (419,31,68,183687082421695345525088655),(163,287,324,579604022647180755755337181),(419,287,68,408392982853833642019860792),
       (387,127,36,889161730912851437788075191),(131,383,292,833475122070355577373665051),(3,511,292,863680193302267529070010332),
       (259,383,164,30205071231911951696345281),(131,63,356,1118618040945511927300683371),(387,319,100,1062931432103016066886273231),
       (435,79,20,319642502794262831755338913),(179,335,276,1582065380927304563422671337),(179,15,84,213905281842875009243495022),
       (179,271,340,156122500245687932008182063),(435,271,84,1632450660221604672919009509),(51,399,340,604277857245366995040651715),
       (403,367,52,242509553843938989363407411),(147,47,372,1709583609171928515310941011),(147,303,372,242509553843938989363407411),
       (403,303,116,1709583609171928515310941011),(171,87,268,1193359540492334586030060944),(171,343,268,758733622523532918644287478),
       (427,343,12,1011747140547306390240943659),(299,343,140,181612399945028195789117285),(427,279,76,940346022468561114433404763),
       (43,407,332,845850458623300245233513299),(299,23,204,463548798071073592322895217),(43,23,460,1027342205606082938473764084),
       (299,279,204,1011747140547306390240943659),(139,119,44,552857037450740799060853956),(395,119,44,1399236125565126705613494466),
       (11,247,300,434705123291886619172741984),(11,375,172,964531002273240086440752482),(267,375,172,373565716925204871420088884),
       (395,55,108,552857037450740799060853956),(139,311,364,1399236125565126705613494466),(267,439,108,1038356565769707563602521166),
       (267,55,236,540170880320955069651738372),(11,311,236,552857037450740799060853956),(443,71,28,681327690968484420605176951),
       (187,327,284,681327690968484420605176951),(443,327,28,1270765472047383084069171471),(315,71,156,440097747147124723138541372),
       (187,7,348,1079991172869905538956917135),(187,263,348,190774299177477545112254336),(315,391,92,830667724900258360930630099),
       (59,263,220,1079991172869905538956917135),(59,7,476,872101990145961965717431287),(315,263,220,681327690968484420605176951),
       (411,359,60,1728209392296157708085669478),(155,295,380,1342548033799948690063659144),(411,295,124,223883770719709796588678944),
       (283,423,124,1566431804519658486652338088),(283,39,252,385661358496209018022010334),(27,295,252,385661358496209018022010334),
       (27,39,508,1373601125271553977641332921),(413,33,98,700694873226691143422265937),(429,337,2,349396796448580440564266472),
       (397,369,34,653752401363997670961671362),(13,497,290,1276187654244908854265919903),(141,305,354,653752401363997670961671362),
       (189,321,18,493737137422999003007517759),(413,353,50,1251398289789176361252082485),(29,417,370,199209821834629093064238880),
       (133,121,290,268533564289370152607680773),(5,505,290,407371944481588497800747746),(261,505,34,589369628739195897143044458),
       (389,313,98,96133226043962548702368019),(5,441,354,694062904406502838672025345),(309,393,82,722235428231210253785564796),
       (157,321,298,653752401363997670961671362),(285,417,106,163520002548574899747156850),(173,337,266,907326636665338254076038246),
       (45,465,266,611563274953135226111053622),(301,81,138,354852344208970307978369133),(301,17,202,1439439988484974137364990597),
       (45,273,458,1114148169638820855826439336),(141,369,298,1298340761651869833712677060),(269,113,170,360288290608835534918898757),
       (13,49,490,675905508770958650408428519),(269,305,234,1298340761651869833712677060),(445,65,26,349396796448580440564266472),
       (189,65,282,880208118300692132232536608),(61,385,346,824814578899841554948900714),(61,1,474,742011004454311191247619237),
       (317,257,218,1038356565769707563602521166),(157,97,314,722100396489131516303982468),(157,33,378,576240365162738317408694592),
       (29,33,506,612082237863035437959521776),(285,289,250,1788573160467292604927191572),(393,373,38,285579537693573296377996753),
       (441,69,22,146252525072779923814320671),(49,461,262,1013039245812951277351631705),(305,397,70,663315752944101728462017604),
       (289,477,6,675647085742605832946214956),(257,253,38,507404704219862224797761673),(257,509,38,688580380916678818066297739),
       (257,445,102,260161238647760022967707582),(305,333,22,262891665304549197979232359),(305,141,86,839958016628228021277311676),
       (401,13,118,494452750824951950740974057),(401,365,54,560670424032596444090127206),(401,301,118,767602877892825929028951738),
       (17,429,118,109780103723319097330092655),(185,5,334,409774899460009302920208385),(153,293,366,594352097689757310726707704),
       (169,85,270,55850961119316506037135379),(425,341,14,424360121952285016789014110),(297,213,14,827038167836891344463068375),
       (41,469,270,934502869408276461604861249),(297,341,142,715280095718966857291071662),(169,21,334,1542318263555858201754140037),
       (425,277,78,1527733041063582487885334312),(297,21,206,409774899460009302920208385),(137,373,302,467873577295261898405566042),
       (393,373,46,1141607552746611249958529342),(9,117,430,645905891479112574630990135),(393,53,110,229409853839988077400826768),
       (137,53,366,725485963197072687624494902),(9,53,494,997197345978806739649026752),(265,309,238,1697212102219080950197963179),
       (441,325,30,1571684691194898204126304970),(57,197,286,527034209196387917859609810),(313,69,158,1327101387582224005142307241),
       (57,325,414,380408471820969300548043452),(185,261,94,1405579204130019570318052258),(313,389,94,78477816547795565175745017),
       (57,5,478,1044650481998510286266695160),(313,261,222,546513958885847934356296164),(153,357,318,527073340425851833017010619),
       (409,357,62,1225868360244688798364769848),(409,37,126,726224802771178706309578574),(281,421,126,594352097689757310726707704),
       (25,37,510,1064880637875510476158999961),(281,293,254,1357741065326110193947640718),(158,290,377,1709583609171928515310941011),
       (286,290,249,242509553843938989363407411),(130,318,353,721165520711147197860788968),(42,342,389,190360900490886778996274828),
       (10,502,293,633192827889222938192565678),(418,94,5,1198832058976287720301671975),(162,350,261,753261104039579784372676447),
       (34,478,261,1198832058976287720301671975),(290,478,5,753261104039579784372676447),(290,350,133,1198832058976287720301671975),
       (162,286,325,1198832058976287720301671975),(34,286,453,542426050564306461846202445),(386,382,37,1062931432103016066886273231),
       (2,510,293,1062931432103016066886273231),(258,510,37,889161730912851437788075191),(258,126,165,173769701190164629098198040),
       (258,382,165,889161730912851437788075191),(130,318,357,1230927642304720306813559454),(434,334,21,319642502794262831755338913),
       (50,462,277,319642502794262831755338913),(306,462,21,1632450660221604672919009509),(50,334,405,1632450660221604672919009509),
       (178,14,341,220029686183087259749971051),(178,270,341,1732063476832780244924377371),(146,110,309,242509553843938989363407411),
       (146,366,309,1467074055327989525947533600),(402,366,53,242509553843938989363407411),(18,494,309,242509553843938989363407411),
       (274,494,53,1709583609171928515310941011),(274,366,181,242509553843938989363407411),(146,302,373,242509553843938989363407411),
       (18,430,373,1709583609171928515310941011),(170,86,269,197084829196286796568660043),(170,342,269,184895725771774080419859616),
       (426,342,13,197084829196286796568660043),(42,470,269,381980554968060876988519659),(298,470,13,1570112608047806627685828763),
       (42,342,397,1379751707556919848689553935),(170,22,333,1570112608047806627685828763),(426,278,77,1755008333819580708105688379),
       (298,22,205,381980554968060876988519659),(138,374,301,1318900335126644566481782744),(394,374,45,633192827889222938192565678),
       (266,502,45,1318900335126644566481782744),(138,310,365,633192827889222938192565678),(394,310,109,1318900335126644566481782744),
       (10,438,365,1318900335126644566481782744),(266,438,109,633192827889222938192565678),(186,70,285,104306571485417558167820337),
       (186,326,285,1513970529508554550644333341),(442,326,29,314252717862777654909207690),(58,454,285,333816062021895395862194744),
       (314,454,29,1166458900561965525901351134),(58,326,413,123869915644535299120807391),(442,6,93,1166458900561965525901351134),
       (186,262,349,333816062021895395862194744),(442,262,93,471381544591124323863789598),(58,390,349,347511628946589024742982207),
       (314,6,221,785634262453901978772997288),(58,262,477,1146895556402847784948364080),(154,358,317,1149758770651060608646550774),
       (410,358,61,802334392364806896027797648),(26,486,317,802334392364806896027797648),(282,486,61,1149758770651060608646550774),
       (154,38,125,802334392364806896027797648),(410,294,125,1149758770651060608646550774),(26,38,509,956928091402956099635545607),
       (282,294,253,802334392364806896027797648),(280,356,191,213571628240285339000220749),(280,36,255,470528540185753165432292257),
       (24,36,511,1481564622830114339242056165),(280,292,255,797464454404075834809543159)]),
    ((146,268,224),({21,27},{25},{17,19}),
      [(510,97,264,582353092429885559810890303),(494,209,280,174146026933579775724275823),(122,229,392,136739059425838631436087779),
       (106,245,280,404001880358596593710018232),(362,245,152,77615806918821344472159751),(106,501,152,831720311592633543599364664),
       (362,245,408,1319223825547812732735011169),(382,225,140,867188480178430845222929026),(382,225,396,1084904682837436659451419396),
       (254,481,12,940346022468561114433404763),(190,417,76,1011747140547306390240943659),(350,65,428,717518339495097658979306750),
       (350,193,172,613996443817422546813507056),(366,113,156,320836064449825744535363685),(366,241,156,234417466099407682931813817),
       (366,241,412,1396839632466634077207170920),(430,49,348,681327690968484420605176951),(46,433,220,190774299177477545112254336),
       (302,177,476,1079991172869905538956917135),(174,433,92,1121425438115609143743718323),(334,81,188,1079693125925934567895326343),
       (334,209,188,872400037089932936779022079),(14,401,252,378436053658642572602530106),(14,145,508,578492037744313527033015501),
       (398,145,380,609545129215918814610689278),(60,353,14,700694873226691143422265937),(172,145,350,53669743649028107337869330),
       (332,209,190,726224802771178706309578574),(120,487,138,1103217616862514208553628297),(376,231,394,447004866903298107745280054),
       (248,231,266,433203251397394024487256554),(440,167,74,274546685373759604330843767),(344,199,426,1681678197538480135428039199),
       (40,375,10,613996443817422546813507056),(168,55,74,859065245244171635961756094),(72,471,170,882833739494358033185817063),
       (168,503,26,624991775433643499532041181),(104,503,154,1327101387582224005142307241),(40,439,218,913736597246159941071827256),
       (168,183,346,468036142338052369180551147),(424,183,346,659242441777973580544896561),(136,471,58,990358924735025150521460320),
       (328,215,442,855687795281224132488310610),(60,483,142,721228567091867083370808563),(380,227,142,353923938340692796883073006),
       (380,227,398,1598169224675174707791275416),(316,163,206,764214274051292002013700211),(60,419,206,389039747576848236814921779),
       (316,163,462,1187878888964575502660648211),(348,195,174,1435853682296092845203278562),(92,451,174,213571628240285339000220749),
       (348,195,430,516239480719774659471069860),(156,387,110,916300820600761890574297350),(492,115,270,961739332488274537032351794),
       (492,115,286,990353830527592967641996628),(108,499,30,380408471820969300548043452),(364,243,158,380408471820969300548043452),
       (364,243,414,1571684691194898204126304970),(300,51,222,288240157927345834425381516),(300,51,478,483082559065072201618639152),
       (300,179,222,1117339046202673735892670742),(428,179,350,304252176746360708671427061),(332,211,190,704630875349434518119812850),
       (76,467,190,521237484895254280244956998),(332,211,446,521237484895254280244956998),(460,211,62,726224802771178706309578574),
       (12,403,254,594352097689757310726707704),(268,147,510,887212525140357028515348461),(378,68,393,26005542381250227732769361),
       (318,0,461,1523950211642668758060444930),(318,96,141,184895725771774080419859616),(62,480,141,559525356063181238667667348),
       (126,480,141,1207672081180912185586821458),(254,480,13,184895725771774080419859616),(62,32,205,787829637800032234345113392),
       (62,416,205,604738169152654031661567682),(190,160,333,381980554968060876988519659),(94,448,173,1525897774651319557922811826),
       (110,368,157,1528334820834223073460665360),(110,496,157,423758342181644431213683062),(238,496,29,471381544591124323863789598),
       (430,48,349,1270765472047383084069171471),(302,48,477,65451126390474295320616830),(46,432,221,1166458900561965525901351134),
       (302,176,477,739746480222545424405367512),(174,432,93,314252717862777654909207690),(78,464,189,1921081487643478644690571442),
       (14,16,509,995165071612911405038802815),(398,144,381,584063159347530982894758955),(188,288,79,141129975120461041066352143),
       (284,128,239,304290656626821489991974461),(300,144,95,53669743649028107337869330),(396,144,383,146083552893638254241319780),
       (296,54,475,533916990217009117178137947),(40,182,475,424360121952285016789014110),(296,182,475,993816050846573370707196365),
       (8,150,507,1490891003677156530796659301),(392,150,379,206321098541924419401303878),(444,2,335,824814578899841554948900714),
       (252,354,15,1952093163015867504674348422),(508,98,271,892944755626231984558735643),(124,482,143,1952093163015867504674348422),
       (60,418,207,141129975120461041066352143),(188,418,79,1810963187895406463607996279),(444,162,335,892944755626231984558735643),
       (156,322,47,1035792342415105614100051072),(92,322,175,916300820600761890574297350),(92,450,175,822220714174820275099830323),
       (220,450,47,916300820600761890574297350),(28,258,239,770555284397226405391426024),(284,2,495,770555284397226405391426024),
       (28,130,495,319645126002504883091926952),(76,338,175,213571628240285339000220749),(236,370,31,1952093163015867504674348422),
       (108,498,159,1571684691194898204126304970),(428,50,351,1117339046202673735892670742),(44,306,223,1952093163015867504674348422),
       (300,50,479,9761656171747625399787682),(172,434,95,1898423419366839397336479092),(12,466,191,673640896900071689515127712),
       (204,338,63,1738521534775582165674127673),(140,274,127,359655181133923593241540529),(12,402,255,684100168426038504432513006),
       (140,146,383,1079784807351050544123450068)]),
    ((146,193,224),({21,25},{27},{17,19}),
      [(511,192,129,167228812490706165692483148),(255,0,449,428142951373198746613903492),(255,128,449,385863188711936847885037527),
       (127,96,385,314183179005918147466711762),(255,32,321,1138087022930731910175407403),(383,160,65,627709727646507945824799986),
       (127,160,449,942402880401298681861028777),(95,192,417,557273490880945979208666751),(479,64,161,688413893022698930279192012),
       (223,128,353,1230927642304720306813559454),(495,80,1,951244358694095553784997943),(367,208,129,843381648002813410596655013),
       (239,112,257,976046581507933752337174211),(111,240,385,976046581507933752337174211),(111,208,273,976046581507933752337174211),
       (239,208,401,132664933505120341740519198),(367,240,17,492834950435043968793133288),(239,496,145,843381648002813410596655013),
       (367,48,209,615876564578010125284560121),(495,176,209,1000848804321771950889350479),(335,80,177,1000848804321771950889350479),
       (207,16,369,663611670208860731727015744),(463,144,241,1168276707125670160200400357),(87,136,481,317731086289028744708111070),
       (359,56,209,335367794116085428500437822),(231,184,337,104826068069958736905400127),(327,152,113,607151149397907960652577194),
       (71,152,497,663611670208860731727015744),(455,24,241,497923719721021930013785842),(507,100,1,1000848804321771950889350479),
       (507,228,129,941482702522347928385210261),(123,164,321,584673054667764341667221120),(379,164,193,1171735965818669934692748676),
       (251,164,449,195684142529433228314378626),(91,68,289,1051028619194940701477618555),(219,68,417,158595854840245494554169614),
       (219,196,289,613431855335691981138747668),(107,244,257,976046581507933752337174211),(235,116,385,466284459914360643384403725),
       (235,212,401,509762121593573108952770486),(491,116,145,976046581507933752337174211),(235,244,273,976046581507933752337174211),
       (363,52,81,976046581507933752337174211),(107,180,465,976046581507933752337174211),(491,180,81,976046581507933752337174211),
       (459,212,49,211403399117574088908018482),(203,212,305,1230927642304720306813559454),(459,20,241,254881060796786554476385243),
       (99,188,465,976046581507933752337174211),(227,188,337,976046581507933752337174211),(253,128,323,31011675372388859983776980),
       (493,176,83,211497878471550129379630431),(333,16,243,293316421194095367908529863),(357,152,83,576504275339140075389355357),
       (509,130,195,757675348785141092721339220),(253,98,387,471561673523598295599605502),(253,226,259,1449519814119880349090965940),
       (125,34,451,1952093163015867504674348422),(221,66,419,509762121593573108952770486),(477,194,35,663937634752948206334608248),
       (221,194,291,567558353194072866860495686),(93,2,483,356723299718799544334021684),(221,130,483,874772688228221528861082250),
       (365,242,3,533916990217009117178137947),(109,242,387,681446877154681855179105212),(493,114,131,1449519814119880349090965940),
       (493,50,67,291075470424437026203752051),(461,82,163,684100168426038504432513006),(365,82,147,481524608432873824026915211),
       (237,114,275,502573348895987155583382482),(109,242,403,736729295644176532317105263),(237,498,19,380408471820969300548043452),
       (365,178,83,936651564365984563469295264),(109,50,467,533916990217009117178137947),(237,434,83,53669743649028107337869330),
       (237,178,339,1015441598649882941205053158),(333,210,51,872308355664816960550898354),(333,82,179,786468386156955176214920205),
       (205,210,307,1079784807351050544123450068),(77,18,371,1079784807351050544123450068),(77,146,499,872308355664816960550898354),
       (205,18,499,872308355664816960550898354),(325,90,163,37633697927409459809820442),(69,154,355,136676575471315702216508205),
       (441,102,3,234155946748189376733722781),(377,230,3,1153008550678280150778710714),(505,102,131,502573348895987155583382482),
       (249,230,387,799084612337587353895637708),(505,166,67,799084612337587353895637708),(249,166,323,1153008550678280150778710714),
       (345,70,35,1288155528262919298339740174),(473,198,163,720597175068846431479244488),(89,134,483,720597175068846431479244488),
       (217,134,355,940643899316330273596757967),(473,134,227,290852088630690799598345967),(233,246,259,502573348895987155583382482),
       (73,86,419,1442331041422294395721577936),(329,214,163,509762121593573108952770486),(201,214,291,1384534809821794637813852736),
       (489,118,19,1069111342298911048542922488),(489,118,147,882981820716956456131425934),(233,246,275,1449519814119880349090965940),
       (105,182,339,533916990217009117178137947),(105,54,467,1418176172798858387496210475),(201,86,307,312677292397286312384110443),
       (457,214,51,57796231600499757907725200),(201,150,371,254881060796786554476385243),(225,190,323,382805357303483735434032257),
       (353,190,83,173769701190164629098198040),(97,190,339,402734574148975446291157317),(481,190,211,992783530373243693850960808),
       (193,158,371,617427294868030406074513111)]),
    ((292,280,192),({17,27},{25},{19,21}),
      [(126,193,24,744421081834955319087526964),(350,97,184,169186739612745735150527429),(350,97,440,451391640090601563731007187),
       (378,197,272,814479032805698929284521298),(226,477,256,170686150248742069133902445),(194,509,32,554444910878031562179404877),
       (74,117,424,71612448015985084348316615),(250,453,24,210799150782731255172884694),(506,197,260,234468030460874611664587341),
       (210,237,36,315812264223075904578772744),(66,381,420,1483177317302767449685608793),(82,333,180,222397814554721935634268712),
       (82,365,436,627589049204888858837584686),(338,109,436,1324504113810978645836763736),(210,493,308,1059180974239050109514825454),
       (330,213,300,472935035882423459995309021),(330,117,428,1234574823520769845695041672),(202,245,300,151251650190636833757159270),
       (202,501,300,893201353650920591749138147),(378,69,156,478739250360863575717720510),(250,453,284,1270765472047383084069171471),
       (90,101,444,213571628240285339000220749),(346,101,444,1738521534775582165674127673),(218,485,316,1366038503722950724513003087),
       (474,229,316,586054659292916780161345335),(376,197,278,162540262312620706865409224),(496,205,262,802145332414506673315610882),
       (432,13,326,664662558222881412416247614),(352,93,6,636734489565327156429601679),(96,349,390,517317056609378854555149287),
       (192,221,294,979297463836640591267026245),(304,141,342,359744463394295173932621694),(208,333,54,418382539211093591156113332),
       (80,205,310,392138997210150540165415393),(336,237,310,1559954165805716964508933029),(208,493,54,892912188776817395159522968),
       (144,173,374,109780103723319097330092655),(392,181,366,251022210534054543929935658),(184,133,350,306610555445323529327793961),
       (216,229,318,45258640409217645015184239),(216,485,318,586054659292916780161345335),(152,421,126,631516262554931487638062144),
       (408,165,382,594555060542554373188240274),(86,104,417,317731086289028744708111070),(194,380,293,255968903023628499595509513),
       (114,460,277,1120599597401229639598574695),(114,332,405,319642502794262831755338913),(82,332,437,693396743018688445596292792),
       (122,324,269,225499192324688256698776100),(74,372,429,1656596944280172623737352863),(202,500,301,633192827889222938192565678),
       (122,324,413,1589854911265340616539484543),(90,356,445,1738521534775582165674127673),(200,500,295,357166096845802212328894642),
       (352,220,263,574758406013981287672239555),(304,140,343,364077942163093951519994295),(80,364,439,1289539200328329595262623806),
       (208,492,55,248659437817805978193296729),(400,172,375,310446276661480331314706245),(136,500,303,961734238280842354152888102),
       (184,452,287,824814578899841554948900714),(312,4,479,1942331506844119879274560740),(184,388,351,435006670174493402375643413),
       (440,132,351,399747446638700366406034267),(216,484,319,1320779863313733079497818848),(152,420,383,726224802771178706309578574)]),
    ((296,452,256),({17},{25},{19,21,27}),
      [(158,97,416,27061294393503129677941035),(150,41,480,246320946489360396204641326),(102,409,320,153078438249911719623229532),
       (438,9,200,295714165733027046721507811),(262,121,424,597286277935355774412659243),(466,45,480,297693201877552356525756591),
       (114,269,200,511851062820375033320434814),(370,13,456,792977853968034141517126751),(210,301,232,567338268381993865180962542),
       (466,301,488,617152016741047710464434142),(66,317,488,396526540048052471190698735),(450,61,488,938414606226767323019215545),
       (190,321,388,254937847643244398230673039),(222,289,484,163520002548574899747156850),(134,313,484,252036075276772021155390086),
       (54,73,396,237716796180088842380339029),(438,73,140,903292282892408463662302111),(438,329,396,629471683998342002842589997),
       (374,393,332,1106242704392567259440835123),(246,265,460,924750957409784566200584338),(470,265,236,492227814698059366277510918),
       (150,297,492,466859533294762327312549616),(470,297,236,366837430546112269684245176),(470,297,492,905809227087950859183579961),
       (230,25,204,476797224397487522110509546),(390,25,364,139576256963081380756734398),(6,185,108,360879559795419142010973300),
       (198,313,492,579424402633154318178218845),(284,161,358,621055438050530993942960609),(52,329,398,353923938340692796883073006),
       (436,329,142,161660561864340767129395191),(180,9,206,389064241927717962925518047),(500,265,462,535114390908023572196253166),
       (20,489,302,543414154759058981439070343),(276,105,174,302667852479489320470849111),(148,361,430,264579064455709368311389955),
       (404,361,430,525368726361270902260898472),(84,425,110,806382488575117536699224304),(468,41,494,954895817037060765025321670),
       (100,281,78,424360121952285016789014110),(100,281,462,229099883143268429817447045),(4,249,302,310446276661480331314706245),
       (452,313,238,254881060796786554476385243),(374,392,321,229333085417371252831719899),(210,268,361,9761656171747625399787682),
       (446,320,389,1761732262524980725678073594),(302,272,453,66904383532942245991446945),(310,456,269,962632860755057493998533004),
       (374,392,77,197084829196286796568660043),(342,296,493,642403167954474535767210638),(214,296,237,460959583668838485076686004),
       (422,344,397,572341455458947655984794487),(486,24,205,177544801095120361679147689),(230,24,461,428142951373198746613903492),
       (326,280,493,848730411392554483830451780),(390,376,173,297933264918598396474849093),(134,312,493,460959583668838485076686004),
       (454,312,237,1491133579347029019597662418),(20,360,39,356695818549274479740545404),(132,376,423,255968903023628499595509513),
       (308,328,399,1952093163015867504674348422),(436,264,463,1790432601151526737544953231),(372,392,335,234333828489793965166712065),
       (244,8,207,1790432601151526737544953231),(500,8,463,161660561864340767129395191),(340,136,367,806382488575117536699224304),
       (276,488,303,608136464369384389940360961),(148,360,431,553902167942226896070358606),(84,424,367,1145710674440749967975124118),
       (340,424,111,806382488575117536699224304),(212,40,239,811416338541417772939235437),(484,280,207,20530586743879726063043048),
       (260,376,431,1398190995073640608603989816),(324,440,111,385336013289121680409804934)]),
    ((10,17,224),({21,25},{17,19,27},∅),
      [(254,481,16,146141768899329353757510652),(182,489,8,367757336301829707849553867),(102,377,8,96133226043962548702368019),
       (230,249,8,121425923948965591190264441),(118,73,24,571149400962525854263027643),(54,137,344,248984326162605488511081287),
       (374,105,152,419432544009642195833133357),(54,41,472,750876399489446343444385426),(182,169,344,832683207567070150552909290),
       (98,253,264,267898459016790189613019518),(98,125,392,1073069829339399420539824509),(370,77,152,623324500494770420769690650),
       (498,237,24,76326732987074635586642649),(338,205,56,348149938198831712346749144),(152,391,114,234212912975252115228369862),
       (112,495,18,1025372946204143533320542121),(112,111,402,317175087595805156743117023),(176,431,82,385661358496209018022010334),
       (400,15,114,335119560814168976805280699),(176,495,10,926720216811723971353806301),(80,79,426,270414965477387369246309223),
       (32,127,394,479715349908425863608526247),(32,63,202,425123706803838815109990007),(160,191,330,429593578110529886584234042),
       (192,351,42,96133226043962548702368019),(0,159,362,268533564289370152607680773),(0,31,490,1276187654244908854265919903),
       (112,111,410,609545129215918814610689278),(48,431,90,1566431804519658486652338088),(48,47,474,242509553843938989363407411),
       (144,463,58,569595241070691813987472709),(16,143,378,729151073603707020693457524),(16,271,250,163520002548574899747156850),
       (144,143,378,508884128443474391610146528),(182,392,89,129367110265493180814295421),(192,222,299,214108510447726455293229542),
       (16,14,507,461202159338710973877689121),(383,64,145,132664933505120341740519198),(127,96,401,695507103608650675346607883),
       (511,224,17,1004507153327963769000265528),(351,64,177,951244358694095553784997943),(247,488,9,621449195002493622054045774),
       (359,216,9,1330643968013373882620302648),(103,216,265,621449195002493622054045774),(359,88,137,286081400886408193553607952),
       (103,88,393,562400289940118272813903447),(503,200,25,1952093163015867504674348422),(183,136,345,448579978832442894431708343),
       (119,232,281,662553962687537909411724616),(375,104,153,662553962687537909411724616),(119,360,153,626985237640791685850899190),
       (119,104,409,662553962687537909411724616),(87,456,57,280068549141911251757379496),(343,72,185,1289539200328329595262623806),
       (87,72,441,662553962687537909411724616),(251,484,17,454751059252859766880949606),(475,68,49,716463146599431080909790892),
       (219,452,49,495965284413891524548918134),(99,252,265,976046581507933752337174211),(115,76,409,1289539200328329595262623806),
       (115,364,153,662553962687537909411724616),(243,236,281,1289539200328329595262623806),(339,76,185,662553962687537909411724616),
       (467,204,57,688852812739738577831351420),(211,204,313,1263240350276128926842997002),(381,98,147,587586733866037224516007277),
       (509,226,19,502573348895987155583382482),(477,66,51,276706264563382067262149719),(349,66,179,1165624776858912328459428217),
       (85,202,299,354597386505440130283128437),(357,250,11,1375588887676727429284993065),(101,122,395,1053169775931268441486485549),
       (229,250,267,576504275339140075389355357),(325,218,43,1078468018546739694529128465),(325,90,171,835991446541718350335399515),
       (69,90,427,248659437817805978193296729),(197,218,299,873625144469127810145219957),(117,74,411,62355316693410821578532445),
       (373,234,27,1153008550678280150778710714),(373,106,155,799084612337587353895637708),(117,362,155,353923938340692796883073006),
       (117,106,411,1153008550678280150778710714),(501,234,27,322419111745458987798507516),(245,234,283,476665500592128366097130192),
       (181,426,91,1952093163015867504674348422),(341,202,59,996809388921836356959947599),(341,74,187,761584856058374807759077723),
       (85,330,187,469342786246345499054481731),(85,74,443,1128152990264081875336738254),(213,458,59,354597386505440130283128437),
       (213,202,315,600686387588591017431272386),(121,102,403,1215363867371690972357243159),(217,70,307,559631063267530648166787911),
       (217,454,51,451818200432006582910802544),(97,254,267,1375588887676727429284993065),(353,126,139,1778323461825702875576150382),
       (481,254,11,576504275339140075389355357),(65,222,299,509762121593573108952770486),(449,222,43,873625144469127810145219957),
       (129,158,363,255968903023628499595509513),(369,110,155,799084612337587353895637708),(113,110,411,736729295644176532317105263),
       (497,238,27,476665500592128366097130192),(241,238,283,1475427662423739138577218230),(49,174,347,939053917202916227322716717),
       (177,174,347,1013039245812951277351631705),(81,206,315,1128152990264081875336738254),(337,78,187,721165520711147197860788968),
       (81,78,443,823940172751785629337610168),(465,206,59,600686387588591017431272386),(209,206,315,223253785163194611906337782),
       (145,142,379,1745772064473943085273044544)]),
    ((292,193,256),({17,27},∅,{19,21,25}),
      [(458,309,228,254881060796786554476385243),(370,269,196,403125875047942600647011823),(248,5,198,497667781557347915487444877),
       (144,365,422,763833689778382201746636530),(352,413,70,740600267436559060572507188),(64,445,102,904031742131823590044661116),
       (64,316,487,630241254716129289382287068),(383,384,65,1191718501864239217109029238),(511,256,193,780357197197197569981599746),
       (95,288,481,167228812490706165692483148),(351,288,225,781841622788564081724517685),(479,32,225,26176502285103360153827627),
       (335,304,225,951244358694095553784997943),(207,304,481,1000848804321771950889350479),(203,308,481,466284459914360643384403725),
       (123,132,325,753261104039579784372676447),(379,388,69,780357197197197569981599746),(507,4,197,9761656171747625399787682),
       (251,260,453,1301657961233574509479020190),(347,420,101,1000848804321771950889350479),(219,292,485,684100168426038504432513006),
       (75,436,357,721165520711147197860788968),(75,52,485,976046581507933752337174211),(459,308,229,1485808703101506861289944697),
       (371,140,69,372651353481082580797110968),(371,396,69,799084612337587353895637708),(371,268,197,780357197197197569981599746),
       (243,12,453,41104767685044287357678842),(499,268,197,1161974309646922309292960994),(339,428,101,951244358694095553784997943),
       (211,300,485,291946413081895247904661205),(451,316,229,466284459914360643384403725),(61,256,323,385267579661714758477828471),
       (349,256,227,786468386156955176214920205),(93,416,355,874772688228221528861082250),(185,324,391,136739059425838631436087779),
       (377,132,71,799084612337587353895637708),(121,388,327,736729295644176532317105263),(505,260,199,650435201782292995195328232),
       (265,116,39,254881060796786554476385243),(393,372,167,295496218735694880936995559),(73,436,359,509762121593573108952770486),
       (329,436,103,721165520711147197860788968),(177,332,391,939053917202916227322716717),(113,140,327,1215363867371690972357243159),
       (369,396,71,1153008550678280150778710714),(497,12,199,1301657961233574509479020190),(241,12,455,476665500592128366097130192),
       (337,172,103,230078837982948355924208975),(337,428,103,1000848804321771950889350479),(465,44,231,1351406775427276487243076036),
       (209,300,487,1321851908299738215292061354),(33,476,263,1377334757001886217002108867),(161,92,135,353923938340692796883073006),
       (161,348,391,876300186387112645915543926),(1,508,39,357166096845802212328894642),(129,380,423,1696124259992239005078838909),
       (65,444,359,1442331041422294395721577936),(449,316,231,600686387588591017431272386)]),
    ((296,24,259),({17},{19,21},{25,27}),
      [(6,507,296,380408471820969300548043452),(6,123,424,1210805131399479062115331670),(262,315,232,261073568369990166480685130),
       (54,11,472,152531872648104341280302539),(278,107,184,373078628893035371024059419),(150,299,376,465554390631079152246180211),
       (278,427,120,1048165795366105494102719145),(22,43,504,530848738756726639547569858),(278,299,248,530848738756726639547569858),
       (306,79,136,99612816611175572005367862),(39,89,136,388140526433466000792270320),(167,25,328,581425812023465812601413081),
       (39,475,264,449863151983092557395228667),(423,283,72,8537866662955899989257789),(295,411,72,826212187025405192821067044),
       (263,123,168,741288031616388442559016752),(135,59,104,1208820308572953332209691124),(135,315,360,390914245171448735495977216),
       (263,443,104,467532276956564889650674372),(263,59,232,743272854442914172464657298),(7,315,232,380408471820969300548043452),
       (183,267,344,206321098541924419401303878),(311,11,216,349396796448580440564266472),(151,363,312,996403129387805791793750069),
       (407,363,56,373078628893035371024059419),(23,491,312,955690033628061712880598353),(151,299,376,955690033628061712880598353),
       (23,171,120,413791724652779449937211135),(279,43,248,890395685502414225579208706),(35,415,328,439651833949065707256040125),
       (259,127,168,583216082194590203277746984),(259,447,104,275740577486349282813982926),(309,457,10,411376502386720986507035065),
       (149,9,106,722100396489131516303982468),(293,345,138,494023201944382988142350992),(261,281,234,653752401363997670961671362),
       (389,377,42,1855959936971904955971980403),(261,121,170,708971132912673936569632602),(5,57,106,574254337628897783739869240),
       (133,57,362,1019678421412693112416525311),(133,313,362,663881177313804239650142338),(149,105,314,1229992766526735988370365954),
       (21,361,442,825990402257256002939728589),(21,169,378,137817595805947774962049778),(134,378,297,185927728138988556955786783),
       (134,314,361,1053169775931268441486485549),(54,266,473,349396796448580440564266472),(150,298,377,242509553843938989363407411),
       (406,298,121,1709583609171928515310941011),(2,446,361,889161730912851437788075191),(306,270,217,220029686183087259749971051)]),
    ((146,17,259),({21,25},{17,19,27},∅),
      [(310,203,128,266276968416642856954241373),(294,283,208,1157738325053900832945392768),(34,287,80,210835053475273322526474002),
       (16,463,178,598219927524874610356044927),(295,473,16,749346304196410265371725962),(303,467,128,943311768901942307284279611),
       (63,131,464,357166096845802212328894642),(175,83,272,1137614130210168575389827124),(47,467,144,487543909218670917145111813),
       (279,203,160,688618848620417908071080297),(39,219,400,474972161998056888427680730),(295,411,208,376534671794052046481555416),
       (43,471,16,78900498786484320967071039),(291,479,144,1237377756024883218203390998),(291,415,208,417820166167914625247400238),
       (29,193,178,440106230091511830228321829),(5,217,418,276403976498878384461706091),(53,137,466,896991090571195628411658830),
       (293,153,210,275740577486349282813982926),(445,323,2,1602696366567287064110081950),(173,83,258,814479032805698929284521298),
       (429,275,66,405408499478041471191654413),(317,451,146,227341051279634767536042656),(317,387,82,686395545966525173535784600),
       (29,451,50,700694873226691143422265937),(45,147,338,226381718423911422736855464),(301,403,82,157800830321923059330988692),
       (405,75,34,129367110265493180814295421),(21,75,418,845021461616730759282012232),(293,411,66,749346304196410265371725962),
       (293,475,18,432983079388724968346288542),(153,71,306,830667724900258360930630099),(25,391,242,887212525140357028515348461),
       (9,151,498,308989925557948190394331535),(273,207,162,1559954165805716964508933029),(145,15,114,206321098541924419401303878),
       (257,351,178,495946839231566438842581428),(1,159,498,1102708639820801987462113916),(35,158,337,871220513437975015431774084),
       (269,336,51,293464110755162136042772605)]),
    ((276,452,384),({27},{25},{17,19,21}),
      [(462,273,240,252628507082288801105722759),(438,393,64,123615030392089991447948503),(422,409,336,210344006618898612616571168),
       (462,401,356,554036011064298430882829509),(166,281,340,475886354837398482284796669),(506,133,324,279444103847593250833551374),
       (490,405,340,251022210534054543929935658),(242,397,68,331146572613796818269206597),(338,141,356,279439111006057146490835542),
       (98,29,468,179924980908320346840961771),(482,157,340,464784240153359551410782317),(194,29,500,630482575461807926522486365),
       (450,285,244,328944063429590629671158603),(450,413,116,242509553843938989363407411),(292,345,22,517317056609378854555149287),
       (304,269,454,413791724652779449937211135),(368,397,326,814479032805698929284521298),(496,141,326,472951571987287162973579510),
       (32,93,406,517317056609378854555149287),(416,221,278,574758406013981287672239555),(160,413,86,968983341735369454738433823),
       (128,477,54,80128010995360074268584916),(320,29,502,373554388792258233353263638),(166,472,277,242509553843938989363407411),
       (288,476,279,574758406013981287672239555),(416,220,279,1377334757001886217002108867)]),
    ((10,193,224),({21,25},{27},{17,19}),
      [(246,169,328,243405861136282371575821909),(166,121,392,196042098958880980302642811),(486,185,72,548838698734331190729498550),
       (498,45,200,721063026643298074984523313),(242,45,456,933336934495017073164068518),(242,173,328,687609655907053613241073307),
       (482,125,136,879023333676468084134523913),(226,61,456,225778374552816289993153153),(226,189,72,568504410593175221134525039),
       (240,111,394,1025372946204143533320542121),(160,63,458,408351415266516762263675044),(128,30,491,1084064969784223538743783782),
       (375,40,201,127564890681407285969662812),(247,168,329,1330643968013373882620302648),(471,136,105,379399609319278328835304705),
       (487,88,137,1103611472189341038306837023),(231,344,137,562400289940118272813903447),(487,24,201,848481690826526466367511399),
       (231,120,393,1077063901571112352424269838),(103,56,457,768243678073255609806399201),(499,172,73,790118853368945195381387428),
       (243,172,329,621449195002493622054045774),(483,60,201,976046581507933752337174211),(227,60,457,976046581507933752337174211),
       (117,170,331,382805357303483735434032257),(501,42,203,476665500592128366097130192),(245,42,459,1475427662423739138577218230),
       (501,170,75,1153008550678280150778710714),(213,330,171,867442278656343176145652178),(341,10,235,193698918035656339955323100),
       (469,138,107,1822726052750374323860053001),(213,138,363,129367110265493180814295421),(229,122,395,898923387084599063187862873),
       (101,314,203,898923387084599063187862873),(229,58,459,476665500592128366097130192),(485,186,75,61182142761130214521062143),
       (197,346,171,248659437817805978193296729),(197,90,427,829808580728933716335831736),(497,110,139,173769701190164629098198040),
       (209,78,427,406987469552934677475949286),(225,62,331,1569287805712383769240316165),(481,62,203,382805357303483735434032257),
       (193,94,427,466637674916193132669270671),(193,30,491,868028193231643965930564640)]),
    ((146,193,384),({19,25},{27},{17,21}),
      [(414,449,160,86585556018858543044654840),(406,457,160,242509553843938989363407411),(458,405,240,215444516536169548494374444),
       (392,407,242,1024424276606932438372349199),(456,407,114,81818427785634821068485924),(464,399,98,1155265063745213812549714466),
       (464,399,226,192550242025286697083982241),(384,415,114,1094621162898887172170908059),(448,414,243,790211363631680323143979337),
       (455,280,113,875029261444755152250078584),(327,408,113,469912752173204391771692644),(429,464,3,31011675372388859983776980),
       (453,408,243,193698918035656339955323100),(381,258,67,170088614919103868205331943),(381,386,195,1194417814230726411953009202),
       (509,386,67,691844465334739256369626720),(477,258,99,1011449263699537231077590455),(461,402,115,1267992994589829000241835416),
       (485,410,211,959309632642623810823387614),(345,390,227,663937634752948206334608248),(473,390,99,940643899316330273596757967),
       (457,278,243,197084829196286796568660043),(321,286,227,210835053475273322526474002),(321,414,115,684100168426038504432513006),
       (449,414,243,477781630958148677097856079)]),
    ((146,280,224),({21,27},{25},{17,19}),
      [(86,457,176,1298207106785207528803905946),(342,201,432,1267649484135388941476190366),(446,161,344,85956623452091076774759912),
       (378,229,408,632869337468054771939337253),(346,197,440,213571628240285339000220749),(432,175,338,348376687590069864935384091),
       (336,207,434,392138997210150540165415393),(272,143,370,109780103723319097330092655),(376,103,410,1342548033799948690063659144),
       (120,487,154,624991775433643499532041181),(504,231,282,1071885044715175372441811814),(184,423,90,385661358496209018022010334),
       (88,455,186,1952093163015867504674348422),(344,199,442,270414965477387369246309223),(56,422,219,1952093163015867504674348422)]),
    ((276,129,257),({19},{17,27},{21,25}),
      [(175,81,384,119109302903750119250477594),(431,273,192,585316486294757847742186327),(175,337,400,695369729901948810034043704),
       (167,89,384,541820385782021691406170232),(167,345,400,588394295190640225008168061),(135,345,432,352358609271465436968680082),
       (391,25,240,174036439057062261631361425),(165,89,402,676996258614073668385158030),(41,405,342,1017590293607591043069487173),
       (433,77,134,1328768662521097083904657772),(433,269,198,623324500494770420769690650),(385,285,230,818481232397936264381748561),
       (289,477,22,1025631916029159528325646105),(417,349,150,1434776106406488650119199135),(33,157,342,574758406013981287672239555),
       (289,29,214,250814161244102143402487361),(417,29,214,517317056609378854555149287),(385,93,182,328944063429590629671158603),
       (385,285,246,804667867188340610621441258),(169,340,407,353923938340692796883073006),(161,92,407,721869038288062061875731490)]),
    ((276,268,192),({27},{25},{17,19,21}),
      [(230,473,276,370027782088562941251677085),(322,221,308,283367059560898580548833690),(106,341,156,478002634958645778350909038),
       (362,85,412,555253530549233427467177502),(74,469,60,223883770719709796588678944),(224,93,278,275740577486349282813982926),
       (360,85,158,244583303612674198983997729),(488,213,286,434705123291886619172741984),(72,341,446,334450310385969852243353612),
       (328,85,446,1096405367734643372186037812),(200,469,318,793706522887881246480808229),(392,149,382,470325577332956102970759687),
       (70,344,437,817351417616801575875650488),(142,400,381,771322716992418036044020668),(106,340,413,238368336105991589014056488),
       (330,84,189,31011675372388859983776980),(330,84,445,213571628240285339000220749),(220,448,303,191861559874753981584824531),
       (76,336,447,1217284049880327885429170675),(96,92,407,876300186387112645915543926),(360,84,159,380408471820969300548043452),
       (104,340,415,624991775433643499532041181),(360,84,415,1327101387582224005142307241),(232,468,287,1127278584116025949725447708),
       (72,340,447,734809113135539619245177747)]),
    ((146,268,384),({21,27},{25},{17,19}),
      [(270,401,252,802334392364806896027797648),(398,401,124,161777587776499221433331390),(260,347,182,553902167942226896070358606),
       (412,451,46,810485610269256254715819080),(270,400,253,1149758770651060608646550774),(412,384,111,760374661151628287565319184),
       (264,406,251,1952093163015867504674348422),(276,458,167,1041288846166993794263138350),(388,346,55,197283750237659139561773654),
       (284,386,239,65830883450401836351712500),(268,466,191,1064880637875510476158999961),(396,466,63,213571628240285339000220749),
       (396,274,127,1592437981881943911432807893)]),
    ((292,280,384),({17,27},{25},{19,21}),
      [(384,509,294,277867977469799576748103182),(256,317,486,357166096845802212328894642),(432,461,278,939053917202916227322716717),
       (272,429,374,1842313059292548407344255767),(312,389,350,9761656171747625399787682),(440,389,350,1277799031003407533937470388),
       (408,421,382,726224802771178706309578574),(256,508,295,1594927066170065292345453780),(400,492,311,1306527325540218196554361478),
       (424,468,271,824814578899841554948900714),(408,452,319,631313299702134425176529574),(280,292,511,470528540185753165432292257)]),
    ((40,193,224),({21,25},{27},{17,19}),
      [(466,109,168,627589049204888858837584686),(479,224,33,764920462073073270089630293),(79,112,417,663611670208860731727015744),
       (463,112,161,312434911299073020610158467),(207,240,289,287632688485234822057982199),(471,168,97,621449195002493622054045774),
       (215,360,169,414509938883574443012545222),(343,40,233,662553962687537909411724616),(471,40,233,350557971105504536353725557),
       (327,120,169,875029261444755152250078584),(455,248,41,579140181850090422410483996),(199,248,297,1103611472189341038306837023),
       (199,56,489,848481690826526466367511399),(91,484,33,176562240449274658295579968),(347,100,161,951244358694095553784997943),
       (475,228,33,1010610460493519576289138161),(75,116,417,254881060796786554476385243),(83,236,297,662553962687537909411724616),
       (467,108,169,662553962687537909411724616),(211,492,41,396906399657843329926690215),(467,44,233,600686387588591017431272386),
       (67,124,425,976046581507933752337174211),(195,124,425,976046581507933752337174211),(451,252,41,976046581507933752337174211)]),
    ((292,452,192),({17,27},{25},{19,21}),
      [(454,121,416,181260088919586660781732993),(202,373,416,57032495280421059932256285),(462,113,420,435042392462673216993021841),
       (214,233,292,254937847643244398230673039),(326,249,36,348680777902727652757325135),(194,381,164,396526540048052471190698735),
       (222,352,421,1528334820834223073460665360),(206,368,421,423758342181644431213683062),(226,348,133,413239013941216949347079880),
       (204,496,39,213571628240285339000220749)]),
    ((146,452,384),({21,27},{25},{17,19}),
      [(414,449,164,1525361551735903081787304406),(478,385,228,310501130135265596887115012),(358,409,196,81086269680113607458760705),
       (460,403,246,387369440793089744942625351),(404,459,166,811416338541417772939235437),(390,472,181,1514583641134187727442764931),
       (404,330,167,615308098113178829474214513),(388,474,183,1754809412778208365112574768)]),
    ((40,17,259),({17,21},{19,27},{25}),
      [(183,10,345,1297192085641500190841336201),(55,10,473,461202159338710973877689121),(311,266,217,1602696366567287064110081950),
       (27,38,225,192830679248104509011005167),(35,222,265,354597386505440130283128437),(35,94,393,286623429123386651703405776),
       (259,446,105,1062931432103016066886273231),(51,142,345,206321098541924419401303878),(307,398,89,1822726052750374323860053001),
       (307,14,217,129367110265493180814295421),(51,14,473,1141494207228576090232392829),(275,430,121,242509553843938989363407411),
       (19,46,505,1952093163015867504674348422),(275,302,249,1709583609171928515310941011)]),
    ((276,193,256),({19},{27},{17,21,25}),
      [(79,272,497,1288481492807006772947332678),(71,408,369,1288481492807006772947332678),(363,20,213,976046581507933752337174211),
       (331,404,117,1230927642304720306813559454),(331,20,245,721165520711147197860788968),(203,276,501,254881060796786554476385243),
       (355,156,85,894935221901311826958987008),(355,412,85,1057157941114555677715361414),(483,284,213,976046581507933752337174211),
       (323,412,117,721165520711147197860788968),(323,28,245,1230927642304720306813559454),(67,28,501,721165520711147197860788968),
       (195,284,501,976046581507933752337174211),(361,148,87,1952093163015867504674348422),(329,404,119,721165520711147197860788968),
       (457,276,247,1697212102219080950197963179),(97,412,343,173769701190164629098198040),(321,156,119,1057157941114555677715361414)]),
    ((296,193,256),({17},{27},{19,21,25}),
      [(375,392,73,1161974309646922309292960994),(215,296,489,848730411392554483830451780),(231,280,457,207802903434678142530775010),
       (339,300,233,338294841634234041477625863),(67,316,489,254881060796786554476385243),(69,440,363,1566757149726745824264543488)]),
    ((276,268,384),({27},{25},{17,19,21}),
      [(412,385,366,381232891594982962393210158),(296,277,478,424360121952285016789014110),(424,405,94,468036142338052369180551147),
       (398,272,381,596707286675918485735568799),(444,448,271,234333828489793965166712065),(284,320,303,190360900490886778996274828)]),
    ((292,268,192),({17,27},{25},{19,21}),
      [(220,481,302,630359154300066293515005792),(94,352,173,128262123445949550276687503),(94,352,429,295496218735694880936995559),
       (28,288,495,861892752616136216190995446)]),
    ((40,17,224),({21,25},{17,19,27},∅),
      [(351,96,49,219007181533207869164832794),(223,96,305,538499973096316732276336367),(223,224,305,182665547614830465584452601),
       (87,104,49,309254151351762941142788120),(87,488,57,382485413545626657654345120),(471,232,57,600686387588591017431272386),
       (215,232,313,688852812739738577831351420),(83,108,441,1289539200328329595262623806)]),
    ((10,17,259),({21,25},{17,19,27},∅),
      [(309,395,74,818481232397936264381748561),(53,267,202,87529467727054552199367818),(37,155,330,1522499584905337618090114380),
       (37,27,458,429593578110529886584234042),(437,75,26,977704591133643564578040769),(53,11,474,967572604717617324063321774),
       (277,139,122,1952093163015867504674348422),(21,11,506,143263703335932967490557823),(1,31,106,492218426349263304883339864),
       (273,463,58,392138997210150540165415393),(17,15,506,1196747221816899099224268823)]),
    ((292,452,384),({17,27},{25},{19,21}),
      [(322,317,484,1198400526122012821154755045),(476,417,358,357166096845802212328894642),(456,437,358,227171497772313369325845611)]),
    ((296,24,192),({17},{25,27},{19,21}),
      [(86,361,440,336154969941631231162331406),(66,381,424,72389305665047583798040894),(82,333,440,408709556237568264606202232)]),
    ((146,129,257),({19,25},{17,27},{21}),
      [(189,67,386,578147907292176369434294055),(429,275,194,1166276191716856732934650557),(397,19,226,1298340761651869833712677060),
       (173,19,466,230287493544830321313788878),(437,331,130,974388571882223940096307653),(165,27,450,1275096904401793836289190392),
       (421,283,194,785816971299010771739697865),(421,91,146,1166276191716856732934650557),(137,87,434,758733622523532918644287478)]),
    ((292,17,257),({17,27},{19},{21,25}),
      [(305,460,23,185927728138988556955786783),(17,460,311,645565837475649308119986944)]),
    ((146,17,192),({19,25},{17,27},{21}),
      [(95,192,433,1227590859644215359773198523),(123,196,401,614159004308523378634450855),(91,196,433,724502303371652144901149899),
       (93,194,435,720597175068846431479244488),(89,198,435,1231495987947021073195103934)]),
    ((40,193,384),({21,25},{27},{17,19}),
      [(479,416,97,472582305634991944151698490),(463,432,97,471381544591124323863789598),(475,420,97,225019555922916847475419369),
       (451,444,105,509762121593573108952770486)]),
    ((10,193,384),({21,25},{27},{17,19}),
      [(469,394,107,129367110265493180814295421),(485,282,203,193698918035656339955323100),(485,410,75,737902469576457139374575565),
       (453,282,235,1758394244980211164719025322)]),
    ((276,452,192),({27},{25},{17,19,21}),
      [(206,336,437,441345002380377483202405142),(192,348,439,662553962687537909411724616)]),
    ((292,268,384),({17,27},{25},{19,21}),
      [(414,417,364,220450101239554909293114391)]),
    ((10,17,384),({21,25},{17,19,27},∅),
      [(405,394,123,1822726052750374323860053001),(401,398,123,129367110265493180814295421)])]
  refine ⟨T, ?_⟩
  unfold T
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private lemma odd_coupling {f : Finset ℕ → ℕ}
    (hi : (∀ X Y, 0 < f X → 0 < f Y → ∃ x ∈ X ∩ Y, ∃ y ∈ X ∩ Y, x+y ∈ X ∩ Y))
    (hf : ∀ T, f T ≤ 1) {X Y Z : Finset ℕ}
    (hx : X ⊆ {2,4,6,8,10,12,14,16,18,20,22,24,26})
    (hy : Y ⊆ {2,4,6,8,10,12,14,16,18,20,22,24,26})
    (hz : Z ⊆ {2,4,6,8,10,12,14,16,18,20,22,24,26})
    (ha : Y ∩ Z ⊆ {2,8,20,26}) (hb : Z ∩ X ⊆ {4,6,22,24})
    (hc : X ∩ Y ⊆ {10,12,14,16,18}) :
    (∑ S ∈ ({1,3,5,7,9,11,13,15,17,19,21,23,25,27} : Finset ℕ).powerset, f (X ∪ S)) +
    (∑ S ∈ ({1,3,5,7,9,11,13,15,17,19,21,23,25,27} : Finset ℕ).powerset, f (Y ∪ S)) +
    (∑ S ∈ ({1,3,5,7,9,11,13,15,17,19,21,23,25,27} : Finset ℕ).powerset, f (Z ∪ S)) ≤ 2^14 := by
  let E : Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26}
  let D : Finset ℕ := {1,3,5,7,9,11,13,15,17,19,21,23,25,27}
  let H : List ℕ := [1,3,5,7,9,11,13,15,23]
  let R : Finset ℕ := {17,19,21,25,27}
  let d := H.foldr (fun x rec' t => if t.testBit 0 then insert x (rec' (t/2)) else rec' (t/2))
      (fun _ : ℕ => (∅ : Finset ℕ))
  have hd : Disjoint E D := by unfold E D; decide +kernel
  have hr : R ⊆ D := by unfold R D; decide +kernel
  have he : D = H.toFinset ∪ R := by unfold D R H; decide +kernel
  have hh : Disjoint H.toFinset R := by unfold H R; decide +kernel
  obtain ⟨hs,hand,hsum⟩ := decode_masks H (by unfold H; decide +kernel)
  have hs' (j : ℕ) : d j ⊆ D := he.symm ▸ (hs j).trans subset_union_left
  have hd' (j : ℕ) : Disjoint (d j) R := hh.mono_left (hs j)
  have incap {j k a : ℕ} (h : j &&& k &&& a = j &&& k) : d j ∩ d k ⊆ d a := by
    have h1 : d j ∩ d k = d (j &&& k) := hand j k
    have h2 : d (j &&& k) ∩ d a = d (j &&& k) := (hand _ a).trans (congrArg d h)
    exact h1.symm ▸ (inter_eq_left.mp h2)
  have restrict {A K L P : Finset ℕ} (hk : K ⊆ L)
      (hl : ∀ x ∈ A ∪ L ∪ P, ∀ y ∈ A ∪ L ∪ P, x+y ∉ A ∪ L ∪ P) :
      ∀ x ∈ A ∪ K ∪ P, ∀ y ∈ A ∪ K ∪ P, x+y ∉ A ∪ K ∪ P := by
    have h : A ∪ K ∪ P ⊆ A ∪ L ∪ P :=
      union_subset_union (union_subset_union (Subset.refl _) hk) (Subset.refl _)
    exact fun x hx y hy hxy => hl x (h hx) y (h hy) (h hxy)
  let g := fun (A : Finset ℕ) (j : ℕ) => ∑ S ∈ R.powerset, f (A ∪ (d j ∪ S))
  have split_sum (A : Finset ℕ) : (∑ S ∈ D.powerset, f (A ∪ S)) = ∑ i ∈ range 512, g A i := by
    rw [he, sum_powerset_union _ hh]
    exact (hsum (fun J => ∑ S ∈ R.powerset, f (A ∪ (J ∪ S)))).symm
  rw [split_sum X, split_sum Y, split_sum Z]
  obtain ⟨T,hw,h1,h2,h3,hrow,hgroup⟩ := certified_table
  have hcR : R.card = 5 := by unfold R; decide +kernel
  have hm : 2^14 = 512 * 2^R.card := by rw [hcR]; decide
  rw [hm]
  refine uniform_rows (T.flatMap (fun p => p.2.2)) 512 (2^128) 1952093163015867504674348422
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hw h1 h2 h3 (g X) (g Y) (g Z) (2^R.card) ?_
  intro r h
  obtain ⟨p,hp,hpr⟩ := List.mem_flatMap.mp h
  obtain ⟨hj,hk,hl,qa,qb,qc⟩ := hrow p hp r hpr
  obtain ⟨hu,hv,hw',dv,dw,du,sa,sb,sc⟩ := hgroup p hp
  refine ⟨hj,hk,hl,?_⟩
  exact couple_row hi hf hd hr hx hy hz ha hb hc (d r.1) (d r.2.1) (d r.2.2.1)
    p.2.1.1 p.2.1.2.1 p.2.1.2.2
    ⟨hs' _,hs' _,hs' _,hd' _,hd' _,hd' _,hu,hv,hw',dv,dw,du,
      restrict (incap qa) sa,restrict (incap qb) sb,restrict (incap qc) sc⟩

-- Two traces with disjoint even parts cannot both have nonempty fibers.
private lemma antipodal_zero {D : Finset ℕ} (hs : ∀ x ∈ D, ∀ y ∈ D, x+y ∉ D)
    {f : Finset ℕ → ℕ}
    (hi : (∀ X Y, 0 < f X → 0 < f Y → ∃ x ∈ X ∩ Y, ∃ y ∈ X ∩ Y, x+y ∈ X ∩ Y))
    {X Y : Finset ℕ} (he : Disjoint X Y) :
    (∑ S ∈ D.powerset, f (X ∪ S)) = 0 ∨ (∑ S ∈ D.powerset, f (Y ∪ S)) = 0 := by
  by_contra! h
  obtain ⟨J,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero h.1
  obtain ⟨K,hk,hk'⟩ := exists_ne_zero_of_sum_ne_zero h.2
  have sub : (X ∪ J) ∩ (Y ∪ K) ⊆ D := by
    intro i hi'
    rcases mem_inter.mp hi' with ⟨h₁,h₂⟩
    rcases mem_union.mp h₁ with hx'|hj''
    · exact mem_powerset.mp hk ((mem_union.mp h₂).resolve_left (disjoint_left.mp he hx'))
    · exact mem_powerset.mp hj hj''
  obtain ⟨x,hx',y,hy',hxy⟩ := hi _ _ (Nat.pos_of_ne_zero hj') (Nat.pos_of_ne_zero hk')
  exact hs x (sub hx') y (sub hy') (sub hxy)

private lemma eight_values (a b c d e f g h m : ℕ)
    (ha : a = 0 ∨ e = 0) (hb : b = 0 ∨ f = 0) (hc : c = 0 ∨ g = 0) (hd : d = 0 ∨ h = 0)
    (t₁ : b+c+d ≤ m) (t₂ : a+d+c ≤ m) (t₃ : d+a+b ≤ m) (t₄ : c+b+a ≤ m)
    (u₁ : f+g+h ≤ m) (u₂ : e+h+g ≤ m) (u₃ : h+e+f ≤ m) (u₄ : g+f+e ≤ m) :
    a+b+c+d+e+f+g+h ≤ 2*m := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> omega

-- If two masks differ outside K, the two translates intersect only in K.
private lemma masked_inter {E X S T K : Finset ℕ} (hx : X ⊆ E)
    (hc : S ∩ T ∪ (E \ (S ∪ T)) ⊆ K) :
    ((X \ S) ∪ (S \ X)) ∩ ((X \ T) ∪ (T \ X)) ⊆ K := by
  intro i hi
  apply hc
  have e : i ∈ X → i ∈ E := fun h => hx h
  simp only [mem_union, mem_inter, mem_sdiff] at hi ⊢
  tauto

-- A bound for three families implies a bound for all eight traces
-- obtained by complementing three blocks of coordinates.
private lemma eight_average {E A B C : Finset ℕ} (g : Finset ℕ → ℕ) (m : ℕ)
    (hzero : ∀ X Y, Disjoint X Y → g X = 0 ∨ g Y = 0)
    (htri : ∀ X Y Z, X ⊆ E → Y ⊆ E → Z ⊆ E →
      Y ∩ Z ⊆ A → Z ∩ X ⊆ B → X ∩ Y ⊆ C → g X + g Y + g Z ≤ m)
    (P Q R S : Finset ℕ) (hmask :
      P ⊆ E ∧ Q ⊆ E ∧ R ⊆ E ∧ S ⊆ E ∧
      P ∩ Q ∪ (E \ (P ∪ Q)) ⊆ A ∧ P ∩ R ∪ (E \ (P ∪ R)) ⊆ B ∧
      P ∩ S ∪ (E \ (P ∪ S)) ⊆ C ∧ Q ∩ R ∪ (E \ (Q ∪ R)) ⊆ C ∧
      Q ∩ S ∪ (E \ (Q ∪ S)) ⊆ B ∧ R ∩ S ∪ (E \ (R ∪ S)) ⊆ A) :
    4 * ∑ X ∈ E.powerset, g X ≤ 2^E.card * m := by
  obtain ⟨hp,hq,hr,hs,hpq,hpr,hps,hqr,hqs,hrs⟩ := hmask
  let T := fun I X : Finset ℕ => (X \ I) ∪ (I \ X)
  let w := fun X => g (T P X) + g (T Q X) + g (T R X) + g (T S X)
  have sub {I X : Finset ℕ} (hi : I ⊆ E) (hx : X ⊆ E) : T I X ⊆ E :=
    union_subset (sdiff_subset.trans hx) (sdiff_subset.trans hi)
  have four (X : Finset ℕ) (hx : X ⊆ E) :
      (g (T Q X) + g (T R X) + g (T S X) ≤ m) ∧
      (g (T P X) + g (T S X) + g (T R X) ≤ m) ∧
      (g (T S X) + g (T P X) + g (T Q X) ≤ m) ∧
      (g (T R X) + g (T Q X) + g (T P X) ≤ m) := by
    have p := sub hp hx
    have q := sub hq hx
    have r := sub hr hx
    have s := sub hs hx
    have pq := masked_inter hx hpq
    have pr := masked_inter hx hpr
    have ps := masked_inter hx hps
    have qr := masked_inter hx hqr
    have qs := masked_inter hx hqs
    have rs := masked_inter hx hrs
    have flip {I J K : Finset ℕ} (h : I ∩ J ⊆ K) : J ∩ I ⊆ K := by rwa [inter_comm]
    exact ⟨htri _ _ _ q r s rs (flip qs) qr,
      htri _ _ _ p s r (flip rs) (flip pr) ps,
      htri _ _ _ s p q pq qs (flip ps),
      htri _ _ _ r q p (flip pq) pr (flip qr)⟩
  have step (X : Finset ℕ) (hx : X ⊆ E) : w X + w (E \ X) ≤ 2*m := by
    have vanish (I : Finset ℕ) (hi : I ⊆ E) :
        g (T I X) = 0 ∨ g (T I (E \ X)) = 0 := by
      apply hzero
      rw [disjoint_left]
      intro i h₁ h₂
      have e : i ∈ X → i ∈ E := fun h => hx h
      have e' : i ∈ I → i ∈ E := fun h => hi h
      simp only [T, mem_union, mem_sdiff] at h₁ h₂
      tauto
    obtain ⟨a,b,c,d⟩ := four X hx
    obtain ⟨a',b',c',d'⟩ := four (E \ X) sdiff_subset
    have hw := eight_values _ _ _ _ _ _ _ _ m (vanish P hp) (vanish Q hq)
      (vanish R hr) (vanish S hs) a b c d a' b' c' d'
    dsimp only [w]
    omega
  have hw : (∑ X ∈ E.powerset, w X) = 4 * ∑ X ∈ E.powerset, g X := by
    dsimp only [w, T]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, cube_flip hp g,
      cube_flip hq g, cube_flip hr g, cube_flip hs g]
    omega
  have hcomp : ∑ X ∈ E.powerset, w (E \ X) = ∑ X ∈ E.powerset, w X := by
    rw [← cube_flip (Subset.rfl : E ⊆ E) w]
    apply sum_congr rfl
    intro X hX
    rw [sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp hX), empty_union]
  have H := sum_le_sum (s:=E.powerset) (fun X hx => step X (mem_powerset.mp hx))
  rw [sum_add_distrib, hcomp, hw, sum_const, card_powerset, smul_eq_mul] at H
  rw [← mul_assoc, mul_comm _ 2, mul_assoc] at H
  omega

-- Each of the eight translations preserves counting measure.
set_option maxHeartbeats 1200000 in
theorem quarter_through_twentyseven (n : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ T ∈ F, T ⊆ Icc 1 n) (hi : SumIntersecting F) (hn : n ≤ 27) :
    4 * F.card ≤ 2^n := by
  refine small_to_large n 27 hn F hF hi ?_
  intro f hf hI
  let E : Finset ℕ := {2,4,6,8,10,12,14,16,18,20,22,24,26}
  let D : Finset ℕ := {1,3,5,7,9,11,13,15,17,19,21,23,25,27}
  have hE : Icc 1 27 = E ∪ D := by unfold E D; decide +kernel
  have hdis : Disjoint E D := by unfold E D; decide +kernel
  have hsf : ∀ x ∈ D, ∀ y ∈ D, x+y ∉ D := by unfold D; decide +kernel
  let g := fun X => ∑ T ∈ D.powerset, f (X ∪ T)
  have hzero : ∀ X Y, Disjoint X Y → g X = 0 ∨ g Y = 0 := by
    intro X Y h
    exact antipodal_zero hsf hI h
  have htri : ∀ X Y Z, X ⊆ E → Y ⊆ E → Z ⊆ E →
      Y ∩ Z ⊆ {2,8,20,26} → Z ∩ X ⊆ {4,6,22,24} →
      X ∩ Y ⊆ {10,12,14,16,18} → g X + g Y + g Z ≤ 2^14 := by
    intro X Y Z hx hy hz ha hb hc
    exact odd_coupling hI hf hx hy hz ha hb hc
  have h := eight_average g (2^14) hzero htri
    ∅ {4,6,10,12,14,16,18,22,24} {2,8,10,12,14,16,18,20,26} {2,4,6,8,20,22,24,26} (by unfold E; decide +kernel)
  rw [hE, sum_powerset_union _ hdis]
  have he : E.card = 13 := by unfold E; decide +kernel
  rw [he] at h
  exact h

/-- The sharp quarter bound by coupling three families. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ Icc 1 n) → SumIntersecting F →
    n ≤ 27 → 4 * F.card ≤ 2^n

-- The remaining compression problem for n > 27. Whenever the weighted sum of squared
-- pair biases is too small, increase it while preserving size and the
-- intersection property. The principal family containing {x,2x} attains
-- equality in both the bias threshold and the weighted inequality.
def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, A ⊆ Icc 1 n) → SumIntersecting F → 27 < n →
    let B (G : Finset (Finset ℕ)) := ∑ T ∈ (Icc 1 n).powersetCard 2,
      (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) * (∑ A ∈ G, (-1:ℝ)^(T ∩ A).card)^2
    B F < 1875*(F.card:ℝ)^2 → ∃ G : Finset (Finset ℕ),
      (∀ A ∈ G, A ⊆ Icc 1 n) ∧ SumIntersecting G ∧ G.card = F.card ∧ B F < B G

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2304_14167_R2.H2 := by
  classical
  intro h1 h2 h3 n F hF hI _ _
  by_cases hn : n ≤ 27
  · exact h2 n F hF hI hn
  let B (G : Finset (Finset ℕ)) := ∑ T ∈ (Icc 1 n).powersetCard 2,
    (if ∃ x ∈ T, 2*x ∈ T then (1875:ℝ) else 3568) * (∑ A ∈ G, (-1:ℝ)^(T ∩ A).card)^2
  let C := (Icc 1 n).powerset.powerset.filter
    (fun G => SumIntersecting G ∧ G.card = F.card)
  have hmem (G : Finset (Finset ℕ)) : G ∈ C ↔
      (∀ A ∈ G, A ⊆ Icc 1 n) ∧ SumIntersecting G ∧ G.card = F.card := by
    simp only [C, mem_filter, mem_powerset, Finset.subset_iff]
  have hm : F ∈ C := (hmem F).mpr ⟨hF,hI,rfl⟩
  obtain ⟨G,hG,hmax⟩ := exists_max_image C B ⟨F,hm⟩
  obtain ⟨hGS,hGI,hc⟩ := (hmem G).mp hG
  have hB : 1875*(G.card:ℝ)^2 ≤ B G := by
    by_contra! hl
    obtain ⟨J,hJS,hJI,hc',hinc⟩ := h3 n G hGS hGI (lt_of_not_ge hn) hl
    exact (hmax J ((hmem J).mpr ⟨hJS,hJI,hc'.trans hc⟩)).not_gt hinc
  have hw : 13125*(G.card:ℝ)^2 + B G ≤ 3750*2^n*(G.card:ℝ) := h1 n G hGS hGI
  rw [← hc]
  by_cases he : G.card = 0
  · simp [he]
  have hp : 0 < (G.card:ℝ) := by positivity
  have hr : 4 * (G.card:ℝ) ≤ 2^n := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hw,hB]
  exact_mod_cast hr

end OMA.R_arxiv_2304_14167_R2_H2_R1
