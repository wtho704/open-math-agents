import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R2
import Mathlib

namespace Covering142
open Finset Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.lean#L54-L110 (via LTS Wiki)
theorem popularShift : ∀ N : ℕ, 2 ≤ N → ∀ A U : Finset ℕ, A ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
    ∃ s t : ℕ, ∃ V ⊆ U, (V.card : ℝ) ≤ (1 - (A.card : ℝ)/(2*N)) * U.card ∧
      ∀ x ∈ U, x ∉ V → ∃ y ∈ A, x+s = y+t := by
  classical
  intro N hN A U hA hU
  let P := U ×ˢ A
  let D := Finset.range (2*N)
  let diff (z : ℕ × ℕ) := z.1 + N - z.2
  let fiber (j : ℕ) := P.filter fun z => diff z = j
  have hxy {z : ℕ × ℕ} (hz : z ∈ P) :
      (1 ≤ z.1 ∧ z.1 ≤ N) ∧ 1 ≤ z.2 ∧ z.2 ≤ N :=
    ⟨Finset.mem_Icc.mp (hU (Finset.mem_product.mp hz).1),
     Finset.mem_Icc.mp (hA (Finset.mem_product.mp hz).2)⟩
  have hmap : (P : Set (ℕ × ℕ)).MapsTo diff D := by
    intro z hz
    have hh := hxy hz
    apply Finset.mem_range.mpr
    dsimp [diff]
    omega
  obtain ⟨j,hj,hmax⟩ := D.exists_max_image (fun i => (fiber i).card)
    (show D.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have hmass : U.card*A.card ≤ (2*N)*(fiber j).card := by
    calc
      U.card*A.card = P.card := (Finset.card_product U A).symm
      _ = ∑ i ∈ D, (fiber i).card := Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ D, (fiber j).card := Finset.sum_le_sum hmax
      _ = _ := by simp [D]
  let E := (fiber j).image Prod.fst
  have heq {z : ℕ × ℕ} (hz : z ∈ fiber j) : z.1+N = z.2+j := by
    obtain ⟨hzP,hj'⟩ := Finset.mem_filter.mp hz
    have hh := hxy hzP
    change z.1+N-z.2 = j at hj'
    omega
  have hcard : E.card = (fiber j).card := by
    apply Finset.card_image_of_injOn
    intro z hz w hw h
    apply Prod.ext h
    have h1 := heq hz
    have h2 := heq hw
    change z.1 = w.1 at h
    omega
  have hEU : E ⊆ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  refine ⟨N,j,U \ E,Finset.sdiff_subset,?_,?_⟩
  · have hNpos : 0 < (2*(N:ℝ)) := by exact_mod_cast (show 0 < 2*N by omega)
    have hm : (U.card:ℝ)*A.card ≤ (2*(N:ℝ))*E.card := by rw [hcard]; exact_mod_cast hmass
    have hfrac : (A.card:ℝ)/(2*N)*U.card ≤ E.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      nlinarith only [hm]
    rw [Finset.card_sdiff_of_subset hEU, Nat.cast_sub (Finset.card_mono hEU)]
    linarith
  · intro x hx hn
    have hxE : x ∈ E := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2,heq hz⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2bf67c970de63fdf766f0fc7999a238707974674/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H2.lean#L7-L72 (via LTS Wiki)
theorem iterateCover {N : ℕ} (hN : 2 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (m : ℕ) :
    ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ,
      (U.card : ℝ) ≤ N * exp (-((A.card : ℝ)/(2*N)) * m) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ i < m, ∃ y ∈ A, x+s i = y+t i := by
  let p : ℝ := (A.card : ℝ)/(2*N)
  change ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ, (U.card : ℝ) ≤ N * exp (-p * m) ∧ _
  induction m with
  | zero =>
    refine ⟨_, Finset.Subset.rfl, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp [Nat.card_Icc]
    · intro x hx hn
      exact (hn hx).elim
  | succ m ih =>
    obtain ⟨U, hU, s, t, hcount, hcovered⟩ := ih
    obtain ⟨u, v, V, hVU, hV, hnew⟩ := popularShift N hN A U hA hU
    refine ⟨V, hVU.trans hU, Function.update s m u, Function.update t m v, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ (1-p) * U.card := hV
        _ ≤ exp (-p) * U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.add_one_le_exp (-p)]
        _ ≤ exp (-p) * (N * exp (-p * m)) :=
          mul_le_mul_of_nonneg_left hcount (exp_pos _).le
        _ = N * exp (-p * (m+1 : ℕ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
          ring
    · intro x hx hxV
      by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hxy⟩ := hnew x hxU hxV
        exact ⟨m, by omega, y, hy, by simpa using hxy⟩
      · obtain ⟨i, hi, y, hy, hxy⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using hxy⟩
theorem translateCover {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ → ℕ,
      (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i < q, ∃ y ∈ A, x+s i = y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := (1+log N)/p
  let q := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hlo : 1+log N ≤ (q:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U, _, s, t, hcnt, hc⟩ := iterateCover hN hA q
  have hlt : (U.card : ℝ) < 1 := by
    calc
      (U.card : ℝ) ≤ N * exp (-p*q) := hcnt
      _ < N * exp (-log N) := by
        apply mul_lt_mul_of_pos_left _ hNr
        apply exp_lt_exp.mpr
        linarith [mul_comm (q:ℝ) p]
      _ = 1 := by rw [exp_neg, exp_log hNr]; exact mul_inv_cancel₀ hNr.ne'
  have hzero : U.card = 0 := by
    have : U.card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨q, s, t, ?_, fun x hx => hc x hx (by simp [Finset.card_eq_zero.mp hzero])⟩
  have heq : z*(A.card:ℝ) = (1+log N)*(2*N) := by dsimp [z,p]; field_simp
  have h := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul, heq, one_mul] at h
  nlinarith [mul_nonneg hNr.le hlog]

end Covering142

open Filter Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos142.erdos_142.variants.lower.R12.H2.R4.lean#L61-L128 (via LTS Wiki)
namespace LongerProgressions
open Erdos142
open scoped Classical Topology BigOperators
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end LongerProgressions

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R2.H1 := by
  intro k j hk A hA
  let B := A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hk' : 1 < k := by omega
  by_cases htriv : j = 0 ∨ B.card = 0
  · let f := fun x : ℕ => if hx : x < 2 ^ j then (⟨x, hx⟩ : Fin (2 ^ j)) else ⟨0, by positivity⟩
    refine ⟨2 ^ j, f, ?_, ?_⟩
    · intro c
      rw [LongerProgressions.apFree_iff hk']
      rintro ⟨a, d, hd, h⟩
      have h0 : a < 2 ^ j ∧ f a = c := by simpa using h 0 (by omega)
      have h1 : a+d < 2 ^ j ∧ f (a+d) = c := by simpa using h 1 (by omega)
      have heq := congrArg Fin.val (h0.2.trans h1.2.symm)
      simp only [f, dif_pos h0.1, dif_pos h1.1] at heq
      omega
    · change (((2 : ℕ)^j : ℕ) : ℝ) * B.card ≤ _
      rcases htriv with rfl | h0
      · have hc := Finset.card_le_card (Finset.inter_subset_right (s₁ := A)
          (s₂ := Finset.Ico ((2 : ℕ)^0) (2^(0+1))))
        have hb : (B.card : ℝ) ≤ 1 := by
          exact_mod_cast (show B.card ≤ 1 by simpa [B, Nat.card_Ico] using hc)
        norm_num at hb ⊢
        omega
      · rw [h0, Nat.cast_zero, mul_zero]
        positivity
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hb : B ⊆ Finset.Icc 1 (2^(j+1)) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow).trans hl, hu.le⟩
  have hN : 2 ≤ (2 : ℕ) ^ (j+1) := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
  obtain ⟨q, s, t, hcost, hc⟩ := Covering142.translateCover hN hb (by omega)
  obtain ⟨i₀, hi₀, _⟩ := hc 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hcover (x : ℕ) (hx : x < 2^j) := hc (x+1)
    (Finset.mem_Icc.mpr ⟨by omega, by rw [pow_succ]; omega⟩)
  let f (x : ℕ) : Fin q := if hx : x < 2 ^ j then
      ⟨(hcover x hx).choose, (hcover x hx).choose_spec.1⟩ else ⟨i₀, hi₀⟩
  have hcol (x : ℕ) (hx : x < 2 ^ j) : ∃ y ∈ A, x + 1 + s (f x).val = y + t (f x).val := by
    obtain ⟨y, hy, he⟩ := (hcover x hx).choose_spec.2
    exact ⟨y, (Finset.mem_inter.mp hy).1, by simpa only [f, dif_pos hx] using he⟩
  refine ⟨q, f, ?_, ?_⟩
  · intro c
    rw [LongerProgressions.apFree_iff hk']
    rintro ⟨a,d,hd,h⟩
    have ha : a < 2 ^ j ∧ f a = c := by simpa using h 0 (by omega)
    obtain ⟨b, _, he⟩ := hcol a ha.1
    rw [ha.2] at he
    apply (LongerProgressions.apFree_iff hk').mp hA
    refine ⟨b,d,hd,?_⟩
    intro i hi
    obtain ⟨y, hy, he'⟩ := hcol _ (h i hi).1
    rw [(h i hi).2] at he'
    rw [show b + i * d = y by omega]
    exact hy
  · push_cast at hcost
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one, pow_succ] at hcost
    have hl : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
    apply hcost.trans
    calc
      _ = 6 * (1 + ((j : ℝ) + 1) * Real.log 2) * 2 ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
