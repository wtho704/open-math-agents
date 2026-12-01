import FormalConjectures.GreensOpenProblems.«14»
import Mathlib.Combinatorics.HalesJewett

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Certifying off-diagonal van der Waerden lower bounds

The interval and progression lemmas adapt the Apache-2.0 work of the
Left to Solve contributors Halldon, Dominic Dabish and MrSeizy.
See Green14.W_3_15.R1 in lefttosolve2/open-math-agents.

To certify a coloring, the checker intersects shifted copies of its
color masks. The finitary Hales–Jewett argument shows that the set whose
infimum defines W is nonempty.

The new witnesses extend the corresponding colorings in Table 3 of Ahmed,
Kullmann and Snevily, On the van der Waerden numbers w(2; 3, t).
Each hexadecimal mask uses a set bit for red at a zero-based position.

Reference https://arxiv.org/abs/1102.5433.
-/

open Set Green14
open scoped Classical

namespace OMA.VanDerWaerdenCertificates

private theorem mixedMonoAPGuaranteeSet_upward (k r : ℕ) {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet k r) :
    N ∈ mixedMonoAPGuaranteeSet k r := by
  intro coloring
  let emb : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N ↦ (z : Nat)) h⟩
  let restricted : Icc 1 M → Fin 2 := fun x ↦ coloring (emb x)
  rcases hM restricted with hzero | hone
  · left
    rcases hzero with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy
  · right
    rcases hone with ⟨s, hsAP, hsColor⟩
    let t : Finset (Icc 1 N) := s.map emb
    have hsets : ({(x : Nat) | x ∈ t} : Set Nat) = {(x : Nat) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y,hy,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨emb y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hsets]
      exact hsAP
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      simpa [restricted] using hsColor y hy

/-- One bad coloring of `{1, ..., N}` proves the numerical lower bound
`W(k,r) ≥ N+1`. -/
private theorem W_ge_succ_of_not_mem (k r N : ℕ)
    (hne : (mixedMonoAPGuaranteeSet k r).Nonempty) (hbad : N ∉ mixedMonoAPGuaranteeSet k r) :
    N + 1 ≤ W k r := by
  rw [W]
  apply le_csInf hne
  intro b hb
  by_contra hle
  have hbN : b ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  exact hbad (mixedMonoAPGuaranteeSet_upward k r hbN hb)

private lemma progression_at {N k a d : Nat} (hd : 0 < d)
    (c : Icc 1 N → Fin 2) (color : Fin 2)
    (bound : ∀ i : Fin k, a+i.val*d < N)
    (mono : ∀ (i : Fin k) (hi : a+i.val*d < N), c ⟨a+i.val*d+1, by constructor <;> omega⟩ = color) :
    ∃ s : Finset (Icc 1 N), ({(z : Nat) | z ∈ s}).IsAPOfLength k ∧
      ∀ z ∈ s, c z = color := by
  classical
  let value (i : Fin k) := a + i.val*d + 1
  have inj : Function.Injective value := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (by simpa [value] using h)
  let point : Fin k ↪ Icc 1 N := ⟨fun i => ⟨value i, by
    have := bound i
    dsimp [value]
    constructor <;> omega⟩, fun i j h => inj (congrArg Subtype.val h)⟩
  let s := Finset.univ.map point
  have eqs : ({(z : Nat) | z ∈ s} : Set Nat) = range value := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨point i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨s, ?_, ?_⟩
  · rw [eqs]
    refine ⟨a+1,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, ← Set.image_univ, inj.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]; omega⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]; omega⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact mono i (bound i)


private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2
  omega

private theorem guarantee_nonempty (k r : ℕ) :
    (mixedMonoAPGuaranteeSet k r).Nonempty := by
  classical
  let q := max k r
  obtain ⟨ι, _, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin q) (Fin 2)
  let N := Fintype.card ι * (q - 1) + 1
  refine ⟨N, fun c => ?_⟩
  let point (w : ι → Fin q) : Icc 1 N :=
    ⟨(∑ i, (w i).val) + 1, by
      have hs : (∑ i, (w i).val) ≤ Fintype.card ι * (q - 1) := by
        calc
          _ ≤ ∑ _ : ι, (q - 1) := Finset.sum_le_sum (fun i _ => by have := (w i).isLt; omega)
          _ = _ := by simp
      change 1 ≤ (∑ i, (w i).val) + 1 ∧ _ ≤ N
      exact ⟨by omega, Nat.add_le_add_right hs 1⟩⟩
  obtain ⟨line, col, hMono⟩ := hj (c ∘ point)
  let free : Finset ι := Finset.univ.filter (fun i => line.idxFun i = none)
  let a := ∑ i ∈ freeᶜ, (((line.idxFun i).map Fin.val).getD 0)
  let d := free.card
  have hd : 0 < d :=
    Finset.card_pos.mpr ⟨line.proper.choose, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, line.proper.choose_spec⟩⟩
  have hPosition (t : Fin q) : (point (line t)).val = a + t.val*d + 1 := by
    change (∑ i, (line t i).val) + 1 = _
    rw [← Finset.sum_add_sum_compl free]
    have hFree : (∑ i ∈ free, (line t i).val) = t.val*d := by
      calc
        _ = ∑ _ ∈ free, t.val := Finset.sum_congr rfl (by
          intro i hi
          rw [line.apply_none t i (Finset.mem_filter.mp hi).2])
        _ = _ := by simp [d, Nat.mul_comm]
    have hFixed : (∑ i ∈ freeᶜ, (line t i).val) = a := by
      apply Finset.sum_congr rfl
      intro i hi
      have hn : line.idxFun i ≠ none := by simpa [free] using hi
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists.mp hn
      simp [← hj]
    rw [hFree, hFixed, Nat.add_comm (t.val*d) a]
  have hProgression (m : ℕ) (hm : m ≤ q) :
      ∃ s : Finset (Icc 1 N), ({(z : ℕ) | z ∈ s}).IsAPOfLength m ∧
        ∀ z ∈ s, c z = col := by
    apply progression_at (a := a) hd c col
    · intro i
      have h := (point (line ⟨i.val, i.isLt.trans_le hm⟩)).property.2
      rw [hPosition] at h
      change a + i.val*d + 1 ≤ N at h
      omega
    · intro i hi
      let t : Fin q := ⟨i.val, i.isLt.trans_le hm⟩
      have h := hMono t
      change c (point (line t)) = col at h
      have hEq : point (line t) =
          ⟨a + i.val*d + 1, by constructor <;> omega⟩ :=
        Subtype.ext (hPosition t)
      simpa only [hEq] using h
  fin_cases col
  · exact Or.inl (hProgression k (le_max_left _ _))
  · exact Or.inr (hProgression r (le_max_right _ _))

private def lowMask (n : ℕ) : ℕ := 2^n - 1

private def colorMask (n red : ℕ) (isRed : Bool) : ℕ :=
  if isRed then red &&& lowMask n else (red &&& lowMask n) ^^^ lowMask n

private theorem colorMask_bit (n red i : ℕ) (b : Bool) :
    (colorMask n red b).testBit i = true ↔ i < n ∧ red.testBit i = b := by
  cases b <;> by_cases hi : i < n <;> simp [colorMask, lowMask, hi]

/-- Bit i of the result is set when all positions i, i+d, …, i+k*d are set. -/
private def runs (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 => m &&& (runs m d k >>> d)

private theorem runs_bit (m d k a : ℕ) :
    (runs m d k).testBit a = true ↔ ∀ t ≤ k, m.testBit (a + t*d) = true := by
  induction k generalizing a with
  | zero => simp [runs]
  | succ k ih =>
    simp only [runs, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0,hrest⟩ t ht
      cases t with
      | zero => simpa using h0
      | succ t =>
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest t (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun t ht => ?_⟩
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (t+1) (by omega)

def checkColoring (n k r red : ℕ) : Bool :=
  let redMask := colorMask n red true
  let blueMask := colorMask n red false
  (List.range' 1 ((n-1)/(k-1))).all (fun d => runs redMask d (k-1) == 0) &&
  (List.range' 1 ((n-1)/(r-1))).all (fun d => runs blueMask d (r-1) == 0)

private theorem no_colored_progression {n k red a d : ℕ} {b : Bool}
    (hk : 2 ≤ k) (hd : 0 < d) (hEnd : a + (k-1)*d < n)
    (hCheck : (List.range' 1 ((n-1)/(k-1))).all
        (fun d => runs (colorMask n red b) d (k-1) == 0) = true)
    (hMono : ∀ i : Fin k, red.testBit (a + i.val*d) = b) : False := by
  have hDiv : d ≤ (n-1)/(k-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm]
    omega)
  have hdList : d ∈ List.range' 1 ((n-1)/(k-1)) := List.mem_range'_1.mpr ⟨hd, by omega⟩
  have hMask : runs (colorMask n red b) d (k-1) = 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp hCheck d hdList)
  have hBit : (runs (colorMask n red b) d (k-1)).testBit a = true := (runs_bit _ _ _ _).mpr (by
    intro t ht
    have htd := Nat.mul_le_mul_right d ht
    exact (colorMask_bit _ _ _ _).mpr ⟨by omega, hMono ⟨t, by omega⟩⟩)
  simp [hMask] at hBit

/-- A coloring accepted by the bit-mask checker proves an exact lower bound. -/
theorem lower_of_checked {n k r red : ℕ}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (h : checkColoring n k r red = true) :
    n + 1 ≤ Green14.W k r := by
  apply W_ge_succ_of_not_mem _ _ _ (guarantee_nonempty k r)
  let q (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
  have ha := h
  simp only [checkColoring, Bool.and_eq_true] at ha
  intro hall
  rcases hall (fun x => q (x.val-1)) with hRed | hBlue
  · obtain ⟨a,d,hd,hEnd,hMono⟩ := extract_progression hk q 0 hRed
    refine no_colored_progression hk hd hEnd ha.1 ?_
    intro t
    have ht := hMono t
    by_cases hb : red.testBit (a.val + t.val*d.val)
    · exact hb
    · simp [q,hb] at ht
  · obtain ⟨a,d,hd,hEnd,hMono⟩ := extract_progression hr q 1 hBlue
    refine no_colored_progression hr hd hEnd ha.2 ?_
    intro t
    have ht := hMono t
    by_cases hb : red.testBit (a.val + t.val*d.val)
    · simp [q,hb] at ht
    · exact Bool.eq_false_iff.mpr hb

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- A coloring of 1011 positions gives this off-diagonal lower bound. -/
theorem W_three_32_lower_bound : 1012 ≤ Green14.W 3 32 := by
  apply lower_of_checked (red := 0x4020000042090000080000004040024000008011000400020800200110000400080000006801100101020180080200000010c0080002820040000024001000202014800000080000204001300003400800080800000040008020008404410004000290000101048000010000000800042000420020800000100000)
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- A coloring of 1205 positions gives this off-diagonal lower bound. -/
theorem W_three_35_lower_bound : 1206 ≤ Green14.W 3 35 := by
  apply lower_of_checked (red := 0x40000030200000200000800400000200084001000101002800080200040010500a000004004000040020000080810080000100040000280400014002200000100008000000826000000011000020000000a0000440000900200008280400004000000008121104000080884002020012001400000800208100000404000400084040000001003100000201000000800020000)
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- A coloring of 1259 positions gives this off-diagonal lower bound. -/
theorem W_three_36_lower_bound : 1260 ≤ Green14.W 3 36 := by
  apply lower_of_checked (red := 0x2800000040000200010000028048400184400000080004140000008000020001010000442c00004000200000110200001200480000000240800802000000411000000020040100000000280088004100040002000010800040001002020004820000000100200000088580000900000000800041000651000a0000080000010000428000000204002410a000000800810008000400000001000)
  · decide
  · decide
  · decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
/-- A coloring of 1420 positions gives this off-diagonal lower bound. -/
theorem W_three_39_lower_bound : 1421 ≤ Green14.W 3 39 := by
  apply lower_of_checked (red := 0x200100000000840000080400000010808400048320000000118300000004080000004000002003000002000000001a000080225000000100010000009001010044000400020902000000001000000200000000500040800040200000100000000084088000012080080004044000100000020000409090000000c2000000420001040000000810100100002000000208004000002019000008000000004808000080000200001400000000800210)
  · decide
  · decide
  · decide +kernel

end OMA.VanDerWaerdenCertificates
