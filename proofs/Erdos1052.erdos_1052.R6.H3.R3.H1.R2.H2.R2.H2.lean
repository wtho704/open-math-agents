import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R2

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! A uniform gap between a bounded product of one plus reciprocals
and a prescribed rational upper bound. Large factors give a gap directly.
Remove one small factor for the induction, allowing repeated values. -/

namespace IndexedGap

private lemma large (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) (hm : 0 < m)
    (hf : ∀ i ∈ S, m ≤ f i) :
    m * (∏ i ∈ S, (1+f i)) ≤ (m + 3^S.card)*(∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := hf i (Finset.mem_insert_self i S)
    have hpos : 0 < f i := hm.trans_le h
    have ht : m+3^S.card ≤ 2*3^S.card*f i := by
      have h1 : f i ≤ 3^S.card*f i := Nat.le_mul_of_pos_left _ (by positivity)
      have h2 : 3^S.card ≤ 3^S.card*f i := Nat.le_mul_of_pos_right _ hpos
      rw [mul_assoc]
      omega
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    calc
      _ = (1+f i)*(m*∏ j ∈ S,(1+f j)) := by ring
      _ ≤ (1+f i)*((m+3^S.card)*(∏ j ∈ S,f j)) :=
        Nat.mul_le_mul_left _ (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      _ = ((1+f i)*(m+3^S.card))*(∏ j ∈ S,f j) := by ring
      _ ≤ ((m+3^S.card*3)*f i)*(∏ j ∈ S,f j) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

private lemma gap (k : ℕ) : ∀ A B : ℕ, 0 < A →
    ∃ C : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ), S.card ≤ k → (∀ p ∈ S, 0 < f p) →
      let N := A * ∏ p ∈ S, (1+f p)
      let D := B * ∏ p ∈ S, f p
      N < D → N ≤ C * (D-N) := by
  induction k with
  | zero =>
    intro A B _
    refine ⟨A, ?_⟩
    intro S f hc _ N D h
    have hN : N = A := by simp [N,Finset.card_eq_zero.mp (by omega : S.card = 0)]
    rw [← hN]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | succ k ih =>
    intro A B hA
    let m := 2*A*3^(k+1)
    have hm : 0 < m := by unfold m; positivity
    choose c hc using fun x : ℕ => ih (A*(1+x)) (B*x) (by positivity)
    refine ⟨max (2*A+1) ((Finset.range m).sup c), ?_⟩
    intro S f hS hf N D h
    by_cases hs : ∃ i ∈ S, f i < m
    · obtain ⟨i,hi,hi'⟩ := hs
      have hN : N = A*(1+f i)*∏ p ∈ S.erase i, (1+f p) := by
        unfold N
        rw [← Finset.mul_prod_erase S _ hi,mul_assoc]
      have hD : D = B*f i*∏ p ∈ S.erase i, f p := by
        unfold D
        rw [← Finset.mul_prod_erase S _ hi,mul_assoc]
      have hlt : c (f i) ≤ max (2*A+1) ((Finset.range m).sup c) :=
        (Finset.le_sup (f := c) (Finset.mem_range.mpr hi')).trans (le_max_right _ _)
      apply le_trans _ (Nat.mul_le_mul_right (D-N) hlt)
      rw [hN,hD] at h ⊢
      exact hc (f i) (S.erase i) f (by rw [Finset.card_erase_of_mem hi]; omega)
        (fun p hp => hf _ (Finset.mem_of_mem_erase hp)) h
    · push Not at hs
      let F := ∏ p ∈ S, f p
      have hF : 0 < F := Finset.prod_pos hf
      have hle : A*F ≤ N := Nat.mul_le_mul_left _ (Finset.prod_le_prod
        (fun _ _ => Nat.zero_le _) (fun _ _ => by omega))
      have hab : A < B := lt_of_mul_lt_mul_right (hle.trans_lt h) (Nat.zero_le F)
      have hAB : (A+1)*F ≤ D := Nat.mul_le_mul_right _ hab
      have hbig := large S f m hm hs
      have h2 : 2*N ≤ (2*A+1)*F := by
        apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^(k+1))
        calc
          _ = m * (∏ p ∈ S, (1+f p)) := by unfold m N; ring
          _ ≤ (m+3^S.card)*F := hbig
          _ ≤ (m+3^(k+1))*F := Nat.mul_le_mul_right _ (Nat.add_le_add_left
            (Nat.pow_le_pow_right (by decide) hS) _)
          _ = _ := by unfold m; ring
      have h3 : F ≤ 2*(D-N) := by nlinarith [Nat.sub_add_cancel h.le]
      apply le_trans _ (Nat.mul_le_mul_right (D-N) (le_max_left (2*A+1) _))
      have ht := h2.trans (Nat.mul_le_mul_left _ h3)
      rw [mul_left_comm (2*A+1) 2] at ht
      omega

end IndexedGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R2.H2 := by
  intro K
  obtain ⟨C,hC⟩ := IndexedGap.gap (K+1) 1 2 (by decide)
  refine ⟨C, ?_⟩
  intro S f t hS ht hf N D h
  let j := S.sup id + 1
  have hj : j ∉ S := by
    intro hh
    have h : j ≤ S.sup id := Finset.le_sup (f := id) hh
    unfold j at h
    omega
  let g := Function.update f j t
  have hg (i : ℕ) (hi : i ∈ S) : g i = f i :=
    Function.update_of_ne (by rintro rfl; exact hj hi) _ _
  have hjg : g j = t := Function.update_self _ _ _
  have hpos : ∀ i ∈ insert j S, 0 < g i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rwa [hjg]
    · rw [hg i hi]; exact hf i hi
  have hgap := hC (insert j S) g (by rw [Finset.card_insert_of_notMem hj];omega) hpos
  dsimp only at hgap
  have hN : (∏ i ∈ insert j S, (1+g i)) = N := by
    rw [Finset.prod_insert hj,hjg]
    exact congrArg ((1+t)*·) (Finset.prod_congr rfl fun i hi => by rw [hg i hi])
  have hD : (∏ i ∈ insert j S, g i) = D := by
    rw [Finset.prod_insert hj,hjg,Finset.prod_congr (s₂ := S) rfl hg]
  rw [one_mul,hN,hD] at hgap
  exact (hgap h).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le)
