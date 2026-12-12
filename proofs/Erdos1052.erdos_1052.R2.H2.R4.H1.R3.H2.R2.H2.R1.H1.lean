import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Process the primes in decreasing order. No smaller odd prime
contributes to the valuation of a shifted factor at the current prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H2_R2_H2_R1.H1 := by
  intro A Q x e hA hQ T hT he
  let step := fun (n p : ℕ) =>
    if p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ x ∧ Q.factorization p < n.factorization p then
      n / p * (1+p) else n
  have test (c p : ℕ) (S : Finset ℕ) (hc : 0 < c)
      (hS : ∀ r ∈ S, r.Prime ∧ 3 ≤ r ∧ ¬ r ∣ x)
      (hb : ∀ r ∈ S, r ≤ p)
      (h : c * (∏ r ∈ S, (1+r)) = Q * 2^e * ∏ r ∈ S,r)
      (hp : p.Prime) (h3 : 3 ≤ p) :
      c.factorization p = Q.factorization p + if p ∈ S then 1 else 0 := by
    have hno : ¬p ∣ ∏ r ∈ S, (1+r) := by
      intro hd
      obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      have hle := Nat.le_of_dvd (by omega : 0 < 1+r) hrd
      have hm := hb r hr
      obtain ⟨hrp,hr3,_⟩ := hS r hr
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := hrp.odd_of_ne_two (by omega)
      have heq : p = r := by omega
      rw [← heq] at hrd
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr hrd)
    have hn2 : ¬p ∣ 2^e := fun hd =>
      (show p ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
    have hshift : (∏ r ∈ S, (1+r)) ≠ 0 := (Finset.prod_pos (fun _ _ => by omega)).ne'
    have hprod : (∏ r ∈ S, r) ≠ 0 := (Finset.prod_pos (fun r hr => (hS r hr).1.pos)).ne'
    have hs : (∏ r ∈ S,r).factorization p = if p ∈ S then 1 else 0 := by
      rw [Nat.factorization_prod (fun r hr => (hS r hr).1.ne_zero), Finsupp.finsetSum_apply]
      have hval (r : ℕ) (hr : r ∈ S) : r.factorization p = if r = p then 1 else 0 := by
        rw [(hS r hr).1.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr (s₂ := S) rfl hval]
      simp
    have hh := congrArg (fun n : ℕ => n.factorization p) h
    rw [Nat.factorization_mul hc.ne' hshift, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hno, add_zero,
      Nat.factorization_mul (by positivity) hprod,Finsupp.add_apply,
      Nat.factorization_mul hQ.ne' (by positivity),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn2,add_zero,hs] at hh
    exact hh
  have descend : ∀ b c : ℕ, 0 < c → ∀ S : Finset ℕ,
      (∀ r ∈ S, r.Prime ∧ 3 ≤ r ∧ ¬r ∣ x) → (∀ r ∈ S, r ≤ b) →
      c * (∏ r ∈ S, (1+r)) = Q * 2^e * (∏ r ∈ S,r) →
      (List.range (b+1)).reverse.foldl step c = Q * 2^e := by
    intro b
    induction b with
    | zero =>
      intro c _ S hS hb h
      have h0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
        have := hb r hr
        have := (hS r hr).2.1
        omega
      simp [h0] at h
      simpa [step,List.range_succ] using h
    | succ b ih =>
      intro c hc S hS hb h
      rw [List.range_succ, List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.foldl_cons]
      let p := b+1
      change (List.range (b+1)).reverse.foldl step (step c p) = _
      by_cases hmem : p ∈ S
      · obtain ⟨hp,h3,hx⟩ := hS p hmem
        have hv := test c p S hc hS hb h hp h3
        rw [if_pos hmem] at hv
        have hd : p ∣ c := by
          by_contra hnd
          have := Nat.factorization_eq_zero_of_not_dvd hnd
          omega
        have hstep : step c p = c/p*(1+p) := if_pos ⟨hp,h3,hx,by omega⟩
        rw [hstep]
        apply ih _ (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hc hd) hp.pos)
          (by omega)) (S.erase p)
        · exact fun r hr => hS r (Finset.mem_of_mem_erase hr)
        · intro r hr
          obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
          have := hb r hr
          unfold p at hne
          omega
        · rw [← Finset.mul_prod_erase S (fun r => 1+r) hmem,
            ← Finset.mul_prod_erase S (fun r => r) hmem] at h
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' hd,mul_assoc c,mul_left_comm p,h]
      · have hstep : step c p = c := by
          apply if_neg
          rintro ⟨hp,h3,_,hv⟩
          have hh := test c p S hc hS hb h hp h3
          rw [if_neg hmem] at hh
          omega
        rw [hstep]
        apply ih _ hc S hS _ h
        intro r hr
        have := hb r hr
        have hne : r ≠ b+1 := fun he => hmem (show b+1 ∈ S by rwa [← he])
        omega
  apply descend A A hA T hT _ he
  intro r hr
  have hne : T.Nonempty := ⟨r,hr⟩
  let p := T.max' hne
  have hm : p ∈ T := T.max'_mem hne
  obtain ⟨hp,h3,_⟩ := hT p hm
  have hv := test A p T hA hT (fun y hy => T.le_max' y hy) he hp h3
  rw [if_pos hm] at hv
  have hd : p ∣ A := by
    by_contra hnd
    have := Nat.factorization_eq_zero_of_not_dvd hnd
    omega
  exact (T.le_max' r hr).trans (Nat.le_of_dvd hA hd)
