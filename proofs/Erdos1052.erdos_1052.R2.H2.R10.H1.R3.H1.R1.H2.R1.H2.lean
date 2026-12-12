import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! The valuation comparison detects membership among the remaining
primes. Processing one member preserves the equation after erasing it. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H1_R1_H2_R1.H2 := by
  intro N D B F V hN hD hv he
  let step := fun (s : ℕ × ℕ) (p : ℕ) =>
    if p.Prime ∧ p ∉ F ∧ s.1.factorization p < s.2.factorization p then
      (s.1*p,s.2*(p+1)) else s
  let good := fun (r : ℕ) => r.Prime ∧ r ≠ 2 ∧ r ∉ F
  have test (c d p : ℕ) (S : Finset ℕ) (hc : 0 < c) (hd : 0 < d)
      (hS : ∀ r ∈ S, good r) (hb : ∀ r ∈ S, r ≤ p)
      (h : d * (∏ r ∈ S, (r+1)) = c * ∏ r ∈ S, r)
      (hp : p.Prime) :
      d.factorization p = c.factorization p + if p ∈ S then 1 else 0 := by
    have hno : ¬ p ∣ ∏ r ∈ S, (r+1) := by
      intro hdiv
      obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hrd
      have hm := hb r hr
      obtain ⟨hrp,hr2,_⟩ := hS r hr
      have := hrp.two_le
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := hrp.odd_of_ne_two hr2
      have heq : p = r := by omega
      rw [← heq] at hrd
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hrd)
    have hshift : (∏ r ∈ S, (r+1)) ≠ 0 := (Finset.prod_pos (fun _ _ => by omega)).ne'
    have hprod : (∏ r ∈ S, r) ≠ 0 := (Finset.prod_pos (fun r hr => (hS r hr).1.pos)).ne'
    have hs : (∏ r ∈ S,r).factorization p = if p ∈ S then 1 else 0 := by
      rw [Nat.factorization_prod (fun r hr => (hS r hr).1.ne_zero), Finsupp.finsetSum_apply]
      have hval (r : ℕ) (hr : r ∈ S) : r.factorization p = if r = p then 1 else 0 := by
        rw [(hS r hr).1.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr (s₂ := S) rfl hval]
      simp
    have hh := congrArg (fun n : ℕ => n.factorization p) h
    rw [Nat.factorization_mul hd.ne' hshift,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hno,add_zero,
      Nat.factorization_mul hc.ne' hprod,Finsupp.add_apply,hs] at hh
    exact hh
  have descend : ∀ b c d : ℕ, 0 < c → 0 < d → ∀ S : Finset ℕ,
      (∀ r ∈ S, good r) → (∀ r ∈ S, r ≤ b) →
      d * (∏ r ∈ S, (r+1)) = c * (∏ r ∈ S,r) →
      let z := (List.range (b+1)).reverse.foldl step (c,d)
      z.1 = z.2 := by
    intro b
    induction b with
    | zero =>
      intro c d _ _ S hS hb h
      have h0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
        have := hb r hr
        have := (hS r hr).1.two_le
        omega
      simp [h0] at h
      simpa [step,List.range_succ] using h.symm
    | succ b ih =>
      intro c d hc hd S hS hb h
      dsimp only
      rw [List.range_succ, List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.foldl_cons]
      let p := b+1
      by_cases hmem : p ∈ S
      · obtain ⟨hp,_,hf⟩ := hS p hmem
        have hm := test c d p S hc hd hS hb h hp
        rw [if_pos hmem] at hm
        have hstep : step (c,d) p = (c*p,d*(p+1)) := if_pos ⟨hp,hf,by dsimp; omega⟩
        rw [hstep]
        refine ih _ _ (Nat.mul_pos hc hp.pos) (Nat.mul_pos hd (Nat.succ_pos _)) (S.erase p)
          (fun r hr => hS r (Finset.mem_of_mem_erase hr)) ?_ ?_
        · intro r hr
          obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
          have := hb r hr
          unfold p at hne
          omega
        · rw [← Finset.mul_prod_erase S (fun r => r+1) hmem,
            ← Finset.mul_prod_erase S (fun r => r) hmem] at h
          simpa only [mul_assoc] using h
      · have hstep : step (c,d) p = (c,d) := by
          apply if_neg
          rintro ⟨hp,_,hlt⟩
          have hv := test c d p S hc hd hS hb h hp
          rw [if_neg hmem,add_zero] at hv
          exact hlt.ne hv.symm
        rw [hstep]
        apply ih _ _ hc hd S hS _ h
        intro r hr
        have := hb r hr
        have hne : r ≠ b+1 := fun he => hmem (show b+1 ∈ S by rwa [← he])
        omega
  exact descend B N D hN hD V (fun p hp =>
    ⟨(hv p hp).1,(hv p hp).2.1,(hv p hp).2.2.1⟩) (fun p hp => (hv p hp).2.2.2) he
