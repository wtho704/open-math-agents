import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2

-- Credit: @wtho704
-- SPDX-License-Identifier: Apache-2.0

/-! Count primes by the terminal prime and the number of steps back up a chain.
Squarefreeness at each prime of S makes the upward step unique. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R2.H1 := by
  classical
  intro S k c L hp hd0 hlen
  have hS (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ ¬p ∣ 3^c := by
    obtain ⟨hp,h2,h3⟩ := hp p h
    exact ⟨hp,h2,fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (hp.dvd_of_dvd_pow h))⟩
  have hd : (∏ p ∈ S, (1+p)) ∣ 2^k*3^c*∏ p ∈ S,p := by
    simpa only [add_comm (1:ℕ)] using hd0
  have unique (r : ℕ) (hr : r ∈ S) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
      (hra : r ∣ 1+a) (hrb : r ∣ 1+b) : a = b := by
    obtain ⟨hpr,h2,hc⟩ := hS r hr
    by_contra hne
    have hsub : ({a,b} : Finset ℕ) ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    have hsq : r*r ∣ 2^k*3^c*∏ p ∈ S, p := by
      apply dvd_trans _ hd
      apply dvd_trans (mul_dvd_mul hra hrb)
      simpa [hne] using Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q) hsub
    rw [← Finset.mul_prod_erase S (fun x => x) hr, mul_left_comm] at hsq
    have hr' := Nat.dvd_of_mul_dvd_mul_left hpr.pos hsq
    rcases hpr.dvd_mul.mp hr' with h | h
    · rcases hpr.dvd_mul.mp h with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))
      · exact hc h
    · obtain ⟨p,hp,hdiv⟩ := (hpr.prime.dvd_finsetProd_iff _).mp h
      obtain ⟨hne',hp'⟩ := Finset.mem_erase.mp hp
      exact hne' ((Nat.prime_dvd_prime_iff_eq hpr (hS p hp').1).mp hdiv).symm
  have smaller (p r : ℕ) (hp : p ∈ S) (hr : r ∈ S) (h : r ∣ 1+p) : r < p := by
    have hl := Nat.le_of_dvd (by omega : 0 < 1+p) h
    have hp' := (hS p hp).1.odd_of_ne_two (hS p hp).2.1
    have hr' := (hS r hr).1.odd_of_ne_two (hS r hr).2.1
    obtain ⟨u,hu⟩ := hp'
    obtain ⟨v,hv⟩ := hr'
    have hne : r ≠ p := by
      rintro rfl
      have h1 : r ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl r)).mpr h
      exact (hS r hr).1.not_dvd_one h1
    omega
  let T := S.filter (fun p => ∀ r ∈ S, ¬ r ∣ 1+p)
  let g := fun r => if h : ∃ p ∈ S, r ∣ 1+p then h.choose else 0
  have step (p r : ℕ) (hp : p ∈ S) (hr : r ∈ S) (h : r ∣ 1+p) : g r = p := by
    have he : ∃ p ∈ S, r ∣ 1+p := ⟨p,hp,h⟩
    rw [show g r = he.choose by simp only [g,dif_pos he]]
    exact unique r hr _ _ he.choose_spec.1 hp he.choose_spec.2 h
  have path : ∀ p ∈ S, ∃ r ∈ T, ∃ n : ℕ, g^[n] r = p ∧
      (∀ i ≤ n, g^[i] r ∈ S) ∧
      (∀ i < n, g^[i] r < g^[i+1] r ∧ g^[i] r ∣ 1 + g^[i+1] r) := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases h : ∃ r ∈ S, r ∣ 1+p
      · obtain ⟨r,hr,hdv⟩ := h
        have hlt := smaller p r hp hr hdv
        obtain ⟨z,hz,n,he,hm,hs⟩ := ih r hlt hr
        have hn : g^[n+1] z = p := by rw [Function.iterate_succ_apply',he,step p r hp hr hdv]
        refine ⟨z,hz,n+1,hn,?_,?_⟩
        · intro i hi
          rcases eq_or_lt_of_le hi with rfl | hlo
          · rwa [hn]
          · exact hm i (by omega)
        · intro i hi
          by_cases h' : i = n
          · subst i; rw [hn,he]; exact ⟨hlt,hdv⟩
          · exact hs i (by omega)
      · push Not at h
        refine ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩,0,rfl,?_,?_⟩
        · intro i hi; have : i = 0 := by omega
          subst i; exact hp
        · intro i hi; omega
  have hsub : S ⊆ (T ×ˢ Finset.range (L+1)).image (fun x => g^[x.2] x.1) := by
    intro p hp
    obtain ⟨r,hr,n,he,hm,hs⟩ := path p hp
    have hn : n ≤ L := by
      apply hlen n (fun i => g^[n-i] r)
      · intro i hi
        exact hm _ (by omega)
      · intro i hi
        have h := (hs (n-(i+1)) (by omega)).2
        rw [show n-(i+1)+1 = n-i by omega,add_comm (1:ℕ)] at h
        exact h
    exact Finset.mem_image.mpr ⟨(r,n),Finset.mem_product.mpr
      ⟨hr,Finset.mem_range.mpr (by omega)⟩,he⟩
  have hh := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range] at hh
  simpa only [T, add_comm (1:ℕ)] using hh
