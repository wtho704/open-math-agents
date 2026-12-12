import OMAReductions.R_erdos_404_R1

/-!
# A two-point test for the arithmetic part of Erdős 404

For an endpoint E of 53-adic order d, use the H consecutive factorials
immediately before E. Normalize by (E-H)! and reduce modulo 53^(2d).
Each normalized term is an integral polynomial in E. Its value on multiples
of 53^d is affine in the multiplier, since the square of 53^d vanishes.
Thus a subset giving the same sum at 0 and 53^d works at *every* endpoint.
Two sets of these common values of density greater than one half suffice,
using disjoint sets of indices. The two density bounds remain conjectural.

The coverage approach via intervals is motivated by the discussion on
https://www.erdosproblems.com/forum/thread/404 and by the prior reduction
erdos-404.R1.H1.R1. The argument below starts at 1! and includes ordinary
single-level steps in the same test.
-/

namespace OMA.R_erdos_404_R1_H1_R2

open Finset
open scoped Classical

/-- Even offsets. Count each common output once, regardless of multiplicity. -/
def H1 : Prop := ∀ d : ℕ, 1 ≤ d →
  let H := 53 * ((3*d+3)/4)
  let M := 53 ^ (2*d)
  let P := fun (x : ZMod M) (j : ℕ) => ∏ i ∈ range j, (x + i + 1 - H)
  M < 2 * (univ.filter (fun z : ZMod M => ∃ S : Finset ℕ,
    (∀ j ∈ S, j < H ∧ j % 2 = 0) ∧
    ∑ j ∈ S, P 0 j = z ∧ ∑ j ∈ S, P (53^d) j = z)).card

/-- Odd offsets, using the same length, modulus and two sample points. -/
def H2 : Prop := ∀ d : ℕ, 1 ≤ d →
  let H := 53 * ((3*d+3)/4)
  let M := 53 ^ (2*d)
  let P := fun (x : ZMod M) (j : ℕ) => ∏ i ∈ range j, (x + i + 1 - H)
  M < 2 * (univ.filter (fun z : ZMod M => ∃ S : Finset ℕ,
    (∀ j ∈ S, j < H ∧ j % 2 = 1) ∧
    ∑ j ∈ S, P 0 j = z ∧ ∑ j ∈ S, P (53^d) j = z)).card

/-- Affine dependence on the multiplier, valid over any commutative ring. -/
theorem affine_products {R : Type} [CommRing R] (T : R) (hT : T ^ 2 = 0)
    (b : ℕ → R) (j : ℕ) :
    ∃ a c : R, ∀ u : R, (∏ i ∈ range j, (u*T + b i)) = a + u*T*c := by
  induction j with
  | zero => exact ⟨1,0,fun u => by simp⟩
  | succ j ih =>
    obtain ⟨a,c,h⟩ := ih
    refine ⟨a*b j,a+c*b j,fun u => ?_⟩
    rw [prod_range_succ, h]
    linear_combination u^2*c*hT

theorem two_points {R : Type} [CommRing R] (T : R) (hT : T ^ 2 = 0)
    (H : ℕ) (S : Finset ℕ) (z : R)
    (h₀ : ∑ j ∈ S, ∏ i ∈ range j, ((0:R) + i + 1 - H) = z)
    (h₁ : ∑ j ∈ S, ∏ i ∈ range j, (T + i + 1 - H) = z) (u : R) :
    ∑ j ∈ S, ∏ i ∈ range j, (u*T + i + 1 - H) = z := by
  choose a c hc using affine_products T hT (fun i => (i:R) + 1 - H)
  have h (v : R) : (∑ j ∈ S, ∏ i ∈ range j, (v*T + i + 1 - H)) =
      (∑ j ∈ S, a j) + v*T*(∑ j ∈ S, c j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← hc j v]
    exact prod_congr rfl (fun i _ => by ring)
  have h0 := h 0
  have h1 := h 1
  rw [zero_mul, h₀, zero_mul, add_zero] at h0
  rw [one_mul, h₁, ← h0] at h1
  rw [h, ← h0, mul_assoc, show T * (∑ j ∈ S, c j) = 0 from
    add_left_cancel (h1.symm.trans (add_zero z).symm), mul_zero, add_zero]

theorem overlap {G : Type} [AddCommGroup G] [Fintype G] (A B : Finset G)
    (hA : Fintype.card G < 2 * A.card) (hB : Fintype.card G < 2 * B.card)
    (x : G) : ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  let D := B.image (fun b => x-b)
  have hD : D.card = B.card := card_image_of_injective _ (fun _ _ he => sub_right_inj.mp he)
  have hs := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at hs
  obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ \ A).card < D.card by omega)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact ⟨_,by simpa using h,b,hb,sub_add_cancel _ _⟩

theorem normalized_cover (he : H1) (ho : H2) (d : ℕ) (hd : 1 ≤ d)
    (E : ℕ) (hE : 53^d ∣ E) :
    let H := 53 * ((3*d+3)/4)
    let M := 53 ^ (2*d)
    ∀ z : ZMod M, ∃ S : Finset ℕ, (∀ j ∈ S, j < H) ∧
      ∑ j ∈ S, ∏ i ∈ range j, ((E : ZMod M) + i + 1 - H) = z := by
  intro H M z
  let T : ZMod M := 53^d
  have hT : T^2 = 0 := by
    have h : (M : ZMod M) = 0 := ZMod.natCast_eq_zero_iff _ _ |>.mpr (dvd_refl _)
    simpa only [M, T, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm d 2] using h
  obtain ⟨k,rfl⟩ := hE
  have hek : ((53^d*k : ℕ) : ZMod M) = (k : ZMod M)*T := by
    simp [T, mul_comm]
  have h0 := he d hd
  have h1 := ho d hd
  let P := fun (x : ZMod M) (j : ℕ) => ∏ i ∈ range j, (x + i + 1 - H)
  let A := fun t : ℕ => univ.filter (fun w : ZMod M => ∃ S : Finset ℕ,
    (∀ j ∈ S, j < H ∧ j % 2 = t) ∧
    ∑ j ∈ S, P 0 j = w ∧ ∑ j ∈ S, P T j = w)
  obtain ⟨a,ha,b,hb,hab⟩ := overlap (A 0) (A 1) (by rw [ZMod.card]; exact h0)
    (by rw [ZMod.card]; exact h1) z
  obtain ⟨S,hS,hs₀,hs₁⟩ := (mem_filter.mp ha).2
  obtain ⟨U,hU,hu₀,hu₁⟩ := (mem_filter.mp hb).2
  have hsu : Disjoint S U := disjoint_left.mpr fun j hj hj' => by
    have := (hS j hj).2
    have := (hU j hj').2
    omega
  refine ⟨S ∪ U, ?_, ?_⟩
  · intro j hj
    exact (mem_union.mp hj).elim (fun x => (hS j x).1) (fun x => (hU j x).1)
  · rw [sum_union hsu,hek,two_points T hT H S a hs₀ hs₁,two_points T hT H U b hu₀ hu₁,hab]

/-- Bounding the valuation of a preceding factorial by reflecting
the last terms in E. -/
theorem reflected {p E d k : ℕ} [Fact p.Prime]
    (he : p^d ∣ E) (he0 : 0 < E) (hk : 0 < k) (hkd : k < p^d) :
    padicValNat p (E-k) ≤ padicValNat p k := by
  have hke := hkd.trans_le (Nat.le_of_dvd he0 he)
  by_contra! h
  have hlt : padicValNat p k < d := by
    by_contra! hn
    exact (not_le_of_gt hkd) (Nat.le_of_dvd hk ((padicValNat_dvd_iff_le hk.ne').mpr hn))
  have ht := Nat.dvd_sub ((Nat.pow_dvd_pow p hlt).trans he)
    ((padicValNat_dvd_iff_le (show E-k ≠ 0 by omega)).mpr h)
  rw [show E-(E-k)=k by omega] at ht
  exact pow_succ_padicValNat_not_dvd hk.ne' ht

theorem end_bound {p E d : ℕ} [Fact p.Prime] (he : p^d ∣ E) (he0 : 0 < E)
    (k : ℕ) (hk : k < p^d) :
    padicValNat p (E-1).factorial ≤
      padicValNat p (E-(k+1)).factorial + padicValNat p k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := hk.trans_le (Nat.le_of_dvd he0 he)
    have hh := ih (by omega)
    have hmul : padicValNat p (E-(k+1)).factorial =
        padicValNat p (E-(k+1)) + padicValNat p (E-(k+1+1)).factorial := by
      have eq : (E-(k+1)).factorial = (E-(k+1))*(E-(k+1+1)).factorial := by
        conv => lhs; rw [show E-(k+1) = E-(k+1+1)+1 by omega,Nat.factorial_succ]
        rw [show E-(k+1+1)+1 = E-(k+1) by omega]
      rw [eq,padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    have h := reflected he he0 (Nat.succ_pos k) hk
    rw [hmul] at hh
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    apply hh.trans
    rw [add_comm (padicValNat p (E-(k+1))),add_assoc]
    exact Nat.add_le_add le_rfl (Nat.add_le_add h le_rfl)

theorem block_bound {E d H : ℕ} [Fact (Nat.Prime 53)]
    (he : 53^d ∣ E) (hd : d = padicValNat 53 E) (he0 : 0 < E)
    (hh : H = 53*((3*d+3)/4)) (hd0 : 1 ≤ d) (hlt : H ≤ 53^d) :
    padicValNat 53 E.factorial ≤ padicValNat 53 (E-H).factorial + 2*d := by
  have hpd : H - 1 < 53^d := by omega
  have h := end_bound he he0 (H-1) hpd
  rw [show H-1+1 = H by omega] at h
  have hb := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 53
    (show H-1 ≠ 0 by omega)
  have hv : padicValNat 53 (H-1).factorial ≤ d := by omega
  have hm : padicValNat 53 E.factorial = d + padicValNat 53 (E-1).factorial := by
    conv => lhs; rw [show E = E-1+1 by omega, Nat.factorial_succ,
      show E-1+1 = E by omega, padicValNat.mul he0.ne' (Nat.factorial_ne_zero _)]
    rw [hd]
  omega

theorem length_bound (d : ℕ) (h : 1 ≤ d) :
    53*((3*d+3)/4) ≤ 53^d ∧ (2 ≤ d → 53 + 53*((3*d+3)/4) < 53^d) := by
  have bound : ∀ k : ℕ, 53*(k+3) < 53^(k+2) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+2 = k+2+1 by omega, pow_succ]
      omega
  by_cases hd : d = 1
  · subst d; decide
  have hb := bound (d-2)
  rw [show d-2+2=d by omega] at hb
  omega

/-- If a prefix sum W vanishes to the order of N!, append a subset of
the next block to pay for all digits up to the order of E!. -/
theorem lift_block (he : H1) (ho : H2) [Fact (Nat.Prime 53)]
    {N E d H W : ℕ} (hE : 53^d ∣ E) (hd : 1 ≤ d) (hH : H = 53 * ((3*d+3)/4))
    (eq : E = N+H) (hW : 53 ^ padicValNat 53 N.factorial ∣ W)
    (hb : padicValNat 53 E.factorial ≤ padicValNat 53 N.factorial + 2*d) :
    ∃ U : Finset ℕ, U ⊆ Ico N E ∧
      53 ^ padicValNat 53 E.factorial ∣ W + ∑ i ∈ U, i.factorial := by
  let M := 53 ^ (2*d)
  let V := 53 ^ padicValNat 53 N.factorial
  obtain ⟨w,hw⟩ := hW
  obtain ⟨v,hv⟩ := (show V ∣ N.factorial from pow_padicValNat_dvd)
  have cop : Nat.Coprime 53 v := by
    apply (show Nat.Prime 53 by decide).coprime_iff_not_dvd.mpr
    intro h
    apply pow_succ_padicValNat_not_dvd (p := 53) (Nat.factorial_ne_zero N)
    rw [pow_succ]
    exact dvd_trans (Nat.mul_dvd_mul_left V h) (dvd_of_eq hv.symm)
  have hvu : IsUnit (v : ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr (cop.symm.pow_right _)
  obtain ⟨u,hu⟩ := hvu
  let z := (↑u⁻¹ : ZMod M) * (-(w : ZMod M))
  have hz : (w : ZMod M) + v*z = 0 := by
    dsimp only [z]
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
  obtain ⟨S,hS,hs⟩ := normalized_cover he ho d hd E hE z
  let f := fun j => N+j
  have inj : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  have hsub : S.image f ⊆ Ico N E := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := hS i hi
    dsimp only [f]
    apply mem_Ico.mpr
    omega
  refine ⟨S.image f,hsub,?_⟩
  let P := fun j => ∏ i ∈ range j, ((E : ZMod M) + i + 1 - H)
  have hP : ∑ j ∈ S, P j = z := by subst H; exact hs
  let r := fun j => ∏ i ∈ range j, (N+i+1)
  have hr (j : ℕ) : (N+j).factorial = N.factorial * r j := by
    dsimp only [r]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, Nat.factorial_succ, ih, prod_range_succ]
      ring
  have rr (j : ℕ) : (r j : ZMod M) = P j := by
    dsimp only [r]
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    rw [eq]
    push_cast
    ring
  have hdiv : M ∣ w + v*(∑ j ∈ S, r j) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,sum_congr rfl (fun j _ => rr j),hP]
    exact hz
  apply (Nat.pow_dvd_pow 53 hb).trans
  rw [pow_add,sum_image inj.injOn,hw]
  simp only [f,hr]
  rw [← mul_sum]
  change V * M ∣ V*w + N.factorial * (∑ i ∈ S, r i)
  rw [hv,mul_assoc,← mul_add]
  exact Nat.mul_dvd_mul_left V hdiv

theorem endpoint (he : H1) (ho : H2) [Fact (Nat.Prime 53)] (E : ℕ)
    (he0 : 0 < E) (hE : 53 ∣ E) :
    ∃ A : Finset ℕ, A ⊆ Ico 1 E ∧ 1 ∈ A ∧
      53 ^ padicValNat 53 E.factorial ∣ ∑ i ∈ A, i.factorial := by
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    have he53 : 53 ≤ E := Nat.le_of_dvd he0 hE
    by_cases e : E = 53
    · subst E
      have hval : padicValNat 53 (Nat.factorial 53) ≤ 1 := by
        have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 53 (show 53 ≠ 0 by decide)
        omega
      refine ⟨{1,2,5,6,7}, ?_, by simp, (Nat.pow_dvd_pow 53 hval).trans ?_⟩
      · simp [Finset.insert_subset_iff,Finset.mem_Ico]
      · decide
    let d := padicValNat 53 E
    let H := 53*((3*d+3)/4)
    have hd : 1 ≤ d := (padicValNat_dvd_iff_le he0.ne').mp (by simpa using hE)
    have hpow : 53^d ∣ E := pow_padicValNat_dvd
    obtain ⟨hl,hlt⟩ := length_bound d hd
    have hHE : H < E := by
      by_cases h : d = 1
      · dsimp only [H]
        rw [h]
        omega
      · have h1 := hlt (by omega)
        have h2 := Nat.le_of_dvd he0 hpow
        dsimp only [H]
        omega
    let N := E-H
    have hh0 : 0 < H := by dsimp only [H]; omega
    have hN : N < E := Nat.sub_lt he0 hh0
    have hN0 : 0 < N := Nat.sub_pos_of_lt hHE
    have hdiv : 53 ∣ N := Nat.dvd_sub hE (dvd_mul_right 53 _)
    have eq : E = N+H := (Nat.sub_add_cancel hHE.le).symm
    obtain ⟨A,hA,h1,hv⟩ := ih N hN hN0 hdiv
    have hv' := block_bound (H := H) hpow rfl he0 rfl hd hl
    obtain ⟨B,hB,hs⟩ := lift_block he ho hpow hd rfl eq hv hv'
    have hdisj : Disjoint A B := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (not_lt_of_ge (mem_Ico.mp (hB hj)).1) (mem_Ico.mp (hA hi)).2
    refine ⟨A ∪ B, ?_, mem_union_left _ h1, by rw [sum_union hdisj]; exact hs⟩
    intro i hi
    apply mem_Ico.mpr
    rcases mem_union.mp hi with ha | hb
    · have := mem_Ico.mp (hA ha)
      omega
    · have := mem_Ico.mp (hB hb)
      omega

theorem main : H1 → H2 → OMA.R_erdos_404_R1.H1 := by
  intro he ho
  have hp : Nat.Prime 53 := by decide
  let inst : Fact (Nat.Prime 53) := ⟨hp⟩
  refine ⟨53,hp,1,le_rfl,fun k => ?_⟩
  by_cases hk : k = 0
  · exact ⟨{1}, by simp [hk], by simp, by simp [hk]⟩
  have he0 : 0 < 53*k := by omega
  obtain ⟨A,hA,h1,hdiv⟩ := endpoint he ho (53*k) he0 (dvd_mul_right 53 k)
  refine ⟨A,?_,h1,?_⟩
  · intro i hi
    have h := mem_Ico.mp (hA hi)
    apply mem_Ico.mpr
    omega
  · have hb : k ≤ padicValNat 53 (53*k).factorial := by
      rw [padicValNat_factorial_mul]
      omega
    exact (Nat.pow_dvd_pow _ hb).trans hdiv

end OMA.R_erdos_404_R1_H1_R2
