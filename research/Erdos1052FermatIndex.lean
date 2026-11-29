import research.Erdos1052PrimePairs
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4
import proofs.«mo-383878»
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# At most four divisors of a prime Fermat index in the 3^11 branch

If v₂(n)=2^s and F_s itself is prime, descend to a genuine unitary perfect
number with odd binary valuation b=2^s-1. Witeg4's reviewed odd-exponent
bound gives 2^ω(b)+v₃(b)≤9. For every divisor d>1 of s, Bang's theorem
supplies a different prime of order d dividing b. The sole exception d=6
is already excluded by the predecessor sieve. Thus
2^(τ(s)-1)+v₃(2^s-1)≤9, and τ(s)≤4.

The base-two Bang theorem is taken directly from JamesSlash's merged
mo-383878 proof, credited there to sebastianbachmaier's #3563. The
odd-exponent bound is the reviewed H1.R4 calculation of witeg4, based on
the observations of aroth01 and studer. The descent and its application to
the prime Fermat index are due to wtho704.
-/

namespace Erdos1052FermatIndex

private theorem prime_of_order {d : ℕ} (h : 1<d) (except : d≠6) :
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p)=d := by
  by_cases big : 7≤d
  · exact OMAmo383878.zsigmondy d big
  have small : d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases small with rfl | rfl | rfl | rfl
  · refine ⟨3,by decide,?_⟩
    rw [orderOf_eq_iff (by decide)]
    exact ⟨by decide,by intro m hm hm0; interval_cases m; decide⟩
  · refine ⟨7,by decide,?_⟩
    rw [orderOf_eq_iff (by decide)]
    exact ⟨by decide,by intro m hm hm0; interval_cases m <;> decide⟩
  · refine ⟨5,by decide,?_⟩
    rw [orderOf_eq_iff (by decide)]
    exact ⟨by decide,by intro m hm hm0; interval_cases m <;> decide⟩
  · refine ⟨31,by decide,?_⟩
    rw [orderOf_eq_iff (by decide)]
    exact ⟨by decide,by intro m hm hm0; interval_cases m <;> decide⟩

theorem index_injection_bound {s : ℕ} (hs : 0<s) (six : ¬6∣s) :
    s.divisors.card-1 ≤ (2^s-1).primeFactors.card := by
  classical
  let b : ℕ := 2^s-1
  have bp : 0<b := by
    have p := Nat.le_self_pow hs.ne' 2
    dsimp [b]; omega
  let orders := b.primeFactors.image (fun p => orderOf (2 : ZMod p))
  have incl : s.divisors.erase 1 ⊆ orders := by
    intro d hd
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨div,_⟩ := Nat.mem_divisors.mp mem
    have pos := Nat.pos_of_dvd_of_pos div hs
    obtain ⟨p,pr,ord⟩ := prime_of_order (by omega : 1<d) (fun e => six (e ▸ div))
    have : Fact p.Prime := ⟨pr⟩
    have root := (OMAmo383878.two_pow_dvd_of_orderOf ord).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 div)
    exact Finset.mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pr,root,bp.ne'⟩,ord⟩
  rw [←Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hs.ne')]
  exact (Finset.card_le_card incl).trans Finset.card_image_le

/-- The restriction applies to the actual proper-unitary-divisor declaration. -/
theorem index_budget {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11)
    (ha : padicValNat 2 n=2^s) (hs : 1<s) (hf : (2^(2^s)+1).Prime) :
    2^(s.divisors.card-1)+padicValNat 3 (2^s-1) ≤ 9 ∧ s.divisors.card≤4 := by
  have high : 2 ≤ (2:ℕ)^s := Nat.le_self_pow (by omega) 2
  obtain ⟨w,_,hw,hv,we,wk⟩ := Erdos1052FermatDescent.descend_prime_source hn hk he ha high hf
  have periods := Erdos1052FermatDescent.predecessor_periods hw wk we (by omega) hv
  have six : ¬6∣s := periods 6 (by decide)
  have even : Even (2^s : ℕ) := Even.pow_of_ne_zero (by decide) (by omega)
  obtain ⟨v,ev⟩ := even
  have odd : Odd (padicValNat 2 w) := ⟨v-1,by omega⟩
  have bound :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4.ElevenSpecial.refined hw wk we odd
  have b : padicValNat 2 w=2^s-1 := by omega
  rw [b] at bound
  have inject := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (index_injection_bound (by omega) six)
  refine ⟨by omega,?_⟩
  by_contra! bad
  have power := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 4 ≤ s.divisors.card-1 by omega)
  omega

private theorem prime_of_small_divisor_count {u : ℕ} (hu : 1<u) (hc : u.divisors.card≤2) :
    u.Prime := by
  by_contra np
  have f := Nat.minFac_prime hu.ne'
  have lo := f.one_lt
  have lt := (Nat.not_prime_iff_minFac_lt hu).mp np
  have incl : ({1,u.minFac,u} : Finset ℕ) ⊆ u.divisors := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have num : ({1,u.minFac,u} : Finset ℕ).card=3 := by
    simp [ne_of_lt lo,ne_of_lt lt,ne_of_lt hu]
  have := Finset.card_le_card incl
  omega

theorem shape_at_factor {s p : ℕ} (hs : 1<s) (hc : s.divisors.card≤4)
    (hp : p.Prime) (pd : p∣s) :
    s=p ∨ s=p^2 ∨ s=p^3 ∨ ∃ q, q.Prime ∧ p≠q ∧ s=p*q := by
  let e := s.factorization p
  let u := s/p^e
  have s0 : s≠0 := by omega
  have u0 : 0<u := Nat.ordCompl_pos p s0
  have ep : 0<e := hp.factorization_pos_of_dvd s0 pd
  have mul : p^e*u=s := Nat.ordProj_mul_ordCompl_eq_self s p
  have cop : p.Coprime u := Nat.coprime_ordCompl hp s0
  have card := (cop.pow_left e).card_divisors_mul
  rw [mul,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range] at card
  by_cases unit : u=1
  · rw [unit,mul_one] at mul
    rw [unit] at card
    simp only [Nat.divisors_one,Finset.card_singleton,mul_one] at card
    have ex : e=1 ∨ e=2 ∨ e=3 := by omega
    rcases ex with a | a | a
    · exact Or.inl (by simpa [a] using mul.symm)
    · exact Or.inr (Or.inl (by simpa [a] using mul.symm))
    · exact Or.inr (Or.inr (Or.inl (by simpa [a] using mul.symm)))
  · have uu : 1<u := by omega
    have count : 2≤u.divisors.card := by
      have incl : ({1,u} : Finset ℕ) ⊆ u.divisors := by
        simp [Finset.insert_subset_iff,Nat.mem_divisors_self u u0.ne',u0.ne']
      have hcard : ({1,u} : Finset ℕ).card=2 := by simp [uu.ne]
      have := Finset.card_le_card incl
      omega
    have e1 : e=1 := by nlinarith only [ep,count,card,hc]
    rw [e1] at card mul
    simp only [pow_one] at mul
    have pr := prime_of_small_divisor_count uu (by omega)
    exact Or.inr (Or.inr (Or.inr ⟨u,pr,(Nat.coprime_primes hp pr).mp cop,mul.symm⟩))

/-- Every admissible level is a prime, prime square, prime cube, or a
product of distinct primes. In particular, the even levels above 19 are twice a prime. -/
theorem prime_index_shapes {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11)
    (ha : padicValNat 2 n=2^s) (hs : 20 ≤ s) (hf : (2^(2^s)+1).Prime) :
    (∃ p, p.Prime ∧ (s=p ∨ s=p^2 ∨ s=p^3 ∨ ∃ q, q.Prime ∧ p≠q ∧ s=p*q)) ∧
    (Even s → ∃ q, q.Prime ∧ 11≤q ∧ s=2*q) := by
  have hbig : 1<s := by omega
  have c := (index_budget hn hk he ha hbig hf).2
  refine ⟨⟨s.minFac,Nat.minFac_prime hbig.ne',shape_at_factor hbig c (Nat.minFac_prime hbig.ne')
    (Nat.minFac_dvd _)⟩,?_⟩
  intro even
  rcases shape_at_factor hbig c Nat.prime_two (even_iff_two_dvd.mp even) with h | h | h | ⟨q,pr,_,eqn⟩
  · omega
  · omega
  · omega
  · have q10 : q≠10 := by rintro rfl; exact (by decide : ¬Nat.Prime 10) pr
    exact ⟨q,pr,by omega,eqn⟩

end Erdos1052FermatIndex
