import research.Erdos1052FermatIndex
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Zero density of possible prime Fermat indices

The preceding descent gives at most two distinct prime divisors for the index.
Choose three pairwise coprime squarefree moduli, each with arbitrarily small
totient ratio, using divergence of the sum of reciprocals of the primes. An
index supported on two primes must be coprime to one of the three moduli.
Counting whole periods and bounding the final incomplete period proves
ordinary natural density zero.
-/

namespace Erdos1052IndexDensity

private theorem product_ratio (T : Finset ℕ) (prime : ∀ p ∈ T, p.Prime) :
    (1 + ∑ p ∈ T, (1:ℝ)/p) * (∏ p ∈ T, p).totient ≤ (∏ p ∈ T, p : ℕ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have hp := prime p (Finset.mem_insert_self ..)
    have hS : ∀ q ∈ S, q.Prime := fun q h => prime q (Finset.mem_insert_of_mem h)
    have cp : p.Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hp (hS q h)).mpr (fun e => fresh (e ▸ h))
    have old := ih hS
    rw [Finset.sum_insert fresh,Finset.prod_insert fresh,Nat.totient_mul cp,Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    let A := ∑ q ∈ S, (1:ℝ)/q
    let F : ℝ := (∏ q ∈ S, q).totient
    let M : ℝ := (∏ q ∈ S, q : ℕ)
    have pos : (0:ℝ)<p := by exact_mod_cast hp.pos
    have nn : 0≤A := Finset.sum_nonneg (fun q _ => by positivity)
    have fn : 0≤F := by dsimp [F]; positivity
    change (1+A)*F ≤ M at old
    rw [←Nat.cast_prod]
    change (1+(1/(p:ℝ)+A))*((p-1)*F) ≤ p*M
    have prod := mul_le_mul_of_nonneg_left old pos.le
    have inv : (1:ℝ)/p*p=1 := div_mul_cancel₀ _ pos.ne'
    nlinarith only [prod,mul_nonneg nn fn,mul_nonneg (one_div_nonneg.mpr pos.le) fn,
      congrArg (fun t : ℝ => t*F) inv]

private theorem thin_modulus (L K : ℕ) (hL : 0<L) :
    ∃ M : ℕ, 0<M ∧ L.Coprime M ∧ K*M.totient ≤ M := by
  classical
  let f := Set.indicator {p : ℕ | p.Prime} (fun p => (1:ℝ)/p)
  have fpos (p : ℕ) : 0≤f p := by
    by_cases pr : p.Prime <;> simp [f,pr]
  let cut := Finset.range (L+1)
  obtain ⟨U,hU⟩ : ∃ U : Finset ℕ, (K:ℝ)+(∑ p ∈ cut,f p) < ∑ p ∈ U,f p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le fpos h)
  let T := (U \ cut).filter Nat.Prime
  have pr : ∀ p ∈ T, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  have split : (∑ p ∈ U,f p) ≤ (∑ p ∈ U \ cut,f p)+∑ p ∈ cut,f p := by
    calc
      _ = ∑ p ∈ (U \ cut) ∪ (U ∩ cut),f p := by rw [Finset.sdiff_union_inter]
      _ = _ := Finset.sum_union (Finset.disjoint_left.mpr (fun p hp hq =>
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2))
      _ ≤ _ := add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p _ _ => fpos p)) _
  have same : (∑ p ∈ T,(1:ℝ)/p) = ∑ p ∈ U \ cut,f p := by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [f,h]
  have large : (K:ℝ) ≤ 1+∑ p ∈ T,(1:ℝ)/p := by rw [same]; linarith
  let M := ∏ p ∈ T,p
  have mpos : 0<M := Finset.prod_pos fun p hp => (pr p hp).pos
  refine ⟨M,mpos,Nat.coprime_prod_right_iff.mpr (fun p hp => ?_),?_⟩
  · apply ((pr p hp).coprime_iff_not_dvd.mpr ?_).symm
    intro dv
    have le := Nat.le_of_dvd hL dv
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_range.mpr (by omega))
  · exact_mod_cast (mul_le_mul_of_nonneg_right large
      (show 0≤(M.totient:ℝ) by positivity)).trans (product_ratio T pr)

private theorem count_coprime (M N : ℕ) (hM : 0<M) :
    ((Finset.range N).filter M.Coprime).card ≤ (N/M+1)*M.totient := by
  let target := (Finset.range (N/M+1)) ×ˢ ((Finset.range M).filter M.Coprime)
  have le : ((Finset.range N).filter M.Coprime).card ≤ target.card :=
    Finset.card_le_card_of_injOn (fun n : ℕ => (n/M,n%M)) (by
      intro n hn
      obtain ⟨hr,c⟩ := Finset.mem_filter.mp hn
      have q := Nat.div_le_div_right (Finset.mem_range.mp hr).le (c:=M)
      have rem : M.Coprime (n%M) := by
        change Nat.gcd M (n%M)=1
        rw [Nat.gcd_comm,←Nat.gcd_rec M n]
        exact c
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le q),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),rem⟩⟩) (by
      intro i _ j _ eq
      obtain ⟨q,r⟩ := Prod.mk.inj eq
      have hi := Nat.mod_add_div i M
      have hj := Nat.mod_add_div j M
      rw [q,r] at hi
      omega)
  simpa [target,Finset.card_product,←Nat.totient_eq_card_coprime] using le

private theorem prime_hits_once {p A B : ℕ} (pr : p.Prime) (ab : A.Coprime B) :
    ¬(p∣A ∧ p∣B) := by
  rintro ⟨a,b⟩
  have h := Nat.dvd_gcd a b
  rw [ab.gcd_eq_one] at h
  exact pr.ne_one (Nat.dvd_one.mp h)

private theorem missing_column (P Q R U V W : Prop)
    (a : ¬(P ∧ Q)) (b : ¬(P ∧ R)) (c : ¬(Q ∧ R))
    (d : ¬(U ∧ V)) (e : ¬(U ∧ W)) (f : ¬(V ∧ W)) :
    (¬P ∧ ¬U) ∨ (¬Q ∧ ¬V) ∨ (¬R ∧ ¬W) := by tauto

private theorem small_support_avoids {s A B C : ℕ} (large : 1<s) (few : s.divisors.card≤4)
    (ab : A.Coprime B) (ac : A.Coprime C) (bc : B.Coprime C) :
    A.Coprime s ∨ B.Coprime s ∨ C.Coprime s := by
  let p := s.minFac
  have hp := Nat.minFac_prime large.ne'
  have shape := Erdos1052FermatIndex.shape_at_factor large few hp (Nat.minFac_dvd s)
  have pair : ∃ q : ℕ, q.Prime ∧ ∀ M : ℕ, ¬p∣M → ¬q∣M → M.Coprime s := by
    rcases shape with h | h | h | ⟨q,hq,_,h⟩
    · exact ⟨p,hp,fun M a _ => h ▸ (hp.coprime_iff_not_dvd.mpr a).symm⟩
    · exact ⟨p,hp,fun M a _ => h ▸ (hp.coprime_iff_not_dvd.mpr a).symm.pow_right 2⟩
    · exact ⟨p,hp,fun M a _ => h ▸ (hp.coprime_iff_not_dvd.mpr a).symm.pow_right 3⟩
    · exact ⟨q,hq,fun M a b => h ▸ (hp.coprime_iff_not_dvd.mpr a).symm.mul_right
        (hq.coprime_iff_not_dvd.mpr b).symm⟩
  obtain ⟨q,hq,hit⟩ := pair
  have pab := prime_hits_once hp ab
  have pac := prime_hits_once hp ac
  have pbc := prime_hits_once hp bc
  have qab := prime_hits_once hq ab
  have qac := prime_hits_once hq ac
  have qbc := prime_hits_once hq bc
  have pat : (¬p∣A ∧ ¬q∣A) ∨ (¬p∣B ∧ ¬q∣B) ∨ (¬p∣C ∧ ¬q∣C) :=
    missing_column _ _ _ _ _ _ pab pac pbc qab qac qbc
  exact pat.imp (fun h => hit _ h.1 h.2)
    (Or.imp (fun h => hit _ h.1 h.2) (fun h => hit _ h.1 h.2))

private theorem period_slice {N M K : ℕ} (mp : 0<M) (le : M≤N) (thin : (6*K)*M.totient≤M) :
    3*(K*((Finset.range N).filter M.Coprime).card) ≤ N := by
  have a := Nat.mul_le_mul_left (6*K) (count_coprime M N mp)
  have b := Nat.mul_le_mul_left (N/M+1) thin
  have c := Nat.div_mul_le_self N M
  have eqn : (6*K)*((N/M+1)*M.totient)=(N/M+1)*(6*K*M.totient) := by ring
  rw [eqn] at a
  have endBound := a.trans b
  rw [Nat.add_mul,one_mul] at endBound
  rw [Nat.mul_assoc] at endBound
  omega

/-- The integers greater than one with at most four divisors have natural
density zero, expressed by an eventual inverse-integer upper bound. -/
theorem four_divisor_density (K : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    K*((Finset.range N).filter (fun s => 1<s ∧ s.divisors.card≤4)).card ≤ N := by
  obtain ⟨A,ap,_,ta⟩ := thin_modulus 1 (6*K) (by decide)
  obtain ⟨B,bp,ab,tb⟩ := thin_modulus A (6*K) ap
  obtain ⟨C,cp,abc,tc⟩ := thin_modulus (A*B) (6*K) (Nat.mul_pos ap bp)
  obtain ⟨ac,bc⟩ := Nat.coprime_mul_iff_left.mp abc
  refine ⟨max A (max B C),?_⟩
  intro N hi
  have ma := period_slice ap ((le_max_left ..).trans hi) ta
  have mb := period_slice bp ((le_max_left ..).trans ((le_max_right ..).trans hi)) tb
  have mc := period_slice cp ((le_max_right ..).trans ((le_max_right ..).trans hi)) tc
  let X := (Finset.range N).filter A.Coprime
  let Y := (Finset.range N).filter B.Coprime
  let Z := (Finset.range N).filter C.Coprime
  have inc : (Finset.range N).filter (fun s => 1<s ∧ s.divisors.card≤4) ⊆ (X ∪ Y) ∪ Z := by
    intro s mem
    obtain ⟨range,h,few⟩ := Finset.mem_filter.mp mem
    rcases small_support_avoids h few ab ac bc with a|b|c
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨range,a⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨range,b⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨range,c⟩)
  have cnt : ((Finset.range N).filter (fun s => 1<s ∧ s.divisors.card≤4)).card ≤ X.card+Y.card+Z.card := by
    have h := Finset.card_le_card inc
    have g := Finset.card_union_le (X ∪ Y) Z
    have f := Finset.card_union_le X Y
    omega
  have mul := Nat.mul_le_mul_left K cnt
  simp only [Nat.mul_add] at mul
  change 3*(K*X.card)≤N at ma
  change 3*(K*Y.card)≤N at mb
  change 3*(K*Z.card)≤N at mc
  omega

/-- A Fermat index of a genuine candidate with exponent-eleven kernel. -/
def compatible (s : ℕ) : Prop :=
  20 ≤ s ∧ (2^(2^s)+1).Prime ∧ ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧ n.factorization 3=11 ∧ padicValNat 2 n=2^s

open scoped Classical in
/-- The high prime-source levels of actual unitary perfect numbers in the
3^11 branch have ordinary natural density zero. -/
theorem prime_fermat_level_density_zero (K : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    K*((Finset.range N).filter compatible).card ≤ N := by
  obtain ⟨N₀,h⟩ := four_divisor_density K
  refine ⟨N₀,fun N hi => (Nat.mul_le_mul_left K (Finset.card_le_card ?_)).trans (h N hi)⟩
  intro s mem
  obtain ⟨range,big,pr,n,hn,hk,he,ha⟩ := Finset.mem_filter.mp mem
  have large : 1<s := by omega
  exact Finset.mem_filter.mpr ⟨range,large,(Erdos1052FermatIndex.index_budget hn hk he ha large pr).2⟩

end Erdos1052IndexDensity
