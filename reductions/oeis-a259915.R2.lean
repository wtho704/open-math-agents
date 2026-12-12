import OMAStatements.S_oeis_a259915

-- Reduction oeis-a259915.R2 of A259915: Least positive integer k such that phi(k) and sigma(k*n) are both squares, where phi(.) is Euler's totient function and sigma(m) i
-- Credit: @wtho704
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a259915_R2
/-!
# Square classes of Euler totients and divisor sums

Work over F₂ on the full space of valuation vectors. No smoothness
restriction is imposed. If a prescribed pair of classes cannot be attained
using squarefree multipliers with all primes > B, a single linear functional
separating it from the span produces two completely additive parities f,g
satisfying f(p-1)=g(p+1) at *every* prime p>B.

H1 is the inverse problem for this extremal correlation on primes. It asks
only for structure up to a set of primes with convergent reciprocal sum.
For example, agreement at primes outside such a set with two quadratic
Dirichlet characters, in additive notation, suffices for its conclusion.
A comparison for one shifted multiplicative function alone does not give
this two-shift input.

H2 is an independent thin-set version of Dirichlet's theorem. It follows
classically by logarithmic weighting, Dirichlet on fixed progressions and
Brun–Titchmarsh on the tail. For q outside the modulus use CRT and bound
the reciprocal sum over primes p ≤ X in either of the two excluded classes
modulo dq by O_d(1/q) + O(log log X / (φ(d) q)). First remove finitely
many q exactly by CRT. The remaining tail can be made arbitrarily small,
while the finite local density product stays bounded away from zero.

Below, comparisons near +1 and -1 eliminate the two residual parities.
The result gives the full rational conjecture in the comments of A259915,
with squarefree multiplier avoiding any finite list of primes.
-/

open Finset ArithmeticFunction
open scoped Classical

/-- Extremal inverse problem. The values 0,1 represent the signs +1,-1. -/
def H1 : Prop :=
  ∀ f g : ℕ → ZMod 2,
    (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) →
    (∀ x y, 0 < x → 0 < y → g (x*y) = g x + g y) →
    (∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → f (p-1) = g (p+1)) →
    ∃ d : ℕ, 0 < d ∧ ∃ E : Set ℕ, (∀ q ∈ E, q.Prime) ∧
      Summable (fun q : ℕ => if q ∈ E then (q:ℝ)⁻¹ else 0) ∧
      ∀ x : ℕ, 0 < x → x ≡ 1 [MOD d] → (∀ q ∈ E, ¬ q ∣ x) → f x = 0 ∧ g x = 0

/-- Arbitrarily large primes in a progression whose two neighbours
avoid a thin set of prime factors away from the modulus. -/
def H2 : Prop :=
  ∀ E : Set ℕ, (∀ q ∈ E, q.Prime) →
    Summable (fun q : ℕ => if q ∈ E then (q:ℝ)⁻¹ else 0) →
    ∀ D r B : ℕ, 0 < D → 6 ∣ D → r.Coprime D →
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≡ r [MOD D] ∧
      ∀ q ∈ E, ¬q ∣ D → ¬q ∣ p-1 ∧ ¬q ∣ p+1

lemma parity_eq {x y : ZMod 2} (h : x+y=0) : x=y := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

/-- An infinite generating family poses no difficulty. A linear
combination is finitely supported, and every nonzero scalar equals one. -/
lemma subset_sum {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (P : Set ℕ) (v : ℕ → V) (z : V)
    (h : ∀ L : Module.Dual (ZMod 2) V, (∀ p ∈ P, L (v p) = 0) → L z = 0) :
    ∃ I : Finset ℕ, (∀ p ∈ I, p ∈ P) ∧ ∑ p ∈ I, v p = z := by
  let g : P → V := fun p => v p.val
  let W := Submodule.span (ZMod 2) (Set.range g)
  have hz : z ∈ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W z).mp
    intro L hL
    apply h L
    intro p hp
    exact (Submodule.mem_dualAnnihilator L).mp hL _
      (Submodule.subset_span (Set.mem_range_self (f:=g) (⟨p,hp⟩ : P)))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine ⟨c.support.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  · rw [sum_image Subtype.val_injective.injOn, ← hc]
    unfold Finsupp.sum
    apply sum_congr rfl
    intro p hp
    have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    change v p.val = c p • g p
    rw [hone _ (Finsupp.mem_support_iff.mp hp),one_smul]

lemma of_trivial_parities
    (h : ∀ f g : ℕ → ZMod 2,
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) →
      (∀ x y, 0 < x → 0 < y → g (x*y) = g x + g y) →
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → f (p-1) = g (p+1)) →
      ∀ a : ℕ, 0 < a → f a = 0 ∧ g a = 0)
    {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (v : ℕ → V)
    (hm : ∀ x y, 0 < x → 0 < y → v (x*y) = v x + v y)
    (a b B : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧ B < p) ∧
      ∑ p ∈ I, (v (p-1),v (p+1)) = (v a,v b) := by
  apply subset_sum {p : ℕ | p.Prime ∧ B < p} (fun p => (v (p-1),v (p+1))) (v a,v b)
  intro L hL
  let f (n : ℕ) := L (v n,0)
  let g (n : ℕ) := L (0,v n)
  have split (x y : ℕ) : L (v x,v y) = f x + g y := by
    simp only [f,g,← map_add,Prod.mk_add_mk,zero_add,add_zero]
  have hf (x y) (hx : 0 < x) (hy : 0 < y) : f (x*y) = f x + f y := by
    simp only [f,hm x y hx hy,← map_add,Prod.mk_add_mk,zero_add]
  have hg (x y) (hx : 0 < x) (hy : 0 < y) : g (x*y) = g x + g y := by
    simp only [g,hm x y hx hy,← map_add,Prod.mk_add_mk,zero_add]
  have hfg := h f g hf hg ⟨B,fun p hp hp' => parity_eq
    ((split (p-1) (p+1)).symm.trans (hL p ⟨hp,hp'⟩))⟩
  rw [split,(hfg a ha).1,(hfg b hb).2,add_zero]

/-- Choose a prime with one specified neighbour 2*M*z, where z = 1 mod M.
Prime factors of M are allowed at this stage. -/
lemma near (h2 : H2) {E : Set ℕ} (hp : ∀ q ∈ E, q.Prime)
    (hs : Summable (fun q : ℕ => if q ∈ E then (q:ℝ)⁻¹ else 0))
    (M B r : ℕ) (hm : 0 < M) (h6 : 6 ∣ M) (hr : r.Coprime (2*M)) :
    ∃ p t : ℕ, p.Prime ∧ B < p ∧ p = r + (2*M)^2*t ∧
      ∀ q ∈ E, ¬ q ∣ M → ¬q ∣ p-1 ∧ ¬q ∣ p+1 := by
  have h6' : 6 ∣ (2*M)^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left (h6.trans (dvd_mul_left M 2)) _
  obtain ⟨p,hpp,hbp,hpr,he⟩ := h2 E hp hs ((2*M)^2) r (B+r)
    (by positivity) h6' (hr.pow_right 2)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : r ≤ p)).mp hpr.symm
  refine ⟨p,t,hpp,by omega,by omega,?_⟩
  intro q hq hqm
  apply he q hq
  intro h
  rcases (hp q hq).dvd_mul.mp ((hp q hq).dvd_of_dvd_pow h) with hq2 | hqM
  · exact hqm (hq2.trans ((by decide : 2 ∣ 6).trans h6))
  · exact hqm hqM

lemma clean {E : Set ℕ} (hp : ∀ q ∈ E, q.Prime) {M d : ℕ}
    (hd : d ∣ M) {x y : ℕ} (hxy : M*x+1 ∣ y)
    (hy : ∀ q ∈ E, ¬ q ∣ M → ¬ q ∣ y) :
    M*x+1 ≡ 1 [MOD d] ∧ (∀ q ∈ E, ¬ q ∣ M*x+1) := by
  constructor
  · simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd x)).add_right 1
  · intro q hq h
    by_cases hdq : q ∣ M
    · exact (hp q hq).not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdq x)).mpr h)
    · exact hy q hq hdq (h.trans hxy)

/-- The +1 progression gives f(2M)=g(2), so varying M kills f.
With f gone, the -1 progression gives g(2M)=0 and kills g. -/
theorem rigid (h1 : H1) (h2 : H2) :
    ∀ f g : ℕ → ZMod 2,
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) →
      (∀ x y, 0 < x → 0 < y → g (x*y) = g x + g y) →
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → f (p-1) = g (p+1)) →
      ∀ a : ℕ, 0 < a → f a = 0 ∧ g a = 0 := by
  intro f g hf hg hfg
  obtain ⟨d,hd,E,hp,hs,hclean⟩ := h1 f g hf hg hfg
  obtain ⟨B,hB⟩ := hfg
  have plus (M : ℕ) (hm : 0 < M) (h6 : 6 ∣ M) (hmd : d ∣ M) : f (2*M) = g 2 := by
    obtain ⟨p,t,hpp,hbp,hval,he⟩ := near h2 hp hs M B (2*M+1) hm h6
      (Nat.coprime_self_add_left.mpr (by simp))
    let z := M*(2*t)+1
    have hv : p = 2*M*z+1 := by rw [hval]; dsimp [z]; ring
    have hm1 : p-1 = 2*M*z := by omega
    have hp1 : p+1 = 2*(M*z+1) := by rw [hv]; ring
    obtain ⟨hu,hu'⟩ := clean hp hmd (x:=2*t) (y:=p-1)
      (by rw [hm1]; exact dvd_mul_left _ _) (fun q hq h => (he q hq h).1)
    obtain ⟨hv,hv'⟩ := clean hp hmd (x:=z) (y:=p+1)
      (by rw [hp1]; exact dvd_mul_left _ _) (fun q hq h => (he q hq h).2)
    have hz := (hclean z (Nat.succ_pos _) hu hu').1
    have hw := (hclean (M*z+1) (Nat.succ_pos _) hv hv').2
    have ht := hB p hpp hbp
    rwa [hm1,hp1,hf _ _ (by positivity) (Nat.succ_pos _),hz,add_zero,
      hg _ _ (by decide) (Nat.succ_pos _),hw,add_zero] at ht
  have vanish (a : ℕ) (ha : 0 < a) : f a = 0 := by
    have h := plus (6*d*a) (by positivity)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    rw [← mul_assoc 2,hf _ _ (by positivity) ha,
      plus (6*d) (by positivity) (dvd_mul_right _ _) (dvd_mul_left _ _)] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have minus (M : ℕ) (hm : 0 < M) (h6 : 6 ∣ M) (hmd : d ∣ M) : g (2*M) = 0 := by
    obtain ⟨p,t,hpp,hbp,hval,he⟩ := near h2 hp hs M B (2*M-1) hm h6
      ((Nat.coprime_self_sub_left (by omega)).mpr (by simp))
    let z := M*(2*t)+1
    have hp1 : p+1 = 2*M*z := by
      rw [hval,add_right_comm,Nat.sub_add_cancel (by omega)]
      dsimp [z]
      ring
    obtain ⟨hu,hu'⟩ := clean hp hmd (x:=2*t) (y:=p+1)
      (by rw [hp1]; exact dvd_mul_left _ _) (fun q hq h => (he q hq h).2)
    have hz := (hclean z (Nat.succ_pos _) hu hu').2
    have ht := (hB p hpp hbp).symm
    rwa [vanish _ (Nat.sub_pos_of_lt hpp.one_lt),hp1,hg _ _ (by positivity) (Nat.succ_pos _),
      hz,add_zero] at ht
  intro a ha
  refine ⟨vanish a ha,?_⟩
  have h := minus (6*d*a) (by positivity)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rwa [← mul_assoc 2,hg _ _ (by positivity) ha,
    minus (6*d) (by positivity) (dvd_mul_right _ _) (dvd_mul_left _ _),zero_add] at h

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp

lemma product_data {V : Type} [AddCommGroup V] (v : ℕ → V)
    (hm : ∀ x y, 0 < x → 0 < y → v (x*y) = v x + v y) (hv : v 1 = 0)
    (b : ℕ) (hb : 0 < b) (I : Finset ℕ) (hi : ∀ p ∈ I, p.Prime ∧ b < p) :
    let m := ∏ p ∈ I, p
    0 < m ∧ Squarefree m ∧ m.Coprime b ∧
    (v m.totient, v (sigma 1 m)) = ∑ p ∈ I, (v (p-1), v (p+1)) := by
  induction I using Finset.induction_on with
  | empty =>
    simp [sigma_apply,hv]
  | @insert p I hp ih =>
    obtain ⟨pp,pb⟩ := hi p (mem_insert_self ..)
    have hi' := fun q (hq : q ∈ I) => hi q (mem_insert_of_mem hq)
    obtain ⟨hn,sn,cn,ev⟩ := ih hi'
    let n := ∏ q ∈ I, q
    have hpn : p.Coprime n := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes pp (hi' q hq).1).mpr (fun h => hp (h ▸ hq))
    have hpb : p.Coprime b := pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb pb)
    rw [prod_insert hp,sum_insert hp,← ev]
    refine ⟨Nat.mul_pos pp.pos hn,(Nat.squarefree_mul hpn).mpr ⟨pp.squarefree,sn⟩,
      hpb.mul_left cn,?_⟩
    rw [Nat.totient_mul hpn,Nat.totient_prime pp,isMultiplicative_sigma.map_mul_of_coprime hpn,
      sigma_prime pp,hm _ _ (Nat.sub_pos_of_lt pp.one_lt) (Nat.totient_pos.mpr hn),
      hm _ _ (Nat.succ_pos _) (sigma_pos 1 n hn.ne'),Prod.mk_add_mk]

lemma square_of_zero {x : ℕ} (hx : 0 < x)
    (h : (fun p : ℕ => (x.factorization p : ZMod 2)) = 0) : IsSquare x := by
  refine ⟨∏ p ∈ x.factorization.support, p^(x.factorization p / 2), ?_⟩
  rw [← sq,← Finset.prod_pow]
  calc
    x = ∏ p ∈ x.factorization.support, p^(x.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hx.ne').symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      have hd := (ZMod.natCast_eq_zero_iff _ 2).mp
        (show (x.factorization p : ZMod 2) = 0 from congrFun h p)
      rw [← pow_mul,Nat.div_mul_cancel hd]

/-- A simultaneous prescription of any two square classes, with an
independent set of forbidden prime factors specified by b. -/
lemma prescribe
    (h : ∀ f g : ℕ → ZMod 2,
      (∀ x y, 0 < x → 0 < y → f (x*y) = f x + f y) →
      (∀ x y, 0 < x → 0 < y → g (x*y) = g x + g y) →
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → f (p-1) = g (p+1)) →
      ∀ a : ℕ, 0 < a → f a = 0 ∧ g a = 0)
    (c d b : ℕ) (hc : 0 < c) (hd : 0 < d) (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime b ∧
      IsSquare (c*m.totient) ∧ IsSquare (d*sigma 1 m) := by
  let v := fun x p : ℕ => (x.factorization p : ZMod 2)
  have hm (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : v (x*y) = v x + v y := by
    funext p
    simp [v,Nat.factorization_mul hx.ne' hy.ne']
  have hv : v 1 = 0 := by funext p; simp [v]
  obtain ⟨I,hi,hs⟩ := of_trivial_parities h v hm c d b hc hd
  let m := ∏ p ∈ I, p
  obtain ⟨hpos,hsq,hcop,he⟩ := product_data v hm hv b hb I hi
  have he' : (v m.totient, v (sigma 1 m)) = (v c,v d) := he.trans hs
  obtain ⟨hf,hg⟩ := Prod.mk.inj he'
  have ha (u : ℕ → ZMod 2) : u+u=0 := by
    funext p
    change u p + u p = 0
    simpa only [CharTwo.neg_eq] using add_neg_cancel (u p)
  refine ⟨m,hpos,hsq,hcop,square_of_zero (Nat.mul_pos hc (Nat.totient_pos.mpr hpos)) ?_,
    square_of_zero (Nat.mul_pos hd (sigma_pos 1 m hpos.ne')) ?_⟩
  · change v (c*m.totient) = 0
    rw [hm _ _ hc (Nat.totient_pos.mpr hpos),hf,ha]
  · change v (d*sigma 1 m) = 0
    rw [hm _ _ hd (sigma_pos 1 m hpos.ne'),hg,ha]

/-- Simultaneous realization for the numerator and denominator of every
positive rational, even after a prescribed collection of exclusions. -/
theorem rational (h1 : H1) (h2 : H2) (u v b : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ m.Coprime b ∧ m.Coprime u ∧ m.Coprime v ∧
      IsSquare (u*m).totient ∧ IsSquare (sigma 1 (v*m)) := by
  obtain ⟨m,hm,hs,hc,hf,hg⟩ := prescribe (rigid h1 h2) u.totient (sigma 1 v) (b*(u*v))
    (Nat.totient_pos.mpr hu) (sigma_pos 1 v hv.ne') (by positivity)
  obtain ⟨hmb,hmuv⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨hmu,hmv⟩ := Nat.coprime_mul_iff_right.mp hmuv
  rw [← Nat.totient_mul hmu.symm] at hf
  rw [← isMultiplicative_sigma.map_mul_of_coprime hmv.symm] at hg
  exact ⟨m,hm,hs,hmb,hmu,hmv,hf,hg⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259915.main := by
  intro h1 h2 n hn
  obtain ⟨m,hm,_,_,_,_,hf,hg⟩ := rational h1 h2 1 n 1 Nat.one_pos hn Nat.one_pos
  rw [one_mul] at hf
  rw [mul_comm] at hg
  exact ⟨m,hm,hf,hg⟩

end OMA.R_oeis_a259915_R2
