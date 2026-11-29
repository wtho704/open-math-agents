import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A power cutoff for prime failures on polynomial families

A parameter fails when the central binomial coefficient at its endpoint has
smaller p-adic valuation than the falling factorial of the specified width.
Theorem `finite_interval_sieve` bounds the failures of any nonconstant signed
integer polynomial. The constants use its degree and the gcd of its derivative
coefficients. `uniform_interval_cutoff` works on every translated interval,
`uniform_subpower` gives density one, and `primitive_quadratic_one_percent`
gives a numerical width-eighteen cutoff independent of coefficient sizes.

The final section treats arithmetic progressions with unrestricted stride.
It also classifies the prime-power residue classes on which every sufficiently
large endpoint passes the valuation test, including the extra binary carry.
For width eighteen, `width18_eventual_stride_iff` proves that the multiples of
7,599,692,616,516,000 are exactly the positive strides q for which every
sufficiently large n congruent to -1 modulo q passes all primes through 18.
The odd divisor 4095 supplies eleven binary carries. The stride divides the
one in the project's factorial-progression reduction (PR #40392) with
quotient 2048. Desk note #202982 develops the earlier factorial stripping.

The new arbitrary-translate classification is stated in `some_translation_iff`.
At the minimum stride, `width18_translation_test_iff` supplies an executable
test for an entire class. The binary argument reduces the high block to a
12-bit remainder. It uses the period of 2 modulo the odd part of the stride
and a five-bit construction. The finite certificates below use kernel reduction.
The Chinese remainder count in `width18_protected_count` gives 162,791,424
classes. Theorem `width18_first_protected` identifies their least nonnegative member.
The prime 103 already fails at that endpoint, as shown in `first_protected_fails_103`.

The underlying prime-power root argument and Taylor decomposition come from
Erdős 396 desk note #216657, commit 049f4e6a6f06172c85053394b839ca6e607f49b2.
The carry recurrence and the count of prime divisors in a size band come from
note #209075, commit ca24b2853f64d9db95e59d2c12a0b50a91c9e1ab. The
maximal-valuation offset argument is from note #218287, commit
0be7bd16443947ac9aecebafb28cd670eb76802e.
-/
namespace Erdos396PolynomialCutoff
open Finset Polynomial

private theorem prime_power_dvd_int_iff_natAbs {p e : ℕ} {z : ℤ} :
    (p : ℤ)^e ∣ z ↔ p^e ∣ z.natAbs := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]

private theorem remove_factor_with_bounded_order {p k r : ℕ} (hp : p.Prime)
    {x y : ℤ} (hNo : ¬ (p : ℤ)^(r+1) ∣ x) (hProduct : (p : ℤ)^k ∣ x*y) :
    (p : ℤ)^(k-r) ∣ y := by
  by_cases hr : k ≤ r
  · simp [Nat.sub_eq_zero_of_le hr]
  have hAbs : x.natAbs ≠ 0 := by
    intro hx
    exact hNo (prime_power_dvd_int_iff_natAbs.mpr (hx ▸ dvd_zero _))
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hAbs p hp.ne_one
  have hE : e < r+1 := by
    by_contra! h
    apply hNo
    apply prime_power_dvd_int_iff_natAbs.mpr
    rw [he]
    exact (Nat.pow_dvd_pow p h).trans (dvd_mul_right _ _)
  have hNat := prime_power_dvd_int_iff_natAbs.mp hProduct
  rw [Int.natAbs_mul,he] at hNat
  have hPow : p^k = p^e*p^(k-e) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [hPow,mul_assoc] at hNat
  have hTail : p^(k-e) ∣ u*y.natAbs :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hNat
  have hReduced : p^(k-e) ∣ y.natAbs :=
    (hp.coprime_pow_of_not_dvd hu).symm.dvd_of_dvd_mul_left hTail
  exact prime_power_dvd_int_iff_natAbs.mpr
    ((Nat.pow_dvd_pow p (by omega)).trans hReduced)

/-- At a high enough precision, a polynomial of degree d can have roots
over at most d classes of a coarser prime-power modulus. Here the input
contains at most one point from each class modulo p^(r+1). Each removed
linear factor loses at most r digits of precision. -/
theorem polynomial_near_root_count_of_injective {p : ℕ} (hp : p.Prime) (r j : ℕ)
    (f : Polynomial ℤ) (hLead : ¬ C ((p : ℤ)^j) ∣ f) (X : Finset ℕ)
    (hInj : Set.InjOn (fun x : ℕ => x % p^(r+1)) (X : Set ℕ))
    (hRoots : ∀ x ∈ X, (p : ℤ)^(f.natDegree*r+j) ∣ f.eval (x : ℤ)) :
    X.card ≤ f.natDegree := by
  have main (d : ℕ) : ∀ F : Polynomial ℤ, F.natDegree = d →
      (¬ C ((p : ℤ)^j) ∣ F) → ∀ T : Finset ℕ,
      Set.InjOn (fun x : ℕ => x % p^(r+1)) (T : Set ℕ) →
      (∀ x ∈ T, (p : ℤ)^(d*r+j) ∣ F.eval (x : ℤ)) → T.card ≤ d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro F hD hL T hT hF
      by_cases hEmpty : T = ∅
      · simp [hEmpty]
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hEmpty
      by_cases hd : d = 0
      · have hf := eq_C_of_natDegree_eq_zero (hD.trans hd)
        have he : F.eval (a : ℤ) = F.leadingCoeff := by rw [hf,eval_C,leadingCoeff_C]
        have hRoot := hF a ha
        simp only [hd,zero_mul,zero_add,he] at hRoot
        apply (hL _).elim
        rw [hf]
        apply _root_.map_dvd C
        simpa only [←hD.trans hd, coeff_natDegree] using hRoot
      let Q := F /ₘ (Polynomial.X - C (a : ℤ))
      have hQdeg : Q.natDegree = d-1 := by
        dsimp [Q]
        rw [natDegree_divByMonic _ (monic_X_sub_C _),hD,natDegree_X_sub_C]
      have hQcontent : ¬ C ((p:ℤ)^j) ∣ Q := by
        intro qdiv
        have constant := (pow_dvd_pow (p:ℤ) (Nat.le_add_left j (d*r))).trans (hF a ha)
        apply hL
        rw [← F.modByMonic_add_div (Polynomial.X-C (a:ℤ)), modByMonic_X_sub_C_eq_C_eval]
        exact dvd_add (map_dvd C constant) (dvd_mul_of_dvd_right qdiv _)
      have hEval (b : ℕ) : ((b : ℤ)-(a : ℤ)) * Q.eval (b : ℤ) =
          F.eval (b : ℤ) - F.eval (a : ℤ) := by
        have he := congrArg (fun G : Polynomial ℤ => G.eval (b : ℤ))
          (F.modByMonic_add_div (Polynomial.X - C (a : ℤ)))
        rw [modByMonic_X_sub_C_eq_C_eval,eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_C] at he
        change F.eval (a : ℤ) + ((b : ℤ)-(a : ℤ))*Q.eval (b : ℤ) = F.eval (b : ℤ) at he
        linear_combination he
      have hExp : Q.natDegree*r+j = d*r+j-r := by
        rw [hQdeg]
        have hMul : d*r=(d-1)*r+r := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega)]
          rw [Nat.add_mul,one_mul]
        rw [hMul]
        omega
      have hNew (b : ℕ) (hb : b ∈ T.erase a) :
          (p : ℤ)^(Q.natDegree*r+j) ∣ Q.eval (b : ℤ) := by
        obtain ⟨hba,hbT⟩ := mem_erase.mp hb
        have hNo : ¬ (p : ℤ)^(r+1) ∣ (b : ℤ)-(a : ℤ) := by
          intro h
          have hMod : a ≡ b [MOD p^(r+1)] := (Nat.modEq_iff_dvd).mpr (by simpa using h)
          exact hba ((hT ha hbT hMod).symm)
        have hProd : (p : ℤ)^(d*r+j) ∣ ((b : ℤ)-(a : ℤ))*Q.eval (b : ℤ) := by
          rw [hEval]
          exact dvd_sub (hF b hbT) (hF a ha)
        rw [hExp]
        exact remove_factor_with_bounded_order hp hNo hProd
      have hSmall : Q.natDegree < d := by omega
      have hRest := ih Q.natDegree hSmall Q rfl hQcontent (T.erase a)
        (hT.mono (by exact_mod_cast erase_subset a T)) hNew
      rw [card_erase_of_mem ha,hQdeg] at hRest
      omega
  exact main f.natDegree f rfl hLead X hInj hRoots

/-- The same bound for the image of a root set in the coarser modulus. -/
theorem polynomial_near_root_class_count {p : ℕ} (hp : p.Prime) (r j : ℕ)
    (f : Polynomial ℤ) (hLead : ¬ C ((p : ℤ)^j) ∣ f) (X : Finset ℕ)
    (hRoots : ∀ x ∈ X, (p : ℤ)^(f.natDegree*r+j) ∣ f.eval (x : ℤ)) :
    (X.image fun x => x % p^(r+1)).card ≤ f.natDegree := by
  classical
  let R := X.image fun x => x % p^(r+1)
  have hx (q : {x : ℕ // x ∈ R}) : ∃ x ∈ X, x%p^(r+1) = q.val := mem_image.mp q.prop
  choose section' hSecX hSecEq using hx
  let T := R.attach.image section'
  have hSecInj : Function.Injective section' := by
    intro x y h
    apply Subtype.ext
    rw [←hSecEq x,←hSecEq y,h]
  have hTCard : T.card = R.card := by
    rw [show T = R.attach.image section' from rfl,card_image_of_injective _ hSecInj,card_attach]
  have hTInj : Set.InjOn (fun x : ℕ => x % p^(r+1)) (T : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    change section' a % p^(r+1) = section' b % p^(r+1) at he
    rw [hSecEq a,hSecEq b] at he
    exact congrArg section' (Subtype.ext he)
  have hTRoot (x : ℕ) (hx : x ∈ T) : (p : ℤ)^(f.natDegree*r+j) ∣ f.eval (x : ℤ) := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    exact hRoots _ (hSecX q)
  change R.card ≤ _
  rw [←hTCard]
  exact polynomial_near_root_count_of_injective hp r j f hLead T hTInj hTRoot


/-- Number of carries in doubling m in base p, with incoming carry e ∈ {0,1}. -/
def carry (p e m : ℕ) : ℕ :=
  m.centralBinom.factorization p + if e = 1 then (2*m+1).factorization p else 0

@[simp] theorem carry_initial (p n : ℕ) : carry p 0 n = n.centralBinom.factorization p := by
  simp [carry]

@[simp] theorem carry_empty (p e : ℕ) : carry p e 0 = 0 := by simp [carry]

theorem carry_mono (p e n : ℕ) : carry p 0 n ≤ carry p e n := by simp [carry]

theorem carry_factorial (p e m : ℕ) (he : e ≤ 1) :
    carry p e m + 2 * m.factorial.factorization p = (2*m+e).factorial.factorization p := by
  have identity : m.centralBinom * m.factorial * m.factorial = (2*m).factorial := by
    simpa [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m
  have h := congrArg (fun j : ℕ => j.factorization p) identity
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero m) m.factorial_ne_zero)
    m.factorial_ne_zero, Nat.factorization_mul (Nat.centralBinom_ne_zero m) m.factorial_ne_zero,
    Finsupp.coe_add, Pi.add_apply] at h
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · simp only [carry_initial, add_zero]
    omega
  · simp only [carry, ↓reduceIte, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (2*m).factorial_ne_zero, Finsupp.coe_add, Pi.add_apply,
      Nat.succ_eq_add_one]
    omega

theorem factorial_block {p : ℕ} (hp : p.Prime) (m d : ℕ) (hd : d < p) :
    (p*m+d).factorial.factorization p = m.factorial.factorization p + m := by
  induction d with
  | zero => simpa using Nat.factorization_factorial_mul (n := m) hp
  | succ d ih =>
    have hn : ¬p ∣ p*m+(d+1) := by
      intro h
      have hh := Nat.mod_eq_zero_of_dvd h
      simp [Nat.add_mod, Nat.mod_eq_of_lt hd] at hh
    rw [show p*m+(d+1) = (p*m+d)+1 by omega] at hn ⊢
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
    exact ih (by omega)

theorem carry_digit {p : ℕ} (hp : p.Prime) (e m d : ℕ) (he : e ≤ 1) (hd : d < p) :
    carry p e (p*m+d) =
      if p ≤ 2*d+e then 1+carry p 1 m else carry p 0 m := by
  have H := carry_factorial p e (p*m+d) he
  rw [factorial_block hp m d hd] at H
  split_ifs with hc
  · have rem : 2*d+e-p < p := by omega
    have id : 2*(p*m+d)+e = p*(2*m+1)+(2*d+e-p) := by
      rw [Nat.mul_add p (2*m) 1, Nat.mul_one]
      have : 2*(p*m+d) = p*(2*m)+2*d := by ring
      omega
    rw [id, factorial_block hp (2*m+1) _ rem] at H
    have := carry_factorial p 1 m (by decide)
    omega
  · have id : 2*(p*m+d)+e = p*(2*m)+(2*d+e) := by ring
    rw [id, factorial_block hp (2*m) _ (by omega)] at H
    have h0 := carry_factorial p 0 m (by decide)
    simp only [add_zero] at h0
    omega

theorem carry_shift {p : ℕ} (hp : p.Prime) (a m : ℕ) :
    carry p 0 (p^a*m) = carry p 0 m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    have h := carry_digit hp 0 (p^a*m) 0 (by decide) hp.pos
    simpa [hp.ne_zero, ih] using h

theorem carry_prefix {p : ℕ} (hp : p.Prime) (a m r : ℕ) (hr : r < p^a) :
    carry p 0 m ≤ carry p 0 (p^a*m+r) := by
  induction a generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ a ih =>
    have hv : r/p < p^a := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hr)
    have e : p^(a+1)*m+r = p*(p^a*m+r/p)+(r%p) := by
      rw [pow_succ', mul_assoc, Nat.mul_add]
      have h := Nat.mod_add_div r p
      omega
    rw [e, carry_digit hp 0 _ _ (by decide) (Nat.mod_lt _ hp.pos)]
    have lower := ih (r/p) hv
    have grow := carry_mono p 1 (p^a*m+r/p)
    split_ifs <;> omega

/-- The carries already produced by the low digits persist in any extension. -/
theorem carry_suffix {p : ℕ} (hp : p.Prime) (a e m r : ℕ) (he : e≤1) (hr : r<p^a) :
    carry p e r ≤ carry p e (p^a*m+r) := by
  induction a generalizing r e with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ a ih =>
    have hd : r/p < p^a := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hr)
    have lo := carry_digit hp e (r/p) (r%p) he (Nat.mod_lt _ hp.pos)
    rw [Nat.add_comm (p*(r/p)) (r%p), Nat.mod_add_div] at lo
    have e1 : p^(a+1)*m+r = p*(p^a*m+r/p)+(r%p) := by
      rw [pow_succ', mul_assoc, Nat.mul_add]
      have := Nat.mod_add_div r p
      omega
    rw [lo,e1,carry_digit hp e _ _ he (Nat.mod_lt _ hp.pos)]
    have z := ih 0 (r/p) (by decide) hd
    have o := ih 1 (r/p) (by decide) hd
    split_ifs <;> omega

private theorem eval_modEq (f : Polynomial ℕ) {m x y : ℕ} (h : x ≡ y [MOD m]) :
    f.eval x ≡ f.eval y [MOD m] := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simpa only [eval_add] using ha.add hb
  | monomial n a => simpa only [eval_monomial] using (h.pow n).mul_left a

private def unitSequence (p b : ℕ) (F : ℕ → ℕ) (t : ℕ) : ℕ := p*F t+b*t

private theorem unit_sequence_recovers {p : ℕ} (hp : p.Prime) (b : ℕ) (hB : ¬p ∣ b)
    (F : ℕ → ℕ) (hF : ∀ m {x y}, x ≡ y [MOD m] → F x ≡ F y [MOD m]) (k : ℕ) :
    ∀ {x y}, unitSequence p b F x ≡ unitSequence p b F y [MOD p^k] →
      x ≡ y [MOD p^k] := by
  induction k with
  | zero => intro x y _; simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    intro x y he
    have he' : unitSequence p b F x ≡ unitSequence p b F y [MOD p*p^k] := by
      simpa only [pow_succ'] using he
    have hOld := ih (Nat.ModEq.of_mul_left p he')
    have hRest := (hF (p^k) hOld).mul_left' p
    have hLinear : b*x ≡ b*y [MOD p^(k+1)] := by
      rw [pow_succ']
      exact hRest.add_left_cancel he'
    exact Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_pow_of_not_dvd hB).symm.gcd_eq_one hLinear

private theorem taylor_split_two (P : Polynomial ℕ) (a t : ℕ) :
    P.eval (a+t) = P.eval a + P.derivative.eval a*t +
      t^2 * ((P.taylor a).divX.divX).eval t := by
  let G := P.taylor a
  have h0 : G.coeff 0 = P.eval a := by simp [G]
  have h1 : G.divX.coeff 0 = P.derivative.eval a := by simp [G,coeff_divX]
  have he : G.eval t = P.eval (a+t) := by
    simp [G,taylor_apply,eval_comp,Nat.add_comm]
  have ha := congrArg (fun g : Polynomial ℕ => g.eval t) (X_mul_divX_add G)
  have hb := congrArg (fun g : Polynomial ℕ => g.eval t) (X_mul_divX_add G.divX)
  simp only [eval_add,eval_mul,eval_X,eval_C] at ha hb
  rw [←he,←ha,←hb,h0,h1]
  ring


theorem card_indicator (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (s.filter f).card = ∑ x ∈ s, if f x then (1:ℕ) else 0 := by simp
theorem count_multiples (p T : ℕ) :
    (∑ m ∈ range T, if p∣m+1 then 1 else 0) = T/p := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, ih, Nat.succ_div]

theorem primes_per_integer (S : Finset ℕ) (j T m : ℕ) (hm : 0<m) (hT : m≤T)
    (hs : ∀ p∈S, Nat.Prime p ∧ T<p^(j+2)) :
    (S.filter (fun p => p∣m)).card ≤ j+1 := by
  let f := S.filter (fun p => p∣m)
  change f.card ≤ j+1
  rcases f.eq_empty_or_nonempty with emp | ne
  · simp [emp]
  let q := f.min' ne
  have qf : q∈f := min'_mem _ ne
  have qh := hs q (mem_filter.mp qf).1
  have sub : f ⊆ m.primeFactors := by
    intro p hp
    have h := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p h.1).1,h.2,hm.ne'⟩
  have div : (∏ p ∈ f, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset f m.primeFactors (fun p => p) sub).trans (Nat.prod_primeFactors_dvd m)
  have prod : q^f.card ≤ ∏ p ∈ f, p := by
    calc
      _ = ∏ _p ∈ f, q := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => min'_le f p hp)
  by_contra! tooMany
  have step := Nat.pow_le_pow_right qh.1.pos (show j+2≤f.card by omega)
  exact qh.2.not_ge ((step.trans prod).trans ((Nat.le_of_dvd hm div).trans hT))

theorem floor_band (S : Finset ℕ) (j T : ℕ) (hs : ∀ p∈S, Nat.Prime p ∧ T<p^(j+2)) :
    (∑ p ∈ S, T/p) ≤ (j+1)*T := by
  simp_rw [← count_multiples]
  rw [sum_comm]
  calc
    _ ≤ ∑ _m ∈ range T, (j+1) := by
      apply sum_le_sum
      intro m hm
      rw [←card_indicator]
      exact primes_per_integer S j T (m+1) (by omega) (Nat.succ_le_of_lt (mem_range.mp hm)) hs
    _ = _ := by simp [Nat.mul_comm]


private theorem sum_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (s n : ℕ) :
    ∑ i ∈ range (s*n), f i = ∑ m ∈ range n, ∑ d ∈ range s, f (s*m+d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private theorem split_digits (p t : ℕ) (x y : ℝ) (ht : t≤p) :
    (∑ d ∈ range p, if d<t then x else y) = t*x+(p-t:ℕ)*y := by
  conv_lhs => rw [show p=t+(p-t) by omega, sum_range_add]
  have a : (∑ d ∈ range t, if d<t then x else y) = ∑ _ ∈ range t, x :=
    sum_congr rfl (fun _ h => if_pos (mem_range.mp h))
  have b : (∑ d ∈ range (p-t), if t+d<t then x else y) = ∑ _ ∈ range (p-t), y :=
    sum_congr rfl (fun _ _ => if_neg (by omega))
  rw [a,b]; simp

noncomputable def carryWeight (p b : ℕ) : ℝ := ∑ m ∈ range (p^b), (1/2:ℝ)^(carry p 0 m)

theorem carry_weight_bound {p : ℕ} (hp : p.Prime) (b : ℕ) :
    carryWeight p b ≤ ((5/6:ℝ)*p)^b := by
  let t := (p+1)/2
  have pp := hp.two_le
  have ht : t≤p := by dsimp [t]; omega
  have small : 3*t≤2*p := by dsimp [t]; omega
  have hs : 3*(t:ℝ)≤2*(p:ℝ) := by exact_mod_cast small
  induction b with
  | zero => simp [carryWeight]
  | succ b ih =>
    have block (m : ℕ) : (∑ d ∈ range p, (1/2:ℝ)^carry p 0 (p*m+d)) ≤
        (5/6*(p:ℝ))*(1/2:ℝ)^carry p 0 m := by
      let x := (1/2:ℝ)^carry p 0 m
      calc
        _ ≤ ∑ d ∈ range p, if d<t then x else x/2 := by
          apply sum_le_sum; intro d hd
          rw [carry_digit hp 0 m d (by decide) (mem_range.mp hd)]
          by_cases h : d<t
          · rw [if_pos h,if_neg (by dsimp [t] at h; omega)]
          · rw [if_neg h,if_pos (by dsimp [t] at h; omega),pow_add]
            have mono := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2)
              (by norm_num : (1/2:ℝ)≤1) (carry_mono p 1 m)
            dsimp [x]; linarith [show (1/2:ℝ)^1=1/2 by norm_num]
        _ = t*x+(p-t:ℕ)* (x/2) := split_digits p t _ _ ht
        _ ≤ _ := by
          rw [Nat.cast_sub ht]
          change _ ≤ (5/6*(p:ℝ))*x
          have hx : 0≤x := by dsimp [x]; positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr hs) hx]
    calc
      carryWeight p (b+1) = ∑ m ∈ range (p^b), ∑ d ∈ range p,
          (1/2:ℝ)^carry p 0 (p*m+d) := by unfold carryWeight; rw [pow_succ',sum_blocks]
      _ ≤ ∑ m ∈ range (p^b), (5/6*(p:ℝ))*(1/2:ℝ)^carry p 0 m := sum_le_sum (fun m _ => block m)
      _ = (5/6*(p:ℝ))*carryWeight p b := (mul_sum _ _ _).symm
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (by positivity)

def lowSupply (p b k : ℕ) : Finset ℕ := (range (p^b)).filter (fun m => carry p 0 m < k)

theorem low_supply_count {p : ℕ} (hp : p.Prime) (b k : ℕ) :
    ((lowSupply p b k).card:ℝ) ≤ (2:ℝ)^k*((5/6:ℝ)*p)^b := by
  have h (m : ℕ) (hm : m∈lowSupply p b k) : (1:ℝ) ≤ 2^k*(1/2:ℝ)^carry p 0 m := by
    have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
       (mem_filter.mp hm).2.le
    calc
      (1:ℝ) = 2^k*(1/2:ℝ)^k := by rw [←mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
  calc
    _ = ∑ _ ∈ lowSupply p b k, (1:ℝ) := by simp
    _ ≤ ∑ m ∈ lowSupply p b k, (2:ℝ)^k*(1/2:ℝ)^carry p 0 m := sum_le_sum h
    _ ≤ ∑ m ∈ range (p^b), (2:ℝ)^k*(1/2:ℝ)^carry p 0 m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (2:ℝ)^k*carryWeight p b := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (carry_weight_bound hp b) (by positivity)

theorem extracted_carries {p : ℕ} (hp : p.Prime) (n s b : ℕ) :
    carry p 0 (n/p^s%p^b) ≤ carry p 0 n := by
  have a := carry_suffix hp b 0 ((n/p^s)/p^b) (n/p^s%p^b) (by decide) (Nat.mod_lt _ (pow_pos hp.pos _))
  have z := carry_prefix hp s (n/p^s) (n%p^s) (Nat.mod_lt _ (pow_pos hp.pos _))
  rw [Nat.div_add_mod] at a z
  exact a.trans z

/-- Above a fixed initial block, the normalized output separates all input residues. -/
theorem high_digits_recover {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ) (a k : ℕ)
    (hgood : ¬p^k ∣ F.derivative.eval a) : ∃ s : ℕ, s≤2*k ∧ ∀ b x y : ℕ,
    F.eval (a+p^k*x)/p^s ≡ F.eval (a+p^k*y)/p^s [MOD p^b] → x ≡ y [MOD p^b] := by
  have nz : F.derivative.eval a ≠ 0 := fun h => hgood (h ▸ dvd_zero _)
  obtain ⟨e,u,hu,hder⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz p hp.ne_one
  have he : e<k := by
    by_contra! h
    exact hgood (hder.symm ▸ (Nat.pow_dvd_pow p h).trans (dvd_mul_right _ _))
  let Q := (F.taylor a).divX.divX
  let G (v : ℕ) := p^(k-e-1)*v^2*Q.eval (p^k*v)
  have modG (m : ℕ) {x y : ℕ} (h : x ≡ y [MOD m]) : G x ≡ G y [MOD m] :=
    ((h.pow 2).mul_left _).mul (eval_modEq Q (h.mul_left _))
  have factor : p^(k+e)*p*p^(k-e-1)=(p^k)^2 := by
    rw [←pow_succ,←pow_add,show k+e+1+(k-e-1)=k+k by omega,pow_add,pow_two]
  have form (v : ℕ) : F.eval (a+p^k*v) = F.eval a+p^(k+e)*unitSequence p u G v := by
    calc
      _ = F.eval a+(p^e*u)*(p^k*v)+(p^k*v)^2*Q.eval (p^k*v) := by rw [taylor_split_two,hder]
      _ = F.eval a+(p^(k+e)*u)*v+((p^k)^2)*(v^2*Q.eval (p^k*v)) := by rw [pow_add]; ring
      _ = _ := by rw [←factor]; unfold unitSequence G; ring
  refine ⟨k+e,by omega,fun b x y h => ?_⟩
  simp only [form,Nat.add_mul_div_left _ _ (pow_pos hp.pos _)] at h
  exact unit_sequence_recovers hp u hu G modG b (Nat.ModEq.add_left_cancel' _ h)

private noncomputable def integral (F : Polynomial ℕ) : Polynomial ℤ := F.map (Nat.castRingHom ℤ)
private noncomputable def shift (F : Polynomial ℕ) (i : ℕ) : Polynomial ℤ := integral F - C (i:ℤ)
private noncomputable def family (F : Polynomial ℕ) (w : ℕ) : Finset (Polynomial ℤ) :=
  insert (integral F.derivative) ((range w).image (shift F))

private theorem integral_eval (F : Polynomial ℕ) (n : ℕ) : (integral F).eval (n:ℤ) = ((F.eval n : ℕ):ℤ) :=
  Polynomial.eval_map_apply (Nat.castRingHom ℤ) n
private theorem shift_eval (F : Polynomial ℕ) (i t : ℕ) :
    (shift F i).eval (t:ℤ) = ((F.eval t : ℕ):ℤ)-(i:ℤ) := by simp [shift,integral_eval]
private theorem shift_congr (F : Polynomial ℕ) (i t m : ℕ) :
    (m:ℤ) ∣ (shift F i).eval (t:ℤ) ↔ i ≡ F.eval t [MOD m] := by
  rw [shift_eval,Nat.modEq_iff_dvd]

private theorem degree_integral (F : Polynomial ℕ) : (integral F).natDegree=F.natDegree :=
  natDegree_map_eq_of_injective (Nat.cast_injective (R:=ℤ)) F
private theorem family_data {F : Polynomial ℕ} (hF : 0<F.natDegree) {w : ℕ}
    {g : Polynomial ℤ} (hg : g∈family F w) : g≠0 ∧ g.natDegree≤F.natDegree := by
  rcases mem_insert.mp hg with rfl | hi
  · exact ⟨(Polynomial.map_ne_zero_iff (Nat.cast_injective (R:=ℤ))).mpr (derivative_ne_zero.mpr hF.ne'),
      (degree_integral _).le.trans ((natDegree_derivative_le F).trans (Nat.sub_le ..))⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    have eq : (shift F i).natDegree=F.natDegree := natDegree_sub_C.trans (degree_integral F)
    exact ⟨fun h => by rw [h,natDegree_zero] at eq; omega,eq.le⟩

/-- Only divisibility of all coefficients matters, even if the leading
coefficient vanishes modulo the prime. -/
private def Controlled (F : Polynomial ℕ) (w B p : ℕ) : Prop :=
  ∀ g∈family F w, ∀ e≤Nat.log 2 B+1, B<p^e → ¬ C ((p:ℤ)^e) ∣ g

private theorem family_size (F : Polynomial ℕ) (w : ℕ) : (family F w).card ≤ w+1 := by
  unfold family
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_range _).le) 1)

private theorem large_precision {p : ℕ} (hp : p.Prime) {F : Polynomial ℕ} {w B : ℕ}
    (hc : Controlled F w B p) {g : Polynomial ℤ} (hg : g∈family F w) :
    ¬ C ((p:ℤ)^(Nat.log 2 B+1)) ∣ g :=
  hc g hg _ le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1<2) B).trans_le (Nat.pow_le_pow_left hp.two_le _))

private theorem unit_precision {p : ℕ} {F : Polynomial ℕ} {w B : ℕ}
    (hc : Controlled F w B p) {g : Polynomial ℤ} (hg : g∈family F w) (large : B<p) :
    ¬ C ((p:ℤ)^1) ∣ g := hc g hg 1 (by omega) (by simpa using large)

abbrev Fails (p w n : ℕ) : Prop := w≤n ∧ carry p 0 n < (n.descFactorial w).factorization p

private theorem window_cap {p : ℕ} (hp : p.Prime) (n w K : ℕ) (hn : w≤n)
    (h : ∀ i<w, ¬p^(K+1)∣n-i) : (n.descFactorial w).factorization p ≤ w*K := by
  induction w with
  | zero => simp
  | succ w ih =>
    have nz : n-w ≠ 0 := by omega
    have point : (n-w).factorization p ≤ K := by
      by_contra! big
      exact h w (by omega) ((hp.pow_dvd_iff_le_factorization nz).2 (by omega))
    have rest := ih (by omega) (fun i hi => h i (by omega))
    rw [Nat.descFactorial_succ,Nat.factorization_mul nz
      (Nat.descFactorial_pos.mpr (show w≤n by omega)).ne', Finsupp.coe_add, Pi.add_apply,Nat.succ_mul]
    omega

private theorem valuation_prod {s : Finset ℕ} {f : ℕ → ℕ} (p : ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) :
    (s.prod f).factorization p = ∑ i ∈ s, (f i).factorization p := by
  rw [Nat.factorization_prod h, Finsupp.finsetSum_apply]

/-- At a maximal-valuation offset j, the other factors contribute at most the
valuation of the factorials of the two distances to the window edges. -/
private theorem window_from_max {n k j p : ℕ} (hp : p.Prime) (hn : k<n) (hj : j≤k)
    (hmax : ∀i≤k, (n-i).factorization p ≤ (n-j).factorization p) :
    (n.descFactorial (k+1)).factorization p ≤
      (n-j).factorization p+j.factorial.factorization p+(k-j).factorial.factorization p := by
  have hpos : ∀ i≤k, n-i≠0 := by omega
  let v := fun i : ℕ => (n-i).factorization p
  have powers (i : ℕ) (hi : i ≤ k) : p^(v i) ∣ n-i ∧ p^(v i) ∣ n-j :=
    ⟨(hp.pow_dvd_iff_le_factorization (hpos i hi)).mpr le_rfl,
     (hp.pow_dvd_iff_le_factorization (hpos j hj)).mpr (hmax i hi)⟩
  have hleft : ∑ i ∈ range j, v i ≤ j.factorial.factorization p := by
    rw [← Nat.descFactorial_self j, Nat.descFactorial_eq_prod_range,
      valuation_prod p (fun i hi => by have := mem_range.mp hi; omega)]
    apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    obtain ⟨ha,hb⟩ := powers i (by omega)
    apply (hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp
    simpa only [show (n-i)-(n-j) = j-i by omega] using Nat.dvd_sub ha hb
  have hright : ∑ i ∈ range (k-j), v (j+1+i) ≤ (k-j).factorial.factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one, valuation_prod p (fun i _ => Nat.succ_ne_zero i)]
    apply sum_le_sum
    intro i hi
    have hib := mem_range.mp hi
    obtain ⟨ha,hb⟩ := powers (j+1+i) (by omega)
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp
    simpa only [show (n-j)-(n-(j+1+i)) = i+1 by omega] using Nat.dvd_sub hb ha
  rw [Nat.descFactorial_eq_prod_range,
    valuation_prod p (fun i hi => hpos _ (by have := mem_range.mp hi; omega))]
  change (∑ i ∈ range (k+1), v i) ≤ v j+j.factorial.factorization p+(k-j).factorial.factorization p
  rw [show k+1 = (j+1)+(k-j) by omega, sum_range_add, sum_range_succ]
  omega

private theorem window_max_cap {p : ℕ} (hp : p.Prime) (n w K : ℕ) (hn : w≤n)
    (h : ∀i<w, ¬p^(K+1)∣n-i) : (n.descFactorial w).factorization p ≤ w+K := by
  cases w with
  | zero => simp
  | succ k =>
    obtain ⟨j,hj,hm⟩ := (range (k+1)).exists_max_image (fun i => (n-i).factorization p)
      ⟨0, mem_range.mpr (by omega)⟩
    have hjk := mem_range.mp hj
    have bound := window_from_max hp (show k<n by omega) (show j≤k by omega)
      (fun i hi => hm i (mem_range.mpr (by omega)))
    have vmax : (n-j).factorization p ≤ K := by
      by_contra! fail
      exact h j hjk ((hp.pow_dvd_iff_le_factorization (by omega : n-j≠0)).2 (by omega))
    have left := (Nat.factorization_factorial_le_div_pred hp j).trans (Nat.div_le_self ..)
    have right := (Nat.factorization_factorial_le_div_pred hp (k-j)).trans (Nat.div_le_self ..)
    omega

private theorem activated {p w : ℕ} (hp : p.Prime) (n : ℕ)
    (h : Fails p w n) : ∃ i<w, i ≡ n [MOD p] := by
  by_contra! none
  have cap := window_cap hp n w 0 h.1 (fun i hi => by
    rw [pow_one]; exact fun d => none i hi ((Nat.modEq_iff_dvd' (hi.le.trans h.1)).2 d))
  have bad := h.2
  simp at cap
  omega

private theorem lifts_bound (X : Finset ℕ) {T M : ℕ} (hX : X ⊆ range T) :
    X.card ≤ (T/M+1)*(X.image (fun t => t%M)).card := by
  rw [← card_range (n:=T/M+1),←card_product]
  apply card_le_card_of_injOn (fun t => (t/M,t%M))
  · intro t ht
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hX ht)).le)),
      mem_image.mpr ⟨t,ht,rfl⟩⟩
  · intro x _ y _ eq
    obtain ⟨hq,hr⟩ := Prod.mk.inj eq
    rw [←Nat.div_add_mod x M,←Nat.div_add_mod y M,hq,hr]

private def rootsBelow (p k T : ℕ) (g : Polynomial ℤ) : Finset ℕ :=
  (range T).filter (fun t => (p:ℤ)^k∣g.eval (t:ℤ))

private noncomputable def deep (p k T : ℕ) (F : Polynomial ℕ) (w : ℕ) : Finset ℕ :=
  (family F w).biUnion (rootsBelow p k T)

private noncomputable def precision (F : Polynomial ℕ) (B r : ℕ) : ℕ :=
  max (r+2) (F.natDegree*(r+1)+Nat.log 2 B+1)

private theorem precision_ge (F : Polynomial ℕ) (B r : ℕ) : r+2 ≤ precision F B r := by
  exact le_max_left _ _

private theorem deep_count {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ) (hF : 0<F.natDegree)
    (w r T B : ℕ) (hc : Controlled F w B p) (fit : p^(r+2)≤T) :
    (deep p (precision F B r) T F w).card ≤ (2*((w+1)*F.natDegree))*(T/p^(r+2)) := by
  let k := precision F B r
  have bound (g : Polynomial ℤ) (hg : g∈family F w) :
      (rootsBelow p k T g).card ≤ (2*(T/p^(r+2)))*F.natDegree := by
    let X := rootsBelow p k T g
    have deg := (family_data hF hg).2
    have exp : g.natDegree*(r+1)+(Nat.log 2 B+1) ≤ k := by
      have e := Nat.mul_le_mul_right (r+1) deg
      exact (show g.natDegree*(r+1)+(Nat.log 2 B+1) ≤
        F.natDegree*(r+1)+Nat.log 2 B+1 by omega).trans (le_max_right _ _)
    have root (x : ℕ) (hx : x∈X) : (p:ℤ)^(g.natDegree*(r+1)+(Nat.log 2 B+1)) ∣ g.eval (x:ℤ) :=
      (pow_dvd_pow (p:ℤ) exp).trans (mem_filter.mp hx).2
    have cls := polynomial_near_root_class_count hp (r+1) (Nat.log 2 B+1) g (large_precision hp hc hg) X root
    have lifts := lifts_bound X (M:=p^(r+2)) (filter_subset _ _ : X⊆range T)
    have pos := Nat.div_pos fit (pow_pos hp.pos (r+2))
    exact lifts.trans (Nat.mul_le_mul (by omega) (cls.trans deg))
  calc
    _ ≤ ∑ g ∈ family F w, (rootsBelow p k T g).card := card_biUnion_le
    _ ≤ ∑ _g ∈ family F w, (2*(T/p^(r+2)))*F.natDegree := sum_le_sum bound
    _ = (family F w).card*((2*(T/p^(r+2)))*F.natDegree) := by simp
    _ ≤ (w+1)*((2*(T/p^(r+2)))*F.natDegree) := Nat.mul_le_mul_right _ (family_size F w)
    _ = _ := by ring

private noncomputable def firstRoots (p : ℕ) (F : Polynomial ℕ) (w : ℕ) : Finset ℕ :=
  deep p 1 p F w

private noncomputable def classBound (F : Polynomial ℕ) (w B : ℕ) : ℕ := (w+1)*F.natDegree+B

private theorem first_roots_count {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ)
    (hF : 0<F.natDegree) (w B : ℕ) (hc : Controlled F w B p) : (firstRoots p F w).card ≤ classBound F w B := by
  by_cases large : B<p
  · have bound (g : Polynomial ℤ) (hg : g∈family F w) : (rootsBelow p 1 p g).card ≤ F.natDegree := by
      let X := rootsBelow p 1 p g
      have inj : Set.InjOn (fun x : ℕ => x % p^(0+1)) (X : Set ℕ) := by
        intro x hx y hy h
        simpa only [Nat.zero_add, pow_one,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using h
      exact (polynomial_near_root_count_of_injective hp 0 1 g (unit_precision hc hg large) X inj
        (fun x hx => by simpa using (mem_filter.mp hx).2)).trans (family_data hF hg).2
    calc
      _ ≤ ∑ g ∈ family F w, (rootsBelow p 1 p g).card := card_biUnion_le
      _ ≤ ∑ _ ∈ family F w, F.natDegree := sum_le_sum bound
      _ = (family F w).card*F.natDegree := by simp
      _ ≤ (w+1)*F.natDegree := Nat.mul_le_mul_right _ (family_size F w)
      _ ≤ _ := Nat.le_add_right _ _
  · have sub : firstRoots p F w ⊆ range p := by
      intro x hx; obtain ⟨g,_,hg⟩ := mem_biUnion.mp hx; exact (mem_filter.mp hg).1
    have b := (card_le_card sub).trans (card_range p).le
    unfold classBound; omega

private noncomputable def rows (p k : ℕ) (F : Polynomial ℕ) (w : ℕ) : Finset ℕ :=
  (range (p^k)).filter (fun a => a%p ∈ firstRoots p F w)

private theorem rows_count {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ) (hF : 0<F.natDegree)
    (w k B : ℕ) (hc : Controlled F w B p) (hk : 0<k) : (rows p k F w).card ≤ p^(k-1)*classBound F w B := by
  apply le_trans _ (Nat.mul_le_mul_left _ (first_roots_count hp F hF w B hc))
  rw [←card_range (n:=p^(k-1)),←card_product]
  apply card_le_card_of_injOn (fun a => (a/p,a%p))
  · intro a ha
    obtain ⟨haR,haV⟩ := mem_filter.mp ha
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr ?_),haV⟩
    simpa only [←pow_succ,Nat.sub_add_cancel hk] using (mem_range.mp haR)
  · intro x _ y _ eq
    obtain ⟨hq,hr⟩ := Prod.mk.inj eq
    rw [←Nat.div_add_mod x p,←Nat.div_add_mod y p,hq,hr]

private noncomputable def bad (p w T : ℕ) (N : ℕ → ℕ) : Finset ℕ :=
  (range T).filter (fun t => Fails p w (N t))

private def Matches (p E w T : ℕ) (N : ℕ → ℕ) (F : Polynomial ℕ) : Prop :=
  ∀ t<T, Fails p w (N t) → N t ≡ F.eval t [MOD p^E]

private theorem Matches.lower {p e E w T : ℕ} {N : ℕ → ℕ} {F : Polynomial ℕ}
    (h : Matches p E w T N F) (le : e≤E) : Matches p e w T N F :=
  fun t ht hf => (h t ht hf).of_dvd (Nat.pow_dvd_pow p le)

private noncomputable def regular (p k w T : ℕ) (N : ℕ → ℕ) (F : Polynomial ℕ) : Finset ℕ :=
  bad p w T N \ deep p k T F w

private theorem regular_info {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ) {N : ℕ → ℕ} {k w T t : ℕ}
    (matchK : Matches p k w T N F)
    (hk : 0<k) (ht : t∈regular p k w T N F) :
    t<T ∧ t%p^k ∈ rows p k F w ∧ ¬p^k∣F.derivative.eval (t%p^k) ∧ carry p 0 (N t)<(w+k) := by
  obtain ⟨hbad,hclean⟩ := mem_sdiff.mp ht
  obtain ⟨hT,hfails⟩ := mem_filter.mp hbad
  have ck := matchK t (mem_range.mp hT) hfails
  have no (g : Polynomial ℤ) (hg : g∈family F w) : ¬(p:ℤ)^k∣g.eval (t:ℤ) :=
    fun hh => hclean (mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨hT,hh⟩⟩)
  have hs (i : ℕ) (hi : i<w) : shift F i∈family F w :=
    mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  have modp : t%p^k ≡ t [MOD p] := (Nat.mod_modEq t (p^k)).of_dvd (dvd_pow_self p hk.ne')
  refine ⟨mem_range.mp hT, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),?_⟩,?_,?_⟩
  · obtain ⟨i,hi,he⟩ := activated hp (N t) hfails
    have ar := (Nat.mod_modEq (t%p^k) p).trans modp
    have hit := (shift_congr F i (t%p^k%p) p).2 ((he.trans (ck.of_dvd (dvd_pow_self p hk.ne'))).trans (eval_modEq F ar).symm)
    exact mem_biUnion.mpr ⟨shift F i,hs i hi,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),by simpa using hit⟩⟩
  · intro hv
    have eval := eval_modEq F.derivative (Nat.mod_modEq t (p^k))
    have dvd := (eval.dvd_iff (dvd_refl _)).mp hv
    apply no (integral F.derivative) (mem_insert_self ..)
    rw [integral_eval]; exact_mod_cast dvd
  · have cap := window_max_cap hp (N t) w k hfails.1 (fun i hi dvd => by
      have v := (Nat.pow_dvd_pow p (Nat.le_succ k)).trans dvd
      have hcong := (Nat.modEq_iff_dvd' (hi.le.trans hfails.1)).2 v
      have he := (shift_congr F i t (p^k)).2 (hcong.trans ck)
      apply no (shift F i) (hs i hi)
      simpa using he)
    exact hfails.2.trans_le cap

private theorem single_row {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ) (k w b T a : ℕ)
    {N : ℕ → ℕ} (matchB : Matches p (2*k+b) w T N F) (hk : 0<k) :
    ((regular p k w T N F).filter (fun t => t%p^k=a)).card ≤
      (T/p^(k+b)+1)*(lowSupply p b (w+k)).card := by
  let X := (regular p k w T N F).filter (fun t => t%p^k=a)
  rcases X.eq_empty_or_nonempty with emp | ⟨u,hu⟩
  · change X.card ≤ _; simp [emp]
  obtain ⟨hreg,ha⟩ := mem_filter.mp hu
  have good := (regular_info hp F (matchB.lower (by omega)) hk hreg).2.2.1
  rw [ha] at good
  obtain ⟨s,hs,sep⟩ := high_digits_recover hp F a k good
  rw [←card_range (n:=T/p^(k+b)+1),←card_product]
  apply card_le_card_of_injOn (fun t : ℕ => (t/p^k/p^b,F.eval t/p^s%p^b))
  · intro t ht
    obtain ⟨hh,_⟩ := mem_filter.mp ht
    have v := regular_info hp F (matchB.lower (by omega)) hk hh
    have hf : Fails p w (N t) := (mem_filter.mp (mem_sdiff.mp hh).1).2
    have e : N t ≡ F.eval t [MOD p^s*p^b] := by
      rw [←pow_add]; exact matchB.lower (by omega : s+b≤2*k+b) t v.1 hf
    have dig : N t/p^s%p^b = F.eval t/p^s%p^b := by
      simpa only [Nat.mod_mul_right_div_self] using congrArg (fun x : ℕ => x/p^s) (show N t%(p^s*p^b)=F.eval t%(p^s*p^b) from e)
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),
      by change carry p 0 (F.eval t/p^s%p^b)<(w+k); rw [←dig]; exact (extracted_carries hp (N t) s b).trans_lt v.2.2.2⟩⟩
    change t/p^k/p^b < T/p^(k+b)+1
    rw [Nat.div_div_eq_div_mul,←pow_add]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right v.1.le)
  · intro x hx y hy eq
    have ax : x%p^k=a := (mem_filter.mp hx).2
    have ay : y%p^k=a := (mem_filter.mp hy).2
    have ex : a+p^k*(x/p^k)=x := ax ▸ Nat.mod_add_div x (p^k)
    have ey : a+p^k*(y/p^k)=y := ay ▸ Nat.mod_add_div y (p^k)
    obtain ⟨hq,hd⟩ := Prod.mk.inj eq
    have cong := sep b (x/p^k) (y/p^k) (by rw [ex,ey]; exact hd)
    have qeq := (Nat.modEq_iff_eq_of_div_eq hq).mp cong
    rw [←ex,←ey,qeq]

private theorem regular_count {p : ℕ} (hp : p.Prime) (F : Polynomial ℕ) (hF : 0<F.natDegree)
    (k w b T B : ℕ) (hc : Controlled F w B p) {N : ℕ → ℕ} (matchB : Matches p (2*k+b) w T N F) (hk : 0<k) (fit : p^(k+b)≤T) :
    ((regular p k w T N F).card:ℝ) ≤
      (2*(classBound F w B:ℝ)*2^(w+k))*(5/6:ℝ)^b*(T/p:ℕ) := by
  let R := rows p k F w
  let X := regular p k w T N F
  have carte : X.card ≤ R.card*((T/p^(k+b)+1)*(lowSupply p b (w+k)).card) := by
    calc
      _ = ∑ a ∈ R, (X.filter (fun t => t%p^k=a)).card :=
        (sum_card_fiberwise_eq_card_filter _ _ _).trans (by
          congr 1; exact filter_true_of_mem (fun t ht => (regular_info hp F (matchB.lower (by omega)) hk ht).2.1)) |>.symm
      _ ≤ ∑ _ ∈ R, (T/p^(k+b)+1)*(lowSupply p b (w+k)).card :=
        sum_le_sum (fun a _ => single_row hp F k w b T a matchB hk)
      _ = _ := by simp
  have count := carte.trans (Nat.mul_le_mul_right _ (rows_count hp F hF w k B hc hk))
  have ca : ((regular p k w T N F).card:ℝ) ≤
      ((p:ℝ)^(k-1)*classBound F w B)*(((T/p^(k+b):ℕ):ℝ)+1)*((lowSupply p b (w+k)).card:ℝ) := by
    rw [mul_assoc]; exact_mod_cast count
  let blocks := T/p^(k+b)
  have pos : 0<blocks := Nat.div_pos fit (pow_pos hp.pos _)
  have ps : p^(k-1)*p^b*p = p^(k+b) := by
    rw [←pow_add,←pow_succ,show k-1+b+1=k+b by omega]
  have can : blocks*(p^(k-1)*p^b) ≤ T/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by
    rw [Nat.mul_assoc,ps]; exact Nat.div_mul_le_self _ _)
  have comb : (blocks+1)*(p^(k-1)*p^b) ≤ 2*(T/p) := calc
    _ ≤ (2*blocks)*(p^(k-1)*p^b) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(blocks*(p^(k-1)*p^b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ can
  have cs : ((blocks:ℝ)+1)*((p:ℝ)^(k-1)*p^b) ≤ 2*((T/p:ℕ):ℝ) := by exact_mod_cast comb
  have low := low_supply_count hp b (w+k)
  calc
    _ ≤ _ := ca
    _ ≤ ((p:ℝ)^(k-1)*(classBound F w B:ℝ))*((blocks:ℝ)+1)*(2^(w+k)*((5/6:ℝ)*p)^b) :=
      mul_le_mul_of_nonneg_left low (by positivity)
    _ = ((classBound F w B:ℝ)*2^(w+k)*(5/6:ℝ)^b)*(((blocks:ℝ)+1)*((p:ℝ)^(k-1)*p^b)) := by rw [mul_pow]; ring
    _ ≤ ((classBound F w B:ℝ)*2^(w+k)*(5/6:ℝ)^b)*(2*(T/p:ℕ)) :=
      mul_le_mul_of_nonneg_left cs (by positivity)
    _ = _ := by ring

private noncomputable def reciprocal (n : ℕ) : ℝ := 1/((n:ℝ)-1)
private theorem inv_square_sum (S : Finset ℕ) (hs : ∀p∈S, 2≤p) :
    ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 ≤ 1 := by
  let M := S.sup id+1
  have sub : S ⊆ Ico 2 M := fun p hp => mem_Ico.mpr ⟨hs p hp,Nat.lt_succ_of_le (le_sup (f:=id) hp)⟩
  have pt (p : ℕ) (hp : 2≤p) : (1:ℝ)/(p:ℝ)^2 ≤ reciprocal p - reciprocal (p+1) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast hp
    have hp' : (0:ℝ)<p := by linarith
    have hlow : (0:ℝ)<p-1 := by linarith
    unfold reciprocal
    rw [Nat.cast_add_one,add_sub_cancel_right]
    field_simp
    nlinarith
  calc
    _ ≤ ∑ p ∈ Ico 2 M, (1:ℝ)/(p:ℝ)^2 := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico 2 M, (reciprocal p-reciprocal (p+1)) := sum_le_sum (fun p hp => pt p (mem_Ico.mp hp).1)
    _ = reciprocal 2-reciprocal (2+(M-2)) := by
      rw [sum_Ico_eq_sum_range]
      simpa only [Nat.add_assoc,Nat.add_zero] using sum_range_sub' (fun i => reciprocal (2+i)) (M-2)
    _ ≤ 1 := by
      have h : (0:ℝ) ≤ reciprocal (2+(M-2)) := by
        unfold reciprocal; apply div_nonneg (by norm_num)
        have hh : (1:ℕ)≤2+(M-2) := by omega
        exact sub_nonneg.mpr (by exact_mod_cast hh)
      have he : reciprocal 2=1 := by norm_num [reciprocal]
      rw [he]; linarith

private theorem inv_power_sum (r : ℕ) (S : Finset ℕ) (hs : ∀p∈S, 2≤p) :
    ∑ p ∈ S, (1:ℝ)/(p:ℝ)^(r+2) ≤ (1/2:ℝ)^r := by
  calc
    _ ≤ ∑ p ∈ S, (1/2:ℝ)^r*(1/(p:ℝ)^2) := by
      apply sum_le_sum; intro p hp
      have h2 : (2:ℝ)≤p := by exact_mod_cast hs p hp
      have h0 : (0:ℝ)<p := by linarith
      have h : (1:ℝ)/p ≤ 1/2 := by rw [div_le_div_iff₀ h0 (by norm_num)]; linarith
      rw [pow_add,←one_div_mul_one_div,←one_div_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h r) (by positivity)
    _ = (1/2:ℝ)^r*∑ p ∈ S, 1/(p:ℝ)^2 := (mul_sum _ _ _).symm
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (inv_square_sum S hs) (by positivity : 0≤(1/2:ℝ)^r)

private theorem deep_sum (F : Polynomial ℕ) (hF : 0<F.natDegree) (w r T B : ℕ) (S : Finset ℕ)
    (hs : ∀p∈S, p.Prime ∧ p^(r+2)≤T) (model : ∀p∈S, Controlled F w B p) :
    (∑ p ∈ S, ((deep p (precision F B r) T F w).card:ℝ)) ≤ (2*((w:ℝ)+1)*F.natDegree*T)*(1/2:ℝ)^r := by
  calc
    _ ≤ ∑ p ∈ S, (2*((w:ℝ)+1)*F.natDegree*T)*(1/(p:ℝ)^(r+2)) := by
      apply sum_le_sum; intro p hp
      have h := deep_count (hs p hp).1 F hF w r T B (model p hp) (hs p hp).2
      have c : ((deep p (precision F B r) T F w).card:ℝ) ≤ (2*(((w:ℝ)+1)*F.natDegree))*((T/p^(r+2):ℕ):ℝ) := by exact_mod_cast h
      have d : ((T/p^(r+2):ℕ):ℝ)*(p:ℝ)^(r+2) ≤ T := by exact_mod_cast Nat.div_mul_le_self T (p^(r+2))
      have pos : 0<(p:ℝ)^(r+2) := by exact_mod_cast pow_pos (hs p hp).1.pos (r+2)
      have dd := (le_div_iff₀ pos).mpr d
      calc
        _ ≤ _ := c
        _ ≤ (2*(((w:ℝ)+1)*F.natDegree))*((T:ℝ)/(p:ℝ)^(r+2)) := mul_le_mul_of_nonneg_left dd (by positivity)
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_power_sum r S (fun p hp => (hs p hp).1.two_le)) (by positivity)

private noncomputable def bandTail (k j : ℕ) : ℝ := (6*((k:ℝ)+j)+30)*(5/6:ℝ)^j
private theorem tail_diff (k j : ℕ) : ((k:ℝ)+j)*(5/6:ℝ)^j = bandTail k j-bandTail k (j+1) := by
  simp [bandTail,pow_succ]; ring

private theorem sum_tail (k d T : ℕ) :
    (∑ j ∈ Ico d T, ((k:ℝ)+j)*(5/6:ℝ)^j) ≤ bandTail k d := by
  simp_rw [tail_diff]
  rw [sum_Ico_eq_sum_range]
  have h := sum_range_sub' (fun i => bandTail k (d+i)) (T-d)
  simp only [Nat.add_zero] at h
  simp only [Nat.add_assoc]
  rw [h]; exact sub_le_self _ (by unfold bandTail; positivity)

private theorem regular_band (F : Polynomial ℕ) (hF : 0<F.natDegree) (w k b T B : ℕ) (hk : 0<k)
    (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^(k+b)≤T ∧ T<p^(k+b+1))
    (model : ∀p∈S, Controlled F w B p) {N : ℕ → ℕ} (matchB : ∀p∈S, Matches p (2*k+b) w T N F) :
    (∑ p ∈ S, ((regular p k w T N F).card:ℝ)) ≤
      (2*(classBound F w B:ℝ)*2^(w+k)*T)*(((k:ℝ)+b)*(5/6:ℝ)^b) := by
  have floor := floor_band S (k+b-1) T (fun p hp => ⟨(hs p hp).1,by
    rw [show k+b-1+2=k+b+1 by omega]; exact (hs p hp).2.2⟩)
  rw [show k+b-1+1=k+b by omega] at floor
  have cast : (∑ p ∈ S, ((T/p:ℕ):ℝ)) ≤ ((k:ℝ)+b)*T := by exact_mod_cast floor
  calc
    _ ≤ ∑ p ∈ S, ((2*(classBound F w B:ℝ)*2^(w+k))*(5/6:ℝ)^b)*((T/p:ℕ):ℝ) :=
      sum_le_sum fun p hp => regular_count (hs p hp).1 F hF k w b T B (model p hp) (matchB p hp) hk (hs p hp).2.1
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ ((2*(classBound F w B:ℝ)*2^(w+k))*(5/6:ℝ)^b)*(((k:ℝ)+b)*T) :=
      mul_le_mul_of_nonneg_left cast (by positivity)
    _ = _ := by ring

private theorem regular_sum (F : Polynomial ℕ) (hF : 0<F.natDegree) (w k d T B : ℕ)
    (hk : 0<k) (hT : 0<T) (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^(k+d)≤T)
    (model : ∀p∈S, Controlled F w B p) {N : ℕ → ℕ} (matchT : ∀p∈S, Matches p (2*k+T) w T N F) :
    (∑ p ∈ S, ((regular p k w T N F).card:ℝ)) ≤
      (2*(classBound F w B:ℝ)*2^(w+k)*T)*bandTail k d := by
  let idx := fun p => Nat.log p T-k
  have info (p : ℕ) (hpS : p∈S) : d ≤ idx p ∧ idx p<T ∧ p^(k+idx p)≤T ∧ T<p^(k+idx p+1) := by
    obtain ⟨prime,fit⟩ := hs p hpS
    have logLo := Nat.le_log_of_pow_le prime.one_lt fit
    have logHi := Nat.log_lt_self p hT.ne'
    have e : k+(Nat.log p T-k) = Nat.log p T := by omega
    dsimp [idx]; rw [e]
    exact ⟨by omega,by omega,Nat.pow_log_le_self p hT.ne',Nat.lt_pow_succ_log_self prime.one_lt T⟩
  have maps (p : ℕ) (hpS : p∈S) : idx p∈Ico d T := mem_Ico.mpr ⟨(info p hpS).1,(info p hpS).2.1⟩
  calc
    _ = ∑ j ∈ Ico d T, ∑ p ∈ S.filter (fun p => idx p=j), ((regular p k w T N F).card:ℝ) :=
      (sum_fiberwise_of_maps_to maps (fun p => ((regular p k w T N F).card:ℝ))).symm
    _ ≤ ∑ j ∈ Ico d T, (2*(classBound F w B:ℝ)*2^(w+k)*T)*(((k:ℝ)+j)*(5/6:ℝ)^j) := by
      apply sum_le_sum; intro j _
      apply regular_band F hF w k j T B hk
      · intro p hp
        obtain ⟨hpS,he⟩ := mem_filter.mp hp
        rw [←he]; exact ⟨(hs p hpS).1,(info p hpS).2.2⟩
      · exact fun p hp => model p (mem_filter.mp hp).1
      · intro p hp
        obtain ⟨hpS,he⟩ := mem_filter.mp hp
        exact (matchT p hpS).lower (by have := (info p hpS).2.1; omega)
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_tail k d T) (by positivity)

/-- Each parameter is counted once, even if several primes reject the endpoint. -/
noncomputable def failingParameters (N : ℕ → ℕ) (w T : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun p => bad p w T N)

/-- Initial precision that bounds the derivative and all window valuations outside
at most (w+1)D exceptional classes modulo p^(r+2). Here B bounds the common prime powers in the derivative coefficients. -/
def initialPrecision (D B r : ℕ) : ℕ := max (r+2) (D*(r+1)+Nat.log 2 B+1)

/-- Explicit upper bound for the rejected proportion. Its input is only the
width, degree, a bound on derivative content, and the two precisions. -/
noncomputable def errorBound (w D B r d : ℕ) : ℝ :=
  let k := initialPrecision D B r
  2*((w:ℝ)+1)*D*(1/2:ℝ)^r +
    2*((((w+1)*D+B:ℕ):ℝ))*2^(w+k)*bandTail k d

/-- A polynomial congruent to the endpoint sequence at sufficient precision
controls the number of failures. Only failed endpoints need to agree. -/
private theorem finite_local_sieve (F : Polynomial ℕ) (hF : 0<F.natDegree) (w r d T B : ℕ)
    (hT : 0<T) (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^(initialPrecision F.natDegree B r+d)≤T)
    (model : ∀p∈S, Controlled F w B p) {N : ℕ → ℕ} (matchT : ∀p∈S, Matches p (2*precision F B r+T) w T N F) :
    ((failingParameters N w T S).card:ℝ) ≤ errorBound w F.natDegree B r d*T := by
  let k := precision F B r
  have hkr := precision_ge F B r
  have hk : 0<k := by unfold k; omega
  have prime (p : ℕ) (hpS : p∈S) : p.Prime ∧ p^(k+d)≤T := hs p hpS
  have ds := deep_sum F hF w r T B S (fun p hp => ⟨(prime p hp).1,
    (Nat.pow_le_pow_right (prime p hp).1.pos (hkr.trans (Nat.le_add_right _ _))).trans (prime p hp).2⟩) model
  have rs := regular_sum F hF w k d T B hk hT S prime model matchT
  have count (p : ℕ) : ((bad p w T N).card : ℝ) ≤
      ((deep p k T F w).card:ℝ)+((regular p k w T N F).card:ℝ) := by
    have card : (bad p w T N).card ≤ (regular p k w T N F).card+(deep p k T F w).card := by
      unfold regular; rw [card_sdiff_add_card]; exact card_le_card subset_union_left
    rw [add_comm]; exact_mod_cast card
  calc
    _ ≤ ∑ p ∈ S, ((bad p w T N).card:ℝ) := by
      exact_mod_cast (card_biUnion_le : (failingParameters N w T S).card≤∑ p∈S,(bad p w T N).card)
    _ ≤ ∑ p ∈ S, (((deep p k T F w).card:ℝ)+((regular p k w T N F).card:ℝ)) := sum_le_sum (fun p _ => count p)
    _ = _ := sum_add_distrib
    _ ≤ (2*((w:ℝ)+1)*F.natDegree*T)*(1/2:ℝ)^r+(2*(classBound F w B:ℝ)*2^(w+k)*T)*bandTail k d :=
      add_le_add ds rs
    _ = _ := by
      unfold errorBound
      change _ = (2*((w:ℝ)+1)*F.natDegree*(1/2:ℝ)^r+2*(classBound F w B:ℝ)*2^(w+k)*bandTail k d)*T
      ring

private theorem band_tail_geometric (k d : ℕ) : bandTail k d ≤ (6*(k:ℝ)+60)*(11/12:ℝ)^d := by
  have linear (j : ℕ) : 6*((k:ℝ)+j)+30 ≤ (6*(k:ℝ)+60)*(11/10:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have one : (1:ℝ)≤(11/10:ℝ)^j := one_le_pow₀ (by norm_num)
      have h : 0≤(k:ℝ) := by positivity
      have extra := mul_nonneg h (sub_nonneg.mpr one)
      rw [Nat.cast_succ,pow_succ]; nlinarith
  calc
    bandTail k d ≤ ((6*(k:ℝ)+60)*(11/10:ℝ)^d)*(5/6:ℝ)^d :=
      mul_le_mul_of_nonneg_right (linear d) (by positivity)
    _ = _ := by rw [mul_assoc,←mul_pow]; norm_num

theorem error_arbitrarily_small (w D B : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ r d : ℕ, errorBound w D B r d < ε := by
  let U : ℝ := 2*((w:ℝ)+1)*D
  have u0 : 0≤U := by unfold U; positivity
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) (show 0<U+1 by linarith))
    (by norm_num : (1/2:ℝ)<1)
  have first : U*(1/2:ℝ)^r < ε/2 := by
    have h := (lt_div_iff₀ (show 0<U+1 by linarith)).mp hr
    have step : 0<(1/2:ℝ)^r := by positivity
    nlinarith
  let k := initialPrecision D B r
  let V : ℝ := 2*((((w+1)*D+B:ℕ):ℝ))*2^(w+k)
  let W : ℝ := V*(6*(k:ℝ)+60)
  have v0 : 0≤V := by unfold V; positivity
  have w0 : 0≤W := mul_nonneg v0 (by positivity)
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) (show 0<W+1 by linarith))
    (by norm_num : (11/12:ℝ)<1)
  have second : V*bandTail k d < ε/2 := calc
    _ ≤ V*((6*(k:ℝ)+60)*(11/12:ℝ)^d) := mul_le_mul_of_nonneg_left (band_tail_geometric k d) v0
    _ = W*(11/12:ℝ)^d := by unfold W; ring
    _ < _ := by
      have h := (lt_div_iff₀ (show 0<W+1 by linarith)).mp hd
      have step : 0<(11/12:ℝ)^d := by positivity
      nlinarith
  exact ⟨r,d,by change U*(1/2:ℝ)^r+V*bandTail k d < ε; linarith⟩

/-! Signed coefficients and translation of the input interval. For a finite set
of primes choose nonnegative coefficient representatives at sufficient precision.
A negative coefficient is lifted to a positive representative. Only a bound
on the common divisors of derivative coefficients is needed. -/

private def liftCoeff (Q : ℕ) (z : ℤ) : ℕ := if 0≤z then z.toNat else (z%(Q:ℤ)).toNat+Q
private theorem lift_zero (Q : ℕ) : liftCoeff Q 0=0 := by simp [liftCoeff]
private theorem lift_agrees {Q : ℕ} (hQ : 0<Q) (z : ℤ) : z ≡ (liftCoeff Q z:ℤ) [ZMOD (Q:ℤ)] := by
  unfold liftCoeff
  split_ifs with h
  · rw [Int.toNat_of_nonneg h]
  · rw [Nat.cast_add,Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hQ.ne'))]
    simp [Int.ModEq]

private noncomputable def representative (G : Polynomial ℤ) (Q : ℕ) : Polynomial ℕ :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff (G.toFinsupp.coeff.mapRange (liftCoeff Q) (lift_zero Q)))

private theorem representative_coeff (G : Polynomial ℤ) (Q i : ℕ) :
    (representative G Q).coeff i=liftCoeff Q (G.coeff i) := rfl

private theorem representative_degree (G : Polynomial ℤ) (hG : G.leadingCoeff≠0) {Q : ℕ} (hQ : 0<Q) :
    (representative G Q).natDegree=G.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
    rw [representative_coeff,coeff_eq_zero_of_natDegree_lt hi,lift_zero]
  · rw [representative_coeff,coeff_natDegree,liftCoeff]
    split_ifs <;> omega

private theorem representative_agrees (G : Polynomial ℤ) (hG : G.leadingCoeff≠0) {Q : ℕ} (hQ : 0<Q) (t : ℕ) :
    G.eval (t:ℤ) ≡ (((representative G Q).eval t : ℕ):ℤ) [ZMOD (Q:ℤ)] := by
  let H := representative G Q
  have sums (S : Finset ℕ) : (∑ i ∈ S, G.coeff i*(t:ℤ)^i) ≡
      (∑ i ∈ S, (integral H).coeff i*(t:ℤ)^i) [ZMOD (Q:ℤ)] := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [sum_insert ha,sum_insert ha]
      apply Int.ModEq.add _ ih
      apply Int.ModEq.mul_right
      change G.coeff a ≡ (H.map (Nat.castRingHom ℤ)).coeff a [ZMOD (Q:ℤ)]
      rw [coeff_map]; exact lift_agrees hQ (G.coeff a)
  change _ ≡ ((H.eval t : ℕ):ℤ) [ZMOD (Q:ℤ)]
  rw [←integral_eval H t,eval_eq_sum_range,eval_eq_sum_range,degree_integral,representative_degree G hG hQ]
  exact sums _

/-- The gcd of the derivative coefficients is at most B. Divisibility by the
constant polynomial C(m) means that m divides every coefficient. -/
def DerivativeBound (G : Polynomial ℤ) (B : ℕ) : Prop := ∀ m : ℕ, C (m:ℤ) ∣ G.derivative → m≤B

private theorem derivative_dvd {m : ℤ} {P : Polynomial ℤ} (h : C m∣P) : C m∣P.derivative := by
  obtain ⟨q,rfl⟩ := h
  rw [derivative_C_mul]; exact dvd_mul_right _ _

theorem bounded_by_leading (G : Polynomial ℤ) (hD : 0<G.natDegree) :
    DerivativeBound G (G.leadingCoeff.natAbs*G.natDegree) := by
  intro m hm
  have hv := (C_dvd_iff_dvd_coeff _ _).mp hm G.derivative.natDegree
  rw [coeff_natDegree,leadingCoeff_derivative] at hv
  have hn := Int.natAbs_dvd_natAbs.mpr hv
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
  have nz : G≠0 := by intro h; simp [h] at hD
  exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr nz)) hD) hn

private theorem translated_bound {G : Polynomial ℤ} {B : ℕ} (bound : DerivativeBound G B)
    (U : ℤ) : DerivativeBound (G.taylor U) B := by
  intro m h
  apply bound
  have eq : (G.taylor U).derivative=G.derivative.taylor U := by simp [taylor_apply,derivative_comp]
  rw [eq] at h
  obtain ⟨q,hq⟩ := h
  have back := congrArg (fun P : Polynomial ℤ => P.taylor (-U)) hq
  refine ⟨q.taylor (-U),?_⟩
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] using back

private theorem representative_divisor (G : Polynomial ℤ) {Q m : ℕ} (hQ : 0<Q) (hm : m∣Q)
    (h : C (m:ℤ)∣integral (representative G Q).derivative) : C (m:ℤ)∣G.derivative := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have input := (C_dvd_iff_dvd_coeff _ _).mp h i
  have modc : G.coeff (i+1) ≡ (liftCoeff Q (G.coeff (i+1)):ℤ) [ZMOD (m:ℤ)] :=
    (lift_agrees hQ _).of_dvd (by exact_mod_cast hm)
  have dh : G.derivative.coeff i ≡ (integral (representative G Q).derivative).coeff i [ZMOD (m:ℤ)] := by
    unfold integral; rw [coeff_map,coeff_derivative,coeff_derivative,representative_coeff]
    simpa using modc.mul_right ((i:ℤ)+1)
  exact Int.modEq_zero_iff_dvd.mp (dh.trans (Int.modEq_zero_iff_dvd.mpr input))

/-- Only powers of primes actually tested by the sieve need a content bound. -/
def PrimeDerivativeBound (G : Polynomial ℤ) (B p : ℕ) : Prop :=
  ∀ e : ℕ, C (((p^e : ℕ) : ℤ)) ∣ G.derivative → p^e ≤ B

private theorem representative_control (G : Polynomial ℤ) {w B Q p : ℕ} (bound : PrimeDerivativeBound G B p)
    (hQ : 0<Q) (hq : p^(Nat.log 2 B+1)∣Q) : Controlled (representative G Q) w B p := by
  let F := representative G Q
  intro g hg e he tooBig divg
  have modQ := (Nat.pow_dvd_pow p he).trans hq
  have deriv : C (((p^e:ℕ):ℤ)) ∣ integral F.derivative := by
    rcases mem_insert.mp hg with rfl | hi
    · simpa using divg
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      have h := derivative_dvd divg
      simpa [shift,integral,derivative_map] using h
  exact (tooBig.not_ge (bound e (representative_divisor G hQ modQ deriv)))

private theorem finite_signed_sieve (G : Polynomial ℤ) (hG : 0<G.natDegree) (B : ℕ)
    (w r d T : ℕ) (hw : 0<w) (hT : 0<T) (S : Finset ℕ)
    (bounds : ∀ p∈S, PrimeDerivativeBound G B p)
    (hs : ∀p∈S, p.Prime ∧ p^(initialPrecision G.natDegree B r+d)≤T) :
    ((failingParameters (fun t => (G.eval (t:ℤ)).toNat) w T S).card:ℝ) ≤
      errorBound w G.natDegree B r d*T := by
  let k := initialPrecision G.natDegree B r
  let Q := ∏ p ∈ S, p^(2*k+T)
  have hQ : 0<Q := prod_pos (fun p hp => pow_pos (hs p hp).1.pos _)
  let F := representative G Q
  have nz : G.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (fun eq => by simp [eq] at hG)
  have deg := representative_degree G nz hQ
  change F.natDegree=G.natDegree at deg
  have pk : precision F B r=k := by change initialPrecision F.natDegree B r=k; rw [deg]
  have exp : Nat.log 2 B+1≤2*k+T := by
    have h : G.natDegree*(r+1)+Nat.log 2 B+1≤k := le_max_right _ _
    omega
  have model (p : ℕ) (hpS : p∈S) : Controlled F w B p :=
    representative_control G (bounds p hpS) hQ ((Nat.pow_dvd_pow p exp).trans (dvd_prod_of_mem _ hpS))
  have good (p : ℕ) (hpS : p∈S) : Matches p (2*precision F B r+T) w T (fun t => (G.eval (t:ℤ)).toNat) F := by
    rw [pk]; intro t _ hf
    have nonneg : 0≤G.eval (t:ℤ) := by
      have pos : 0<(G.eval (t:ℤ)).toNat := hw.trans_le hf.1
      omega
    apply Nat.ModEq.of_dvd (dvd_prod_of_mem (fun q => q^(2*k+T)) hpS)
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg nonneg]
    exact representative_agrees G nz hQ t
  have result := finite_local_sieve F (by rwa [deg]) w r d T B hT S
    (fun p hp => by rw [deg]; exact hs p hp) model good
  rwa [deg] at result

/-- Parameters in a length-T interval starting at U whose endpoint is at least w
and fails a prime comparison from S. Negative endpoints have no failures. -/
noncomputable def intervalFailures (G : Polynomial ℤ) (U : ℤ) (w T : ℕ) (S : Finset ℕ) : Finset ℕ :=
  failingParameters (fun t => (G.eval ((t:ℤ)+U)).toNat) w T S

/-- A fully finite bound for every signed polynomial and every translated interval. -/
theorem finite_interval_sieve (G : Polynomial ℤ) (hG : 0<G.natDegree) (B : ℕ) (bound : DerivativeBound G B)
    (U : ℤ) (w r d T : ℕ) (hw : 0<w) (hT : 0<T) (S : Finset ℕ)
    (hs : ∀p∈S, p.Prime ∧ p^(initialPrecision G.natDegree B r+d)≤T) :
    ((intervalFailures G U w T S).card:ℝ) ≤ errorBound w G.natDegree B r d*T := by
  have h := finite_signed_sieve (G.taylor U) (by simpa using hG) B
    w r d T hw hT S (fun p _ e => translated_bound bound U (p^e)) (by simpa using hs)
  simpa only [intervalFailures,taylor_eval,natDegree_taylor] using h

/-- One exponent works in all intervals and for all integer polynomials of the
given degree whose derivative coefficients have gcd at most B. -/
theorem uniform_interval_cutoff (w D B : ℕ) (hw : 0<w) (hD : 0<D) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, 0<K ∧ ∀ (G : Polynomial ℤ) (U : ℤ) (T : ℕ) (S : Finset ℕ),
      G.natDegree=D → DerivativeBound G B → 0<T → (∀p∈S, p.Prime ∧ p^K≤T) →
      ((intervalFailures G U w T S).card:ℝ) < ε*T := by
  obtain ⟨r,d,err⟩ := error_arbitrarily_small w D B hε
  refine ⟨initialPrecision D B r+d,by unfold initialPrecision; omega,fun G U T S deg bound hT hs => ?_⟩
  have le := finite_interval_sieve G (by rwa [deg]) B bound U w r d T hw hT S (by simpa [deg] using hs)
  rw [deg] at le
  exact le.trans_lt (mul_lt_mul_of_pos_right err (by positivity))

/-- If Y(T)^K is eventually at most T for each positive K, the rejected fraction
tends to zero uniformly over the polynomial family and all starting points. -/
theorem uniform_subpower (w D B : ℕ) (hw : 0<w) (hD : 0<D) (Y : ℕ → ℕ)
    (hY : ∀ K : ℕ, 0<K → ∃ M : ℕ, ∀ T≥M, (Y T)^K≤T) {ε : ℝ} (hε : 0<ε) :
    ∃ M : ℕ, ∀ (G : Polynomial ℤ) (U : ℤ) (T : ℕ), G.natDegree=D → DerivativeBound G B → M≤T →
      ((intervalFailures G U w T ((range (Y T+1)).filter Nat.Prime)).card:ℝ) < ε*T := by
  obtain ⟨K,hK,h⟩ := uniform_interval_cutoff w D B hw hD hε
  obtain ⟨M,hM⟩ := hY K hK
  refine ⟨M+1,fun G U T hg hb hT => h G U T _ hg hb (by omega) (fun p hp => ?_)⟩
  obtain ⟨hi,prime⟩ := mem_filter.mp hp
  have pp : p≤Y T := Nat.le_of_lt_succ (mem_range.mp hi)
  exact ⟨prime,(Nat.pow_le_pow_left pp _).trans (hM T (by omega))⟩
/-- Gcd of the absolute values of the coefficients of X through X^D. -/
noncomputable def nonconstantContent (G : Polynomial ℤ) : ℕ :=
  (range G.natDegree).gcd (fun i => (G.coeff (i+1)).natAbs)

/-- The least common multiple of 1 through D. -/
def indexLCM (D : ℕ) : ℕ := (range D).lcm (fun i => i+1)

/-- The derivative's content divides the nonconstant content times lcm(1,…,D).
In particular the coefficient-size restriction disappears for primitive
nonconstant coefficients. -/
theorem derivative_content_divides (G : Polynomial ℤ) (m : ℕ) (hm : C (m:ℤ) ∣ G.derivative) :
    m ∣ indexLCM G.natDegree * nonconstantContent G := by
  let L := indexLCM G.natDegree
  have term (i : ℕ) (hi : i∈range G.natDegree) : m ∣ L*(G.coeff (i+1)).natAbs := by
    have h := (C_dvd_iff_dvd_coeff _ _).mp hm i
    rw [coeff_derivative] at h
    have hv := Int.natAbs_dvd_natAbs.mpr h
    have ci : ((i:ℤ)+1).natAbs=i+1 := by simpa only [Nat.cast_add,Nat.cast_one] using Int.natAbs_natCast (i+1)
    have div : m∣(G.coeff (i+1)).natAbs*(i+1) := by simpa only [Int.natAbs_mul,Int.natAbs_natCast,ci] using hv
    have ix : i+1∣L := Finset.dvd_lcm (f:=fun j : ℕ => j+1) hi
    exact div.trans (by simpa only [mul_comm L _] using Nat.mul_dvd_mul_left (G.coeff (i+1)).natAbs ix)
  have all := Finset.dvd_gcd term
  simpa only [Finset.gcd_mul_left,normalize_eq,nonconstantContent,L] using all

theorem primitive_derivative_bound (G : Polynomial ℤ) (primitive : nonconstantContent G=1) :
    DerivativeBound G (indexLCM G.natDegree) := by
  intro m hm
  have div := derivative_content_divides G m hm
  rw [primitive,mul_one] at div
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => Nat.succ_ne_zero i))) div

/-- For a fixed degree there is one exponent for every polynomial whose
nonconstant coefficients have gcd one, regardless of their signs or magnitudes. -/
theorem primitive_interval_cutoff (w D : ℕ) (hw : 0<w) (hD : 0<D) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, 0<K ∧ ∀ (G : Polynomial ℤ) (U : ℤ) (T : ℕ) (S : Finset ℕ),
      G.natDegree=D → nonconstantContent G=1 → 0<T → (∀p∈S, p.Prime ∧ p^K≤T) →
      ((intervalFailures G U w T S).card:ℝ) < ε*T := by
  obtain ⟨K,hK,h⟩ := uniform_interval_cutoff w D (indexLCM D) hw hD hε
  refine ⟨K,hK,fun G U T S deg prim hT hs => h G U T S deg ?_ hT hs⟩
  simpa only [←deg] using primitive_derivative_bound G prim

/-- Direct description of membership in the exception set, in terms of the
valuations of the falling factorial and of the central binomial coefficient. -/
theorem mem_intervalFailures {G : Polynomial ℤ} {U : ℤ} {w T t : ℕ} {S : Finset ℕ} :
    t∈intervalFailures G U w T S ↔ t<T ∧ ∃ p∈S,
      let n := (G.eval ((t:ℤ)+U)).toNat
      w≤n ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p := by
  simp only [intervalFailures,failingParameters,mem_biUnion,bad,mem_filter,mem_range,Fails,carry_initial]
  exact ⟨fun ⟨p,hp,ht,h⟩ => ⟨ht,p,hp,h⟩, fun ⟨ht,p,hp,h⟩ => ⟨p,hp,ht,h⟩⟩

private theorem quadratic_error_bound : errorBound 18 2 2 14 285 < (1/100:ℝ) := by
  unfold errorBound; rw [show initialPrecision 2 2 14=32 by decide]; unfold bandTail
  rw [show (5/6:ℝ)^285=(5/6:ℝ)^140*(5/6:ℝ)^145 by rw [←pow_add]]
  norm_num

/-- Every quadratic whose derivative has content at most two, at every integer
starting point and every positive T.
Fewer than one parameter in a hundred (as a fraction of the interval) fails
any eligible prime at width eighteen. -/
theorem quadratic_one_percent (G : Polynomial ℤ) (hd : G.natDegree=2) (bound : DerivativeBound G 2)
    (U : ℤ) (T : ℕ) (hT : 0<T) (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^317≤T) :
    100*(intervalFailures G U 18 T S).card < T := by
  have precision32 : initialPrecision 2 2 14=32 := by decide
  have small := quadratic_error_bound
  have h := finite_interval_sieve G (by omega) 2 bound U 18 14 285 T
    (by decide) hT S (by
      intro p hp; rw [hd,precision32,show (32:ℕ)+285=317 by decide]; exact hs p hp)
  rw [hd] at h
  have result := h.trans_lt (mul_lt_mul_of_pos_right small (by positivity : (0:ℝ)<T))
  have real : 100*((intervalFailures G U 18 T S).card:ℝ) < T := by linarith
  exact_mod_cast real

/-- In particular the numerical estimate holds for every monic quadratic. -/
theorem monic_quadratic_one_percent (G : Polynomial ℤ) (hd : G.natDegree=2) (hm : G.Monic)
    (U : ℤ) (T : ℕ) (hT : 0<T) (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^317≤T) :
    100*(intervalFailures G U 18 T S).card < T := by
  apply quadratic_one_percent G hd _ U T hT S hs
  simpa [hd,hm.leadingCoeff] using bounded_by_leading G (show 0<G.natDegree by omega)

/-- Applies in particular to aX²+bX+c with coprime a and b, without a bound
on any coefficient or on the location of the interval. -/
theorem primitive_quadratic_one_percent (G : Polynomial ℤ) (hd : G.natDegree=2)
    (prim : nonconstantContent G=1) (U : ℤ) (T : ℕ) (hT : 0<T) (S : Finset ℕ)
    (hs : ∀p∈S, p.Prime ∧ p^317≤T) : 100*(intervalFailures G U 18 T S).card < T := by
  apply quadratic_one_percent G hd _ U T hT S hs
  have h := primitive_derivative_bound G prim
  rwa [hd,show indexLCM 2=2 by decide] at h

private theorem carry_bound {p : ℕ} (hp : p.Prime) (b e n : ℕ) (he : e≤1) (hn : n<p^b) :
    carry p e n ≤ b := by
  induction b generalizing n e with
  | zero =>
    have : n=0 := by simpa using hn
    simp [this]
  | succ b ih =>
    have hd : n/p<p^b := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hn)
    have v := carry_digit hp e (n/p) (n%p) he (Nat.mod_lt _ hp.pos)
    rw [Nat.add_comm (p*(n/p)) (n%p), Nat.mod_add_div] at v
    have h1 := ih 1 (n/p) (by decide) hd
    have h0 := ih 0 (n/p) (by decide) hd
    split_ifs at v <;> omega


private theorem first_factor (n w : ℕ) (h : 0<w) : n ∣ n.descFactorial w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ]; exact dvd_mul_of_dvd_right (ih (by omega)) _


/-- Allowing arbitrarily large derivative content precludes a finite bound
uniform over all linear polynomials. At the endpoints 2^(b+1)t, every 1 ≤ t < 2^b fails at 2. -/
theorem unbounded_lead_obstruction (b w t : ℕ) (hw : 0<w) (hsize : w≤2^(b+1))
    (ht : 0<t) (hlt : t<2^b) : Fails 2 w (2^(b+1)*t) := by
  let n := 2^(b+1)*t
  have hn : w≤n := hsize.trans (Nat.le_mul_of_pos_right _ ht)
  have supply : carry 2 0 n ≤ b := by
    unfold n; rw [carry_shift Nat.prime_two]; exact carry_bound Nat.prime_two b 0 t (by decide) hlt
  have hdvd : 2^(b+1)∣n.descFactorial w := (dvd_mul_right _ _).trans (first_factor n w hw)
  have demand := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hn).ne').mp hdvd
  exact ⟨hn,supply.trans_lt (Nat.lt_of_succ_le demand)⟩

/-- The quadratic example written directly in terms of the three coefficients. -/
theorem coprime_quadratic_interval (a b c U : ℤ) (ha : a≠0) (cop : a.natAbs.Coprime b.natAbs)
    (T : ℕ) (hT : 0<T) (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^317≤T) :
    100*(failingParameters (fun t =>
      (a*((t:ℤ)+U)^2+b*((t:ℤ)+U)+c).toNat) 18 T S).card < T := by
  let G : Polynomial ℤ := monomial 2 a+monomial 1 b+monomial 0 c
  have formula (i : ℕ) : G.coeff i=(if 2=i then a else 0)+(if 1=i then b else 0)+(if 0=i then c else 0) := by
    simp only [G,coeff_add,coeff_monomial]
  have coeffTwo : G.coeff 2=a := by rw [formula]; norm_num
  have coeffOne : G.coeff 1=b := by rw [formula]; norm_num
  have deg : G.natDegree=2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (coeffTwo ▸ ha)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [formula]; simp [show 2≠i by omega,show 1≠i by omega,show 0≠i by omega]
  have prim : nonconstantContent G=1 := by
    unfold nonconstantContent; rw [deg]
    rw [show range 2=insert 1 ({0}:Finset ℕ) by decide,Finset.gcd_insert,Finset.gcd_singleton,normalize_eq,gcd_eq_nat_gcd]
    change Nat.gcd (G.coeff 2).natAbs (G.coeff 1).natAbs=1
    rw [coeffTwo,coeffOne]; exact cop
  have h := primitive_quadratic_one_percent G deg prim U T hT S hs
  simpa [intervalFailures,G,eval_monomial] using h

/-! ## Progressions of unrestricted stride -/

private theorem scaled_prime_bound (H : Polynomial ℤ) (B q p : ℕ)
    (bound : DerivativeBound H B) (cop : p.Coprime q) :
    PrimeDerivativeBound (H.comp (C (q:ℤ) * X)) B p := by
  intro e div
  apply bound
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have h := (C_dvd_iff_dvd_coeff _ _).mp div i
  rw [coeff_derivative, comp_C_mul_X_coeff] at h
  have v : (((p^e : ℕ) : ℤ)) ∣ H.derivative.coeff i * (q:ℤ)^(i+1) := by
    simpa only [coeff_derivative, mul_assoc, mul_comm, mul_left_comm] using h
  have hv := Int.natAbs_dvd_natAbs.mpr v
  simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] at hv
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact ((cop.pow_left e).pow_right (i+1)).dvd_mul_right.mp hv

/-- Indices in the progression U, U+q, ..., U+(T-1)q with a failed endpoint. -/
noncomputable def progressionFailures (G : Polynomial ℤ) (U : ℤ) (q w T : ℕ)
    (S : Finset ℕ) : Finset ℕ :=
  failingParameters (fun t => (G.eval ((q:ℤ)*(t:ℤ)+U)).toNat) w T S

/-- The constants in the finite sieve are independent of the stride. At each
tested prime the stride must be a unit. -/
theorem finite_progression_sieve (G : Polynomial ℤ) (hG : 0<G.natDegree)
    (B : ℕ) (bound : DerivativeBound G B) (U : ℤ) (q w r d T : ℕ)
    (hq : 0<q) (hw : 0<w) (hT : 0<T) (S : Finset ℕ)
    (hs : ∀ p∈S, p.Prime ∧ ¬p∣q ∧ p^(initialPrecision G.natDegree B r+d)≤T) :
    ((progressionFailures G U q w T S).card:ℝ) ≤ errorBound w G.natDegree B r d*T := by
  let H := (G.taylor U).comp (C (q:ℤ)*X)
  have hqi : (q:ℤ)≠0 := by exact_mod_cast hq.ne'
  have deg : H.natDegree=G.natDegree := by
    simp only [H,natDegree_comp,natDegree_taylor,natDegree_C_mul hqi,natDegree_X,mul_one]
  have bounds (p : ℕ) (hp : p∈S) : PrimeDerivativeBound H B p :=
    scaled_prime_bound (G.taylor U) B q p (translated_bound bound U)
      ((hs p hp).1.coprime_iff_not_dvd.mpr (hs p hp).2.1)
  have h := finite_signed_sieve H (by rwa [deg]) B w r d T hw hT S bounds (by
    intro p hp
    exact ⟨(hs p hp).1, by rw [deg]; exact (hs p hp).2.2⟩)
  rw [deg] at h
  simpa only [H,progressionFailures,eval_comp,eval_mul,eval_C,eval_X,taylor_eval] using h

/-- The same exponent works for all primitive degree-D families and for any
positive stride, even if the stride and the coefficients depend on T. -/
theorem primitive_progression_cutoff (w D : ℕ) (hw : 0<w) (hD : 0<D)
    {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, 0<K ∧ ∀ (G : Polynomial ℤ) (U : ℤ) (q T : ℕ) (S : Finset ℕ),
      G.natDegree=D → nonconstantContent G=1 → 0<q → 0<T →
      (∀p∈S, p.Prime ∧ ¬p∣q ∧ p^K≤T) →
      ((progressionFailures G U q w T S).card:ℝ) < ε*T := by
  let B := indexLCM D
  obtain ⟨r,d,err⟩ := error_arbitrarily_small w D B hε
  refine ⟨initialPrecision D B r+d,by unfold initialPrecision; omega,fun G U q T S deg prim hq hT hs => ?_⟩
  have bound : DerivativeBound G B := by simpa only [B,deg] using primitive_derivative_bound G prim
  have le := finite_progression_sieve G (by rwa [deg]) B bound U q w r d T hq hw hT S (by simpa [deg] using hs)
  rw [deg] at le
  exact le.trans_lt (mul_lt_mul_of_pos_right err (by positivity))

/-- Width eighteen with an explicit exponent and a one-percent error. -/
theorem quadratic_progression_one_percent (G : Polynomial ℤ) (hd : G.natDegree=2)
    (prim : nonconstantContent G=1) (U : ℤ) (q T : ℕ) (hq : 0<q) (hT : 0<T)
    (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ ¬p∣q ∧ p^317≤T) :
    100*(progressionFailures G U q 18 T S).card < T := by
  have bound := primitive_derivative_bound G prim
  rw [hd,show indexLCM 2=2 by decide] at bound
  have precision32 : initialPrecision 2 2 14=32 := by decide
  have small := quadratic_error_bound
  have le := finite_progression_sieve G (by omega) 2 bound U q 18 14 285 T hq (by decide) hT S (by
    intro p hp; rw [hd,precision32,show (32:ℕ)+285=317 by decide]; exact hs p hp)
  rw [hd] at le
  have result := le.trans_lt (mul_lt_mul_of_pos_right small (by positivity : (0:ℝ)<T))
  have real : 100*((progressionFailures G U q 18 T S).card:ℝ) < T := by linarith
  exact_mod_cast real


/-! ## Exact local criteria for a class modulo a prime power -/

/-- Doubling the first a base-p digits leaves one carry bit for the next block.
The bit depends only on the low block and its incoming carry. -/
private theorem carry_block_state {p : ℕ} (hp : p.Prime) (a e r : ℕ)
    (he : e≤1) (hr : r<p^a) :
    ∃ u≤1, ∀ m : ℕ, carry p e (p^a*m+r) = carry p e r + carry p u m := by
  induction a generalizing e r with
  | zero =>
    have h : r=0 := by simpa using hr
    subst r
    exact ⟨e,he,by simp⟩
  | succ a ih =>
    have small : r/p<p^a := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hr)
    have lo := carry_digit hp e (r/p) (r%p) he (Nat.mod_lt _ hp.pos)
    rw [Nat.add_comm (p*(r/p)) (r%p), Nat.mod_add_div] at lo
    have split (m : ℕ) : p^(a+1)*m+r = p*(p^a*m+r/p)+(r%p) := by
      rw [pow_succ',mul_assoc,Nat.mul_add]
      have := Nat.mod_add_div r p
      omega
    by_cases ht : p≤2*(r%p)+e
    · obtain ⟨u,hu,step⟩ := ih 1 (r/p) (by decide) small
      refine ⟨u,hu,fun m => ?_⟩
      rw [split,carry_digit hp e _ _ he (Nat.mod_lt _ hp.pos),lo,if_pos ht,step]
      simp only [if_pos ht]; omega
    · obtain ⟨u,hu,step⟩ := ih 0 (r/p) (by decide) small
      refine ⟨u,hu,fun m => ?_⟩
      rw [split,carry_digit hp e _ _ he (Nat.mod_lt _ hp.pos),lo,if_neg ht,step]
      simp only [if_neg ht]

/-- A positive high block necessarily contributes one carry in base two.
At an odd prime a single isolated leading digit 1 contributes zero. -/
def extraCarry (p : ℕ) : ℕ := if p=2 then 1 else 0

private theorem extraCarry_le {p : ℕ} (hp : p.Prime) (u m : ℕ) (hm : 0<m) :
    extraCarry p ≤ carry p u m := by
  by_cases h : p=2
  · subst p
    have div : 2^1 ∣ m.centralBinom := by simpa using Nat.two_dvd_centralBinom_of_one_le hm
    have val := (Nat.prime_two.pow_dvd_iff_le_factorization m.centralBinom_ne_zero).mp div
    exact (show extraCarry 2 ≤ carry 2 0 m by simpa [extraCarry] using val).trans (carry_mono 2 u m)
  · simp [extraCarry,h]

private theorem one_carry {p : ℕ} (hp : p.Prime) : carry p 0 1 = extraCarry p := by
  have h := carry_digit hp 0 0 1 (by decide) hp.one_lt
  by_cases H : p=2
  · subst p
    simpa [extraCarry] using h
  · have gt : ¬p≤2 := by have := hp.two_le; omega
    simpa [extraCarry,H,gt] using h

/-- Arbitrarily far out in the class, a single high digit after a zero gap
achieves the *least possible* extra carry from a nonempty high block. -/
private theorem sparse_lift {p : ℕ} (hp : p.Prime) (a r M : ℕ) (hr : r<p^a) :
    ∃ e n : ℕ, M≤e ∧ M≤n ∧ n=p^e+r ∧ n%p^a=r ∧
      carry p 0 n=carry p 0 r+extraCarry p := by
  let e := a+1+M
  have factor : p^e=p^a*(p*p^M) := by dsimp [e]; rw [pow_add,pow_succ,mul_assoc]
  have high : e<p^e := Nat.lt_pow_self hp.one_lt
  refine ⟨e,p^e+r,by dsimp [e]; omega,by dsimp [e] at high ⊢; omega,rfl,?_,?_⟩
  · rw [factor,Nat.add_comm]; simp [Nat.mod_eq_of_lt hr]
  · obtain ⟨u,hu,block⟩ := carry_block_state hp a 0 r (by decide) hr
    have off : ¬p≤u := by have := hp.two_le; omega
    have reset := carry_digit hp u (p^M) 0 hu hp.pos
    simp only [add_zero,mul_zero,zero_add,if_neg off] at reset
    have one : carry p 0 (p^M)=carry p 0 1 := by simpa using carry_shift hp M 1
    rw [factor,block,reset,one,one_carry hp]

/-- A representative lying in the window permits deficits of any prescribed
size, at arbitrarily large endpoints in its congruence class. -/
theorem unbounded_class_deficit {p : ℕ} (hp : p.Prime) (w a r L M : ℕ)
    (hr : r<p^a) (hit : r<w) :
    ∃ n≥M, w≤n ∧ n%p^a=r ∧ n.centralBinom.factorization p + L ≤ (n.descFactorial w).factorization p := by
  obtain ⟨e,n,he,hn,hnr,cong,supply⟩ := sparse_lift hp a r (M+w+L+carry p 0 r+extraCarry p) hr
  have nw : w≤n := by omega
  have off : n-r ∣ n.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hit)
  rw [show n-r=p^e by rw [hnr]; omega] at off
  have demand := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr nw).ne').mp off
  rw [carry_initial] at supply
  exact ⟨n,by omega,nw,cong,by omega⟩

theorem factorization_low {p : ℕ} (hp : p.Prime) (a m d : ℕ) (hpos : 0<d) (hd : d<p^a) :
    (p^a*m+d).factorization p = d.factorization p := by
  have nz : p^a*m+d ≠ 0 := by omega
  have equivalence (j : ℕ) (hj : j≤a) : p^j ∣ (p^a*m+d) ↔ p^j ∣ d := by
    have dv : p^j ∣ p^a*m := dvd_mul_of_dvd_left (pow_dvd_pow p hj) _
    exact Nat.dvd_add_right dv
  have nd : ¬p^a∣d := Nat.not_dvd_of_pos_of_lt hpos hd
  have nc : ¬p^a∣p^a*m+d := fun h => nd ((equivalence a le_rfl).1 h)
  have smallA : (p^a*m+d).factorization p < a := Nat.lt_of_not_ge
    (fun hh => nc ((hp.pow_dvd_iff_le_factorization nz).2 hh))
  have smallB : d.factorization p < a := Nat.lt_of_not_ge
    (fun hh => nd ((hp.pow_dvd_iff_le_factorization hpos.ne').2 hh))
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hpos.ne').1 ((equivalence _ smallA.le).1
      ((hp.pow_dvd_iff_le_factorization nz).2 le_rfl))
  · exact (hp.pow_dvd_iff_le_factorization nz).1 ((equivalence _ smallB.le).2
      ((hp.pow_dvd_iff_le_factorization hpos.ne').2 le_rfl))

theorem window_low_eq {p : ℕ} (hp : p.Prime) (a m r w : ℕ) (hr : r<p^a) (hw : w≤r) :
    ((p^a*m+r).descFactorial w).factorization p = (r.descFactorial w).factorization p := by
  induction w with
  | zero => simp
  | succ k ih =>
    have low : 0<r-k := by omega
    have high : 0<p^a*m+r-k := by omega
    have nz := (Nat.descFactorial_pos.mpr (show k≤p^a*m+r by omega)).ne'
    have nz' := (Nat.descFactorial_pos.mpr (show k≤r by omega)).ne'
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.factorization_mul high.ne' nz,
      Nat.factorization_mul low.ne' nz', Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      show p^a*m+r-k=p^a*m+(r-k) by omega, factorization_low hp _ _ _ low (by omega), ih (by omega)]

private theorem window_mod {p : ℕ} (hp : p.Prime) (a n r w : ℕ) (hr : r<p^a)
    (hw : w≤r) (cong : n%p^a=r) :
    (n.descFactorial w).factorization p = (r.descFactorial w).factorization p := by
  have h := window_low_eq hp a (n/p^a) r w hr hw
  rw [←cong,Nat.div_add_mod] at h
  rwa [cong] at h

/-- A finite test for every endpoint above the least representative of its
class. The threshold p^a works simultaneously for all representatives. -/
theorem safe_above_first {p : ℕ} (hp : p.Prime) (w a r n : ℕ) (hr : r<p^a) (hw : w≤r)
    (test : (r.descFactorial w).factorization p ≤ r.centralBinom.factorization p + extraCarry p)
    (hn : p^a≤n) (cong : n%p^a=r) : ¬Fails p w n := by
  have hm : 0<n/p^a := Nat.div_pos hn (pow_pos hp.pos a)
  obtain ⟨u,_,block⟩ := carry_block_state hp a 0 r (by decide) hr
  have h := block (n/p^a)
  rw [←cong,Nat.div_add_mod,cong] at h
  have high := extraCarry_le hp u (n/p^a) hm
  rw [←carry_initial] at test
  intro fail
  have val := fail.2
  rw [window_mod hp a n r w hr hw cong] at val
  omega

/-- Exact classification for *all* lifts, including the representative itself. -/
theorem all_lifts_iff {p : ℕ} (hp : p.Prime) (w a r : ℕ) (hr : r<p^a) :
    (∀ n : ℕ, n%p^a=r → ¬Fails p w n) ↔
      w≤r ∧ (r.descFactorial w).factorization p ≤ r.centralBinom.factorization p := by
  constructor
  · intro h
    have hw : w≤r := by
      by_contra! hit
      obtain ⟨n,_,hn,cong,deficit⟩ := unbounded_class_deficit hp w a r 1 0 hr hit
      exact h n cong ⟨hn,by rw [carry_initial]; omega⟩
    refine ⟨hw,?_⟩
    by_contra! bad
    exact h r (Nat.mod_eq_of_lt hr) ⟨hw,by simpa using bad⟩
  · rintro ⟨hw,test⟩ n cong fail
    have low := carry_suffix hp a 0 (n/p^a) r (by decide) hr
    rw [←cong,Nat.div_add_mod,cong] at low
    have bad := fail.2
    rw [window_mod hp a n r w hr hw cong] at bad
    rw [←carry_initial] at test
    omega

/-- Exact classification after an arbitrary finite prefix is discarded.
A binary class may pass eventually even when its least representative fails. -/
theorem eventually_all_lifts_iff {p : ℕ} (hp : p.Prime) (w a r : ℕ) (hr : r<p^a) :
    (∃ M : ℕ, ∀ n≥M, n%p^a=r → ¬Fails p w n) ↔
      w≤r ∧ (r.descFactorial w).factorization p ≤ r.centralBinom.factorization p + extraCarry p := by
  constructor
  · rintro ⟨M,h⟩
    have hw : w≤r := by
      by_contra! hit
      obtain ⟨n,hM,hn,cong,deficit⟩ := unbounded_class_deficit hp w a r 1 M hr hit
      exact h n hM cong ⟨hn,by rw [carry_initial]; omega⟩
    refine ⟨hw,?_⟩
    by_contra! bad
    obtain ⟨e,n,_,hM,hnr,cong,supply⟩ := sparse_lift hp a r M hr
    apply h n hM cong
    refine ⟨by omega,?_⟩
    rw [window_mod hp a n r w hr hw cong,supply,carry_initial]
    exact bad
  · rintro ⟨hw,test⟩
    exact ⟨p^a,fun n hn cong => safe_above_first hp w a r n hr hw test hn cong⟩


/-! ## Binary weights modulo a Mersenne number -/

private theorem binary_state (u n : ℕ) : carry 2 u n=carry 2 0 n := by
  simp [carry,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*n+1 by omega)]

private theorem binary_factorial (n : ℕ) : carry 2 0 n + n.factorial.factorization 2 = n := by
  have h := carry_factorial 2 0 n (by decide)
  have b := factorial_block Nat.prime_two n 0 (by decide)
  simp only [add_zero] at h b
  omega

private theorem binary_subadditive (x y : ℕ) :
    carry 2 0 (x+y) ≤ carry 2 0 x + carry 2 0 y := by
  have dv : x.factorial*y.factorial ∣ (x+y).factorial := by
    refine ⟨(x+y).choose y,?_⟩
    simpa only [mul_left_comm,mul_comm,mul_assoc] using (Nat.add_choose_mul_factorial_mul_factorial x y).symm
  have h : 2^(x.factorial.factorization 2+y.factorial.factorization 2) ∣ (x+y).factorial := by
    rw [pow_add]; exact (Nat.mul_dvd_mul (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)).trans dv
  have f := (Nat.prime_two.pow_dvd_iff_le_factorization (x+y).factorial_ne_zero).mp h
  have oldX := binary_factorial x
  have oldY := binary_factorial y
  have new := binary_factorial (x+y)
  omega

private theorem binary_block (k m r : ℕ) (hr : r<2^k) :
    carry 2 0 (2^k*m+r)=carry 2 0 m+carry 2 0 r := by
  obtain ⟨u,_,h⟩ := carry_block_state Nat.prime_two k 0 r (by decide) hr
  rw [h,binary_state u m,Nat.add_comm]

/-- Folding binary blocks modulo 2^k-1 cannot increase Hamming weight,
written here as the 2-adic valuation of the central binomial coefficient. -/
theorem mersenne_fold (k : ℕ) (hk : 0<k) (n : ℕ) :
    carry 2 0 (n%(2^k-1)) ≤ carry 2 0 n := by
  let P : ℕ := 2^k
  have big : 1<P := one_lt_pow' (by decide) hk.ne'
  change carry 2 0 (n%(P-1)) ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n<P-1
    · rw [Nat.mod_eq_of_lt low]
    by_cases edge : n=P-1
    · rw [edge,Nat.mod_self,carry_empty]; omega
    let m := n/P
    let r := n%P
    have hr : r<P := Nat.mod_lt _ (by omega)
    have hm : 0<m := Nat.div_pos (by omega) (by omega)
    have parts : P*m+r=n := Nat.div_add_mod n P
    have smaller : m+r<n := by
      have grow := Nat.mul_lt_mul_of_pos_right big hm
      omega
    have per : 1 ≡ P [MOD P-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
    have congr : (m+r)%(P-1)=n%(P-1) := by
      have eq : m+r ≡ P*m+r [MOD P-1] := by simpa only [one_mul] using (per.mul_right m).add_right r
      rwa [parts] at eq
    have weight := binary_block k m r hr
    change carry 2 0 (P*m+r)=_ at weight
    rw [parts] at weight
    rw [←congr,weight]
    exact (ih _ smaller).trans (binary_subadditive m r)

private theorem carry_ones {p : ℕ} (hp : p.Prime) (a e : ℕ) (he : e≤1) :
    carry p e (p^a-1)=a := by
  induction a generalizing e with
  | zero => simp
  | succ a ih =>
    have pos : 0<p^a := pow_pos hp.pos _
    have hpa : p≤p*p^a := Nat.le_mul_of_pos_right _ pos
    have split : p^(a+1)-1=p*(p^a-1)+(p-1) := by
      rw [pow_succ',Nat.mul_sub,Nat.mul_one]; have := hp.pos; omega
    have test : p≤2*(p-1)+e := by have := hp.two_le; omega
    rw [split,carry_digit hp e _ _ he (by have := hp.two_le; omega),if_pos test,ih 1 (by decide)]
    omega

private theorem mod_last {m n : ℕ} (hm : 0<m) (div : m∣n+1) : n%m=m-1 := by
  obtain ⟨t,ht⟩ := div
  cases t with
  | zero => simp at ht
  | succ t =>
    rw [Nat.mul_succ] at ht
    have e : n=(m-1)+m*t := by omega
    rw [e]; simp [Nat.mod_eq_of_lt (show m-1<m by omega)]

/-- If 2^(k+1)-1 divides n+1, then doubling n has at least k binary carries. -/
theorem mersenne_binary_supply (k n : ℕ) (h : 2^(k+1)-1∣n+1) :
    k ≤ n.centralBinom.factorization 2 := by
  have pos : 0<2^k := pow_pos (by decide) _
  have hM : 0<2^(k+1)-1 := by rw [pow_succ']; omega
  have folded := mersenne_fold (k+1) (by omega) n
  rw [mod_last hM h] at folded
  have two : 2^(k+1)-1-1=2^1*(2^k-1) := by rw [pow_succ',pow_one,Nat.mul_sub]; omega
  rwa [two,carry_shift Nat.prime_two,carry_ones Nat.prime_two k 0 (by decide),carry_initial] at folded

private theorem reflected_valuation {p : ℕ} (hp : p.Prime) (a i : ℕ) (hi : 0 < i) (hl : i < p^a) :
    (p^a-i).factorization p=i.factorization p := by
  have small (x : ℕ) (hx : 0<x) (h : x<p^a) : x.factorization p<a := by
    by_contra! high
    exact Nat.not_dvd_of_pos_of_lt hx h ((hp.pow_dvd_iff_le_factorization hx.ne').mpr high)
  have transfer (x y : ℕ) (hx : 0<x) (hy : 0<y) (sum : x+y=p^a) :
      x.factorization p ≤ y.factorization p := by
    have m := small x hx (by omega)
    have d := Nat.dvd_sub (pow_dvd_pow p m.le) (Nat.ordProj_dvd x p)
    rw [←sum] at d
    apply (hp.pow_dvd_iff_le_factorization hy.ne').mp
    simpa using d
  exact le_antisymm (transfer _ _ (by omega) hi (by omega)) (transfer _ _ hi (by omega) (by omega))

private theorem window_ones_eq {p : ℕ} (hp : p.Prime) (a w : ℕ) (hw : w<p^a) :
    ((p^a-1).descFactorial w).factorization p=w.factorial.factorization p := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hn : 0<p^a-1-w := by omega
    have prod : (p^a-1).descFactorial w≠0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    rw [Nat.descFactorial_succ,Nat.factorial_succ,Nat.factorization_mul hn.ne' prod,
      Nat.factorization_mul (Nat.succ_ne_zero _) w.factorial_ne_zero,Finsupp.coe_add,
      Finsupp.coe_add,Pi.add_apply,Pi.add_apply,ih (by omega),
      show p^a-1-w=p^a-(w+1) by omega,reflected_valuation hp a (w+1) (Nat.succ_pos _) hw]

/-- Exact prime-power test for the residue -1. -/
theorem minus_one_lifts_iff {p : ℕ} (hp : p.Prime) (w a : ℕ) :
    (∀ n : ℕ, p^a∣n+1 → ¬Fails p w n) ↔ w<p^a ∧ w.factorial.factorization p≤a := by
  have pos := pow_pos hp.pos a
  have diff : p^a-1<p^a := by omega
  have iffMod (n : ℕ) : p^a∣n+1 ↔ n%p^a=p^a-1 := by
    refine ⟨mod_last pos,fun h => ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,h]
    by_cases one : p^a=1
    · simp [one]
    · rw [Nat.mod_eq_of_lt (by omega : 1<p^a),Nat.sub_add_cancel pos,Nat.mod_self]
  simp_rw [iffMod]
  rw [all_lifts_iff hp w a (p^a-1) diff]
  constructor
  · rintro ⟨hw,test⟩
    have less : w<p^a := by omega
    rw [window_ones_eq hp a w less,←carry_initial,carry_ones hp a 0 (by decide)] at test
    exact ⟨less,test⟩
  · rintro ⟨less,test⟩
    refine ⟨by omega,?_⟩
    rwa [window_ones_eq hp a w less,←carry_initial,carry_ones hp a 0 (by decide)]


/-- The high block forced by a Mersenne divisor contributes k carries in
addition to the b low ones. -/
theorem binary_joint_supply (b k n : ℕ) (h : 2^b*(2^(k+1)-1) ∣ n+1) :
    b+k ≤ n.centralBinom.factorization 2 := by
  let M := 2^(k+1)-1
  obtain ⟨t,ht⟩ := h
  change n+1=2^b*M*t at ht
  rw [Nat.mul_assoc] at ht
  have base : 0<2^b := pow_pos (by decide) _
  have high : 0<M*t := by
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,mul_zero] at ht
    omega
  have hmul := Nat.le_mul_of_pos_right (2^b) high
  have split : n=2^b*(M*t-1)+(2^b-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
  have bound := mersenne_binary_supply k (M*t-1) (by
    rw [Nat.sub_add_cancel high]; exact dvd_mul_right _ _)
  rw [←carry_initial] at bound ⊢
  rw [split,binary_block b _ _ (by omega),carry_ones Nat.prime_two b 0 (by decide)]
  omega

/-- The stride equals 2431 · 18! / 2048. -/
def width18Stride : ℕ := 7599692616516000

theorem width18_stride_ratio : width18Stride*2048=2431*(18:ℕ).factorial := by decide

/-- At every endpoint n=-1 modulo this stride, all seven primes through
eighteen supply the full eighteen-factor demand. -/
theorem width18_small_primes {n p : ℕ} (div : width18Stride∣n+1)
    (hp : p.Prime) (hs : p≤18) : ¬Fails p 18 n := by
  have allPrimes : ∀ j : Fin 19, j.val.Prime →
      j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 ∨ j.val=17 := by decide
  have pass (p a : ℕ) (prime : p.Prime) (period : p^a∣width18Stride)
      (wide : 18<p^a) (weight : (18:ℕ).factorial.factorization p≤a) : ¬Fails p 18 n :=
    ((minus_one_lifts_iff prime 18 a).mpr ⟨wide,weight⟩) n (period.trans div)
  rcases allPrimes ⟨p,by omega⟩ hp with h|h|h|h|h|h|h <;> change p=_ at h <;> subst p
  · have stride : 2^5*(2^(11+1)-1)∣width18Stride := by decide
    have high := binary_joint_supply 5 11 n (stride.trans div)
    have mod32 := mod_last (show 0<2^5 by decide) ((show 2^5∣width18Stride by decide).trans div)
    have win := window_mod Nat.prime_two 5 n (2^5-1) 18 (by decide) (by decide) mod32
    rw [window_ones_eq Nat.prime_two 5 18 (by decide),
      Nat.factorization_factorial Nat.prime_two (show Nat.log 2 18<6 by decide)] at win
    have total : (∑ i ∈ Ico 1 6, (18:ℕ)/2^i)=16 := by decide
    rw [total] at win
    intro fail; have need := fail.2; rw [carry_initial,win] at need; omega
  · apply pass 3 8 hp (by decide) (by decide)
    rw [Nat.factorization_factorial hp (show Nat.log 3 18<6 by decide)]; decide
  · apply pass 5 3 hp (by decide) (by decide)
    rw [Nat.factorization_factorial hp (show Nat.log 5 18<6 by decide)]; decide
  · apply pass 7 2 hp (by decide) (by decide)
    rw [Nat.factorization_factorial hp (show Nat.log 7 18<6 by decide)]; decide
  · apply pass 11 2 hp (by decide) (by decide)
    rw [Nat.factorization_factorial hp (show Nat.log 11 18<6 by decide)]; decide
  · apply pass 13 2 hp (by decide) (by decide)
    rw [Nat.factorization_factorial hp (show Nat.log 13 18<6 by decide)]; decide
  · apply pass 17 2 hp (by decide) (by decide)
    rw [Nat.factorization_factorial hp (show Nat.log 17 18<6 by decide)]; decide

/-- All prime divisors of an arbitrary multiple of the stride pass whenever
that multiple divides n+1. The designated primes may exceed any search cutoff. -/
theorem width18_stride_prime {q n p : ℕ} (base : width18Stride∣q) (div : q∣n+1)
    (hp : p.Prime) (h : p∣q) : ¬Fails p 18 n := by
  by_cases small : p≤18
  · exact width18_small_primes (base.trans div) hp small
  have zero := Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_factorial.mp small)
  apply (minus_one_lifts_iff hp 18 1).mpr ⟨by simpa using Nat.lt_of_not_ge small,?_⟩ n
  · simpa using h.trans div
  · rw [zero]; decide

private theorem progression_value_dvd (G : Polynomial ℤ) (U : ℤ) (q t : ℕ)
    (root : (q:ℤ)∣G.eval U+1) : (q:ℤ)∣G.eval ((q:ℤ)*(t:ℤ)+U)+1 := by
  have changeInInput : (q:ℤ)∣(q:ℤ)*(t:ℤ)+U-U := by rw [add_sub_cancel_right]; exact dvd_mul_right _ _
  have h := changeInInput.trans (Polynomial.sub_dvd_eval_sub ((q:ℤ)*(t:ℤ)+U) U G)
  have sum := dvd_add h root
  rwa [←add_assoc,sub_add_cancel] at sum

/-- A polynomial CRT progression preserves all its stride primes, with no
upper bound on their size. Outside the stride the original one-percent
quadratic cutoff still applies. -/
theorem quadratic_crt_one_percent (G : Polynomial ℤ) (hd : G.natDegree=2)
    (prim : nonconstantContent G=1) (U : ℤ) (q T : ℕ) (hq : 0<q) (hT : 0<T)
    (base : width18Stride∣q) (root : (q:ℤ)∣G.eval U+1) (S : Finset ℕ)
    (selected : ∀p∈S, p.Prime ∧ (p^317≤T ∨ p∣q)) :
    100*(progressionFailures G U q 18 T S).card < T := by
  classical
  let A := S.filter (fun p => ¬p∣q)
  have hA (p : ℕ) (hp : p∈A) : p.Prime ∧ ¬p∣q ∧ p^317≤T := by
    obtain ⟨hs,hq'⟩ := mem_filter.mp hp
    exact ⟨(selected p hs).1,hq',(selected p hs).2.resolve_right hq'⟩
  have bound := quadratic_progression_one_percent G hd prim U q T hq hT A hA
  have subset : progressionFailures G U q 18 T S ⊆ progressionFailures G U q 18 T A := by
    intro t ht
    obtain ⟨p,hp,badT⟩ := mem_biUnion.mp ht
    apply mem_biUnion.mpr
    refine ⟨p,mem_filter.mpr ⟨hp,?_⟩,badT⟩
    intro divisor
    have fail := (mem_filter.mp badT).2
    let z := G.eval ((q:ℤ)*(t:ℤ)+U)
    change Fails p 18 z.toNat at fail
    have hz : 0≤z := by have := fail.1; omega
    have val := progression_value_dvd G U q t root
    change (q:ℤ)∣z+1 at val
    have hnat : q∣z.toNat+1 := by
      exact_mod_cast (show (q:ℤ)∣((z.toNat:ℤ)+1) by rwa [Int.toNat_of_nonneg hz])
    exact width18_stride_prime base hnat (selected p hp).1 divisor fail
  exact (Nat.mul_le_mul_left 100 (card_le_card subset)).trans_lt bound


/-! ## Necessity for composite strides -/

private theorem zero_gap {p : ℕ} (hp : p.Prime) (e b m : ℕ) (he : e≤1) (hb : 0<b) :
    carry p e (p^b*m)=carry p 0 m := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have quiet : ¬p≤e := by have := hp.two_le; omega
  have digit := carry_digit hp e (p^b*m) 0 he hp.pos
  simp only [add_zero,mul_zero,zero_add,if_neg quiet] at digit
  rw [pow_succ',mul_assoc,digit,carry_shift hp]

private theorem isolated_ones {p : ℕ} (hp : p.Prime) (a b m : ℕ) (hb : 0<b) :
    carry p 0 (p^a*(p^b*m)+(p^a-1))=a+carry p 0 m := by
  have pos := pow_pos hp.pos a
  obtain ⟨u,hu,h⟩ := carry_block_state hp a 0 (p^a-1) (by decide) (by omega)
  rw [h,zero_gap hp _ _ _ hu hb,carry_ones hp a 0 (by decide)]

private theorem stride_divides_endpoint {p : ℕ} (hp : p.Prime) (a b m M : ℕ)
    (per : p^b ≡ 1 [MOD M]) (div : M∣m+1) :
    p^a*M ∣ p^a*(p^b*m)+(p^a-1)+1 := by
  have congr : p^b*m+1 ≡ m+1 [MOD M] := by
    simpa only [one_mul] using (per.mul_right m).add_right 1
  have dvd := Nat.modEq_zero_iff_dvd.mp (congr.trans div.modEq_zero_nat)
  have pos := pow_pos hp.pos a
  rw [show p^a*(p^b*m)+(p^a-1)+1=p^a*(p^b*m+1) by rw [Nat.mul_add,Nat.mul_one]; omega]
  exact Nat.mul_dvd_mul_left _ dvd

/-- Even after arbitrary restrictions at other primes, a low block shorter
than the window permits an arbitrarily large deficit at arbitrarily large n. -/
theorem shallow_composite_deficit {p : ℕ} (hp : p.Prime) (a M w L N : ℕ)
    (hM : 0<M) (cop : p.Coprime M) (shallow : p^a≤w) :
    ∃ n≥N, p^a*M∣n+1 ∧ w≤n ∧ n.centralBinom.factorization p+L≤(n.descFactorial w).factorization p := by
  let m := 2*M-1
  have hm : 0<m := by dsimp [m]; omega
  have last : M∣m+1 := by
    dsimp [m]; rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_left _ _
  let k := N+w+L+carry p 0 m+1
  let b := M.totient*k
  have periodPos := Nat.totient_pos.mpr hM
  have large : k≤b := Nat.le_mul_of_pos_left _ periodPos
  have hb : 0<b := by dsimp [k] at large; omega
  have per : p^b ≡ 1 [MOD M] := by
    dsimp [b]; rw [pow_mul]; simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow k
  let r := p^a-1
  let n := p^a*(p^b*m)+r
  have factor : p^a*(p^b*m)=p^(a+b)*m := by rw [pow_add,mul_assoc]
  have nEq : n=p^(a+b)*m+r := by dsimp [n]; rw [factor]
  have high : a+b<p^(a+b) := Nat.lt_pow_self hp.one_lt
  have blockSize := Nat.le_mul_of_pos_right (p^(a+b)) hm
  have nw : w≤n := by dsimp [k] at large; omega
  have offset : r<w := by dsimp [r]; have := pow_pos hp.pos a; omega
  have d : p^(a+b)∣n.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range]
    apply dvd_trans _ (dvd_prod_of_mem (fun i => n-i) (mem_range.mpr offset))
    rw [nEq,Nat.add_sub_cancel]; exact dvd_mul_right _ _
  have demand := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr nw).ne').mp d
  have supply : carry p 0 n=a+carry p 0 m := isolated_ones hp a b m hb
  rw [carry_initial] at supply
  refine ⟨n,?_,stride_divides_endpoint hp a b m M per last,nw,?_⟩ <;> dsimp [k] at large <;> omega

/-- At an odd prime, every residue modulo an independent modulus has a
representative with no carries when doubled. Put its ones in positions spaced
by the Euler period of p. -/
private theorem odd_zero_carry_residue {p : ℕ} (hp : p.Prime) (odd : p≠2)
    (M : ℕ) (hM : 0<M) (cop : p.Coprime M) (j : ℕ) :
    ∃ m : ℕ, j≤m ∧ m ≡ j [MOD M] ∧ carry p 0 m=0 := by
  let b := M.totient
  have hb : 0<b := Nat.totient_pos.mpr hM
  have per := Nat.ModEq.pow_totient cop
  induction j with
  | zero => exact ⟨0,le_rfl,Nat.ModEq.refl _,carry_empty _ _⟩
  | succ j ih =>
    obtain ⟨m,size,cong,free⟩ := ih
    refine ⟨p^b*m+1,?_,?_,?_⟩
    · have := Nat.le_mul_of_pos_left m (pow_pos hp.pos b); omega
    · simpa only [one_mul] using (per.mul cong).add_right 1
    · have hd : ¬p≤2 := by have := hp.two_le; omega
      obtain ⟨b',eq⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [eq,pow_succ',mul_assoc,carry_digit hp 0 _ 1 (by decide) hp.one_lt]
      simp only [mul_one,add_zero,if_neg hd,carry_shift hp,free]

/-- For an odd prime, other congruences cannot reduce the needed local
exponent on a progression n=-1 modulo p^a M. This remains true after removal
of an arbitrary finite prefix. -/
theorem odd_stride_necessary {p : ℕ} (hp : p.Prime) (odd : p≠2) (a M w N : ℕ)
    (hM : 0<M) (cop : p.Coprime M)
    (safe : ∀ n≥N, p^a*M∣n+1 → ¬Fails p w n) :
    w<p^a ∧ w.factorial.factorization p≤a := by
  have wide : w<p^a := by
    by_contra! hits
    obtain ⟨n,hN,div,hn,deficit⟩ := shallow_composite_deficit hp a M w 1 N hM cop hits
    exact safe n hN div ⟨hn,by rw [carry_initial]; omega⟩
  let j := M*(N+1)-1
  have size : N+1≤M*(N+1) := Nat.le_mul_of_pos_left _ hM
  obtain ⟨m,hm,cong,free⟩ := odd_zero_carry_residue hp odd M hM cop j
  have last : M∣m+1 := by
    have h := cong.add_right 1
    dsimp [j] at h
    rw [Nat.sub_add_cancel (by omega)] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (dvd_mul_right M (N+1)).modEq_zero_nat)
  let b := M.totient
  have hb : 0<b := Nat.totient_pos.mpr hM
  let r := p^a-1
  let n := p^a*(p^b*m)+r
  have nw : w≤n := by dsimp [n,r]; omega
  have supply : carry p 0 n=a := by
    dsimp [n,r]; rw [isolated_ones hp a b m hb,free,add_zero]
  have demand : (n.descFactorial w).factorization p=w.factorial.factorization p := by
    dsimp [n,r]
    rw [window_low_eq hp a (p^b*m) (p^a-1) w (by omega) (by omega),window_ones_eq hp a w wide]
  refine ⟨wide,?_⟩
  by_contra! tooHigh
  have hN : N≤n := by
    have top := Nat.le_mul_of_pos_left m (pow_pos hp.pos b)
    have bot := Nat.le_mul_of_pos_left (p^b*m) (pow_pos hp.pos a)
    dsimp [j] at hm
    dsimp [n]; omega
  exact safe n hN (stride_divides_endpoint hp a b m M (Nat.ModEq.pow_totient cop) last)
    ⟨nw,by rw [supply,demand]; exact tooHigh⟩

/-- At an odd prime the prime-power criterion also classifies arbitrary
composite strides, even when a finite initial segment may be ignored. -/
theorem odd_composite_stride_iff {p : ℕ} (hp : p.Prime) (odd : p≠2)
    (a M w : ℕ) (hM : 0<M) (cop : p.Coprime M) :
    (∃ N : ℕ, ∀ n≥N, p^a*M∣n+1 → ¬Fails p w n) ↔
      w<p^a ∧ w.factorial.factorization p≤a := by
  refine ⟨fun ⟨N,safe⟩ => odd_stride_necessary hp odd a M w N hM cop safe,fun test => ?_⟩
  exact ⟨0,fun n _ div => (minus_one_lifts_iff hp w a).mpr test n ((dvd_mul_right _ _).trans div)⟩

/-- A finite test for an arbitrary width and composite stride at two. Any
positive b with M dividing 2^b-1 is allowed; the Euler period always works
for odd M. The high block only needs testing among residues below 2^b-1. -/
theorem binary_composite_stride_iff (a b M w : ℕ) (hb : 0<b) (hM : 0<M)
    (cop : Nat.Coprime 2 M) (period : M∣2^b-1) :
    (∀ n : ℕ, 2^a*M∣n+1 → ¬Fails 2 w n) ↔
      w<2^a ∧ ∀ u<2^b-1, M∣u+1 →
        w.factorial.factorization 2≤a+u.centralBinom.factorization 2 := by
  have pa : 0<2^a := pow_pos (by decide) _
  have P : 0<2^b-1 := by have := one_lt_pow' (by decide : 1<(2:ℕ)) hb.ne'; omega
  have block (u : ℕ) : carry 2 0 (2^a*u+(2^a-1))=a+carry 2 0 u := by
    rw [binary_block a u _ (by omega),carry_ones Nat.prime_two a 0 (by decide),Nat.add_comm]
  have demand (u : ℕ) (wide : w<2^a) :
      ((2^a*u+(2^a-1)).descFactorial w).factorization 2=w.factorial.factorization 2 := by
    rw [window_low_eq Nat.prime_two a u (2^a-1) w (by omega) (by omega),window_ones_eq Nat.prime_two a w wide]
  constructor
  · intro safe
    have wide : w<2^a := by
      by_contra! bad
      obtain ⟨n,_,div,hn,deficit⟩ := shallow_composite_deficit Nat.prime_two a M w 1 0 hM cop bad
      exact safe n div ⟨hn,by rw [carry_initial]; omega⟩
    refine ⟨wide,fun u _ div => ?_⟩
    by_contra! bad
    have succ : 2^a*u+(2^a-1)+1=2^a*(u+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    apply safe (2^a*u+(2^a-1)) (by rw [succ]; exact Nat.mul_dvd_mul_left _ div)
    exact ⟨by omega,by rw [block,demand u wide,carry_initial]; exact bad⟩
  · rintro ⟨wide,test⟩ n ⟨t,ht⟩ fail
    rw [Nat.mul_assoc] at ht
    have prod : 0<M*t := by by_contra! z; rw [Nat.eq_zero_of_le_zero z,mul_zero] at ht; omega
    let u := M*t-1
    have uh : M∣u+1 := by dsimp [u]; rw [Nat.sub_add_cancel prod]; exact dvd_mul_right _ _
    have reduced := ((Nat.mod_modEq u (2^b-1)).of_dvd period).add_right 1
    have div := Nat.modEq_zero_iff_dvd.mp (reduced.trans uh.modEq_zero_nat)
    have low := test (u%(2^b-1)) (Nat.mod_lt _ P) div
    have fold := mersenne_fold b hb u
    have mulBound := Nat.le_mul_of_pos_right (2^a) prod
    have nEq : n=2^a*u+(2^a-1) := by dsimp [u]; rw [Nat.mul_sub,Nat.mul_one]; omega
    have bad := fail.2
    rw [nEq,block,demand u wide] at bad
    rw [←carry_initial] at low
    omega


/-- Exact classification even after an arbitrary finite prefix is discarded.
Every stride outside this list has arbitrarily large failing endpoints. -/
theorem width18_eventual_stride_iff (q : ℕ) (hq : 0<q) :
    (∃ N : ℕ, ∀ n≥N, q∣n+1 → ∀ p : ℕ, p.Prime → p≤18 → ¬Fails p 18 n) ↔ width18Stride∣q := by
  constructor
  · rintro ⟨N,safe⟩
    have wide (p : ℕ) (hp : p.Prime) (hs : p≤18) : 18<p^(q.factorization p) := by
      by_contra! shallow
      obtain ⟨n,hN,div,hn,deficit⟩ := shallow_composite_deficit hp (q.factorization p) _ 18 1 N
        (Nat.ordCompl_pos p hq.ne') (Nat.coprime_ordCompl hp hq.ne') shallow
      rw [Nat.ordProj_mul_ordCompl_eq_self] at div
      exact safe n hN div p hp hs ⟨hn,by rw [carry_initial]; omega⟩
    have byWidth (p a : ℕ) (hp : p.Prime) (hs : p≤18) (tooLow : p^a≤18) : p^(a+1)∣q := by
      apply (hp.pow_dvd_iff_le_factorization hq.ne').mpr
      by_contra! low
      have hle := Nat.pow_le_pow_right hp.pos (show q.factorization p≤a by omega)
      have enough := wide p hp hs
      omega
    have byWeight (p : ℕ) (hp : p.Prime) (odd : p≠2) (hs : p≤18) :
        p^((18:ℕ).factorial.factorization p)∣q := by
      apply (hp.pow_dvd_iff_le_factorization hq.ne').mpr
      apply (odd_stride_necessary hp odd (q.factorization p) _ 18 N (Nat.ordCompl_pos p hq.ne')
        (Nat.coprime_ordCompl hp hq.ne') (fun n hN div => ?_)).2
      rw [Nat.ordProj_mul_ordCompl_eq_self] at div
      exact safe n hN div p hp hs
    have d2 : 2^5∣q := byWidth 2 4 (by decide) (by decide) (by decide)
    have d3 := byWeight 3 (by decide) (by decide) (by decide)
    have d5 := byWeight 5 (by decide) (by decide) (by decide)
    rw [Nat.factorization_factorial (by decide : Nat.Prime 3) (show Nat.log 3 18<6 by decide),
      show (∑ i ∈ Ico 1 6, (18:ℕ)/3^i)=8 by decide] at d3
    rw [Nat.factorization_factorial (by decide : Nat.Prime 5) (show Nat.log 5 18<6 by decide),
      show (∑ i ∈ Ico 1 6, (18:ℕ)/5^i)=3 by decide] at d5
    have d7 : 7^2∣q := byWidth 7 1 (by decide) (by decide) (by decide)
    have d11 : 11^2∣q := byWidth 11 1 (by decide) (by decide) (by decide)
    have d13 : 13^2∣q := byWidth 13 1 (by decide) (by decide) (by decide)
    have d17 : 17^2∣q := byWidth 17 1 (by decide) (by decide) (by decide)
    rw [show width18Stride=2^5*(3^8*(5^3*(7^2*(11^2*(13^2*17^2))))) by decide]
    repeat' first | assumption | apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
  · intro base
    exact ⟨0,fun n _ div p hp hs => width18_small_primes (base.trans div) hp hs⟩

/-- The least positive stride protecting all primes through eighteen is
width18Stride, and every other protecting stride is a multiple of it. -/
theorem width18_stride_iff (q : ℕ) (hq : 0<q) :
    (∀ n : ℕ, q∣n+1 → ∀ p : ℕ, p.Prime → p≤18 → ¬Fails p 18 n) ↔ width18Stride∣q :=
  ⟨fun h => (width18_eventual_stride_iff q hq).mp ⟨0,fun n _ => h n⟩,
   fun base _ div _ hp hs => width18_small_primes (base.trans div) hp hs⟩


/-- The classification in terms of the two factorial valuations directly. -/
theorem width18_valuation_criterion (q : ℕ) (hq : 0<q) :
    (∃ N : ℕ, ∀ n≥N, 18≤n → q∣n+1 → ∀ p : ℕ, p.Prime → p≤18 →
      (n.descFactorial 18).factorization p ≤ n.centralBinom.factorization p) ↔ width18Stride∣q := by
  rw [←width18_eventual_stride_iff q hq]
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,fun n hN div p hp hs bad => ?_⟩
    have pass := h n hN bad.1 div p hp hs
    exact (Nat.not_lt_of_ge pass) (by simpa using bad.2)
  · rintro ⟨N,h⟩
    refine ⟨N,fun n hN hn div p hp hs => ?_⟩
    by_contra! bad
    exact h n hN div p hp hs ⟨hn,by simpa using bad⟩



/-! ## Translating the progression -/

private theorem translated_lift_congr {p a b m M R : ℕ} (period : p^b ≡ 1 [MOD M])
    (target : m ≡ R/p^a [MOD M]) :
    p^a*(p^b*m)+R%p^a ≡ R [MOD p^a*M] := by
  have h : p^b*m ≡ R/p^a [MOD M] := by simpa only [one_mul] using period.mul target
  simpa only [Nat.div_add_mod] using (h.mul_left' (p^a)).add_right (R%p^a)

private theorem translated_sparse_supply {p : ℕ} (hp : p.Prime) (a b m r : ℕ)
    (hb : 0<b) (hr : r<p^a) : carry p 0 (p^a*(p^b*m)+r)=carry p 0 r+carry p 0 m := by
  obtain ⟨u,hu,block⟩ := carry_block_state hp a 0 r (by decide) hr
  rw [block,zero_gap hp u b m hu hb]

/-- If the low representative is one of the offsets, even an arbitrary
specified class modulo the coprime part M permits unbounded deficits. -/
theorem translated_shallow_deficit {p : ℕ} (hp : p.Prime) (a M R w L N : ℕ)
    (hM : 0<M) (cop : p.Coprime M) (hit : R%p^a<w) :
    ∃ n≥N, n ≡ R [MOD p^a*M] ∧ w≤n ∧
      n.centralBinom.factorization p+L≤(n.descFactorial w).factorization p := by
  let m := R/p^a+M
  have target : m ≡ R/p^a [MOD M] := by dsimp [m]; simp [Nat.ModEq]
  have hm : 0<m := Nat.add_pos_right _ hM
  let r := R%p^a
  have hr : r<p^a := Nat.mod_lt _ (pow_pos hp.pos _)
  let k := w+N+L+carry p 0 r+carry p 0 m+1
  let b := M.totient*k
  have large : k≤b := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hM)
  have hb : 0<b := by dsimp [k] at large; omega
  have per : p^b ≡ 1 [MOD M] := by
    dsimp [b]; rw [pow_mul]; simpa using (Nat.ModEq.pow_totient cop).pow k
  let n := p^a*(p^b*m)+r
  have nEq : n=p^(a+b)*m+r := by dsimp [n]; rw [pow_add,mul_assoc]
  have high : a+b<p^(a+b) := Nat.lt_pow_self hp.one_lt
  have size := Nat.le_mul_of_pos_right (p^(a+b)) hm
  have bigN : a+b≤n := by rw [nEq]; exact high.le.trans (size.trans (Nat.le_add_right _ _))
  change w+N+L+carry p 0 r+carry p 0 m+1≤b at large
  have nw : w≤n := by omega
  have d : p^(a+b)∣n.descFactorial w := by
    rw [Nat.descFactorial_eq_prod_range]
    apply dvd_trans _ (dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hit))
    change p^(a+b)∣n-r
    rw [nEq,Nat.add_sub_cancel]; exact dvd_mul_right _ _
  have demand := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr nw).ne').mp d
  have supply : carry p 0 n=carry p 0 r+carry p 0 m := translated_sparse_supply hp a b m r hb hr
  rw [carry_initial] at supply
  exact ⟨n,by omega,translated_lift_congr per target,nw,by omega⟩

/-- For an odd prime, checking the least residue modulo its prime-power part
is necessary and sufficient on any translated composite progression. -/
theorem odd_translation_iff {p : ℕ} (hp : p.Prime) (odd : p≠2) (a M R w : ℕ)
    (hM : 0<M) (cop : p.Coprime M) :
    (∃ N : ℕ, ∀ n≥N, n ≡ R [MOD p^a*M] → ¬Fails p w n) ↔
      let r := R%p^a
      w≤r ∧ (r.descFactorial w).factorization p≤r.centralBinom.factorization p := by
  let r := R%p^a
  have hr : r<p^a := Nat.mod_lt _ (pow_pos hp.pos _)
  constructor
  · rintro ⟨N,safe⟩
    have wide : w≤r := by
      by_contra! hit
      obtain ⟨n,hn,cong,size,deficit⟩ := translated_shallow_deficit hp a M R w 1 N hM cop hit
      exact safe n hn cong ⟨size,by rw [carry_initial]; omega⟩
    let j := R/p^a+M*N
    have hj : j ≡ R/p^a [MOD M] := by dsimp [j]; simp [Nat.ModEq]
    obtain ⟨m,hm,cong,free⟩ := odd_zero_carry_residue hp odd M hM cop j
    let b := M.totient
    have hb : 0<b := Nat.totient_pos.mpr hM
    let n := p^a*(p^b*m)+r
    have nw : w≤n := by dsimp [n]; omega
    have hN : N≤n := by
      have hNj : N≤j := (Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_left _ _)
      exact hNj.trans (hm.trans ((Nat.le_mul_of_pos_left m (pow_pos hp.pos b)).trans
        ((Nat.le_mul_of_pos_left (p^b*m) (pow_pos hp.pos a)).trans (Nat.le_add_right _ _))))
    have hmod : n ≡ R [MOD p^a*M] := translated_lift_congr (Nat.ModEq.pow_totient cop) (cong.trans hj)
    have supply : carry p 0 n=carry p 0 r := by
      rw [show carry p 0 n=carry p 0 r+carry p 0 m from translated_sparse_supply hp a b m r hb hr,free,add_zero]
    refine ⟨wide,?_⟩
    by_contra! fail
    apply safe n hN hmod
    refine ⟨nw,?_⟩
    change carry p 0 n < ((p^a*(p^b*m)+r).descFactorial w).factorization p
    rw [supply,window_low_eq hp a _ _ _ hr wide,carry_initial]
    exact fail
  · rintro ⟨wide,pass⟩
    refine ⟨0,fun n _ cong => ?_⟩
    have low : n%p^a=r := cong.of_dvd (dvd_mul_right _ _)
    exact (all_lifts_iff hp w a r hr).mpr ⟨wide,pass⟩ n low

/-- There exists an eventually protective translate of a positive modulus
for the seven small primes exactly when the modulus is a multiple of the
same optimal stride as for the residue -1. -/
theorem some_translation_iff (q : ℕ) (hq : 0<q) :
    (∃ R N : ℕ, ∀ n≥N, n ≡ R [MOD q] → ∀ p : ℕ, p.Prime → p≤18 → ¬Fails p 18 n) ↔
      width18Stride∣q := by
  constructor
  · rintro ⟨R,N,safe⟩
    have wide (p : ℕ) (hp : p.Prime) (hs : p≤18) : 18<p^(q.factorization p) := by
      by_contra! shallow
      have hit : R%p^(q.factorization p)<18 :=
        (Nat.mod_lt _ (pow_pos hp.pos _)).trans_le shallow
      obtain ⟨n,hN,cong,size,deficit⟩ := translated_shallow_deficit hp (q.factorization p) _ R 18 1 N
        (Nat.ordCompl_pos p hq.ne') (Nat.coprime_ordCompl hp hq.ne') hit
      rw [Nat.ordProj_mul_ordCompl_eq_self] at cong
      exact safe n hN cong p hp hs ⟨size,by rw [carry_initial]; omega⟩
    have weight (p : ℕ) (hp : p.Prime) (odd : p≠2) (hs : p≤18) :
        (18:ℕ).factorial.factorization p≤q.factorization p := by
      let a := q.factorization p
      let r := R%p^a
      have condition := (odd_translation_iff hp odd a _ R 18 (Nat.ordCompl_pos p hq.ne')
        (Nat.coprime_ordCompl hp hq.ne')).mp ⟨N,fun n hN c => safe n hN (by
            simpa only [a,Nat.ordProj_mul_ordCompl_eq_self] using c) p hp hs⟩
      have div : (18:ℕ).factorial∣r.descFactorial 18 := Nat.factorial_dvd_descFactorial r 18
      have val := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
        (Nat.descFactorial_pos.mpr condition.1).ne').mpr div p
      have upper := carry_bound hp a 0 r (by decide) (Nat.mod_lt _ (pow_pos hp.pos _))
      rw [carry_initial] at upper
      exact val.trans (condition.2.trans upper)
    have byWidth (p a : ℕ) (hp : p.Prime) (hs : p≤18) (low : p^a≤18) : p^(a+1)∣q := by
      apply (hp.pow_dvd_iff_le_factorization hq.ne').mpr
      by_contra! small
      have hle := Nat.pow_le_pow_right hp.pos (show q.factorization p≤a by omega)
      have hw := wide p hp hs
      omega
    have d2 : 2^5∣q := byWidth 2 4 (by decide) (by decide) (by decide)
    have d7 : 7^2∣q := byWidth 7 1 (by decide) (by decide) (by decide)
    have d11 : 11^2∣q := byWidth 11 1 (by decide) (by decide) (by decide)
    have d13 : 13^2∣q := byWidth 13 1 (by decide) (by decide) (by decide)
    have d17 : 17^2∣q := byWidth 17 1 (by decide) (by decide) (by decide)
    have d3 := ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization hq.ne').mpr
      (weight 3 (by decide) (by decide) (by decide))
    have d5 := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hq.ne').mpr
      (weight 5 (by decide) (by decide) (by decide))
    rw [Nat.factorization_factorial (by decide : Nat.Prime 3) (show Nat.log 3 18<6 by decide),
      show (∑ i ∈ Ico 1 6, (18:ℕ)/3^i)=8 by decide] at d3
    rw [Nat.factorization_factorial (by decide : Nat.Prime 5) (show Nat.log 5 18<6 by decide),
      show (∑ i ∈ Ico 1 6, (18:ℕ)/5^i)=3 by decide] at d5
    rw [show width18Stride=2^5*(3^8*(5^3*(7^2*(11^2*(13^2*17^2))))) by decide]
    repeat' first | assumption | apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
  · intro div
    refine ⟨q-1,0,fun n _ c p hp hs => ?_⟩
    have h : n+1 ≡ q [MOD q] := by simpa only [Nat.sub_add_cancel hq] using c.add_right 1
    exact width18_small_primes (div.trans (Nat.modEq_zero_iff_dvd.mp (h.trans (dvd_refl q).modEq_zero_nat))) hp hs

/-! ### Lifting a chosen binary digit to the full odd modulus -/

def oddWidthModulus : ℕ := 237490394266125
def binaryCore : ℕ := 3828825
private def fibreSize : ℕ := 62026965

private def modularPower (m x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%m
  | k+1,e =>
    let y := modularPower m x k (e/2)
    (y*y*x^(e%2))%m

private theorem modularPower_correct (m x k e : ℕ) (bound : e<2^k) :
    modularPower m x k e ≡ x^e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have h : e=0 := by simpa using bound
    subst e; simpa [modularPower] using Nat.mod_modEq 1 m
  | succ k ih =>
    have half : e/2<2^k := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa [pow_succ] using bound)
    have h := ih (e/2) half
    have eq : x^(e/2)*x^(e/2)*x^(e%2)=x^e := by
      rw [←pow_add,←pow_add]; congr 1; omega
    exact (Nat.mod_modEq _ m).trans (eq ▸ ((h.mul h).mul_right (x^(e%2))))

private theorem modularPower_cast (m x k e : ℕ) (bound : e<2^k) :
    ((modularPower m x k e:ℕ):ZMod m)=(x:ZMod m)^e := by
  rw [←Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
  exact modularPower_correct m x k e bound

private theorem core_order : orderOf ((2:ZMod oddWidthModulus)^120)=fibreSize := by
  let M := oddWidthModulus
  have base : (2:ZMod M)^120=(96149648670076:ℕ) := by
    calc (2:ZMod M)^120 = (modularPower M 2 7 120:ℕ) := by
           simpa only [Nat.cast_ofNat] using (modularPower_cast M 2 7 120 (by decide)).symm
         _ = _ := congrArg (fun z : ℕ => (z:ZMod M)) (by decide)
  change orderOf ((2:ZMod M)^120)=fibreSize
  rw [base]
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [←modularPower_cast M 96149648670076 26 fibreSize (by decide),
      show modularPower M 96149648670076 26 fibreSize=1 by decide,Nat.cast_one]
  · intro p hp dvd
    rw [show fibreSize=3^6*(5*(7*(11*(13*17)))) by decide] at dvd
    simp only [hp.dvd_mul] at dvd
    have mem : p∣3 ∨ p∣5 ∨ p∣7 ∨ p∣11 ∨ p∣13 ∨ p∣17 := dvd.imp_left hp.dvd_of_dvd_pow
    simp only [Nat.dvd_prime (by decide : Nat.Prime 3),Nat.dvd_prime (by decide : Nat.Prime 5),
      Nat.dvd_prime (by decide : Nat.Prime 7),Nat.dvd_prime (by decide : Nat.Prime 11),
      Nat.dvd_prime (by decide : Nat.Prime 13),Nat.dvd_prime (by decide : Nat.Prime 17),
      hp.ne_one,false_or] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [←modularPower_cast M 96149648670076 26 _ (by decide)] <;> decide

private theorem lift_fibre {D C R : ℕ} (hd : 0<D) (hc : 0<C) (f : Fin C → ℕ)
    (bound : ∀ i, f i<D*C) (low : ∀ i, f i ≡ R [MOD D]) (inj : Function.Injective f) :
    ∃ i, f i=R%(D*C) := by
  have recovers {u v : ℕ} (lo : u ≡ v [MOD D]) (hi : u/D=v/D) : u=v := by
    calc u = D*(u/D)+u%D := (Nat.div_add_mod _ _).symm
         _ = D*(v/D)+v%D := by rw [hi,show u%D=v%D from lo]
         _ = v := Nat.div_add_mod _ _
  let F (i : Fin C) : Fin C := ⟨f i/D,(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using bound i)⟩
  have fi : Function.Injective F := by
    intro i j eq
    exact inj (recovers ((low i).trans (low j).symm) (congrArg Fin.val eq))
  let z := R%(D*C)
  have hz : z<D*C := Nat.mod_lt _ (Nat.mul_pos hd hc)
  have target : z ≡ R [MOD D] := (Nat.mod_modEq R _).of_dvd (dvd_mul_right _ _)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective fi ⟨z/D,(Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using hz)⟩
  exact ⟨i,recovers ((low i).trans target.symm) (congrArg Fin.val hi)⟩

/-- One freely moved set bit realizes every lift from the core. Its exponent
can be increased by a multiple of 120 while keeping the other summands fixed. -/
private theorem lift_one_bit (v e R : ℕ) (cong : v+2^e ≡ R [MOD binaryCore]) :
    ∃ j : ℕ, v+2^(e+120*j) ≡ R [MOD oddWidthModulus] := by
  let M := oddWidthModulus
  let f (i : Fin fibreSize) := (v+2^(e+120*i.val))%M
  have modSize : binaryCore*fibreSize=M := by decide
  have period : 2^120 ≡ 1 [MOD binaryCore] := by decide
  have low (i : Fin fibreSize) : f i ≡ R [MOD binaryCore] := by
    have drop := (Nat.mod_modEq (v+2^(e+120*i.val)) M).of_dvd (show binaryCore∣M by decide)
    have step : 2^(e+120*i.val) ≡ 2^e [MOD binaryCore] := by
      rw [pow_add,pow_mul]; simpa using (period.pow i.val).mul_left (2^e)
    exact drop.trans ((step.add_left v).trans cong)
  have injective : Function.Injective f := by
    intro i j eq
    have digits : 2^(e+120*i.val) ≡ 2^(e+120*j.val) [MOD M] :=
      Nat.ModEq.add_left_cancel' v (show v+2^(e+120*i.val) ≡ v+2^(e+120*j.val) [MOD M] from eq)
    simp only [pow_add,pow_mul] at digits
    have cop : M.Coprime (2^e) := (show M.Coprime 2 by decide).pow_right e
    have t := Nat.ModEq.cancel_left_of_coprime cop digits
    have z := (ZMod.natCast_eq_natCast_iff _ _ M).mpr t
    simp only [Nat.cast_pow,Nat.cast_ofNat] at z
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x:=(2:ZMod M)^120) _ _ z
    · change i.val < orderOf ((2:ZMod M)^120); rw [core_order]; exact i.isLt
    · change j.val < orderOf ((2:ZMod M)^120); rw [core_order]; exact j.isLt
  obtain ⟨i,hi⟩ := lift_fibre (D:=binaryCore) (C:=fibreSize) (R:=R) (by decide) (by decide) f
    (fun i => by rw [modSize]; exact Nat.mod_lt _ (by decide : 0<M)) low injective
  rw [modSize] at hi
  exact ⟨i.val,hi⟩

private def verifyRows (f : ℕ → ℕ → Bool) (i : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => f i c && verifyRows f (i+1) cs

private def CheckedRange (f : ℕ → ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∃ c : ℕ, f i c=true

private theorem certifyRows (f : ℕ → ℕ → Bool) (a b : ℕ) (cs : List ℕ)
    (endpoints : a+cs.length=b) (check : verifyRows f a cs=true) : CheckedRange f a b := by
  induction cs generalizing a with
  | nil => intro i lo hi; simp at endpoints; omega
  | cons c cs ih =>
    change (f a c && verifyRows f (a+1) cs)=true at check
    rw [Bool.and_eq_true_iff] at check
    obtain ⟨first,tail⟩ := check
    intro i lo hi
    by_cases h : i=a
    · exact ⟨c,h ▸ first⟩
    · have next : (a+1)+cs.length=b := by simp only [List.length_cons] at endpoints; omega
      exact ih (a+1) next tail i (by omega) hi

private theorem joinChecked {f : ℕ → ℕ → Bool} {a b c : ℕ}
    (left : CheckedRange f a b) (right : CheckedRange f b c) : CheckedRange f a c := by
  intro i lo hi
  by_cases h : i<b
  · exact left i lo h
  · exact right i (by omega) hi

private def seedExp (c : ℕ) : ℕ := 12*(c%10)
private def seedTail (c : ℕ) : ℕ :=
  2^(1+12*(c/10%10)) + 2^(2+12*(c/100%10)) +
  2^(3+12*(c/1000%10)) + 2^(6+12*(c/10000%10))

/-- A decimal digit selects one of ten 12-bit shifts for each of five bits.
Each row in the following certificate is checked by reduction. -/
private def seedRecord (i c : ℕ) : Bool :=
  decide ((seedTail c+2^(seedExp c))%binaryCore=79+4095*i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem seedRecord_table : CheckedRange seedRecord 0 935 :=
  joinChecked (b:=467)
  (joinChecked (b:=233)
  (joinChecked (b:=116)
  (joinChecked (b:=58)
  (joinChecked (b:=29)
  (certifyRows seedRecord 0 29
      [0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,10600,1110,10610,10611,66000,66001,66010,66011,66100,66101,66110,66111,77320,77321,7030,7031] (by decide) (by decide))
  (certifyRows seedRecord 29 58
      [21700,10400,21710,10410,10411,76120,76121,62030,62031,26300,26301,26310,26311,9000,9001,9010,9011,9100,94020,9110,98230,98231,2000,2001,2010,2011,55000,55001,55010] (by decide) (by decide)))
  (joinChecked (b:=87)
  (certifyRows seedRecord 58 87
      [55011,55100,55101,55110,55111,1500,10000,1510,10010,10011,10100,10101,10110,10111,11000,11001,11010,11011,11100,11101,11110,11111,27320,12400,89330,12410,12411,70300,70301] (by decide) (by decide))
  (certifyRows seedRecord 87 116
      [70310,70311,26120,26121,17030,17031,71300,71301,71310,71311,9500,34020,9510,96030,96031,44020,44021,96130,96131,57000,57001,57010,57011,5000,5001,5010,5011,5100,12000] (by decide) (by decide))))
  (joinChecked (b:=174)
  (joinChecked (b:=145)
  (certifyRows seedRecord 116 145
      [5110,12010,12011,60000,60001,60010,60011,60100,60101,60110,60111,61000,61001,61010,61011,61100,70020,61110,94030,94031,72300,72301,72310,72311,20300,20301,20310,20311,71120] (by decide) (by decide))
  (certifyRows seedRecord 145 174
      [71121,67030,67031,21300,54220,21310,74030,74031,84020,84021,46030,46031,99020,99021,46130,46131,7000,7001,7010,7011,7100,30020,7110,90430,90431,62000,62001,62010,62011] (by decide) (by decide)))
  (joinChecked (b:=203)
  (certifyRows seedRecord 174 203
      [15000,15001,15010,15011,15100,15101,15110,15111,81300,98200,81310,98210,98211,20020,20021,44030,44031,22300,22301,22310,22311,13300,13301,13310,13311,21120,78200,87330,78210] (by decide) (by decide))
  (certifyRows seedRecord 203 233
      [78211,4220,4221,24030,24031,39020,39021,91030,91031,49020,49021,91130,91131,89300,76400,89310,76410,76411,80020,80021,70130,70131,17000,17001,17010,17011,65000,65001,65010,65011] (by decide) (by decide)))))
  (joinChecked (b:=350)
  (joinChecked (b:=291)
  (joinChecked (b:=262)
  (certifyRows seedRecord 233 262
      [65100,96000,65110,96010,96011,96100,96101,96110,96111,13020,13021,99030,99031,77300,77301,77310,77311,63300,76000,63310,76010,76011,76100,76101,76110,76111,59220,59221,31030] (by decide) (by decide))
  (certifyRows seedRecord 262 291
      [31031,89020,89021,41030,41031,89120,94000,41130,94010,94011,94100,94101,94110,94111,35020,35021,20130,20131,67000,67001,67010,67011,67100,74000,67110,74010,74011,46000,46001] (by decide) (by decide)))
  (joinChecked (b:=320)
  (certifyRows seedRecord 291 320
      [46010,46011,46100,46101,46110,46111,63020,63021,49030,49031,27300,90400,27310,90410,90411,26000,26001,26010,26011,26100,26101,26110,26111,9220,9221,81030,81031,23320,34000] (by decide) (by decide))
  (certifyRows seedRecord 320 350
      [81130,34010,34011,44000,44001,44010,44011,44100,44101,44110,44111,85020,85021,13130,13131,87300,90000,87310,90010,90011,24000,24001,24010,24011,91000,91001,91010,91011,91100,91101] (by decide) (by decide))))
  (joinChecked (b:=408)
  (joinChecked (b:=379)
  (certifyRows seedRecord 350 379
      [91110,91111,27120,70000,89130,70010,70011,70100,70101,70110,70111,71000,71001,71010,71011,71100,71101,71110,71111,9720,54200,45130,54210,54211,84000,84001,84010,84011,99000] (by decide) (by decide))
  (certifyRows seedRecord 379 408
      [99001,99010,99011,99100,99101,99110,99111,87120,30000,63130,30010,30011,40000,40001,40010,40011,31000,31001,31010,31011,41000,41001,41010,41011,41100,72000,41110,72010,72011] (by decide) (by decide)))
  (joinChecked (b:=437)
  (certifyRows seedRecord 408 437
      [20000,20001,20010,20011,20100,20101,20110,20111,21000,21001,21010,21011,21100,78020,21110,10230,10231,4200,4201,4210,4211,39000,39001,39010,39011,49000,49001,49010,49011] (by decide) (by decide))
  (certifyRows seedRecord 437 467
      [49100,32000,49110,32010,32011,80000,80001,80010,80011,95000,95001,95010,95011,81000,81001,81010,81011,81100,16200,81110,16210,16211,22000,22001,22010,22011,13000,13001,13010,13011] (by decide) (by decide))))))
  (joinChecked (b:=701)
  (joinChecked (b:=584)
  (joinChecked (b:=525)
  (joinChecked (b:=496)
  (certifyRows seedRecord 467 496
      [13100,13101,13110,13111,21500,52240,21510,12230,12231,28020,28021,60230,60231,59200,59201,59210,59211,89000,89001,89010,89011,89100,52200,89110,52210,52211,82000,82001,82010] (by decide) (by decide))
  (certifyRows seedRecord 496 525
      [82011,35000,35001,35010,35011,45000,45001,45010,45011,45100,96220,45110,78030,78031,66200,66201,66210,66211,77000,77001,77010,77011,63000,63001,63010,63011,63100,76220,63110] (by decide) (by decide)))
  (joinChecked (b:=554)
  (certifyRows seedRecord 525 554
      [10450,10451,2240,2241,62230,62231,73020,73021,15230,15231,9200,9201,9210,9211,23300,94220,23310,38030,38031,2200,2201,2210,2211,37000,37001,37010,37011,85000,85001] (by decide) (by decide))
  (certifyRows seedRecord 554 584
      [85010,85011,85100,10200,85110,10210,10211,56120,56121,28030,28031,11200,11201,11210,11211,27000,27001,27010,27011,27100,98600,27110,98610,98611,26220,26221,70350,70351,57240,57241] (by decide) (by decide))))
  (joinChecked (b:=642)
  (joinChecked (b:=613)
  (certifyRows seedRecord 584 613
      [17230,17231,23020,23021,65230,65231,9700,98400,9710,98410,98411,54120,54121,88030,88031,57200,57201,57210,57211,87000,87001,87010,87011,87100,12200,87110,12210,12211,60200] (by decide) (by decide))
  (certifyRows seedRecord 613 642
      [60201,60210,60211,6120,6121,73030,73031,61200,61201,61210,61211,27500,98000,27510,98010,98011,98100,98101,98110,98111,71220,71221,20350,20351,7240,7241,67230,67231,23520] (by decide) (by decide)))
  (joinChecked (b:=671)
  (certifyRows seedRecord 642 671
      [78000,5330,78010,78011,78100,78101,78110,78111,4120,4121,33030,33031,7200,7201,7210,7211,87500,50020,87510,30070,30071,62200,62201,62210,62211,15200,15201,15210,15211] (by decide) (by decide))
  (certifyRows seedRecord 671 701
      [51120,51121,23030,23031,1300,38000,1310,38010,38011,48000,48001,48010,48011,48100,48101,48110,48111,21220,21221,13350,13351,9340,76060,7330,90230,90231,28000,28001,28010,28011] (by decide) (by decide)))))
  (joinChecked (b:=818)
  (joinChecked (b:=759)
  (joinChecked (b:=730)
  (certifyRows seedRecord 701 730
      [28100,28101,28110,28111,59120,59121,83030,83031,9300,52020,9310,70230,70231,20,21,80070,80071,17200,17201,17210,17211,65200,65201,65210,65211,1120,96200,23530,96210] (by decide) (by decide))
  (certifyRows seedRecord 730 759
      [96211,88000,88001,88010,88011,93000,93001,93010,93011,93100,93101,93110,93111,21720,76200,63350,76210,76211,26060,26061,50130,50131,73000,73001,73010,73011,73100,73101,73110] (by decide) (by decide)))
  (joinChecked (b:=788)
  (certifyRows seedRecord 759 788
      [73111,9120,94200,65330,94210,94211,2020,2021,16130,16131,55020,55021,35070,35071,67200,67201,67210,67211,5300,56000,5310,56010,56011,56100,56101,56110,56111,33000,33001] (by decide) (by decide))
  (certifyRows seedRecord 788 818
      [33010,33011,43000,43001,43010,43011,43100,12420,43110,52030,52031,26200,26201,26210,26211,71060,71061,130,131,23000,23001,23010,23011,23100,54000,23110,54010,54011,54100,54101] (by decide) (by decide))))
  (joinChecked (b:=876)
  (joinChecked (b:=847)
  (certifyRows seedRecord 818 847
      [54110,54111,57020,57021,66130,66131,5020,5021,85070,85071,7300,90200,7310,90210,90211,6000,6001,6010,6011,6100,6101,6110,6111,83000,83001,83010,83011,83100,70200] (by decide) (by decide))
  (certifyRows seedRecord 847 876
      [83110,70210,70211,72320,72321,2030,2031,71200,71201,71210,71211,21060,21061,55130,55131,23500,16400,23510,16410,16411,4000,4001,4010,4011,4100,4101,4110,4111,7020] (by decide) (by decide)))
  (joinChecked (b:=905)
  (certifyRows seedRecord 876 905
      [7021,11130,11131,7120,50000,87170,50010,50011,50100,50101,50110,50111,51000,51001,51010,51011,51100,51101,51110,51111,65300,16000,65310,16010,16011,16100,16101,16110,16111] (by decide) (by decide))
  (certifyRows seedRecord 905 935
      [22320,22321,57030,57031,21200,21201,21210,21211,21560,78220,5130,12030,12031,76300,76301,76310,76311,59000,59001,59010,59011,59100,59101,59110,59111,89320,52000,61130,52010,52011] (by decide) (by decide))))))

private theorem binary_single (j : ℕ) : carry 2 0 (2^j)=1 := by
  have h := carry_shift Nat.prime_two j 1
  simpa [one_carry Nat.prime_two,extraCarry] using h

/-- Every high-block residue congruent to 79 modulo 4095 has a positive
representative with at most five ones, even at the full odd modulus. -/
private theorem seed79 (X : ℕ) (hX : X ≡ 79 [MOD 4095]) :
    ∃ y : ℕ, 0<y ∧ y ≡ X [MOD oddWidthModulus] ∧ carry 2 0 y≤5 := by
  let v := X%binaryCore
  have hv : v<4095*935 := Nat.mod_lt _ (by decide : 0<binaryCore)
  let i : Fin 935 := ⟨v/4095,(Nat.div_lt_iff_lt_mul (by decide : 0<4095)).mpr (by omega)⟩
  obtain ⟨c,cert⟩ := seedRecord_table i.val (Nat.zero_le _) i.isLt
  have residue : v%4095=79 :=
    ((Nat.mod_modEq X binaryCore).of_dvd (by decide : 4095∣binaryCore)).trans hX
  have h := of_decide_eq_true cert
  change (seedTail c+2^(seedExp c))%binaryCore=79+4095*(v/4095) at h
  have parts := Nat.mod_add_div v 4095
  rw [residue] at parts
  rw [parts] at h
  obtain ⟨j,cong⟩ := lift_one_bit (seedTail c) (seedExp c) X h
  refine ⟨_,Nat.add_pos_right _ (pow_pos (by decide) _),cong,?_⟩
  have addBit (n e : ℕ) : carry 2 0 (n+2^e)≤carry 2 0 n+1 := by
    simpa only [binary_single] using binary_subadditive n (2^e)
  let A := 2^(1+12*(c/10%10))
  let B := 2^(2+12*(c/100%10))
  let C := 2^(3+12*(c/1000%10))
  let D := 2^(6+12*(c/10000%10))
  have vA : carry 2 0 A=1 := binary_single _
  have vB : carry 2 0 (A+B)≤carry 2 0 A+1 := addBit A _
  have vC : carry 2 0 (A+B+C)≤carry 2 0 (A+B)+1 := addBit (A+B) _
  have vD : carry 2 0 (A+B+C+D)≤carry 2 0 (A+B+C)+1 := addBit (A+B+C) _
  have vE := addBit (A+B+C+D) (seedExp c+120*j)
  change carry 2 0 (A+B+C+D+2^(seedExp c+120*j))≤5
  omega

/-- The number of ones among the k low binary digits. -/
def bitWeight : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => n%2 + bitWeight k (n/2)

private theorem bitWeight_correct (k n : ℕ) (hn : n<2^k) : bitWeight k n=carry 2 0 n := by
  induction k generalizing n with
  | zero =>
    have z : n=0 := by simpa using hn
    simp [z,bitWeight]
  | succ k ih =>
    have high : n/2<2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn)
    have h := carry_digit Nat.prime_two 0 (n/2) (n%2) (by decide) (Nat.mod_lt _ (by decide))
    rw [Nat.add_comm (2*(n/2)) (n%2),Nat.mod_add_div] at h
    have parity : n%2=0 ∨ n%2=1 := by omega
    rw [bitWeight,ih _ high]
    rcases parity with hd|hd <;> simp only [hd] at h ⊢
    · simpa only [mul_zero,add_zero,show ¬2≤0 by decide,if_false,zero_add] using h.symm
    · simpa only [mul_one,add_zero,le_refl,if_true,binary_state 1] using h.symm

private def tailResidue (x j : ℕ) : ℕ := (x+4095-(79*2^j)%4095)%4095
private def foldedWeight (x : ℕ) : ℕ := if x=0 then 12 else bitWeight 12 x

private def rotationRecord (x j : ℕ) : Bool :=
  decide (j<12 ∧ 5+bitWeight 12 (tailResidue x j) ≤ max 10 (foldedWeight x))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem rotationRecord_table : CheckedRange rotationRecord 0 4095 :=
  joinChecked (b:=2047)
  (joinChecked (b:=1023)
  (joinChecked (b:=511)
  (joinChecked (b:=255)
  (joinChecked (b:=127)
  (joinChecked (b:=63)
  (joinChecked (b:=31)
  (certifyRows rotationRecord 0 31
      [0,3,4,4,5,4,5,5,6,3,5,5,6,5,6,7,7,4,4,4,6,4,6,7,7,3,6,7,7,7,8] (by decide) (by decide))
  (certifyRows rotationRecord 31 63
      [1,8,4,5,5,5,5,5,5,7,5,5,5,7,5,8,7,8,4,4,4,7,4,8,7,8,3,8,7,9,2,2] (by decide) (by decide)))
  (joinChecked (b:=95)
  (certifyRows rotationRecord 63 95
      [2,9,2,5,5,6,2,6,6,6,5,6,6,6,2,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 95 127
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))))
  (joinChecked (b:=191)
  (joinChecked (b:=159)
  (certifyRows rotationRecord 127 159
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 159 191
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide)))
  (joinChecked (b:=223)
  (certifyRows rotationRecord 191 223
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 223 255
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide)))))
  (joinChecked (b:=383)
  (joinChecked (b:=319)
  (joinChecked (b:=287)
  (certifyRows rotationRecord 255 287
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 287 319
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1] (by decide) (by decide)))
  (joinChecked (b:=351)
  (certifyRows rotationRecord 319 351
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 351 383
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))))
  (joinChecked (b:=447)
  (joinChecked (b:=415)
  (certifyRows rotationRecord 383 415
      [0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 415 447
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1] (by decide) (by decide)))
  (joinChecked (b:=479)
  (certifyRows rotationRecord 447 479
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 479 511
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1] (by decide) (by decide))))))
  (joinChecked (b:=767)
  (joinChecked (b:=639)
  (joinChecked (b:=575)
  (joinChecked (b:=543)
  (certifyRows rotationRecord 511 543
      [0,0,0,1,0,1,2,1,0,1,2,1,5,2,2,1,0,0,0,0,0,0,0,1,0,0,0,5,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 543 575
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,1,0,1,4,1,0,1,4,1,5,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=607)
  (certifyRows rotationRecord 575 607
      [0,1,1,1,1,1,2,1,1,1,2,1,2,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 607 639
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))))
  (joinChecked (b:=703)
  (joinChecked (b:=671)
  (certifyRows rotationRecord 639 671
      [0,0,0,0,0,0,0,1,0,0,0,2,0,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 671 703
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1] (by decide) (by decide)))
  (joinChecked (b:=735)
  (certifyRows rotationRecord 703 735
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 735 767
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1] (by decide) (by decide)))))
  (joinChecked (b:=895)
  (joinChecked (b:=831)
  (joinChecked (b:=799)
  (certifyRows rotationRecord 767 799
      [0,0,0,1,0,1,2,1,0,1,3,1,3,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 799 831
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,3,1,0,0,0,1,0,1,4,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=863)
  (certifyRows rotationRecord 831 863
      [0,1,1,1,1,1,2,1,1,1,2,1,2,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 863 895
      [0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=959)
  (joinChecked (b:=927)
  (certifyRows rotationRecord 895 927
      [0,0,0,1,0,2,2,1,0,2,2,2,3,2,2,1,0,0,0,0,0,0,0,2,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 927 959
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,1,0,1,7,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=991)
  (certifyRows rotationRecord 959 991
      [0,1,1,1,1,1,2,1,1,1,2,1,3,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 991 1023
      [0,0,0,1,0,1,2,1,0,1,3,1,5,2,2,1,0,0,0,1,0,2,4,1,0,3,3,3,3,2,2,1] (by decide) (by decide)))))))
  (joinChecked (b:=1535)
  (joinChecked (b:=1279)
  (joinChecked (b:=1151)
  (joinChecked (b:=1087)
  (joinChecked (b:=1055)
  (certifyRows rotationRecord 1023 1055
      [0,1,2,1,3,2,2,1,5,2,3,3,3,2,2,1,0,0,0,3,0,2,5,6,0,3,3,3,3,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1055 1087
      [0,1,1,1,1,1,5,1,1,1,3,1,5,2,5,1,0,1,4,1,5,6,5,1,6,3,3,3,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=1119)
  (certifyRows rotationRecord 1087 1119
      [1,1,2,1,2,2,2,1,2,2,2,2,6,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 1119 1151
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))))
  (joinChecked (b:=1215)
  (joinChecked (b:=1183)
  (certifyRows rotationRecord 1151 1183
      [0,0,0,0,0,0,0,2,0,0,0,3,0,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 1183 1215
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1] (by decide) (by decide)))
  (joinChecked (b:=1247)
  (certifyRows rotationRecord 1215 1247
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 1247 1279
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,5,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1] (by decide) (by decide)))))
  (joinChecked (b:=1407)
  (joinChecked (b:=1343)
  (joinChecked (b:=1311)
  (certifyRows rotationRecord 1279 1311
      [0,0,0,1,0,1,3,1,0,1,3,1,3,2,3,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,3,1] (by decide) (by decide))
  (certifyRows rotationRecord 1311 1343
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,4,1,0,0,0,1,0,1,4,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=1375)
  (certifyRows rotationRecord 1343 1375
      [0,1,1,1,1,1,2,1,1,1,2,1,2,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 1375 1407
      [0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=1471)
  (joinChecked (b:=1439)
  (certifyRows rotationRecord 1407 1439
      [0,0,0,1,0,2,2,1,0,2,2,2,3,2,2,1,0,0,0,0,0,0,0,2,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1439 1471
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,1,0,1,4,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=1503)
  (certifyRows rotationRecord 1471 1503
      [0,1,1,1,1,1,2,1,1,1,2,1,6,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1503 1535
      [0,0,0,1,0,1,2,1,0,1,5,1,5,2,2,1,0,0,0,1,0,2,4,1,0,3,3,3,3,2,2,1] (by decide) (by decide))))))
  (joinChecked (b:=1791)
  (joinChecked (b:=1663)
  (joinChecked (b:=1599)
  (joinChecked (b:=1567)
  (certifyRows rotationRecord 1535 1567
      [0,1,2,1,4,2,2,1,4,2,3,3,4,2,2,1,0,0,0,4,0,2,4,4,0,3,3,3,4,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1567 1599
      [0,1,1,1,1,1,4,1,1,1,4,1,5,2,5,1,0,1,4,1,4,4,4,1,4,3,3,3,4,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=1631)
  (certifyRows rotationRecord 1599 1631
      [1,1,2,1,2,2,2,1,2,2,2,2,6,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 1631 1663
      [0,0,0,0,0,0,0,1,0,0,0,5,0,2,2,1,0,0,0,0,0,0,0,4,0,0,0,3,0,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=1727)
  (joinChecked (b:=1695)
  (certifyRows rotationRecord 1663 1695
      [0,0,0,2,0,2,2,2,0,2,3,3,3,2,2,2,0,0,0,0,0,0,0,3,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1695 1727
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,3,1,0,0,0,1,0,1,4,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=1759)
  (certifyRows rotationRecord 1727 1759
      [0,1,1,1,1,1,2,1,1,1,3,1,3,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1759 1791
      [0,0,0,1,0,1,5,1,0,1,3,1,5,2,5,1,0,0,0,1,0,4,4,1,0,3,3,3,3,2,2,1] (by decide) (by decide)))))
  (joinChecked (b:=1919)
  (joinChecked (b:=1855)
  (joinChecked (b:=1823)
  (certifyRows rotationRecord 1791 1823
      [0,1,3,1,3,2,3,1,4,3,3,3,3,2,3,1,0,0,0,3,0,3,4,4,0,3,3,3,3,2,3,1] (by decide) (by decide))
  (certifyRows rotationRecord 1823 1855
      [0,1,1,1,1,1,4,1,1,1,3,1,8,3,8,1,0,1,4,1,4,4,4,1,4,3,3,3,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=1887)
  (certifyRows rotationRecord 1855 1887
      [1,1,2,1,2,2,2,1,2,2,2,2,6,2,2,1,0,0,0,0,0,0,0,2,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1887 1919
      [0,0,0,1,0,2,2,1,0,2,5,8,8,2,2,1,0,0,0,4,0,2,4,4,0,3,3,3,3,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=1983)
  (joinChecked (b:=1951)
  (certifyRows rotationRecord 1919 1951
      [0,2,2,2,3,2,2,2,7,2,3,3,3,2,2,2,0,0,0,3,0,2,4,4,0,3,3,3,3,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 1951 1983
      [0,1,1,1,1,1,7,1,1,1,3,1,7,2,7,1,0,1,4,1,4,4,4,1,7,3,3,3,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2015)
  (certifyRows rotationRecord 1983 2015
      [1,1,2,1,6,2,2,1,6,2,3,3,6,2,2,1,0,0,0,4,0,2,6,6,0,3,3,3,6,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2015 2047
      [0,1,5,1,5,2,5,1,5,3,5,5,5,2,5,1,0,4,4,4,4,4,4,4,4,3,3,3,3,2,2,1] (by decide) (by decide))))))))
  (joinChecked (b:=3071)
  (joinChecked (b:=2559)
  (joinChecked (b:=2303)
  (joinChecked (b:=2175)
  (joinChecked (b:=2111)
  (joinChecked (b:=2079)
  (certifyRows rotationRecord 2047 2079
      [0,2,3,3,4,2,4,4,6,3,3,3,6,2,6,6,0,3,4,4,4,4,4,4,6,3,3,3,6,2,6,1] (by decide) (by decide))
  (certifyRows rotationRecord 2079 2111
      [1,1,4,1,5,4,5,1,6,3,5,6,6,7,6,1,7,4,4,4,4,4,4,4,7,3,3,3,7,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2143)
  (certifyRows rotationRecord 2111 2143
      [2,2,2,2,6,2,2,2,6,2,6,6,6,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] (by decide) (by decide))
  (certifyRows rotationRecord 2143 2175
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2] (by decide) (by decide))))
  (joinChecked (b:=2239)
  (joinChecked (b:=2207)
  (certifyRows rotationRecord 2175 2207
      [0,0,0,0,0,0,0,3,0,0,0,3,0,2,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 2207 2239
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,2,1] (by decide) (by decide)))
  (joinChecked (b:=2271)
  (certifyRows rotationRecord 2239 2271
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 2271 2303
      [0,0,0,0,0,0,0,1,0,0,0,1,0,1,6,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,3,1] (by decide) (by decide)))))
  (joinChecked (b:=2431)
  (joinChecked (b:=2367)
  (joinChecked (b:=2335)
  (certifyRows rotationRecord 2303 2335
      [0,0,0,1,0,1,4,1,0,1,3,1,4,3,4,1,0,0,0,0,0,0,0,1,0,0,0,3,0,3,4,1] (by decide) (by decide))
  (certifyRows rotationRecord 2335 2367
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,8,1,0,0,0,1,0,1,4,1,0,1,3,1,4,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2399)
  (certifyRows rotationRecord 2367 2399
      [0,1,1,1,1,1,2,1,1,1,2,1,2,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 2399 2431
      [0,0,0,0,0,0,0,1,0,0,0,1,0,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=2495)
  (joinChecked (b:=2463)
  (certifyRows rotationRecord 2431 2463
      [0,0,0,1,0,2,2,1,0,2,2,2,7,2,2,1,0,0,0,0,0,0,0,2,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2463 2495
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,2,1,0,0,0,1,0,1,4,1,0,1,3,1,7,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2527)
  (certifyRows rotationRecord 2495 2527
      [0,1,1,1,1,1,2,1,1,1,2,1,6,2,2,1,0,0,0,0,0,0,0,1,0,0,0,6,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2527 2559
      [0,0,0,1,0,1,2,1,0,1,5,1,5,2,2,1,0,0,0,1,0,2,4,1,0,3,3,3,4,2,2,1] (by decide) (by decide))))))
  (joinChecked (b:=2815)
  (joinChecked (b:=2687)
  (joinChecked (b:=2623)
  (joinChecked (b:=2591)
  (certifyRows rotationRecord 2559 2591
      [0,1,2,1,4,2,2,1,5,2,4,4,5,2,2,1,0,0,0,4,0,2,4,4,0,3,4,4,5,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2591 2623
      [0,1,1,1,1,1,5,1,1,1,5,1,5,2,5,1,0,1,4,1,4,4,4,1,5,3,4,4,5,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2655)
  (certifyRows rotationRecord 2623 2655
      [1,1,2,1,2,2,2,1,2,2,2,2,5,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 2655 2687
      [0,0,0,0,0,0,0,1,0,0,0,5,0,2,2,1,0,0,0,0,0,0,0,4,0,0,0,3,0,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=2751)
  (joinChecked (b:=2719)
  (certifyRows rotationRecord 2687 2719
      [0,0,0,2,0,2,2,2,0,2,3,3,3,2,2,2,0,0,0,0,0,0,0,3,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2719 2751
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,3,1,0,0,0,1,0,1,5,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2783)
  (certifyRows rotationRecord 2751 2783
      [0,1,1,1,1,1,2,1,1,1,3,1,3,2,2,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2783 2815
      [0,0,0,1,0,1,5,1,0,1,3,1,5,2,5,1,0,0,0,1,0,4,4,1,0,3,3,3,3,2,2,1] (by decide) (by decide)))))
  (joinChecked (b:=2943)
  (joinChecked (b:=2879)
  (joinChecked (b:=2847)
  (certifyRows rotationRecord 2815 2847
      [0,1,3,1,3,2,3,1,5,3,3,3,3,2,3,1,0,0,0,3,0,3,4,4,0,3,3,3,3,2,3,1] (by decide) (by decide))
  (certifyRows rotationRecord 2847 2879
      [0,1,1,1,1,1,5,1,1,1,3,1,5,3,5,1,0,1,4,1,4,4,4,1,8,3,3,3,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=2911)
  (certifyRows rotationRecord 2879 2911
      [1,1,2,1,2,2,2,1,2,2,2,2,8,2,2,1,0,0,0,0,0,0,0,2,0,0,0,3,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2911 2943
      [0,0,0,1,0,2,2,1,0,2,5,5,5,2,2,1,0,0,0,4,0,2,4,4,0,3,3,3,3,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=3007)
  (joinChecked (b:=2975)
  (certifyRows rotationRecord 2943 2975
      [0,2,2,2,3,2,2,2,7,2,3,3,3,2,2,2,0,0,0,3,0,2,7,7,0,3,3,3,3,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 2975 3007
      [0,1,1,1,1,1,5,1,1,1,3,1,7,2,7,1,0,1,4,1,7,4,7,1,7,3,3,3,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3039)
  (certifyRows rotationRecord 3007 3039
      [1,1,2,1,6,2,2,1,6,2,3,3,6,2,2,1,0,0,0,6,0,2,6,6,0,3,3,3,6,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 3039 3071
      [0,1,5,1,5,2,5,1,5,3,5,5,5,2,5,1,0,4,4,4,4,4,4,4,5,3,3,3,3,2,2,1] (by decide) (by decide)))))))
  (joinChecked (b:=3583)
  (joinChecked (b:=3327)
  (joinChecked (b:=3199)
  (joinChecked (b:=3135)
  (joinChecked (b:=3103)
  (certifyRows rotationRecord 3071 3103
      [0,2,3,3,5,2,5,5,5,3,3,3,5,2,5,5,0,3,4,4,5,4,5,5,6,3,3,3,6,2,6,1] (by decide) (by decide))
  (certifyRows rotationRecord 3103 3135
      [1,1,5,1,5,5,5,1,5,3,5,5,5,5,5,1,10,4,4,4,5,4,5,5,10,3,3,3,10,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3167)
  (certifyRows rotationRecord 3135 3167
      [2,2,2,2,5,2,2,2,6,2,5,5,6,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] (by decide) (by decide))
  (certifyRows rotationRecord 3167 3199
      [0,0,0,0,0,0,0,5,0,0,0,5,0,2,5,5,0,0,0,0,0,0,0,5,0,0,0,3,0,2,2,2] (by decide) (by decide))))
  (joinChecked (b:=3263)
  (joinChecked (b:=3231)
  (certifyRows rotationRecord 3199 3231
      [0,0,0,3,0,2,3,3,0,3,3,3,3,2,3,3,0,0,0,0,0,0,0,7,0,0,0,3,0,2,3,1] (by decide) (by decide))
  (certifyRows rotationRecord 3231 3263
      [0,0,0,1,0,1,1,1,0,1,1,1,1,1,10,1,0,0,0,1,0,1,10,1,0,1,3,1,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3295)
  (certifyRows rotationRecord 3263 3295
      [0,1,1,1,1,1,6,1,1,1,3,1,6,2,6,1,0,0,0,0,0,0,0,1,0,0,0,3,0,2,6,1] (by decide) (by decide))
  (certifyRows rotationRecord 3295 3327
      [0,0,0,1,0,1,5,1,0,1,5,1,5,5,5,1,0,0,0,1,0,4,4,1,0,3,3,3,3,2,3,1] (by decide) (by decide)))))
  (joinChecked (b:=3455)
  (joinChecked (b:=3391)
  (joinChecked (b:=3359)
  (certifyRows rotationRecord 3327 3359
      [0,1,3,1,4,3,4,1,4,3,3,3,4,3,4,1,0,0,0,4,0,4,4,4,0,3,3,3,4,3,4,1] (by decide) (by decide))
  (certifyRows rotationRecord 3359 3391
      [0,1,1,1,1,1,4,1,1,1,4,1,10,4,8,1,0,1,4,1,4,4,4,1,4,3,3,3,4,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3423)
  (certifyRows rotationRecord 3391 3423
      [1,1,2,1,2,2,2,1,2,2,2,2,6,2,2,1,0,0,0,0,0,0,0,2,0,0,0,4,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 3423 3455
      [0,0,0,1,0,2,2,1,0,2,5,5,10,2,2,1,0,0,0,4,0,2,4,4,0,3,3,3,3,2,2,1] (by decide) (by decide))))
  (joinChecked (b:=3519)
  (joinChecked (b:=3487)
  (certifyRows rotationRecord 3455 3487
      [0,2,2,2,4,2,2,2,7,2,3,3,7,2,2,2,0,0,0,4,0,2,4,4,0,3,3,3,7,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 3487 3519
      [0,1,1,1,1,1,7,1,1,1,10,1,7,2,10,1,0,1,4,1,4,4,4,1,10,3,3,3,10,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3551)
  (certifyRows rotationRecord 3519 3551
      [1,1,2,1,6,2,2,1,6,2,6,6,6,2,2,1,0,0,0,4,0,2,6,6,0,3,6,6,6,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 3551 3583
      [0,1,5,1,5,2,5,1,5,5,5,5,5,2,5,1,0,4,4,4,4,4,4,4,4,3,3,3,4,2,2,1] (by decide) (by decide))))))
  (joinChecked (b:=3839)
  (joinChecked (b:=3711)
  (joinChecked (b:=3647)
  (joinChecked (b:=3615)
  (certifyRows rotationRecord 3583 3615
      [0,2,4,4,4,2,4,4,5,3,4,4,5,2,5,5,0,4,4,4,4,4,4,4,9,3,4,4,9,2,9,1] (by decide) (by decide))
  (certifyRows rotationRecord 3615 3647
      [1,1,4,1,5,4,5,1,5,4,5,5,5,5,5,1,9,4,4,4,4,4,4,4,9,3,4,4,9,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3679)
  (certifyRows rotationRecord 3647 3679
      [2,2,2,2,5,2,2,2,6,2,5,5,6,2,2,2,0,0,0,0,0,0,0,9,0,0,0,9,0,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 3679 3711
      [0,0,0,5,0,2,5,5,0,5,5,5,5,2,5,5,0,0,0,4,0,4,4,4,0,3,3,3,3,2,2,2] (by decide) (by decide))))
  (joinChecked (b:=3775)
  (joinChecked (b:=3743)
  (certifyRows rotationRecord 3711 3743
      [0,2,3,3,3,2,3,3,7,3,3,3,3,2,3,3,0,0,0,3,0,3,9,7,0,3,3,3,3,2,3,1] (by decide) (by decide))
  (certifyRows rotationRecord 3743 3775
      [0,1,1,1,1,1,5,1,1,1,3,1,9,3,9,1,0,1,4,1,9,4,9,1,9,3,3,3,3,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3807)
  (certifyRows rotationRecord 3775 3807
      [1,1,3,1,6,2,6,1,6,3,3,3,6,2,6,1,0,0,0,6,0,9,6,9,0,3,3,3,9,2,9,1] (by decide) (by decide))
  (certifyRows rotationRecord 3807 3839
      [0,1,5,1,5,5,5,1,5,3,5,5,5,5,5,1,0,4,4,4,4,4,4,4,4,3,3,3,3,2,3,1] (by decide) (by decide)))))
  (joinChecked (b:=3967)
  (joinChecked (b:=3903)
  (joinChecked (b:=3871)
  (certifyRows rotationRecord 3839 3871
      [0,3,3,3,4,3,4,4,8,3,3,3,8,3,8,8,0,3,4,4,4,4,4,4,8,3,3,3,8,3,8,1] (by decide) (by decide))
  (certifyRows rotationRecord 3871 3903
      [1,1,4,1,5,4,5,1,8,3,5,5,8,5,8,1,8,4,4,4,4,4,4,4,8,3,3,3,8,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=3935)
  (certifyRows rotationRecord 3903 3935
      [2,2,2,2,6,2,2,2,8,2,6,8,8,2,2,2,0,0,0,4,0,2,8,8,0,3,8,8,8,2,2,1] (by decide) (by decide))
  (certifyRows rotationRecord 3935 3967
      [0,2,5,5,5,2,5,5,8,5,5,5,8,2,8,8,0,4,4,4,4,4,4,4,8,3,3,3,3,2,2,2] (by decide) (by decide))))
  (joinChecked (b:=4031)
  (joinChecked (b:=3999)
  (certifyRows rotationRecord 3967 3999
      [0,2,3,3,7,2,7,7,7,3,3,3,7,2,7,7,0,3,4,4,7,4,7,7,7,3,3,3,7,2,7,1] (by decide) (by decide))
  (certifyRows rotationRecord 3999 4031
      [1,1,5,1,7,5,7,1,7,3,7,7,7,7,7,1,7,4,4,4,7,4,7,7,7,3,3,3,7,2,2,1] (by decide) (by decide)))
  (joinChecked (b:=4063)
  (certifyRows rotationRecord 4031 4063
      [1,2,6,6,6,2,6,6,6,3,6,6,6,2,6,6,0,4,6,6,6,6,6,6,6,3,6,6,6,2,6,1] (by decide) (by decide))
  (certifyRows rotationRecord 4063 4095
      [0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,4,4,4,4,4,4,4,4,3,3,3,3,2,2,1] (by decide) (by decide))))))))

private theorem oddModulus_period : 2^(120*fibreSize) ≡ 1 [MOD oddWidthModulus] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,←core_order,pow_orderOf_eq_one]

/-- The five-bit construction and its rotations bound the minimum weight of
every high-block residue. Above ten ones the 12-bit fold gives the exact test. -/
theorem binary_translated_upper (X : ℕ) :
    ∃ h : ℕ, 0<h ∧ h ≡ X [MOD oddWidthModulus] ∧
      carry 2 0 h ≤ max 10 (foldedWeight (X%4095)) := by
  let x : Fin 4095 := ⟨X%4095,Nat.mod_lt _ (by decide)⟩
  obtain ⟨j',cert⟩ := rotationRecord_table x.val (Nat.zero_le _) x.isLt
  have cert' : j'<12 ∧ 5+bitWeight 12 (tailResidue x.val j')≤max 10 (foldedWeight x.val) := of_decide_eq_true cert
  let j : Fin 12 := ⟨j',cert'.1⟩
  have hs := cert'.2
  let u := tailResidue x.val j.val
  have hu : u<4095 := Nat.mod_lt _ (by decide)
  let M := oddWidthModulus
  let P := 120*fibreSize
  have jP : j.val≤P := (Nat.le_of_lt j.isLt).trans (by decide : 12≤P)
  let N := X+M-u
  have uM : u≤M := hu.le.trans (by decide : 4095≤M)
  have nPlus : N+u=X+M := by dsimp [N]; omega
  let Y := 2^(P-j.val)*N
  have total : 2^j.val*Y+u ≡ X [MOD M] := by
    have id : 2^j.val*Y=2^P*N := by
      dsimp [Y]; rw [←mul_assoc,←pow_add,Nat.add_sub_of_le jP]
    rw [id]
    have t : 2^P*N+u ≡ N+u [MOD M] := by simpa only [one_mul] using (oddModulus_period.mul_right N).add_right u
    rw [nPlus] at t
    exact t.trans (by simp [Nat.ModEq])
  have lowU : u+(79*2^j.val)%4095 ≡ X [MOD 4095] := by
    let a := (79*2^j.val)%4095
    have ha : a<4095 := Nat.mod_lt _ (by decide)
    have hz : x.val+4095-a+a=x.val+4095 := by omega
    have h := (Nat.mod_modEq (x.val+4095-a) 4095).add_right a
    rw [hz] at h
    exact h.trans (by dsimp [x]; simp [Nat.ModEq])
  have right : 2^j.val*79+u ≡ X [MOD 4095] := by
    have h := ((Nat.mod_modEq (79*2^j.val) 4095).add_left u).symm.trans lowU
    simpa only [mul_comm 79 _,Nat.add_comm u _] using h
  have product := Nat.ModEq.add_right_cancel' u ((total.of_dvd (by decide : 4095∣M)).trans right.symm)
  have cop := (show Nat.Coprime 4095 2 by decide).pow_right j.val
  obtain ⟨y,hy,cong,weight⟩ := seed79 Y (Nat.ModEq.cancel_left_of_coprime cop product)
  refine ⟨2^j.val*y+u,Nat.add_pos_left (Nat.mul_pos (pow_pos (by decide) _) hy) _,((cong.mul_left _).add_right _).trans total,?_⟩
  have sum := binary_subadditive (2^j.val*y) u
  rw [carry_shift Nat.prime_two,←bitWeight_correct 12 u (by omega)] at sum
  change 5+bitWeight 12 u≤max 10 (foldedWeight (X%4095)) at hs
  omega

private theorem multiple_mersenne_weight (k : ℕ) (hk : 0<k) (n : ℕ)
    (hn : 0<n) (dv : 2^k-1∣n) : k ≤ carry 2 0 n := by
  let P := 2^k
  have one : 1<P := one_lt_pow' (by decide) hk.ne'
  change P-1∣n at dv
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ge := Nat.le_of_dvd hn dv
    by_cases edge : n=P-1
    · exact (edge ▸ (carry_ones Nat.prime_two k 0 (by decide)).ge)
    let m := n/P
    let r := n%P
    have hr : r<P := Nat.mod_lt _ (by omega)
    have hm : 0<m := Nat.div_pos (by omega) (by omega)
    have parts : P*m+r=n := Nat.div_add_mod n P
    have lt : m+r<n := by have := Nat.mul_lt_mul_of_pos_right one hm; omega
    have per : 1 ≡ P [MOD P-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
    have h : m+r ≡ P*m+r [MOD P-1] := by simpa only [one_mul] using (per.mul_right m).add_right r
    rw [parts] at h
    have div := Nat.modEq_zero_iff_dvd.mp (h.trans dv.modEq_zero_nat)
    have res := (ih (m+r) lt (Nat.add_pos_left hm _) div).trans (binary_subadditive m r)
    have weight := binary_block k m r hr
    change carry 2 0 (P*m+r)=_ at weight
    rw [parts] at weight
    rwa [weight]

private theorem folded_lower (n : ℕ) (hn : 0<n) : foldedWeight (n%4095) ≤ carry 2 0 n := by
  by_cases h : n%4095=0
  · rw [h]; exact multiple_mersenne_weight 12 (by decide) n hn (Nat.dvd_of_mod_eq_zero h)
  · simp only [foldedWeight,if_neg h]
    rw [bitWeight_correct 12 _ (by have := Nat.mod_lt n (by decide : 0<4095); omega)]
    exact mersenne_fold 12 (by decide) n

/-- A bounded, executable form of Legendre's factorial valuation. -/
def quotientSum (p : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => n/p + quotientSum p k (n/p)

private theorem quotientSum_correct {p : ℕ} (hp : p.Prime) (k n : ℕ) (hn : n<p^k) :
    quotientSum p k n=n.factorial.factorization p := by
  induction k generalizing n with
  | zero =>
    have z : n=0 := by simpa using hn
    simp [z,quotientSum]
  | succ k ih =>
    have h := factorial_block hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    rw [Nat.div_add_mod] at h
    rw [quotientSum,ih _ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hn)),h,add_comm]

def lowDemand (p k w n : ℕ) : ℕ := quotientSum p k n - quotientSum p k (n-w)
def lowSupplyDigits (p k n : ℕ) : ℕ := quotientSum p (k+1) (2*n) - 2*quotientSum p k n

private theorem lowDemand_correct {p : ℕ} (hp : p.Prime) (k w n : ℕ) (hn : n<p^k) (hw : w≤n) :
    lowDemand p k w n=(n.descFactorial w).factorization p := by
  have h := congrArg (fun x : ℕ => x.factorization p) (Nat.factorial_mul_descFactorial hw)
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.mpr hw).ne',
    Finsupp.coe_add,Pi.add_apply] at h
  rw [lowDemand,quotientSum_correct hp _ _ hn,quotientSum_correct hp _ _ ((Nat.sub_le _ _).trans_lt hn)]
  omega

private theorem lowSupplyDigits_correct {p : ℕ} (hp : p.Prime) (k n : ℕ) (hn : n<p^k) :
    lowSupplyDigits p k n=carry p 0 n := by
  have high : 2*n<p^(k+1) := by
    rw [pow_succ']; exact (Nat.mul_lt_mul_of_pos_left hn (by decide : 0<2)).trans_le
      (Nat.mul_le_mul_right _ hp.two_le)
  have v := carry_factorial p 0 n (by decide)
  rw [add_zero] at v
  rw [lowSupplyDigits,quotientSum_correct hp _ _ high,quotientSum_correct hp _ _ hn]
  omega

def localAccept (p a w r : ℕ) : Bool :=
  decide (w≤r ∧ lowDemand p a w r ≤ lowSupplyDigits p a r)

private theorem localAccept_iff {p : ℕ} (hp : p.Prime) (a w r : ℕ) (hr : r<p^a) :
    localAccept p a w r=true ↔ w≤r ∧ (r.descFactorial w).factorization p≤r.centralBinom.factorization p := by
  simp only [localAccept,decide_eq_true_eq]
  constructor <;> rintro ⟨hw,test⟩ <;> refine ⟨hw,?_⟩
  · rwa [lowDemand_correct hp a w r hr hw,lowSupplyDigits_correct hp a r hr,carry_initial] at test
  · rwa [lowDemand_correct hp a w r hr hw,lowSupplyDigits_correct hp a r hr,carry_initial]

private theorem high_gap (s : ℕ) (hw : 18≤s) (hs : s<32) :
    carry 2 0 s+10<(s.descFactorial 18).factorization 2 := by
  have h : ∀ i : Fin 32, 18 ≤ i.val → bitWeight 5 i.val+10 < lowDemand 2 5 18 i.val := by decide
  rw [←bitWeight_correct 5 s hs,←lowDemand_correct Nat.prime_two 5 18 s hs hw]
  exact h ⟨s,hs⟩ hw

private theorem congr_quotient (d M n R : ℕ) (hd : 0<d) (cong : n ≡ R [MOD d*M]) :
    n/d ≡ R/d [MOD M] := by
  have low : n%d=R%d := cong.of_dvd (dvd_mul_right _ _)
  have h : d*(n/d)+R%d ≡ d*(R/d)+R%d [MOD d*M] := by
    calc d*(n/d)+R%d = n := by rw [←low,Nat.div_add_mod]
         _ ≡ R [MOD d*M] := cong
         _ = d*(R/d)+R%d := (Nat.div_add_mod _ _).symm
  exact Nat.ModEq.mul_left_cancel' hd.ne' (Nat.ModEq.add_right_cancel' _ h)

/-- At the optimal stride the high binary block need only be reduced modulo
4095. Its zero residue has minimum positive weight twelve. -/
theorem binary_at_optimal_stride (R : ℕ) :
    (∃ N : ℕ, ∀ n≥N, n ≡ R [MOD width18Stride] → ¬Fails 2 18 n) ↔
      let s := R%32
      18≤s ∧ (s.descFactorial 18).factorization 2≤carry 2 0 s+foldedWeight ((R/32)%4095) := by
  let s := R%32
  have hs : s<2^5 := Nat.mod_lt R (by decide : 0<32)
  have modulus : 2^5*oddWidthModulus=width18Stride := by decide
  constructor
  · rintro ⟨N,safe⟩
    have wide : 18≤s := by
      by_contra! hit
      obtain ⟨n,hN,cong,hn,deficit⟩ := translated_shallow_deficit Nat.prime_two 5 oddWidthModulus R 18 1 N
        (by decide) (by decide) hit
      rw [modulus] at cong
      exact safe n hN cong ⟨hn,by rw [carry_initial]; omega⟩
    obtain ⟨h,pos,hcong,weight⟩ := binary_translated_upper (R/32)
    let b := (120*fibreSize)*(N+1)
    have period : 2^b ≡ 1 [MOD oddWidthModulus] := by
      dsimp [b]; rw [pow_mul]; simpa only [one_pow] using oddModulus_period.pow (N+1)
    let n := 2^5*(2^b*h)+s
    have congr : n ≡ R [MOD width18Stride] := by
      rw [←modulus]; exact translated_lift_congr period hcong
    have nw : 18≤n := wide.trans (Nat.le_add_left _ _)
    have large : N≤n := by
      have h1 : N+1≤b := Nat.le_mul_of_pos_left _ (by decide : 0<120*fibreSize)
      have h2 : b<2^b := Nat.lt_pow_self (by decide)
      have h3 := (Nat.le_mul_of_pos_right (2^b) pos).trans
        ((Nat.le_mul_of_pos_left (2^b*h) (by decide : 0<2^5)).trans (Nat.le_add_right _ s))
      exact (by omega : N≤2^b).trans h3
    have test : (s.descFactorial 18).factorization 2≤carry 2 0 s+carry 2 0 h := by
      by_contra! bad
      apply safe n large congr
      refine ⟨nw,?_⟩
      change carry 2 0 (2^5*(2^b*h)+s) < ((2^5*(2^b*h)+s).descFactorial 18).factorization 2
      rw [binary_block _ _ _ hs,carry_shift Nat.prime_two,window_low_eq Nat.prime_two _ _ _ _ hs wide]
      omega
    have gap := high_gap s wide hs
    exact ⟨wide,by change (s.descFactorial 18).factorization 2 ≤ carry 2 0 s+foldedWeight ((R/32)%4095); omega⟩
  · rintro ⟨wide,test⟩
    refine ⟨32,fun n hn congr fail => ?_⟩
    rw [←modulus] at congr
    have low : n%32=s := congr.of_dvd (dvd_mul_right _ _)
    have part : 32*(n/32)+s=n := by rw [←low,Nat.div_add_mod]
    have high : (n/32)%4095=(R/32)%4095 := (congr_quotient 32 _ n R (by decide) congr).of_dvd (by decide : 4095∣oddWidthModulus)
    have pos := Nat.div_pos hn (by decide : 0<32)
    have folded := folded_lower (n/32) pos
    rw [high] at folded
    have supply := binary_block 5 (n/32) s hs
    change carry 2 0 (32*(n/32)+s)=_ at supply
    rw [part] at supply
    have demand := window_mod Nat.prime_two 5 n s 18 hs wide low
    have bad := fail.2
    change (s.descFactorial 18).factorization 2 ≤ carry 2 0 s+foldedWeight ((R/32)%4095) at test
    omega

/-! ### Counting the jointly protected residue classes -/

private def enumerateRows (f : ℕ → Bool) (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if f start then start::enumerateRows f (start+1) k else enumerateRows f (start+1) k

private theorem mem_enumerate (f : ℕ → Bool) (start k x : ℕ) :
    x∈enumerateRows f start k ↔ start≤x ∧ x<start+k ∧ f x=true := by
  induction k generalizing start with
  | zero => simp [enumerateRows]; omega
  | succ k ih =>
    rw [enumerateRows]
    split_ifs with keep
    · rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨lo,hi,ok⟩)
        · exact ⟨le_rfl,by omega,keep⟩
        · exact ⟨by omega,by omega,ok⟩
      · rintro ⟨lo,hi,ok⟩
        by_cases h : x=start
        · exact Or.inl h
        · exact Or.inr ⟨by omega,by omega,ok⟩
    · rw [ih]
      constructor
      · rintro ⟨lo,hi,ok⟩; exact ⟨by omega,by omega,ok⟩
      · rintro ⟨lo,hi,ok⟩
        have ne : x≠start := fun eq => keep (eq ▸ ok)
        exact ⟨by omega,by omega,ok⟩

private theorem enum_append (f : ℕ → Bool) (s n m : ℕ) :
    enumerateRows f s (n+m)=enumerateRows f s n ++ enumerateRows f (s+n) m := by
  induction n generalizing s with
  | zero => simp [enumerateRows]
  | succ n ih =>
    simp only [Nat.succ_add,enumerateRows]
    split_ifs <;> rw [ih] <;> simp [Nat.add_comm,Nat.add_left_comm]

private theorem joinTables (f : ℕ → Bool) (s n m : ℕ) (A B : List ℕ)
    (hA : enumerateRows f s n=A) (hB : enumerateRows f (s+n) m=B) :
    enumerateRows f s (n+m)=A++B := by rw [enum_append,hA,hB]

private def rows3 : List ℕ :=
  [3290,3293,3317,3320,3371,3374,3398,3401,3533,3536,3560,3563,3614,3617,3641,3644,4019,4022,4046,4049,4100,4103,4127,4130,4262,4265,4289,4292,4343,4346,4370,4373,5477,5480,5504,5507,5558,5561,5585,5588,5720,5723,5747,5750,5801,5804,5828,5831,6206,6209,6233,6236,6287,6290,6314,6317,6449,6452,6476,6479,6530,6533,6557,6560]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem rows3_exact : enumerateRows (localAccept 3 8 18) 0 6561=rows3 :=
  (joinTables (localAccept 3 8 18) 0 3280 3281 _ _
    (joinTables (localAccept 3 8 18) 0 1640 1640 _ _
    (joinTables (localAccept 3 8 18) 0 820 820 _ _
    (joinTables (localAccept 3 8 18) 0 410 410 _ _
    (joinTables (localAccept 3 8 18) 0 205 205 _ _
    (joinTables (localAccept 3 8 18) 0 102 103 _ _
    (joinTables (localAccept 3 8 18) 0 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 0 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 51 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 102 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 102 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 153 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 205 102 103 _ _
    (joinTables (localAccept 3 8 18) 205 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 205 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 256 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 307 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 307 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 358 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 410 205 205 _ _
    (joinTables (localAccept 3 8 18) 410 102 103 _ _
    (joinTables (localAccept 3 8 18) 410 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 410 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 461 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 512 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 512 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 563 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 615 102 103 _ _
    (joinTables (localAccept 3 8 18) 615 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 615 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 666 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 717 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 717 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 768 52 = [] by decide)))))
    (joinTables (localAccept 3 8 18) 820 410 410 _ _
    (joinTables (localAccept 3 8 18) 820 205 205 _ _
    (joinTables (localAccept 3 8 18) 820 102 103 _ _
    (joinTables (localAccept 3 8 18) 820 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 820 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 871 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 922 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 922 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 973 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 1025 102 103 _ _
    (joinTables (localAccept 3 8 18) 1025 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 1025 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1076 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 1127 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 1127 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1178 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 1230 205 205 _ _
    (joinTables (localAccept 3 8 18) 1230 102 103 _ _
    (joinTables (localAccept 3 8 18) 1230 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 1230 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1281 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 1332 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 1332 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1383 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 1435 102 103 _ _
    (joinTables (localAccept 3 8 18) 1435 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 1435 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1486 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 1537 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 1537 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1588 52 = [] by decide))))))
    (joinTables (localAccept 3 8 18) 1640 820 820 _ _
    (joinTables (localAccept 3 8 18) 1640 410 410 _ _
    (joinTables (localAccept 3 8 18) 1640 205 205 _ _
    (joinTables (localAccept 3 8 18) 1640 102 103 _ _
    (joinTables (localAccept 3 8 18) 1640 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 1640 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1691 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 1742 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 1742 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1793 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 1845 102 103 _ _
    (joinTables (localAccept 3 8 18) 1845 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 1845 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1896 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 1947 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 1947 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 1998 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 2050 205 205 _ _
    (joinTables (localAccept 3 8 18) 2050 102 103 _ _
    (joinTables (localAccept 3 8 18) 2050 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 2050 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2101 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 2152 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 2152 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2203 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 2255 102 103 _ _
    (joinTables (localAccept 3 8 18) 2255 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 2255 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2306 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 2357 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 2357 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2408 52 = [] by decide)))))
    (joinTables (localAccept 3 8 18) 2460 410 410 _ _
    (joinTables (localAccept 3 8 18) 2460 205 205 _ _
    (joinTables (localAccept 3 8 18) 2460 102 103 _ _
    (joinTables (localAccept 3 8 18) 2460 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 2460 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2511 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 2562 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 2562 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2613 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 2665 102 103 _ _
    (joinTables (localAccept 3 8 18) 2665 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 2665 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2716 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 2767 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 2767 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2818 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 2870 205 205 _ _
    (joinTables (localAccept 3 8 18) 2870 102 103 _ _
    (joinTables (localAccept 3 8 18) 2870 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 2870 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 2921 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 2972 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 2972 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 3023 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 3075 102 103 _ _
    (joinTables (localAccept 3 8 18) 3075 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 3075 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 3126 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 3177 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 3177 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 3228 52 = [] by decide)))))))
    (joinTables (localAccept 3 8 18) 3280 1640 1641 _ _
    (joinTables (localAccept 3 8 18) 3280 820 820 _ _
    (joinTables (localAccept 3 8 18) 3280 410 410 _ _
    (joinTables (localAccept 3 8 18) 3280 205 205 _ _
    (joinTables (localAccept 3 8 18) 3280 102 103 _ _
    (joinTables (localAccept 3 8 18) 3280 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 3280 51 = [3290,3293,3317,3320] by decide)
    (show enumerateRows (localAccept 3 8 18) 3331 51 = [3371,3374] by decide))
    (joinTables (localAccept 3 8 18) 3382 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 3382 51 = [3398,3401] by decide)
    (show enumerateRows (localAccept 3 8 18) 3433 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 3485 102 103 _ _
    (joinTables (localAccept 3 8 18) 3485 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 3485 51 = [3533] by decide)
    (show enumerateRows (localAccept 3 8 18) 3536 51 = [3536,3560,3563] by decide))
    (joinTables (localAccept 3 8 18) 3587 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 3587 51 = [3614,3617] by decide)
    (show enumerateRows (localAccept 3 8 18) 3638 52 = [3641,3644] by decide))))
    (joinTables (localAccept 3 8 18) 3690 205 205 _ _
    (joinTables (localAccept 3 8 18) 3690 102 103 _ _
    (joinTables (localAccept 3 8 18) 3690 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 3690 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 3741 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 3792 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 3792 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 3843 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 3895 102 103 _ _
    (joinTables (localAccept 3 8 18) 3895 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 3895 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 3946 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 3997 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 3997 51 = [4019,4022,4046] by decide)
    (show enumerateRows (localAccept 3 8 18) 4048 52 = [4049] by decide)))))
    (joinTables (localAccept 3 8 18) 4100 410 410 _ _
    (joinTables (localAccept 3 8 18) 4100 205 205 _ _
    (joinTables (localAccept 3 8 18) 4100 102 103 _ _
    (joinTables (localAccept 3 8 18) 4100 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 4100 51 = [4100,4103,4127,4130] by decide)
    (show enumerateRows (localAccept 3 8 18) 4151 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 4202 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 4202 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4253 52 = [4262,4265,4289,4292] by decide)))
    (joinTables (localAccept 3 8 18) 4305 102 103 _ _
    (joinTables (localAccept 3 8 18) 4305 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 4305 51 = [4343,4346] by decide)
    (show enumerateRows (localAccept 3 8 18) 4356 51 = [4370,4373] by decide))
    (joinTables (localAccept 3 8 18) 4407 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 4407 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4458 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 4510 205 205 _ _
    (joinTables (localAccept 3 8 18) 4510 102 103 _ _
    (joinTables (localAccept 3 8 18) 4510 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 4510 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4561 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 4612 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 4612 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4663 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 4715 102 103 _ _
    (joinTables (localAccept 3 8 18) 4715 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 4715 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4766 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 4817 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 4817 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4868 52 = [] by decide))))))
    (joinTables (localAccept 3 8 18) 4920 820 821 _ _
    (joinTables (localAccept 3 8 18) 4920 410 410 _ _
    (joinTables (localAccept 3 8 18) 4920 205 205 _ _
    (joinTables (localAccept 3 8 18) 4920 102 103 _ _
    (joinTables (localAccept 3 8 18) 4920 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 4920 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 4971 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 5022 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 5022 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5073 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 5125 102 103 _ _
    (joinTables (localAccept 3 8 18) 5125 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 5125 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5176 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 5227 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 5227 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5278 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 5330 205 205 _ _
    (joinTables (localAccept 3 8 18) 5330 102 103 _ _
    (joinTables (localAccept 3 8 18) 5330 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 5330 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5381 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 5432 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 5432 51 = [5477,5480] by decide)
    (show enumerateRows (localAccept 3 8 18) 5483 52 = [5504,5507] by decide)))
    (joinTables (localAccept 3 8 18) 5535 102 103 _ _
    (joinTables (localAccept 3 8 18) 5535 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 5535 51 = [5558,5561,5585] by decide)
    (show enumerateRows (localAccept 3 8 18) 5586 51 = [5588] by decide))
    (joinTables (localAccept 3 8 18) 5637 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 5637 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5688 52 = [5720,5723] by decide)))))
    (joinTables (localAccept 3 8 18) 5740 410 411 _ _
    (joinTables (localAccept 3 8 18) 5740 205 205 _ _
    (joinTables (localAccept 3 8 18) 5740 102 103 _ _
    (joinTables (localAccept 3 8 18) 5740 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 5740 51 = [5747,5750] by decide)
    (show enumerateRows (localAccept 3 8 18) 5791 51 = [5801,5804,5828,5831] by decide))
    (joinTables (localAccept 3 8 18) 5842 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 5842 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5893 52 = [] by decide)))
    (joinTables (localAccept 3 8 18) 5945 102 103 _ _
    (joinTables (localAccept 3 8 18) 5945 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 5945 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 5996 51 = [] by decide))
    (joinTables (localAccept 3 8 18) 6047 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 6047 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 6098 52 = [] by decide))))
    (joinTables (localAccept 3 8 18) 6150 205 206 _ _
    (joinTables (localAccept 3 8 18) 6150 102 103 _ _
    (joinTables (localAccept 3 8 18) 6150 51 51 _ _
    (show enumerateRows (localAccept 3 8 18) 6150 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 6201 51 = [6206,6209,6233,6236] by decide))
    (joinTables (localAccept 3 8 18) 6252 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 6252 51 = [6287,6290] by decide)
    (show enumerateRows (localAccept 3 8 18) 6303 52 = [6314,6317] by decide)))
    (joinTables (localAccept 3 8 18) 6355 103 103 _ _
    (joinTables (localAccept 3 8 18) 6355 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 6355 51 = [] by decide)
    (show enumerateRows (localAccept 3 8 18) 6406 52 = [6449,6452] by decide))
    (joinTables (localAccept 3 8 18) 6458 51 52 _ _
    (show enumerateRows (localAccept 3 8 18) 6458 51 = [6476,6479] by decide)
    (show enumerateRows (localAccept 3 8 18) 6509 52 = [6530,6533,6557,6560] by decide))))))))

private def rows5 : List ℕ :=
  [68,69,73,74,93,94,98,99,118,119,123,124]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem rows5_exact : enumerateRows (localAccept 5 3 18) 0 125=rows5 :=
  (joinTables (localAccept 5 3 18) 0 62 63 _ _
    (show enumerateRows (localAccept 5 3 18) 0 62 = [] by decide)
    (show enumerateRows (localAccept 5 3 18) 62 63 = [68,69,73,74,93,94,98,99,118,119,123,124] by decide))

private def rows7 : List ℕ :=
  [25,26,27,32,33,34,39,40,41,46,47,48]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem rows7_exact : enumerateRows (localAccept 7 2 18) 0 49=rows7 :=
  (show enumerateRows (localAccept 7 2 18) 0 49 = [25,26,27,32,33,34,39,40,41,46,47,48] by decide)

private def rows11 : List ℕ :=
  [18,19,20,21,29,30,31,32,40,41,42,43,51,52,53,54,61,62,63,64,65,72,73,74,75,76,83,84,85,86,87,94,95,96,97,98,105,106,107,108,109,116,117,118,119,120]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem rows11_exact : enumerateRows (localAccept 11 2 18) 0 121=rows11 :=
  (joinTables (localAccept 11 2 18) 0 60 61 _ _
    (show enumerateRows (localAccept 11 2 18) 0 60 = [18,19,20,21,29,30,31,32,40,41,42,43,51,52,53,54] by decide)
    (show enumerateRows (localAccept 11 2 18) 60 61 = [61,62,63,64,65,72,73,74,75,76,83,84,85,86,87,94,95,96,97,98,105,106,107,108,109,116,117,118,119,120] by decide))

private def rows13 : List ℕ :=
  [20,21,22,23,24,25,33,34,35,36,37,38,46,47,48,49,50,51,59,60,61,62,63,64,72,73,74,75,76,77,85,86,87,88,89,90,96,97,98,99,100,101,102,103,109,110,111,112,113,114,115,116,122,123,124,125,126,127,128,129,135,136,137,138,139,140,141,142,148,149,150,151,152,153,154,155,161,162,163,164,165,166,167,168]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem rows13_exact : enumerateRows (localAccept 13 2 18) 0 169=rows13 :=
  (joinTables (localAccept 13 2 18) 0 84 85 _ _
    (show enumerateRows (localAccept 13 2 18) 0 84 = [20,21,22,23,24,25,33,34,35,36,37,38,46,47,48,49,50,51,59,60,61,62,63,64,72,73,74,75,76,77] by decide)
    (show enumerateRows (localAccept 13 2 18) 84 85 = [85,86,87,88,89,90,96,97,98,99,100,101,102,103,109,110,111,112,113,114,115,116,122,123,124,125,126,127,128,129,135,136,137,138,139,140,141,142,148,149,150,151,152,153,154,155,161,162,163,164,165,166,167,168] by decide))

private def rows17 : List ℕ :=
  [26,27,28,29,30,31,32,33,43,44,45,46,47,48,49,50,60,61,62,63,64,65,66,67,77,78,79,80,81,82,83,84,94,95,96,97,98,99,100,101,111,112,113,114,115,116,117,118,128,129,130,131,132,133,134,135,145,146,147,148,149,150,151,152,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem rows17_exact : enumerateRows (localAccept 17 2 18) 0 289=rows17 :=
  (joinTables (localAccept 17 2 18) 0 144 145 _ _
    (joinTables (localAccept 17 2 18) 0 72 72 _ _
    (show enumerateRows (localAccept 17 2 18) 0 72 = [26,27,28,29,30,31,32,33,43,44,45,46,47,48,49,50,60,61,62,63,64,65,66,67] by decide)
    (show enumerateRows (localAccept 17 2 18) 72 72 = [77,78,79,80,81,82,83,84,94,95,96,97,98,99,100,101,111,112,113,114,115,116,117,118,128,129,130,131,132,133,134,135] by decide))
    (joinTables (localAccept 17 2 18) 144 72 73 _ _
    (show enumerateRows (localAccept 17 2 18) 144 72 = [145,146,147,148,149,150,151,152,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,205,206,207,208,209,210,211,212,213,214,215] by decide)
    (show enumerateRows (localAccept 17 2 18) 216 73 = [216,217,218,219,220,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] by decide)))

private def highRows : List ℕ :=
  [0,2047,3071,3583,3839,3967,4031,4063,4079,4087,4091,4093,4094]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem highRows_exact : enumerateRows (fun x => decide (11≤foldedWeight x)) 0 4095=highRows :=
  (joinTables (fun x => decide (11≤foldedWeight x)) 0 2047 2048 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 0 1023 1024 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 0 511 512 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 0 255 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 0 127 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 0 63 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 0 63 = [0] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 63 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 127 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 127 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 191 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 255 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 255 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 255 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 319 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 383 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 383 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 447 64 = [] by decide))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 511 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 511 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 511 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 511 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 575 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 639 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 639 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 703 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 767 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 767 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 767 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 831 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 895 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 895 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 959 64 = [] by decide)))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1023 512 512 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1023 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1023 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1023 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1023 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1087 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1151 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1151 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1215 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1279 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1279 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1279 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1343 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1407 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1407 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1471 64 = [] by decide))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1535 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1535 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1535 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1535 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1599 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1663 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1663 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1727 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1791 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 1791 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1791 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1855 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 1919 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1919 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 1983 64 = [] by decide))))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2047 1024 1024 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2047 512 512 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2047 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2047 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2047 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2047 64 = [2047] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2111 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2175 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2175 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2239 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2303 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2303 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2303 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2367 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2431 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2431 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2495 64 = [] by decide))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2559 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2559 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2559 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2559 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2623 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2687 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2687 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2751 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2815 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 2815 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2815 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2879 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 2943 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 2943 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3007 64 = [] by decide)))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3071 512 512 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3071 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3071 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3071 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3071 64 = [3071] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3135 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3199 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3199 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3263 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3327 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3327 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3327 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3391 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3455 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3455 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3519 64 = [] by decide))))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3583 256 256 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3583 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3583 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3583 64 = [3583] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3647 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3711 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3711 64 = [] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3775 64 = [] by decide)))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3839 128 128 _ _
    (joinTables (fun x => decide (11≤foldedWeight x)) 3839 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3839 64 = [3839] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3903 64 = [] by decide))
    (joinTables (fun x => decide (11≤foldedWeight x)) 3967 64 64 _ _
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 3967 64 = [3967] by decide)
    (show enumerateRows (fun x => decide (11≤foldedWeight x)) 4031 64 = [4031,4063,4079,4087,4091,4093,4094] by decide)))))))

private theorem listed_iff (p a R : ℕ) (hp : p.Prime) (rows : List ℕ)
    (table : enumerateRows (localAccept p a 18) 0 (p^a)=rows) :
    R%(p^a)∈rows ↔
      let r := R%(p^a)
      18≤r ∧ (r.descFactorial 18).factorization p≤r.centralBinom.factorization p := by
  have h := Nat.mod_lt R (pow_pos hp.pos a)
  rw [←table,mem_enumerate]
  simp only [Nat.zero_le,zero_add,h,true_and]
  exact localAccept_iff hp a 18 _ h

private def OddListed (R : ℕ) : Prop :=
  R%6561∈rows3 ∧ R%125∈rows5 ∧ R%49∈rows7 ∧ R%121∈rows11 ∧ R%169∈rows13 ∧ R%289∈rows17

/-- Congruences coupling the six independent odd tests to the binary one. -/
private def LowPattern (R : ℕ) : Prop :=
  R%32=31 ∧ R%9=8 ∧ R%7=6 ∧ ((R%5=4 ∧ R%13=12) ∨ (R%5=3 ∧ R%13=11))

/-- Every sufficiently large endpoint in a specified progression passes all
seven prime comparisons for the eighteen-factor window. -/
def ProtectedTranslation (q R : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n≥N, n ≡ R [MOD q] → ∀ p : ℕ, p.Prime → p≤18 → ¬Fails p 18 n

private theorem odd_rows_necessary (R : ℕ) (h : ProtectedTranslation width18Stride R) : OddListed R := by
  obtain ⟨N,safe⟩ := h
  have take (p a : ℕ) (rows : List ℕ) (table : enumerateRows (localAccept p a 18) 0 (p^a)=rows)
      (hp : p.Prime) (odd : p≠2) (small : p≤18)
      (pos : 0<width18Stride/p^a) (cop : p.Coprime (width18Stride/p^a))
      (eq : p^a*(width18Stride/p^a)=width18Stride) : R%p^a∈rows := by
    apply (listed_iff p a R hp rows table).mpr
    apply (odd_translation_iff hp odd a (width18Stride/p^a) R 18 pos cop).mp
    rw [eq]; exact ⟨N,fun n hn c => safe n hn c p hp small⟩
  exact ⟨take 3 8 rows3 rows3_exact (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    take 5 3 rows5 rows5_exact (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    take 7 2 rows7 rows7_exact (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    take 11 2 rows11 rows11_exact (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    take 13 2 rows13 rows13_exact (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    take 17 2 rows17 rows17_exact (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def projects (rows : List ℕ) (d z : ℕ) : Bool := rows.any (fun r => r%d == z%d)
private def projectionTest (z : ℕ) : Bool :=
  projects rows3 9 z && projects rows5 5 z && projects rows7 7 z && projects rows13 13 z

private theorem projection_test {R z : ℕ} (h : OddListed R) (hz : R ≡ z [MOD 4095]) :
    projectionTest z=true := by
  obtain ⟨r3,r5,r7,_,r13,_⟩ := h
  have proj (L : List ℕ) (m d : ℕ) (r : R%m∈L) (hd : d∣m) (d0 : d∣4095) : projects L d z=true := by
    apply List.any_eq_true.mpr
    exact ⟨R%m,r,beq_iff_eq.mpr ((Nat.mod_mod_of_dvd R hd).trans (hz.of_dvd d0))⟩
  simp only [projectionTest,Bool.and_eq_true_iff]
  exact ⟨⟨⟨proj _ _ _ r3 (by decide) (by decide),proj _ _ _ r5 (by decide) (by decide)⟩,
    proj _ _ _ r7 (by decide) (by decide)⟩,proj _ _ _ r13 (by decide) (by decide)⟩

private theorem low_coordinate (R : ℕ) :
    R ≡ 32*((R/32)%4095)+R%32 [MOD 4095] := by
  have h := ((Nat.mod_modEq (R/32) 4095).symm.mul_left 32).add_right (R%32)
  rwa [Nat.div_add_mod] at h

private def finalRow (s x : ℕ) : Bool :=
  let v := 32*x+s
  decide (18≤s → lowDemand 2 5 18 s ≤ bitWeight 5 s+foldedWeight x → projectionTest v=true →
    s=31 ∧ v%9=8 ∧ v%7=6 ∧ ((v%5=4 ∧ v%13=12) ∨ (v%5=3 ∧ v%13=11)))

private theorem finalRow_iff (s x : ℕ) :
    finalRow s x=true ↔ (let v := 32*x+s
      18≤s → lowDemand 2 5 18 s ≤ bitWeight 5 s+foldedWeight x → projectionTest v=true →
      s=31 ∧ v%9=8 ∧ v%7=6 ∧ ((v%5=4 ∧ v%13=12) ∨ (v%5=3 ∧ v%13=11))) := by
  simp only [finalRow,decide_eq_true_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem last_filter : ∀ s : Fin 32, ∀ i : Fin 13, finalRow s.val (highRows.get i)=true := by decide

set_option maxHeartbeats 1000000 in
private theorem pattern_necessary {R : ℕ} (h : ProtectedTranslation width18Stride R) (rows : OddListed R) :
    LowPattern R := by
  obtain ⟨N,safe⟩ := h
  have binary := (binary_at_optimal_stride R).mp ⟨N,fun n hn c => safe n hn c 2 Nat.prime_two (by decide)⟩
  let s := R%32
  let x := (R/32)%4095
  let v := 32*x+s
  have hs : s<32 := Nat.mod_lt _ (by decide)
  have hx : x<4095 := Nat.mod_lt _ (by decide)
  obtain ⟨wide,test⟩ := binary
  change 18≤s at wide
  change (s.descFactorial 18).factorization 2≤carry 2 0 s+foldedWeight x at test
  have gap := high_gap s wide hs
  have large : 11≤foldedWeight x := by omega
  have member : x∈highRows := by
    rw [←highRows_exact,mem_enumerate]
    exact ⟨Nat.zero_le _,by simpa using hx,decide_eq_true large⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp member
  have flag : finalRow s x=true := by
    rw [←hi]
    exact last_filter ⟨s,hs⟩ i
  have numeric : lowDemand 2 5 18 s ≤ bitWeight 5 s+foldedWeight x := by
    rw [lowDemand_correct Nat.prime_two 5 18 s hs wide,bitWeight_correct 5 s hs]
    exact test
  have proj : projectionTest v=true := projection_test rows (low_coordinate R)
  have full := (finalRow_iff s x).mp flag wide numeric proj
  change s=31 ∧ v%9=8 ∧ v%7=6 ∧ ((v%5=4 ∧ v%13=12) ∨ (v%5=3 ∧ v%13=11)) at full
  change s=31 ∧ R%9=8 ∧ R%7=6 ∧ ((R%5=4 ∧ R%13=12) ∨ (R%5=3 ∧ R%13=11))
  have eq (d : ℕ) (dv : d∣4095) : R%d=v%d := (low_coordinate R).of_dvd dv
  rw [eq 9 (by decide),eq 7 (by decide),eq 5 (by decide),eq 13 (by decide)]
  exact full

private theorem package_coordinates (R A : ℕ) (x9 : R%9=A%9) (x5 : R%5=A%5)
    (x7 : R%7=A%7) (x13 : R%13=A%13) : R ≡ A [MOD 4095] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (9*5*7) 13)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (9*5) 7)).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 5)).mp ⟨x9,x5⟩,x7⟩,x13⟩

private theorem binary_pattern_pass {n R : ℕ} (cong : n ≡ R [MOD width18Stride]) (pattern : LowPattern R) :
    ¬Fails 2 18 n := by
  obtain ⟨s,r9,r7,mix⟩ := pattern
  have low : n%32=31 := (show n%32=R%32 from cong.of_dvd (by decide : 32∣width18Stride)).trans s
  have b4095 : n ≡ R [MOD 4095] := cong.of_dvd (by decide)
  have hi (c : ℕ) (target : R ≡ 32*c+31 [MOD 4095]) : n/32 ≡ c [MOD 4095] := by
    have form : 32*(n/32)+31=n := by rw [←low,Nat.div_add_mod]
    have h : 32*(n/32)+31 ≡ 32*c+31 [MOD 4095] := by
      rw [form]; exact b4095.trans target
    exact Nat.ModEq.cancel_left_of_coprime (by decide) (Nat.ModEq.add_right_cancel' 31 h)
  have weight : 11≤carry 2 0 (n/32) := by
    have fold := mersenne_fold 12 (by decide) (n/32)
    change carry 2 0 ((n/32)%4095)≤carry 2 0 (n/32) at fold
    rw [←bitWeight_correct 12 _ (by have := Nat.mod_lt (n/32) (by decide : 0<4095); omega)] at fold
    rcases mix with ⟨r5,r13⟩|⟨r5,r13⟩
    · have hc : n/32%4095=4094 := hi 4094 (package_coordinates R _ r9 r5 r7 r13)
      rwa [hc,show bitWeight 12 4094=11 by decide] at fold
    · have hc : n/32%4095=4031 := hi 4031 (package_coordinates R _ r9 r5 r7 r13)
      rwa [hc,show bitWeight 12 4031=11 by decide] at fold
  have part : 32*(n/32)+31=n := by rw [←low,Nat.div_add_mod]
  have supply := binary_block 5 (n/32) 31 (by decide)
  change carry 2 0 (32*(n/32)+31)=_ at supply
  rw [part,←bitWeight_correct 5 31 (by decide),show bitWeight 5 31=5 by decide] at supply
  intro fail
  have bad := fail.2
  rw [window_mod Nat.prime_two 5 n 31 18 (by decide) (by decide) low,
      ←lowDemand_correct Nat.prime_two 5 18 31 (by decide) (by decide),show lowDemand 2 5 18 31=16 by decide] at bad
  omega

private theorem all_seven_pass {R : ℕ} (odd : OddListed R) (pattern : LowPattern R)
    (n : ℕ) (c : n ≡ R [MOD width18Stride]) (p : ℕ) (hp : p.Prime) (hs : p≤18) : ¬Fails p 18 n := by
  obtain ⟨r3,r5,r7,r11,r13,r17⟩ := odd
  have pass (p a : ℕ) (prime : p.Prime) (d : p^a∣width18Stride) (rows : List ℕ)
      (table : enumerateRows (localAccept p a 18) 0 (p^a)=rows) (member : R%p^a∈rows) : ¬Fails p 18 n :=
    (all_lifts_iff prime 18 a _ (Nat.mod_lt _ (pow_pos prime.pos _))).mpr
      ((listed_iff _ _ _ prime rows table).mp member) n (c.of_dvd d)
  have primes : ∀ i : Fin 19, i.val.Prime →
    i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 := by decide
  rcases primes ⟨p,by omega⟩ hp with e|e|e|e|e|e|e <;> change p=_ at e <;> subst p
  · exact binary_pattern_pass c pattern
  · exact pass 3 8 hp (by decide) _ rows3_exact r3
  · exact pass 5 3 hp (by decide) _ rows5_exact r5
  · exact pass 7 2 hp (by decide) _ rows7_exact r7
  · exact pass 11 2 hp (by decide) _ rows11_exact r11
  · exact pass 13 2 hp (by decide) _ rows13_exact r13
  · exact pass 17 2 hp (by decide) _ rows17_exact r17

private theorem pattern_iff (R : ℕ) :
    ProtectedTranslation width18Stride R ↔ OddListed R ∧ LowPattern R := by
  constructor
  · intro h
    have listed := odd_rows_necessary R h
    exact ⟨listed,pattern_necessary h listed⟩
  · rintro ⟨listed,pattern⟩
    exact ⟨0,fun n _ c p hp hs => all_seven_pass listed pattern n c p hp hs⟩

/-! ### A Chinese remainder count in one full period -/

private structure PeriodicRows where
  modulus : ℕ
  positive : 0 < modulus
  rows : Finset ℕ
  bounded : rows ⊆ Finset.range modulus

private def rowPass (A : PeriodicRows) (r : ℕ) : Prop := r%A.modulus∈A.rows

private def mergeRows (A B : PeriodicRows) : PeriodicRows where
  modulus := A.modulus*B.modulus
  positive := Nat.mul_pos A.positive B.positive
  rows := (Finset.range (A.modulus*B.modulus)).filter
    (fun r => r%A.modulus∈A.rows ∧ r%B.modulus∈B.rows)
  bounded := Finset.filter_subset _ _

private theorem merge_pass (A B : PeriodicRows) (r : ℕ) :
    rowPass (mergeRows A B) r ↔ rowPass A r ∧ rowPass B r := by
  simp only [rowPass,mergeRows,Finset.mem_filter,Finset.mem_range,
    Nat.mod_lt r (Nat.mul_pos A.positive B.positive), true_and,
    Nat.mod_mod_of_dvd r (dvd_mul_right A.modulus B.modulus),
    Nat.mod_mod_of_dvd r (dvd_mul_left B.modulus A.modulus)]

private theorem merge_card (A B : PeriodicRows) (cop : A.modulus.Coprime B.modulus) :
    (mergeRows A B).rows.card=A.rows.card*B.rows.card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun r _ => (r%A.modulus,r%B.modulus))
  · intro r hr
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hr).2
  · intro r hr s hs eq
    have same : r%(A.modulus*B.modulus)=s%(A.modulus*B.modulus) :=
      (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)] at same
  · rintro ⟨u,v⟩ mem
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp mem
    let z := Nat.chineseRemainder cop u v
    have left : z.val%A.modulus=u :=
      (show z.val%A.modulus=u%A.modulus from z.property.1).trans
        (Nat.mod_eq_of_lt (Finset.mem_range.mp (A.bounded hu)))
    have right : z.val%B.modulus=v :=
      (show z.val%B.modulus=v%B.modulus from z.property.2).trans
        (Nat.mod_eq_of_lt (Finset.mem_range.mp (B.bounded hv)))
    refine ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.chineseRemainder_lt_mul cop u v A.positive.ne' B.positive.ne'),?_⟩,Prod.ext left right⟩
    rw [left,right]
    exact ⟨hu,hv⟩

private def cell (m d k : ℕ) (hm : 0<m) (L : List ℕ) : PeriodicRows where
  modulus := m
  positive := hm
  rows := L.toFinset.filter (fun r => r<m ∧ r%d=k)
  bounded := fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2.1

private theorem cell_pass (m d k r : ℕ) (hm : 0<m) (L : List ℕ) (hd : d∣m) :
    rowPass (cell m d k hm L) r ↔ r%m∈L ∧ r%d=k := by
  simp only [rowPass,cell,Finset.mem_filter,List.mem_toFinset,Nat.mod_lt r hm,
    true_and,Nat.mod_mod_of_dvd r hd]

private def box (a b : ℕ) : PeriodicRows :=
  mergeRows (cell 32 1 0 (by decide) [31])
    (mergeRows (cell 6561 9 8 (by decide) rows3)
    (mergeRows (cell 125 5 a (by decide) rows5)
    (mergeRows (cell 49 7 6 (by decide) rows7)
    (mergeRows (cell 121 1 0 (by decide) rows11)
    (mergeRows (cell 169 13 b (by decide) rows13) (cell 289 1 0 (by decide) rows17))))))

private theorem box_pass (a b R : ℕ) : rowPass (box a b) R ↔
    OddListed R ∧ R%32=31 ∧ R%9=8 ∧ R%7=6 ∧ R%5=a ∧ R%13=b := by
  simp (disch := decide) only [box,merge_pass,cell_pass,List.mem_singleton,Nat.mod_one,and_true,OddListed]
  tauto

private theorem box_mem (a b R : ℕ) : R∈(box a b).rows ↔ R<width18Stride ∧ rowPass (box a b) R := by
  have modulus : (box a b).modulus=width18Stride := by
    simp only [box,mergeRows,cell,width18Stride]
  constructor
  · intro h
    have small := Finset.mem_range.mp ((box a b).bounded h)
    exact ⟨modulus ▸ small,by simpa only [rowPass,Nat.mod_eq_of_lt small] using h⟩
  · rintro ⟨small,pass⟩
    have small' : R<(box a b).modulus := by rwa [modulus]
    simpa only [rowPass,Nat.mod_eq_of_lt small'] using pass

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem box_cards : (box 4 12).rows.card=81395712 ∧ (box 3 11).rows.card=81395712 := by
  constructor <;> unfold box <;> repeat' rw [merge_card _ _ (by decide)]
  all_goals decide

/-- The eventually protected representatives in one period of the least positive stride. -/
noncomputable def protectedResidues : Finset ℕ := by
  classical
  exact (Finset.range width18Stride).filter (ProtectedTranslation width18Stride)

private theorem protected_union : protectedResidues=(box 4 12).rows ∪ (box 3 11).rows := by
  classical
  ext r
  simp only [protectedResidues,Finset.mem_filter,Finset.mem_range,Finset.mem_union,
    box_mem,box_pass,pattern_iff,LowPattern]
  tauto

private theorem boxes_disjoint : Disjoint (box 4 12).rows (box 3 11).rows := by
  apply Finset.disjoint_left.mpr
  intro r ha hb
  have first := ((box_pass 4 12 r).mp ((box_mem 4 12 r).mp ha).2).2.2.2.2.1
  have second := ((box_pass 3 11 r).mp ((box_mem 3 11 r).mp hb).2).2.2.2.2.1
  omega

/-- Exact count for a full period, allowing any threshold for protection. -/
theorem width18_protected_count : protectedResidues.card=162791424 := by
  rw [protected_union,Finset.card_union_of_disjoint boxes_disjoint,box_cards.1,box_cards.2]

/-- Eventual protection already guarantees all seven tests at every endpoint. -/
theorem width18_protected_everywhere (R : ℕ) : ProtectedTranslation width18Stride R ↔
    ∀ n : ℕ, n ≡ R [MOD width18Stride] → ∀ p : ℕ, p.Prime → p≤18 → ¬Fails p 18 n := by
  constructor
  · intro h
    obtain ⟨rows,pattern⟩ := (pattern_iff R).mp h
    exact all_seven_pass rows pattern
  · intro h
    exact ⟨0,fun n _ => h n⟩

/-- No member of a protected class is a pentagonal endpoint (24 n + 1 a square). -/
theorem protected_no_pentagonal {R n : ℕ} (safe : ProtectedTranslation width18Stride R)
    (c : n ≡ R [MOD width18Stride]) (x : ℕ) : 24*n+1≠x^2 := by
  obtain ⟨_,_,_,mix⟩ := ((pattern_iff R).mp safe).2
  have eq5 : n%5=R%5 := c.of_dvd (by decide : 5∣width18Stride)
  have choices : n%5=3 ∨ n%5=4 := mix.elim (fun h => Or.inr (eq5.trans h.1))
    (fun h => Or.inl (eq5.trans h.1))
  have obstruction : ∀ a b : Fin 5, (a.val=3 ∨ a.val=4) → (24*a.val+1)%5≠b.val^2%5 := by decide
  intro eq
  apply obstruction ⟨n%5,Nat.mod_lt _ (by decide)⟩ ⟨x%5,Nat.mod_lt _ (by decide)⟩ choices
  calc (24*(n%5)+1)%5 = (24*n+1)%5 := ((Nat.mod_modEq n 5).mul_left 24).add_right 1
       _ = x^2%5 := congrArg (fun t : ℕ => t%5) eq
       _ = (x%5)^2%5 := (Nat.mod_modEq x 5).symm.pow 2

/-- A bounded test for a residue class, using six short factorial-valuation
calculations and the two possible binary-compatible residues modulo 4095. -/
def width18TranslationTest (R : ℕ) : Bool :=
  decide (R%32=31 ∧ (R%4095=4094 ∨ R%4095=2078)) &&
    localAccept 3 8 18 (R%6561) && localAccept 5 3 18 (R%125) &&
    localAccept 7 2 18 (R%49) && localAccept 11 2 18 (R%121) &&
    localAccept 13 2 18 (R%169) && localAccept 17 2 18 (R%289)

private theorem lowPattern_iff (R : ℕ) :
    LowPattern R ↔ R%32=31 ∧ (R%4095=4094 ∨ R%4095=2078) := by
  constructor
  · rintro ⟨s,r9,r7,mix⟩
    refine ⟨s,?_⟩
    rcases mix with ⟨r5,r13⟩|⟨r5,r13⟩
    · exact Or.inl (package_coordinates R 4094 r9 r5 r7 r13)
    · exact Or.inr (package_coordinates R 2078 r9 r5 r7 r13)
  · rintro ⟨s,h|h⟩
    · have c : R ≡ 4094 [MOD 4095] := h
      exact ⟨s,c.of_dvd (by decide),c.of_dvd (by decide),Or.inl ⟨c.of_dvd (by decide),c.of_dvd (by decide)⟩⟩
    · have c : R ≡ 2078 [MOD 4095] := h
      exact ⟨s,c.of_dvd (by decide),c.of_dvd (by decide),Or.inr ⟨c.of_dvd (by decide),c.of_dvd (by decide)⟩⟩

private theorem listed_accept (p a m R : ℕ) (power : p^a=m) (hp : p.Prime) (L : List ℕ)
    (h : enumerateRows (localAccept p a 18) 0 (p^a)=L) :
    R%m∈L ↔ localAccept p a 18 (R%m)=true := by
  subst m
  exact (listed_iff p a R hp L h).trans (localAccept_iff hp a 18 _ (Nat.mod_lt _ (pow_pos hp.pos _))).symm

/-- The executable test captures every eventually protected class. -/
theorem width18_translation_test_iff (R : ℕ) :
    ProtectedTranslation width18Stride R ↔ width18TranslationTest R=true := by
  rw [pattern_iff,lowPattern_iff]
  simp only [OddListed,width18TranslationTest,Bool.and_eq_true_iff,decide_eq_true_eq]
  rw [listed_accept 3 8 6561 R (by decide) (by decide) _ rows3_exact,
    listed_accept 5 3 125 R (by decide) (by decide) _ rows5_exact,listed_accept 7 2 49 R (by decide) (by decide) _ rows7_exact,
    listed_accept 11 2 121 R (by decide) (by decide) _ rows11_exact,listed_accept 13 2 169 R (by decide) (by decide) _ rows13_exact,
    listed_accept 17 2 289 R (by decide) (by decide) _ rows17_exact]
  tauto

private theorem first_candidates (R : ℕ) (h : ProtectedTranslation width18Stride R) :
    R%131040=129023 ∨ R%131040=131039 := by
  obtain ⟨s,a|a⟩ := (lowPattern_iff R).mp ((pattern_iff R).mp h).2
  · exact Or.inr ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 4095)).mp
      (show R ≡ 131039 [MOD 32] ∧ R ≡ 131039 [MOD 4095] from ⟨s,a⟩))
  · exact Or.inl ((Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 4095)).mp
      (show R ≡ 129023 [MOD 32] ∧ R ≡ 129023 [MOD 4095] from ⟨s,a⟩))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
/-- The first protected nonnegative representative is small enough to use
directly when testing a search implementation. -/
theorem width18_first_protected : ProtectedTranslation width18Stride 27385343 ∧
    ∀ R : ℕ, ProtectedTranslation width18Stride R → 27385343≤R := by
  constructor
  · exact (width18_translation_test_iff _).mpr (by decide)
  · intro R h
    by_contra! small
    have r := first_candidates R h
    have div := Nat.div_add_mod R 131040
    have bound : R/131040<208 := by omega
    have excluded : ∀ i : Fin 208,
        width18TranslationTest (131040*i.val+129023)=false ∧
        width18TranslationTest (131040*i.val+131039)=false := by decide
    obtain ⟨a,b⟩ := excluded ⟨R/131040,bound⟩
    have pass := (width18_translation_test_iff R).mp h
    rcases r with ra|rb
    · have eq : 131040*(R/131040)+129023=R := by omega
      change width18TranslationTest (131040*(R/131040)+129023)=false at a
      rw [eq] at a
      exact Bool.noConfusion (pass.symm.trans a)
    · have eq : 131040*(R/131040)+131039=R := by omega
      change width18TranslationTest (131040*(R/131040)+131039)=false at b
      rw [eq] at b
      exact Bool.noConfusion (pass.symm.trans b)

/-- The first protected endpoint still fails the valuation comparison at 103. -/
theorem first_protected_fails_103 : Fails 103 18 27385343 := by
  refine ⟨by decide,?_⟩
  rw [←lowSupplyDigits_correct (by decide : Nat.Prime 103) 4 27385343 (by decide),
    ←lowDemand_correct (by decide : Nat.Prime 103) 4 18 27385343 (by decide) (by decide)]
  decide

end Erdos396PolynomialCutoff
