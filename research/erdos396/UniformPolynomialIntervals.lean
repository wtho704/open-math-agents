import Mathlib.Data.Nat.Choose.Factorization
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

private theorem representative_control (G : Polynomial ℤ) {w B Q p : ℕ} (bound : DerivativeBound G B)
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
  exact (tooBig.not_ge (bound (p^e) (representative_divisor G hQ modQ deriv)))

private theorem finite_signed_sieve (G : Polynomial ℤ) (hG : 0<G.natDegree) (B : ℕ) (bound : DerivativeBound G B)
    (w r d T : ℕ) (hw : 0<w) (hT : 0<T) (S : Finset ℕ)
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
    representative_control G bound hQ ((Nat.pow_dvd_pow p exp).trans (dvd_prod_of_mem _ hpS))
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
  have h := finite_signed_sieve (G.taylor U) (by simpa using hG) B (translated_bound bound U)
    w r d T hw hT S (by simpa using hs)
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

/-- Every quadratic whose derivative has content at most two, at every integer
starting point and every positive T.
Fewer than one parameter in a hundred (as a fraction of the interval) fails
any eligible prime at width eighteen. -/
theorem quadratic_one_percent (G : Polynomial ℤ) (hd : G.natDegree=2) (bound : DerivativeBound G 2)
    (U : ℤ) (T : ℕ) (hT : 0<T) (S : Finset ℕ) (hs : ∀p∈S, p.Prime ∧ p^317≤T) :
    100*(intervalFailures G U 18 T S).card < T := by
  have precision32 : initialPrecision 2 2 14=32 := by decide
  have small : errorBound 18 2 2 14 285 < (1/100:ℝ) := by
    unfold errorBound; rw [precision32]; unfold bandTail
    rw [show (5/6:ℝ)^285=(5/6:ℝ)^140*(5/6:ℝ)^145 by rw [←pow_add]]
    norm_num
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

end Erdos396PolynomialCutoff
