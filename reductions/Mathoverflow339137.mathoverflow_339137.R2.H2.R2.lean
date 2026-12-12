import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R2

-- Reduction Mathoverflow339137.mathoverflow_339137.R2.H2.R2 of step Mathoverflow339137.mathoverflow_339137.R2.H2
-- Credit: @wtho704

/-
# Progressions and four-term factors in the unfair polynomial conjecture

Consider a factor with r coefficients equal to one at 0,m,...,(r-1)m
and a single fractional coefficient t at p, where 0 < p < m. We prove
the following necessary conditions without a bound on the degree of the
other factor.

* The progression has at most nineteen terms.
* In lowest terms the numerator of p/m is at least r.
* The coefficient t is strictly smaller than 1/r.
* It is an algebraic unit satisfying no monic quadratic over the integers.

Write b for the second factor's coefficients, extended by zero. As long
as kp < rm, the coefficient b(kp) stays positive and the preceding r sites
in its residue class modulo m vanish. This gives the numerator bound.
For 0 ≤ k ≤ r the product has a block of ones at kp+jm, 0 ≤ j < r.
Subtract adjacent equations in the block. The diagonal entries b(kp+km)
are t^k, and those immediately below them are t^k (1-(k+1)t).
Nonnegativity at k=r-1 and irrationality give the bound on t.

For the last claim, transport the recurrence to the other root s of the
quadratic. Baravelli's diameter argument for trinomials extends to r unit
terms and gives |s| ≤ r, contradicting integrality of the nonzero norm.
See Alessandro Baravelli, https://hexagonmath.org/2611.00674v2, Section 1.
The steps below address r ≥ 3. The two-unit case is already proved in
Mathoverflow339137.mathoverflow_339137.R2.H1.

Here is the argument excluding all r ≥ 20, with no restriction on the
algebraic degree. As in Baravelli's paper, apply an embedding to t taking
it to a conjugate s of norm R > 1, and write B for the transformed cofactor.
The entries at 20p+10m and 19p+10m differ by a quantity of norm 184756 R^20.

Multiplication by 1-X^m gives a four-term polynomial F in three directions
m, rm, p, with H = 2+2R bounding its magnitude. The coefficients of FB have
norm at most 1. Let U be the difference of the squared magnitudes of the
two summands of F on the unit circle. A sequence of finite approximations to
division gives the uniform bound 84 H^5 for the coefficients of U^3 B.
Near the start, multiplication by U^3 acts by a shift and a change of sign.
Since twice the bound is at most 172032 R^5, the two estimates contradict
each other. See StripEstimate.no_long_strip below.

The theorem ProgressionUnits.unit_ideal works for any number of
exceptional coefficients in arbitrary positions. For U the progression
and P=U+F, the coefficients of the nonzero nonnegative remainder F must
generate the unit ideal in the ring of real algebraic integers. If they
all belonged to a proper ideal, mark the coefficients of the cofactor
outside it. Each window contains at most one mark. A positive term of F
would inject the marks into the marks other than the origin. This is
impossible. Applied to a single coefficient this proves it is a unit.

In the equally spaced four-term case, ThreeUnits.first_gap gives the
bound 3m ≤ 10p. Suppose the two positions just below jp
on its column modulo m vanish in the cofactor for j = 0 through 11.
Positivity forces nine consecutive ones in the product for j = 1 through
11. Take differences in the p direction and apply a conjugate as above.
On the circle of radius 47/50 in the column variable, estimate the energy
of a short filter using the separation of jumps in each binary column.
A weighted Cauchy-Schwarz estimate on two explicit linear combinations
of entries now gives a contradiction. When 10p < 3m the vanishing follows
by induction on j, which proves the stated bound.

For an arbitrary position p, DeepStrip.no_long_progression excludes
every r ≥ 21. Reflect so 2p ≤ (r-1)m and consider the first occupied row
of each column jp+im. A change of first row exposes a stretch of binary
coefficients. Each nonzero offset u modulo r in this stretch requires
an occupied predecessor at offset u-1 in a strictly earlier block. This
bounds the offsets and keeps all jumps away from the highest diagonals.
Iterating two diagonals forces t < 1/8. Column 15, row 12 then has a
large first difference under a conjugate of modulus greater than one.
The filter estimate with block weight 9/10 rules it out, including both
possible errors in the lower layers. There is no restriction on the
degree of the other factor, the field degree, or the spacing m.

A restriction without any support assumptions is proved in
WeightedDigits.all_embeddings. If the coefficients of either factor
are sent to the complex numbers by a field embedding, then for every
x > 0 the weight |a_p| x^p at any interior term is strictly less than
the sum of all the other weights. Take differences of two occupied
product rows as in Baravelli's diameter argument. Weight a difference
of cofactor coefficients at i and j by min(x^i,x^j). For a zero
coefficient use the endpoint with the larger weight. Break ties by
choosing a maximizing pair as near that endpoint as possible. The
shift due to the opposite endpoint is then strictly improving.

For a four-term factor with three unit coefficients we prove a rigidity
theorem without any degree restrictions. Place the fractional term in
the first gap by reversal, and write the factor as 1+tX^p+X^m+X^(m+g).
Then g=m. See ThreeMarks.classified, which also reduces the solution in
either orientation to a first-gap progression with three units.

Here is the proof. The coefficient of the second factor at 2p+m-g is
at least 1-5t+7t². Its product digit is therefore one. Working back
through the recurrence forces a unit at m-g. Thus g ≤ m. Comparing
nearby rows gives 8t ≤ 3. If g < m, reading backwards gives 1 ≤ 4t
and p+g < m. The final contradiction uses a fixed collection of rows
at xp+ym+z(m+g) with integer x,y,z between -5 and 5. We use separate
variables for the coefficients at distinct triples. Coincident indices
are harmless, as witnessed by the map in DigitBoxes.lift.

DigitBoxes.project verifies the bounds on a single variable supplied
by one row. It tests the alternatives zero and one using cross products
of natural numbers. A domain is a union of closed intervals in units of
10⁻⁴. Bounds need only be necessary, so filling gaps is allowed. Ten
closed intervals cover [1/4,3/8]. The cases box0 through box9 in
DigitBoxes.certificates use explicit cases on interval unions, with every leaf a contradiction
verified by the kernel. DigitBoxes.rigidity assembles the argument.

Theorem FractionMass.mass concerns arbitrary supports. Let F and G be
the positions of the fractional coefficients of A and B, with sums s
and t respectively. Suppose F is nonempty and s ≤ 1. For any modulus
m dividing all unit positions of A, the image R of G modulo m contains
zero and is invariant under translation by every p in F. Hence m divides
the product of |R| with the gcd of the support of A. For primitive
support and m positive, G therefore meets every residue class.

In fact |R| (1-s+a) < (1+a) t for every fractional coefficient a of A.
To see this, use the product row indexed by p+j for a=A_p and j in G.
Its digit is one. The other fractional terms contribute at most s-a.
Every unit contribution must be a fractional entry of B in the class
of p+j. Their sum is strictly positive because a B_j < a. Sum the
inequality over the classes of j. If equality held, the difference from
a constant would be multiplied by -a under translation by p. Thus all
fractional entries of B would coincide. The first fractional entries
of A and B add to one, as do the last. Equality would then force both
extremal entries of F to be p and give a squared equal to zero.

If the only unit positions of A are zero and its degree d, use m=d.
Then |R| ≥ |F|+1. Applying the strict inequality to the largest a gives
(|F|+1) t > |R|, in particular t > 1. The fractional entry of B in
class zero cannot be at zero or d, so the degree of B exceeds 2d.

Two further restrictions in FractionMass.mass use no spacing hypotheses.
Write s,t for the sums of fractional coefficients in the two factors.

If the first factor has one or two fractional coefficients, t > 1.
For two such entries a,b we have 4(s+t) ≥ 11+(s-1)² and 4(s+t) > 11.
The first and last fractional entries in the second factor are 1-a,1-b.
In the product row containing b(1-a), the last entry cannot have a unit
partner, since it would create a second contribution in a row already
filled by a unit. Interchange the ends to treat a(1-b). The sum after
deleting both ends must therefore be at least 1-min(a,b)+ab. The row
argument is related to Yi Yu's small-count proof, doi:10.5281/zenodo.24767613.

For any supports, 0 < s ≤ 1 implies t > 1. Here is a proof by a weighted
sum over differences, related to the energy argument in Section 2 of
twinheterodox, https://hexagonmath.org/2612.00827. For each fractional
pair (i,j), add the contributions from pairs with the same difference
that contain at least one fractional entry. Unit entries cannot contribute
from both sides, since crossing them would make a unit pair and a
positive fractional pair in the same product row. The sum is strictly
below s or t because of the original fractional pair. Yet the weighted
average of these sums with weights A_i B_j is exactly one. Indeed, use
inclusion-exclusion on the two fractional index sets, exchanging the
indices from the same set in each of the three terms. This changes
differences to sums and every selected product coefficient is one.
See FractionMass.energy.

The first remaining problem concerns the first gap and 3 ≤ r ≤ 19.
The second excludes that pattern in either order as well as a progression
of length at least 21 with a fractional summand anywhere. It also excludes
all four-term factors with three units and one fractional coefficient.
-/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R2

open Finset
section
open Polynomial Mathoverflow339137

/-- Only bounded lengths, a short interval for t and degrees at least three remain.
The second factor is now just a finite word with a forced triangle of entries. -/
def H1 : Prop :=
  ∀ r m p : ℕ, 3 ≤ r → r ≤ 19 → 0 < p → p < m →
    (r = 3 → 3*m ≤ 10*p) →
    (∀ k j : ℕ, 0 < k → k*p = j*m → r ≤ j) →
    ∀ t : ℝ, 0 < t → (r:ℝ)*t < 1 → IsIntegral ℤ t → IsIntegral ℤ t⁻¹ → Irrational t →
    (∀ T N : ℤ, t^2 - T*t + N ≠ 0) →
    ∀ b : ℤ → ℝ, (∀ i, 0 ≤ b i) → (∀ i, i < 0 → b i = 0) → b 0 = 1 →
      (∃ M : ℤ, ∀ i, M < i → b i = 0) →
      (r = 3 → ¬ (∀ j : ℕ, j ≤ 11 → b ((j:ℤ)*p-m)=0 ∧ b ((j:ℤ)*p-2*m)=0)) →
      (∀ k j : ℕ, k ≤ j → j < r →
        b ((k:ℤ)*p+(j:ℤ)*m) = if k = j then t^k else 0) →
      (∀ k : ℕ, k < r →
        b ((↑(k+1:ℕ):ℤ)*p+(k:ℤ)*m) = t^k * (1-((k:ℝ)+1)*t)) →
      (∀ n : ℤ, let z := (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p)
                z = 0 ∨ z = 1) → False

/-- In the other case neither factor has the above pattern of unit terms
with one fractional term in the first gap, or at any position if r ≥ 21.
Four-term factors with one fractional term are also excluded.
The fractional sums obey the two-entry bound and the general energy
and residue restrictions below.
The weighted inequalities in every embedding apply to both factors
without any spacing assumptions. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
    (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    4 ≤ P.support.card → 4 ≤ Q.support.card →
    (∀ A B : ℝ[X], ((A=P ∧ B=Q) ∨ (A=Q ∧ B=P)) →
      (∀ r m p : ℕ, 3 ≤ r → 0 < p → p < m → ∀ t : ℝ, 0 < t → t < 1 →
        A ≠ (∑ j ∈ range r, X^(j*m)) + C t * X^p) ∧
      (∀ r m p : ℕ, 21 ≤ r → 0 < m → ∀ t : ℝ, 0 < t → t < 1 →
        A ≠ (∑ j ∈ range r, X^(j*m)) + C t * X^p) ∧
      (∀ m g p : ℕ, 0 < m → 0 < g → 0 < p → p < m+g → p ≠ m →
        ∀ t : ℝ, 0 < t → t < 1 → A ≠ 1+C t*X^p+X^m+X^(m+g)) ∧
      (∀ r m : ℕ, 0 < r → 0 < m → ∀ F : ℝ[X], F ≠ 0 → (∀ i, 0 ≤ F.coeff i) →
        A = (∑ j ∈ range r, X^(j*m)) + F →
        ∃ f : ℕ → integralClosure ℤ ℝ, (∀ i, (f i:ℝ) = F.coeff i) ∧
          Ideal.span (Set.range f) = ⊤) ∧
      (let F := A.support.filter (fun i => A.coeff i ≠ 1)
       let G := B.support.filter (fun i => B.coeff i ≠ 1)
       let s := ∑ i ∈ F, A.coeff i
       let t := ∑ j ∈ G, B.coeff j
       F.Nonempty →
       (F.card ≤ 2 → 1 < t ∧ (F.card=2 → 11+(s-1)^2 ≤ 4*(s+t) ∧ 11 < 4*(s+t))) ∧
       (s ≤ 1 → 1 < t ∧
       (∀ m : ℕ, (∀ i, A.coeff i=1 → (i:ZMod m)=0) →
        let R := G.image (fun j : ℕ => (j:ZMod m))
        (0:ZMod m) ∈ R ∧ m ∣ R.card * A.support.gcd id ∧
        ∀ p ∈ F, (p:ZMod m) ∈ R ∧ R.image (fun x : ZMod m => x+p)=R ∧
          (R.card:ℝ)*(1-s+A.coeff p) < (1+A.coeff p)*t) ∧
       ((∀ i, A.coeff i=1 → i=0 ∨ i=A.natDegree) →
        let R := G.image (fun j : ℕ => (j:ZMod A.natDegree))
        2*A.natDegree < B.natDegree ∧ F.card+1 ≤ R.card ∧
        (R.card:ℝ) < ((F.card:ℝ)+1)*t))) ∧
      (∀ (K : Type) [Field K] (f : K →+* ℝ) (U : K[X]), U.map f = A →
        ∀ (σ : K →+* ℂ) (p : ℕ), p ∈ A.support → 0 < p → p < A.natDegree →
        ∀ x : ℝ, 0 < x → ‖σ (U.coeff p)‖*x^p < ∑ k ∈ A.support.erase p, ‖σ (U.coeff k)‖*x^k)) →
    IsZeroOne (P*Q) → IsZeroOne P ∧ IsZeroOne Q

end

/-
# Unit ideal obstruction for arithmetic progressions

Let U = 1 + X^m + ... + X^((r-1)m). Suppose (U+F)Q is binary, the two
factors are monic, F and Q have nonnegative real coefficients, F is
nonzero and Q(0)=1. The coefficients of F generate the unit ideal in the
ring of real algebraic integers. In particular, if F = t X^p, then t is
an algebraic unit. No restriction on p other than p being natural.

Credit: @wtho704. Related to MathOverflow 339137 and Green 28.
See ProgressionUnits.unit_ideal and ProgressionUnits.reciprocal below.

For the counting argument it suffices that all coefficients of FQ lie
in an additive subgroup H of the reals. We show that H must contain 1.
Otherwise mark the coefficients of Q that do not lie in H. Each mark is
1 modulo H. Along each residue class modulo m, the previous r-1 sites
hold at most one mark, so a new mark cannot occur if there is already one.
This proves both assertions by induction. Choose an exponent p with F_p>0.
For every mark at d, the row at d+p receives a positive contribution
from FQ. Hence it is a digit 1 and has a mark e among the r ordinary
contributors. This e cannot be the origin, which alone would fill the
row. The map d ↦ e is injective by separation of marks. But the finite
set of marks contains the origin.
-/

/- The obstruction depends only on an additive subgroup of the real line. -/
namespace ProgressionUnits
open Finset

variable {m : ℤ} {r : ℕ} {b E : ℤ → ℝ}
theorem isolated (H : AddSubgroup ℝ) (mp : 0 < m) (rp : 0 < r)
    (neg : ∀ n < 0, b n = 0) (nn : ∀ n, 0 ≤ b n)
    (er : ∀ n, 0 ≤ E n) (mem : ∀ n, E n ∈ H)
    (digits : ∀ n, let u := (∑ j ∈ range r, b (n-(j:ℤ)*m))+E n
                   u = 0 ∨ u = 1) :
    ∀ n, b n ∉ H → b n-1 ∈ H ∧ ∀ j : ℕ, 0 < j → j < r → b (n-(j:ℤ)*m) ∈ H := by
  have aux : ∀ N : ℕ, ∀ n : ℤ, n < (N:ℤ) → b n ∉ H →
      b n-1 ∈ H ∧ ∀ j : ℕ, 0 < j → j < r → b (n-(j:ℤ)*m) ∈ H := by
    intro N
    induction N with
    | zero =>
      intro n hn a
      exact (a (by rw [neg n (by omega)];exact H.zero_mem)).elim
    | succ N ih =>
      intro n hn a
      let D := (range r).erase 0
      let f := fun j : ℕ => b (n-(j:ℤ)*m)
      have bn : 0 < b n := (nn n).lt_of_ne (by intro e;apply a;rw [← e];exact H.zero_mem)
      have eq : b n + (∑ j ∈ D, f j) + E n = 1 := by
        have t := digits n
        dsimp only at t
        rw [← add_sum_erase _ _ (mem_range.mpr rp),Nat.cast_zero,zero_mul,sub_zero] at t
        exact t.resolve_left (by
          change b n + (∑ j ∈ D, f j) + E n ≠ 0
          exact (add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg bn (sum_nonneg (fun j _ => nn _))) (er n)).ne')
      have prev (j : ℕ) (hj : j ∈ D) (h : f j ∉ H) :
          f j-1 ∈ H ∧ ∀ k : ℕ, 0 < k → k < r → b (n-(j:ℤ)*m-(k:ℤ)*m) ∈ H := by
        have jp : 0 < j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
        have lt : 0 < (j:ℤ)*m := by positivity
        exact ih _ (by omega) h
      have distinct (j k : ℕ) (hj : j ∈ D) (hk : k ∈ D) (lt : j < k) (z : f j ∉ H) :
          f k ∈ H := by
        have kr := mem_range.mp (mem_erase.mp hk).2
        have u := (prev j hj z).2 (k-j) (by omega) (by omega)
        rw [Nat.cast_sub lt.le,sub_mul,show n-(j:ℤ)*m-((k:ℤ)*m-(j:ℤ)*m)=n-(k:ℤ)*m by ring] at u
        exact u
      have all (j : ℕ) (hj : j ∈ D) : f j ∈ H := by
        by_contra bad
        have other : (∑ k ∈ D.erase j, f k) ∈ H := by
          apply H.sum_mem
          intro k hk
          obtain ⟨ne,kd⟩ := mem_erase.mp hk
          rcases lt_or_gt_of_ne ne with lt|gt
          · by_contra kbad
            exact bad (distinct k j kd hj lt kbad)
          exact distinct j k hj kd gt bad
        have u := H.add_mem (H.add_mem (prev j hj bad).1 other) (mem n)
        rw [← add_sum_erase _ _ hj] at eq
        apply a
        rw [show b n = -(f j-1+(∑ k ∈ D.erase j, f k)+E n) by linarith only [eq]]
        exact H.neg_mem u
      constructor
      · rw [show b n-1 = -((∑ j ∈ D, f j)+E n) by linarith only [eq]]
        exact H.neg_mem (H.add_mem (H.sum_mem all) (mem n))
      · intro j jp jr
        exact all j (mem_erase.mpr ⟨jp.ne',mem_range.mpr jr⟩)
  exact fun n a => aux (n.toNat+1) n (by omega) a

end ProgressionUnits

/- Each mark must point to another mark, and the origin cannot be hit. -/
namespace ProgressionUnits
open Finset

/-- Any additive subgroup containing all exceptional row contributions must contain 1. -/
theorem one_mem {m : ℤ} {r : ℕ} {b E : ℤ → ℝ}
    (H : AddSubgroup ℝ) (mp : 0 < m) (rp : 0 < r)
    (neg : ∀ n < 0, b n = 0) (nn : ∀ n, 0 ≤ b n)
    (b0 : b 0 = 1) (finite : ∃ M : ℤ, ∀ n > M, b n = 0)
    (er : ∀ n, 0 ≤ E n) (mem : ∀ n, E n ∈ H)
    (p : ℤ) (has : ∀ n, 0 < b n → 0 < E (n+p))
    (digits : ∀ n, let u := (∑ j ∈ range r, b (n-(j:ℤ)*m))+E n
                   u = 0 ∨ u = 1) : (1:ℝ) ∈ H := by
  classical
  by_contra one
  obtain ⟨M,top⟩ := finite
  let A := (Icc (0:ℤ) M).filter (fun n => b n ∉ H)
  have mark (n : ℤ) : n ∈ A ↔ b n ∉ H := by
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,h⟩⟩
    · exact le_of_not_gt fun e => h (by rw [neg _ e];exact H.zero_mem)
    · exact le_of_not_gt fun e => h (by rw [top _ e];exact H.zero_mem)
  have first : (0:ℤ) ∈ A := (mark _).mpr (by rw [b0];exact one)
  have image (n : ℤ) (hn : n ∈ A) :
      ∃ j : ℕ, j < r ∧ n+p-(j:ℤ)*m ∈ A.erase 0 := by
    have bn : 0 < b n := (nn n).lt_of_ne (by
      intro e;apply (mark _).mp hn;rw [← e];exact H.zero_mem)
    have ep := has _ bn
    have eq : (∑ j ∈ range r, b (n+p-(j:ℤ)*m))+E (n+p) = 1 :=
      (digits _).resolve_left (add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => nn _) ep).ne'
    have existsMark : ∃ j ∈ range r, b (n+p-(j:ℤ)*m) ∉ H := by
      by_contra! none
      exact one (eq ▸ H.add_mem (H.sum_mem none) (mem (n+p)))
    obtain ⟨j,hj,mk⟩ := existsMark
    refine ⟨j,mem_range.mp hj,mem_erase.mpr ⟨?_,(mark _).mpr mk⟩⟩
    intro z
    have q := single_le_sum (f:=fun i : ℕ => b (n+p-(i:ℤ)*m)) (fun _ _ => nn _) hj
    rw [z,b0] at q
    linarith only [q,eq,ep]
  choose! j jr intoA using image
  let f := fun n => n+p-(j n:ℤ)*m
  have sep := isolated H mp rp neg nn er mem digits
  have order (n k : ℤ) (hn : n ∈ A) (hk : k ∈ A) (same : f n = f k) : j n ≤ j k := by
    by_contra! lt
    have r' := jr n hn
    have q := (sep n ((mark _).mp hn)).2 (j n-j k) (by omega) (by omega)
    unfold f at same
    rw [Nat.cast_sub lt.le,sub_mul,show n-((j n:ℤ)*m-(j k:ℤ)*m)=k by linarith only [same]] at q
    exact (mark _).mp hk q
  have inj : Set.InjOn f ↑A := by
    intro n hn k hk same
    have e := (order n k hn hk same).antisymm (order k n hk hn same.symm)
    unfold f at same
    rw [e] at same
    omega
  have le : A.card ≤ (A.erase 0).card := card_le_card_of_injOn f (fun i h => intoA i h) inj
  exact (not_le_of_gt (card_erase_lt_of_mem first)) le

end ProgressionUnits

/- The progression may have any number of exceptional terms in any positions. -/
namespace ProgressionUnits
open Polynomial Finset

theorem convolution {m r : ℕ} {P Q F : ℝ[X]} (mp : 0 < m) (rp : 0 < r)
    (shape : P = (∑ j ∈ range r, X^(j*m)) + F) (ne : F ≠ 0) (fnn : ∀ i, 0 ≤ F.coeff i)
    (b0 : Q.coeff 0 = 1) (nn : ∀ i, 0 ≤ Q.coeff i)
    (binary : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)
    (H : AddSubgroup ℝ) (mem : ∀ i, (F*Q).coeff i ∈ H) :
    (1:ℝ) ∈ H := by
  let b := fun n : ℤ => if n < 0 then 0 else Q.coeff n.toNat
  let E := fun n : ℤ => if n < 0 then 0 else (F*Q).coeff n.toNat
  have neg (n : ℤ) (hn : n < 0) : b n = 0 := if_pos hn
  have nonneg (n : ℤ) : 0 ≤ b n := by
    unfold b;split
    · exact le_rfl
    · exact nn _
  have ib : b 0 = 1 := by simp [b,b0]
  have finite : ∃ M : ℤ, ∀ n > M, b n = 0 := by
    refine ⟨Q.natDegree,?_⟩
    intro i hi
    unfold b
    rw [if_neg (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have pc (u : ℕ × ℕ) : 0 ≤ F.coeff u.1 * Q.coeff u.2 := mul_nonneg (fnn _) (nn _)
  have er (n : ℤ) : 0 ≤ E n := by
    unfold E;split
    · exact le_rfl
    rw [coeff_mul]
    exact sum_nonneg (fun u _ => pc u)
  have em (n : ℤ) : E n ∈ H := by
    unfold E;split
    · exact H.zero_mem
    exact mem _
  let p := F.natDegree
  have fp : 0 < F.coeff p := (fnn _).lt_of_ne (leadingCoeff_ne_zero.mpr ne).symm
  have has (n : ℤ) (a : 0 < b n) : 0 < E (n+p) := by
    have np : 0 ≤ n := le_of_not_gt (by intro z;rw [neg _ z] at a;exact lt_irrefl _ a)
    unfold b at a
    rw [if_neg (by omega)] at a
    unfold E
    rw [if_neg (by omega),coeff_mul]
    exact (mul_pos fp a).trans_le
      (single_le_sum (f:=fun u : ℕ × ℕ => F.coeff u.1 * Q.coeff u.2) (fun u _ => pc u)
        (show (p,n.toNat) ∈ antidiagonal (n+(p:ℤ)).toNat by rw [HasAntidiagonal.mem_antidiagonal];dsimp;omega))
  refine one_mem (m:=(m:ℤ)) H (by omega) rp neg nonneg ib finite er em p has ?_
  intro n
  dsimp only
  by_cases hn : n < 0
  · have z (j : ℕ) (_ : j ∈ range r) : b (n-(j:ℤ)*m) = 0 := by
      have v : (0:ℤ) ≤ (j:ℤ)*m := by positivity
      exact neg _ (by omega)
    left
    rw [sum_eq_zero z,zero_add]
    exact if_pos hn
  have a (j : ℕ) : (X^(j*m)*Q).coeff n.toNat = b (n-(j:ℤ)*m) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | congr 1;omega
  have y := binary n.toNat
  rw [shape,add_mul,Finset.sum_mul,coeff_add,finsetSum_coeff] at y
  have ec : E n = (F*Q).coeff n.toNat := if_neg hn
  simp only [a,← ec] at y
  exact y

theorem coeff_integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have liftsZ : P * Q ∈ lifts (algebraMap ℤ ℝ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases binary i with e|e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp liftsZ
  have rm : R.Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff.mpr (by rw [hR];exact hp.mul hq)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ rm hp _ n
  rw [hR]
  exact dvd_mul_right _ _

theorem criterion {m r : ℕ} {P Q F : ℝ[X]} (mp : 0 < m) (rp : 0 < r)
    (shape : P = (∑ j ∈ range r, X^(j*m)) + F) (ne : F ≠ 0) (fnn : ∀ i, 0 ≤ F.coeff i)
    (hp : P.Monic) (hq : Q.Monic) (b0 : Q.coeff 0 = 1) (nn : ∀ i, 0 ≤ Q.coeff i)
    (binary : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)
    (H : AddSubgroup ℝ) (mem : ∀ i x, IsIntegral ℤ x → F.coeff i*x ∈ H) :
    (1:ℝ) ∈ H := by
  apply convolution mp rp shape ne fnn b0 nn binary H
  intro i
  rw [coeff_mul]
  apply H.sum_mem
  intro j _
  apply mem
  exact coeff_integral hq hp (by rw [mul_comm];exact binary) _

end ProgressionUnits

/- The exceptional coefficients generate the unit ideal. -/
namespace ProgressionUnits
open Finset Polynomial

theorem unit_ideal {m r : ℕ} {P Q F : ℝ[X]} (mp : 0 < m) (rp : 0 < r)
    (shape : P = (∑ j ∈ range r, X^(j*m)) + F) (ne : F ≠ 0) (fnn : ∀ i, 0 ≤ F.coeff i)
    (hp : P.Monic) (hq : Q.Monic) (b0 : Q.coeff 0 = 1) (nn : ∀ i, 0 ≤ Q.coeff i)
    (binary : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) :
    ∃ f : ℕ → integralClosure ℤ ℝ, (∀ i, (f i:ℝ) = F.coeff i) ∧
      Ideal.span (Set.range f) = ⊤ := by
  let R := integralClosure ℤ ℝ
  have ip (i) : IsIntegral ℤ (P.coeff i) := coeff_integral hp hq binary i
  have irr (i) : IsIntegral ℤ (F.coeff i) := by
    have a := ip i
    rw [shape,coeff_add,finsetSum_coeff] at a
    have q : IsIntegral ℤ (∑ j ∈ range r, ((X:ℝ[X])^(j*m)).coeff i) := by
      apply IsIntegral.sum
      intro j _
      rw [coeff_X_pow]
      split
      · exact (integralClosure ℤ ℝ).one_mem
      · exact (integralClosure ℤ ℝ).zero_mem
    simpa only [add_sub_cancel_left] using a.sub q
  let f : ℕ → R := fun i => ⟨F.coeff i,irr i⟩
  refine ⟨f,fun _ => rfl,?_⟩
  let I := Ideal.span (Set.range f)
  let H := I.toAddSubgroup.map R.val.toAddMonoidHom
  have h : (1:ℝ) ∈ H := by
    refine criterion mp rp shape ne fnn hp hq b0 nn binary H ?_
    intro i x hx
    let y : R := ⟨x,hx⟩
    have fi : f i ∈ I := Ideal.subset_span (Set.mem_range_self _)
    exact AddSubgroup.mem_map.mpr ⟨f i*y,I.mul_mem_right y fi,rfl⟩
  obtain ⟨z,hz,eq⟩ := AddSubgroup.mem_map.mp h
  have z1 : z = 1 := Subtype.ext eq
  exact I.eq_top_iff_one.mpr (z1 ▸ (show z ∈ I from hz))

theorem reciprocal {m r p : ℕ} {P Q : ℝ[X]} {t : ℝ} (mp : 0 < m) (rp : 0 < r)
    (tp : 0 < t) (shape : P = (∑ j ∈ range r, X^(j*m)) + C t * X^p)
    (hp : P.Monic) (hq : Q.Monic) (b0 : Q.coeff 0 = 1) (nn : ∀ i, 0 ≤ Q.coeff i)
    (binary : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) :
    IsIntegral ℤ t⁻¹ := by
  let H := (integralClosure ℤ ℝ).toSubring.toAddSubgroup.comap (AddMonoidHom.mulRight t⁻¹)
  have ne : (C t * X^p : ℝ[X]) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr tp.ne') (pow_ne_zero _ X_ne_zero)
  have pos (i : ℕ) : 0 ≤ (C t * X^p).coeff i := by
    rw [coeff_C_mul,coeff_X_pow];split <;> simp [tp.le]
  have h : (1:ℝ) ∈ H := by
    refine criterion mp rp shape ne pos hp hq b0 nn binary H ?_
    intro i x hx
    change IsIntegral ℤ ((C t*X^p).coeff i*x*t⁻¹)
    rw [coeff_C_mul,coeff_X_pow]
    split
    · rw [mul_one,mul_right_comm,mul_inv_cancel₀ tp.ne',one_mul]
      exact hx
    · rw [mul_zero,zero_mul,zero_mul];exact (integralClosure ℤ ℝ).zero_mem
  change IsIntegral ℤ ((1:ℝ)*t⁻¹) at h
  rwa [one_mul] at h

end ProgressionUnits

namespace Spaced

namespace Matches
variable {t s x y z w : ℝ} {T N : ℤ}

theorem zero : (∃ u v : ℤ, 0 = (u:ℝ)+v*t ∧ 0 = (u:ℝ)+v*s) := ⟨0,0, by simp⟩
theorem one : (∃ u v : ℤ, 1 = (u:ℝ)+v*t ∧ 1 = (u:ℝ)+v*s) := ⟨1,0, by simp⟩

theorem add (h : (∃ u v : ℤ, x = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s)) (g : (∃ u v : ℤ, z = (u:ℝ)+v*t ∧ w = (u:ℝ)+v*s)) :
    (∃ u v : ℤ, (x+z) = (u:ℝ)+v*t ∧ (y+w) = (u:ℝ)+v*s) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := g
  refine ⟨a+c,b+d,?_⟩
  push_cast; constructor <;> ring

theorem sub (h : (∃ u v : ℤ, x = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s)) (g : (∃ u v : ℤ, z = (u:ℝ)+v*t ∧ w = (u:ℝ)+v*s)) :
    (∃ u v : ℤ, (x-z) = (u:ℝ)+v*t ∧ (y-w) = (u:ℝ)+v*s) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := g
  refine ⟨a-c,b-d,?_⟩
  push_cast; constructor <;> ring

theorem mul (h : (∃ u v : ℤ, x = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s)) (ht : t+s = T) (hn : t*s = N) :
    (∃ u v : ℤ, (t*x) = (u:ℝ)+v*t ∧ (s*y) = (u:ℝ)+v*s) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨-(b*N),a+b*T,?_⟩
  push_cast
  rw [← ht,← hn]
  constructor <;> ring

theorem unique (h : (∃ u v : ℤ, x = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s)) (g : (∃ u v : ℤ, x = (u:ℝ)+v*t ∧ z = (u:ℝ)+v*s)) (irr : Irrational t) :
    y = z := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,e,rfl⟩ := g
  by_cases q : b = d
  · subst d
    linarith
  exfalso
  apply (irrational_iff_ne_rational t).mp irr (c-a) (b-d) (by omega)
  rw [eq_div_iff (by exact_mod_cast (by omega : b-d ≠ 0) : (↑(b-d:ℤ):ℝ) ≠ 0)]
  push_cast
  linarith

theorem sum {f g : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, (∃ u v : ℤ, (f i) = (u:ℝ)+v*t ∧ (g i) = (u:ℝ)+v*s)) :
    (∃ u v : ℤ, (∑ i ∈ range n, f i) = (u:ℝ)+v*t ∧ (∑ i ∈ range n, g i) = (u:ℝ)+v*s) := by
  induction n with
  | zero => simpa using (zero (t:=t) (s:=s))
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact add (ih (fun i hi => h i (by omega))) (h n (by omega))

end Matches

section
variable {b : ℤ → ℝ} {r : ℕ} {m p : ℤ} {t s : ℝ}
variable {row : (ℤ → ℝ) → ℝ → ℤ → ℝ}
variable (d :
    (∀ (f : ℤ → ℝ) (x : ℝ) (n : ℤ), row f x n =
      (∑ j ∈ range r, f (n - (j : ℤ) * m)) + x * f (n-p)) ∧
    2 ≤ r ∧ 0 < p ∧ p < m ∧ 0 < t ∧ t < 1 ∧ (∀ n, 0 ≤ b n) ∧
    (∀ n, n < 0 → b n = 0) ∧ b 0 = 1 ∧ (∀ n, row b t n = 0 ∨ row b t n = 1))
include d

theorem slide (n : ℤ) :
    row b t n + b (n - (r:ℤ)*m) + t*b (n-m-p) =
    row b t (n-m) + b n + t*b (n-p) := by
  have rule := d.1
  have h := sum_range_succ (fun j : ℕ => b (n-(j:ℤ)*m)) r
  rw [sum_range_succ' _ r] at h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero] at h
  have g (i : ℕ) : n-((i:ℤ)+1)*m = n-m-(i:ℤ)*m := by ring
  simp_rw [g] at h
  simp only [rule]
  linarith only [h]

theorem lower (n : ℤ) (j : ℕ) (hj : j < r) :
    b (n-(j:ℤ)*m) + t*b (n-p) ≤ row b t n := by
  have ⟨rule, _, _, _, _, _, nn, _, _, _⟩ := And.intro d.1 d.2
  simp only [rule]
  exact add_le_add_left (single_le_sum (f:=fun i : ℕ => b (n - (i:ℤ)*m))
    (fun i _ => nn _) (mem_range.mpr hj)) _

theorem before_period (k : ℕ) (h : (k:ℤ)*p < (r:ℤ)*m) :
    0 < b ((k:ℤ)*p) ∧ ∀ j : ℕ, j < r → b ((k:ℤ)*p-m-(j:ℤ)*m) = 0 := by
  have ⟨_, lengthR, pPos, firstGap, tPos, tSmall, nn, negative, initial, binary⟩ := And.intro d.1 d.2
  have hm : 0 < m := pPos.trans firstGap
  have hr : 0 < r := by have := lengthR; omega
  induction k with
  | zero =>
    refine ⟨by simp [initial], ?_⟩
    intro j _
    apply negative
    have hh : 0 ≤ (j:ℤ)*m := by positivity
    simp only [Nat.cast_zero,zero_mul]
    omega
  | succ k ih =>
    obtain ⟨hpos,hzero⟩ := ih (by rw [Nat.cast_succ,add_mul,one_mul] at h; have := pPos; omega)
    let n : ℤ := (↑(k+1:ℕ))*p
    have hn : n-p = (k:ℤ)*p := by unfold n; push_cast; ring
    have hn' : n-m-p = (k:ℤ)*p-m-(↑(0:ℕ):ℤ)*m := by rw [sub_right_comm,hn];simp
    have before : b (n-m-p) = 0 := by rw [hn'];exact hzero 0 hr
    have rear : b (n-(r:ℤ)*m) = 0 := by
      apply negative
      exact sub_neg.mpr h
    have occupied : row b t n = 1 := by
      rcases binary n with e | e
      · have a := lower d n 0 hr
        rw [e, hn] at a
        have z := nn (n-(↑(0:ℕ):ℤ)*m)
        linarith only [a,z,mul_pos tPos hpos]
      · exact e
    have s := slide d n
    rw [occupied,rear,before,hn] at s
    have z : row b t (n-m) = 0 := by
      rcases binary (n-m) with e|e
      · exact e
      · linarith only [e,s,nn n,mul_pos tPos hpos]
    constructor
    · change 0 < b n
      have a := lower d ((k:ℤ)*p) 0 hr
      simp only [Nat.cast_zero,zero_mul,sub_zero] at a
      have hh : row b t ((k:ℤ)*p) ≤ 1 := by
        rcases binary ((k:ℤ)*p) with e|e <;> simp [e]
      have hb : b ((k:ℤ)*p) ≤ 1 := by
        linarith only [a,hh,mul_nonneg tPos.le (nn ((k:ℤ)*p-p))]
      have hlt := (mul_le_mul_of_nonneg_left hb tPos.le).trans_lt (by simpa using tSmall)
      linarith only [z,s,hlt]
    · intro j hj
      have a := lower d (n-m) j hj
      rw [z,before,mul_zero,add_zero] at a
      exact le_antisymm a (nn _)

theorem base (k : ℕ) (h : k ≤ r) :
    0 < b ((k:ℤ)*p) ∧ ∀ j : ℕ, j < r → b ((k:ℤ)*p-m-(j:ℤ)*m) = 0 := by
  have ⟨_, lengthR, pPos, firstGap, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  apply before_period d k
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (k:ℤ) ≤ r) pPos.le).trans_lt
    (mul_lt_mul_of_pos_left firstGap (by have := lengthR; omega))

theorem full (k j : ℕ) (h : k ≤ r) (hj : j < r) :
    row b t ((k:ℤ)*p+(j:ℤ)*m) = 1 := by
  have ⟨_, _, _, _, tPos, _, nn, _, _, binary⟩ := And.intro d.1 d.2
  have a := lower d ((k:ℤ)*p+(j:ℤ)*m) j hj
  rw [add_sub_cancel_right] at a
  rcases binary ((k:ℤ)*p+(j:ℤ)*m) with e|e
  · linarith only [a,e,(base d k h).1,mul_nonneg tPos.le (nn ((k:ℤ)*p+(j:ℤ)*m-p))]
  · exact e

theorem move (k j : ℕ) (hk : k+1 ≤ r) (hj : j+1 < r) :
    b ((↑(k+1:ℕ):ℤ)*p+(↑(j+1:ℕ):ℤ)*m) =
      t*(b ((k:ℤ)*p+(j:ℤ)*m) - b ((k:ℤ)*p+(↑(j+1:ℕ):ℤ)*m)) := by
  let n := (↑(k+1:ℕ):ℤ)*p+(↑(j+1:ℕ):ℤ)*m
  have e0 : n-m = (↑(k+1:ℕ):ℤ)*p+(j:ℤ)*m := by unfold n; push_cast; ring
  have e1 : n-p = (k:ℤ)*p+(↑(j+1:ℕ):ℤ)*m := by unfold n; push_cast; ring
  have e2 : n-m-p = (k:ℤ)*p+(j:ℤ)*m := by rw [e0]; push_cast; ring
  have e3 : n-(r:ℤ)*m = (↑(k+1:ℕ):ℤ)*p-m-(↑(r-j-2:ℕ):ℤ)*m := by
    unfold n
    rw [Nat.cast_sub (by omega : 2 ≤ r-j), Nat.cast_sub (by omega : j ≤ r)]
    push_cast; ring
  have s := slide d n
  have full' : row b t n = 1 := full d _ _ hk hj
  rw [full',e3,(base d (k+1) hk).2 _ (by omega),e2,e0,full d _ _ hk (by omega),e1] at s
  change b n = _
  linarith only [s]

theorem corner (j : ℕ) (hj : j < r) :
    b ((j:ℤ)*m) = if 0 = j then 1 else 0 := by
  have ⟨rule, _, _, _, tPos, _, nn, _, initial, _⟩ := And.intro d.1 d.2
  split
  · next h => subst j;simpa using initial
  · next h =>
    have hi : 0 < j := by omega
    have c := full d 0 j (Nat.zero_le _) hj
    simp only [rule, Nat.cast_zero,zero_mul,zero_add] at c
    have sum := sum_range_succ' (fun i : ℕ => b ((j:ℤ)*m-(i:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at sum
    rw [sum] at c
    simp only [Nat.cast_zero,zero_mul,sub_zero] at c
    have a := single_le_sum (s:=range (r-1))
      (f:=fun i : ℕ => b ((j:ℤ)*m-(↑(i+1:ℕ):ℤ)*m))
      (fun i _ => nn _) (mem_range.mpr (by omega : j-1 < r-1))
    rw [Nat.sub_add_cancel hi,sub_self,initial] at a
    apply le_antisymm _ (nn _)
    linarith only [a,c,mul_nonneg tPos.le (nn ((j:ℤ)*m-p))]

theorem fraction_large (k j : ℕ) (hk : 0 < k) (e : (k:ℤ)*p = (j:ℤ)*m) :
    r ≤ j := by
  have ⟨_, _, pPos, firstGap, _, _, _, _, _, _⟩ := And.intro d.1 d.2
  by_contra! small
  have mpos := pPos.trans firstGap
  have posk : 0 < (k:ℤ)*p := mul_pos (by exact_mod_cast hk) pPos
  have neq : 0 ≠ j := by intro z;rw [← z,Nat.cast_zero,zero_mul] at e;omega
  have hlt := mul_lt_mul_of_pos_right (by exact_mod_cast small : (j:ℤ) < r) mpos
  have h := (before_period d k (e.trans_lt hlt)).1
  rw [e,corner d j small,if_neg neq] at h
  exact lt_irrefl _ h

theorem diag (k j : ℕ) (h : k ≤ j) (hj : j < r) :
    b ((k:ℤ)*p+(j:ℤ)*m) = if k = j then t^k else 0 := by
  induction k generalizing j with
  | zero => simpa using corner d j hj
  | succ k ih =>
    obtain _|j := j
    · omega
    rw [move d k j (by omega) hj, ih j (by omega) (by omega), ih (j+1) (by omega) hj,
      if_neg (by omega : k ≠ j+1)]
    by_cases z : k = j
    · simp [z,pow_succ,mul_comm]
    · simp [z]

theorem subdiag (k : ℕ) (h : k < r) :
    b ((↑(k+1:ℕ):ℤ)*p+(k:ℤ)*m) = t^k * (1 - ((k:ℝ)+1)*t) := by
  have ⟨rule, lengthR, pPos, firstGap, _, _, _, negative, initial, _⟩ := And.intro d.1 d.2
  induction k with
  | zero =>
    have h1 : 1 ≤ r := by omega
    have hh : 1 < r := lengthR
    have s := slide d p
    have z := (base d 1 h1).2
    simp only [Nat.cast_one,one_mul] at z
    have a : b (p-(r:ℤ)*m) = 0 := by
      have e : p-(r:ℤ)*m = p-m-(↑(r-1:ℕ):ℤ)*m := by
        rw [Nat.cast_sub h1];push_cast;ring
      rw [e]; exact z _ (by omega)
    have hh0 : row b t (p-m) = 0 := by
      simp only [rule]
      rw [sum_eq_zero (fun i hi => z i (mem_range.mp hi)), negative _ (by have := pPos;have := firstGap;omega)]
      ring
    have hh1 := full d 1 0 h1 h
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul] at hh1
    rw [hh1,a,hh0,sub_self,initial,negative (p-m-p) (by have := pPos;have := firstGap;omega)] at s
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,pow_zero,zero_add]
    linarith only [s]
  | succ k ih =>
    rw [move d (k+1) k (by omega) h,ih (by omega),diag d (k+1) (k+1) le_rfl h, if_pos rfl]
    push_cast
    rw [pow_succ]
    ring

theorem bound : (r:ℝ)*t ≤ 1 := by
  have ⟨_, lengthR, _, _, tPos, _, nn, _, _, _⟩ := And.intro d.1 d.2
  have h : 1 ≤ r := by have := lengthR; omega
  have z := subdiag d (r-1) (by omega)
  have a := nn ((↑(r-1+1:ℕ):ℤ)*p+(↑(r-1:ℕ):ℤ)*m)
  rw [z,Nat.cast_sub h,Nat.cast_one,sub_add_cancel] at a
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right a (pow_pos tPos _))

variable {T N : ℤ} (ht : t+s = T) (hn : t*s = N)

theorem digit (s : ℝ) (n : ℤ) :
    (∃ u v : ℤ, (row b t n) = (u:ℝ)+v*t ∧ (row b t n) = (u:ℝ)+v*s) := by
  have ⟨_, _, _, _, _, _, _, _, _, binary⟩ := And.intro d.1 d.2
  rcases binary n with h|h
  · rw [h];exact Matches.zero
  · rw [h];exact Matches.one

include ht hn in
theorem conjugate (n : ℤ) : ∃ y : ℝ, (∃ u v : ℤ, (b n) = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s) := by
  have ⟨rule, lengthR, pPos, firstGap, _, _, _, negative, _, _⟩ := And.intro d.1 d.2
  suffices aux : ∀ k : ℕ, ∀ i : ℤ, i < (k:ℤ) → ∃ y : ℝ, (∃ u v : ℤ, (b i) = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s) from
    aux (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [negative i (by omega)]
    exact ⟨0,Matches.zero⟩
  | succ k ih =>
    intro i hi
    have hm := pPos.trans firstGap
    have hp := pPos
    have hl (j : ℕ) : ∃ y : ℝ, (∃ u v : ℤ, (b (i-(↑(j+1:ℕ):ℤ)*m)) = (u:ℝ)+v*t ∧ y = (u:ℝ)+v*s) := by
      have z : 0 < (↑(j+1:ℕ):ℤ)*m := by positivity
      exact ih _ (by omega)
    choose g hg using hl
    obtain ⟨u,hu⟩ := ih (i-p) (by omega)
    have hpos : 1 ≤ r := by have := lengthR;omega
    have hsum := Matches.sum (n:=r-1) (fun j _ => hg j)
    have a := Matches.sub (Matches.sub (digit d s i) (Matches.mul hu ht hn)) hsum
    simp only [rule] at a
    have expand := sum_range_succ' (fun j : ℕ => b (i-(j:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel hpos] at expand
    rw [add_sub_cancel_right,expand] at a
    simp only [Nat.cast_zero,zero_mul,sub_zero,add_sub_cancel_left] at a
    exact ⟨_,a⟩

include ht hn in
theorem map_rows (irr : Irrational t) {g : ℤ → ℝ} (map : ∀ i, (∃ u v : ℤ, (b i) = (u:ℝ)+v*t ∧ (g i) = (u:ℝ)+v*s))
    (n : ℤ) : row g s n = row b t n := by
  have rule := d.1
  have a := Matches.add (Matches.sum (n:=r) (fun j _ => map (n-(j:ℤ)*m))) (Matches.mul (map (n-p)) ht hn)
  rw [← rule b t n,← rule g s n] at a
  exact Matches.unique a (digit d s n) irr

/- The diameter argument for conjugates of a trinomial in Baravelli,
hexagon:2611.00674v2, Section 1, here with r summands in each row. -/
include ht hn in
theorem diameter (irr : Irrational t) (finite : ∃ M : ℤ, ∀ n, M < n → b n = 0) :
    |s| ≤ (r:ℝ) := by
  have ⟨rule, lengthR, pPos, _, tPos, _, nn, negative, initial, binary⟩ := And.intro d.1 d.2
  choose g hg using conjugate d ht hn
  have z {i : ℤ} (hi : b i = 0) : g i = 0 := by
    have a := hg i
    rw [hi] at a
    exact Matches.unique a Matches.zero irr
  have o : g 0 = 1 := by
    have a := hg 0
    rw [initial] at a
    exact Matches.unique a Matches.one irr
  obtain ⟨M,hM⟩ := finite
  have hp := pPos
  let D := insert 0 ((Icc (0:ℤ) M).image g)
  have mem (n : ℤ) : g n ∈ D := by
    by_cases i : n < 0
    · rw [z (negative n i)];exact mem_insert_self _ _
    by_cases j : M < n
    · rw [z (hM n j)];exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem g (mem_Icc.mpr (by omega)))
  have h0 : 0 ∈ D := mem_insert_self _ _
  have h1 : 1 ∈ D := o ▸ mem 0
  have ne : D.Nonempty := ⟨0,h0⟩
  obtain ⟨u,hu,hu'⟩ := exists_min_image D id ne
  obtain ⟨v,hv,hv'⟩ := exists_max_image D id ne
  have low : ∀ x ∈ D, u ≤ x := hu'
  have high : ∀ x ∈ D, x ≤ v := hv'
  have gap : 0 < v-u := by linarith only [low _ h0,high _ h1]
  have row_one (x : ℝ) (hx : x ∈ D) : ∃ n : ℤ, g (n-p) = x ∧ row g s n = 1 := by
    by_cases xz : x = 0
    · refine ⟨0,?_,?_⟩
      · rw [xz];exact z (negative _ (by omega))
      · rw [map_rows d ht hn irr hg]
        have a := full d 0 0 (Nat.zero_le _) (by have := lengthR;omega)
        simpa using a
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp hx).resolve_left xz)
    refine ⟨i+p,by rw [add_sub_cancel_right],?_⟩
    rw [map_rows d ht hn irr hg]
    have pos : 0 < b i := (nn i).lt_of_ne (fun e => xz (z e.symm))
    have m0 := lower d (i+p) 0 (by have := lengthR;omega)
    rw [add_sub_cancel_right] at m0
    rcases binary (i+p) with e|e
    · linarith only [e,m0,nn (i+p-(↑(0:ℕ):ℤ)*m),mul_pos tPos pos]
    · exact e
  have bounds (x : ℝ) (hx : x ∈ D) :
      (r:ℝ)*u ≤ 1 - s*x ∧ 1 - s*x ≤ (r:ℝ)*v := by
    obtain ⟨n,hnx,hr⟩ := row_one x hx
    rw [rule] at hr
    rw [hnx] at hr
    have lo := card_nsmul_le_sum (range r) (fun j : ℕ => g (n-(j:ℤ)*m)) u
      (fun j _ => low _ (mem _))
    have hi := sum_le_card_nsmul (range r) (fun j : ℕ => g (n-(j:ℤ)*m)) v
      (fun j _ => high _ (mem _))
    rw [card_range,nsmul_eq_mul] at lo hi
    rw [← eq_sub_of_add_eq hr]
    exact ⟨lo,hi⟩
  obtain ⟨lu,uu⟩ := bounds u hu
  obtain ⟨lv,uv⟩ := bounds v hv
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ gap <;> linarith only [lu,uu,lv,uv]

include ht hn in
theorem no_quad (irr : Irrational t) (finite : ∃ M : ℤ, ∀ n, M < n → b n = 0) : False := by
  have ⟨_, lengthR, _, _, tPos, _, _, _, _, _⟩ := And.intro d.1 d.2
  have h := diameter d ht hn irr finite
  have strict : (r:ℝ)*t < 1 := by
    refine (bound d).lt_of_ne (fun e => ?_)
    have nz : (r:ℝ) ≠ 0 := by exact_mod_cast (by have := lengthR;omega : r ≠ 0)
    apply irr.ne_rat (1/(r:ℚ))
    push_cast
    exact (eq_div_iff nz).mpr (by rwa [mul_comm])
  have lt : |(N:ℝ)| < 1 := by
    rw [← hn, abs_mul, abs_of_pos tPos,mul_comm]
    exact (mul_le_mul_of_nonneg_right h tPos.le).trans_lt strict
  have nz : N ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at hn
    have sz := (mul_eq_zero.mp hn).resolve_left tPos.ne'
    rw [sz,add_zero] at ht
    exact irr.ne_rat (T:ℚ) (by simpa using ht)
  have ge : (1:ℝ) ≤ |(N:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  exact not_lt_of_ge ge lt

end
end Spaced

/- ## Finite averaging and the sum of squared coefficients -/
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate Pointwise

@[local simp] theorem evT (z : ℂˣ) (n : ℤ) : eval₂ (RingHom.id ℂ) z (T n) = (z:ℂ)^n := by
  simp [eval₂_T,Units.val_zpow_eq_zpow_val]

@[local simp] theorem evC (z : ℂˣ) (c : ℂ) : eval₂ (RingHom.id ℂ) z (C c) = c := by
  simp

theorem flip (n : ℤ) (ne : n ≠ 0) : ∃ z : ℂˣ, ‖(z:ℂ)‖=1 ∧ (z:ℂ)^n = -1 := by
  let w : ℂ := ((Real.pi:ℂ)*Complex.I) / n
  refine ⟨Units.mk0 (Complex.exp w) (Complex.exp_ne_zero _),?_,?_⟩
  · change ‖Complex.exp w‖ = 1
    rw [Complex.norm_exp]
    simp [w,div_eq_mul_inv,Complex.mul_re]
  · change Complex.exp w ^ n = -1
    rw [← Complex.exp_int_mul]
    unfold w
    rw [mul_div_cancel₀ _ (by exact_mod_cast ne : (n:ℂ) ≠ 0),Complex.exp_pi_mul_I]

theorem average {α : Type*} (s : Finset α) (f : α → ℤ) (g : α → ℂ) (M : ℝ)
    (h : ∀ z : ℂˣ, ‖(z:ℂ)‖ = 1 → (∑ i ∈ s, g i * (z:ℂ)^(f i)).re ≤ M) :
    (∑ i ∈ s, if f i = 0 then g i else 0).re ≤ M := by
  classical
  induction s using Finset.induction_on generalizing g M with
  | empty => simpa using h 1 (by simp)
  | @insert i s he ih =>
    simp only [sum_insert he,Complex.add_re] at h ⊢
    by_cases hz : f i = 0
    · simp only [hz,zpow_zero,mul_one,if_true] at h ⊢
      exact add_le_of_le_sub_left (ih g (M-(g i).re) (fun z z1 => by linarith [h z z1]))
    obtain ⟨w,hw,flipw⟩ := flip (f i) hz
    let G := fun j => (g j + g j*(w:ℂ)^(f j))/2
    have b : (∑ j ∈ s, if f j = 0 then G j else 0).re ≤ M := by
      apply ih
      intro z z1
      have a := h z z1
      have c := h (w*z) (by simp [hw,z1])
      rw [Units.val_mul,mul_zpow,flipw,neg_one_mul,mul_neg,Complex.neg_re] at c
      have e : (∑ j ∈ s, G j * (z:ℂ)^(f j)) =
          ((∑ j ∈ s, g j * (z:ℂ)^(f j)) + ∑ j ∈ s, g j * ((↑(w*z):ℂ)^(f j)))/2 := by
        rw [← sum_add_distrib,Finset.sum_div]
        apply sum_congr rfl
        intro j _
        rw [Units.val_mul,mul_zpow]
        unfold G
        ring
      rw [e,Complex.div_ofNat_re,Complex.add_re]
      simp only [Units.val_mul] at *
      linarith
    have e : (∑ j ∈ s, if f j = 0 then G j else 0) =
        ∑ j ∈ s, if f j = 0 then g j else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : f j = 0 <;> simp [hj,G]
    rw [e] at b
    simpa [hz] using b

theorem expand (P : (LaurentPolynomial ℂ)) (z : ℂˣ) :
    eval₂ (RingHom.id ℂ) z P = ∑ i ∈ P.coeff.support, P.coeff i * (z:ℂ)^i := by
  have e : P = ∑ i ∈ P.coeff.support, C (P.coeff i) * T i := by
    ext i
    simp [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      Finsupp.single_apply,Finset.sum_ite_eq',Finsupp.mem_support_iff]
  conv_lhs => rw [e]
  simp

theorem conjpow (z : ℂ) (hz : ‖z‖=1) (j : ℤ) : conj (z^j) = z^(-j) := by
  rw [zpow_neg]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,hz,one_zpow,one_pow,Complex.ofReal_one]

theorem energy (P : (LaurentPolynomial ℂ)) (M : ℝ) (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖ ≤ M) :
    (∑ i ∈ P.coeff.support, ‖P.coeff i‖^2) ≤ M^2 := by
  let s := P.coeff.support
  let f := fun a : ℤ × ℤ => a.1-a.2
  let g := fun a : ℤ × ℤ => P.coeff a.1 * conj (P.coeff a.2)
  have a : (∑ i ∈ s ×ˢ s, if f i = 0 then g i else 0).re ≤ M^2 := by
    apply average
    intro z hz
    have e : (∑ i ∈ s ×ˢ s, g i * (z:ℂ)^f i) = eval₂ (RingHom.id ℂ) z P * conj (eval₂ (RingHom.id ℂ) z P) := by
      rw [sum_product,expand,map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [g,f,map_mul,conjpow _ hz,zpow_sub₀ (Units.ne_zero z),zpow_neg,div_eq_mul_inv]
      ring
    rw [e,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) _
  rw [sum_product] at a
  have e (i : ℤ) (hi : i ∈ s) :
      (∑ j ∈ s, if f (i,j) = 0 then g (i,j) else 0) = ((‖P.coeff i‖^2 : ℝ):ℂ) := by
    simp [f,g,sub_eq_zero,hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl e, ← Complex.ofReal_sum, Complex.ofReal_re] at a
  exact a
theorem product_coeff (P Q : (LaurentPolynomial ℂ)) (n : ℤ) :
    (P*Q).coeff n = ∑ i ∈ P.coeff.support, P.coeff i * Q.coeff (n-i) := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  apply sum_congr rfl
  intro i _
  by_cases h : n-i ∈ Q.coeff.support
  · rw [sum_eq_single_of_mem (n-i) h]
    · rw [if_pos (by omega)]
    · intro j _ ne
      exact if_neg (by omega)
  · rw [Finsupp.notMem_support_iff.mp h,mul_zero]
    apply sum_eq_zero
    intro j hj
    exact if_neg (by intro e;exact h ((show j=n-i by omega) ▸ hj))

theorem cost (P Q : (LaurentPolynomial ℂ)) (n : ℤ) (M : ℝ) (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖ ≤ M)
    (small : ∀ i, ‖Q.coeff i‖ ≤ 1) :
    ‖(P*Q).coeff n‖ ^ 2 ≤ (P.coeff.support.card:ℝ) * M^2 := by
  rw [product_coeff]
  have h1 : ‖∑ i ∈ P.coeff.support, P.coeff i * Q.coeff (n-i)‖ ≤
      ∑ i ∈ P.coeff.support, ‖P.coeff i‖ := by
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun i _ => by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (small _)
  have h2 := sum_mul_sq_le_sq_mul_sq P.coeff.support (fun _ => (1:ℝ)) (fun i => ‖P.coeff i‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (h2.trans (mul_le_mul_of_nonneg_left (energy P M h) (by positivity)))

theorem pointwise (P : (LaurentPolynomial ℂ)) (M : ℝ) (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖ ≤ M)
    (n : ℤ) : ‖P.coeff n‖ ≤ M := by
  have h0 := (norm_nonneg _).trans (h 1 (by simp))
  by_cases mem : n ∈ P.coeff.support
  · exact le_of_sq_le_sq ((single_le_sum (f := fun i => ‖P.coeff i‖ ^ 2)
        (fun i _ => sq_nonneg _) mem).trans (energy P M h)) h0
  · rw [Finsupp.notMem_support_iff.mp mem,norm_zero];exact h0

theorem ev_bound (P : (LaurentPolynomial ℂ)) (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    ‖eval₂ (RingHom.id ℂ) z P‖ ≤ ∑ i ∈ P.coeff.support, ‖P.coeff i‖ := by
  rw [expand]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum (fun i _ => by rw [norm_mul,norm_zpow,hz,one_zpow,mul_one])

theorem coeff_shift (P : (LaurentPolynomial ℂ)) (k n : ℤ) :
    (T k*P).coeff n = P.coeff (n-k) := by
  rw [product_coeff, sum_eq_single k]
  · simp
  · intro i _ ne
    simp [ne.symm]
  · intro hk
    simp [Finsupp.mem_support_iff] at hk

theorem coeff_scalar (P : (LaurentPolynomial ℂ)) (x : ℂ) (n : ℤ) :
    (C x*P).coeff n = x * P.coeff n := by
  rw [product_coeff, sum_eq_single 0]
  · simp
  · intro i _ ne
    simp [ne]
  · intro hk
    simp [Finsupp.mem_support_iff] at hk
    simp [hk]

end StripEstimate

/- ## Counting terms in three directions -/
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate Pointwise

section
variable {m d p : ℤ} {box : ℕ → ℕ → (LaurentPolynomial ℂ) → Prop}
variable (bx : ∀ a b P, box a b P ↔
  ∀ n ∈ P.coeff.support, ∃ i j k : ℤ,
    (-(a:ℤ) ≤ i ∧ i ≤ b) ∧ (-(a:ℤ) ≤ j ∧ j ≤ b) ∧ (-(a:ℤ) ≤ k ∧ k ≤ b) ∧
    i*m+j*d+k*p = n)
include bx

variable {a b c e : ℕ} {P Q : (LaurentPolynomial ℂ)}

theorem widen (h : box a b P) (l : a ≤ c) (r : b ≤ e) : box c e P := by
  rw [bx]
  intro n hn
  obtain ⟨i,j,k,x,y,z,t⟩ := (bx _ _ _).mp h n hn
  exact ⟨i,j,k,by omega,by omega,by omega,t⟩

theorem boxConst (x : ℂ) : box a b (C x) := by
  rw [bx]
  intro n hn
  have h := Finsupp.mem_support_iff.mp hn
  by_cases z : n=0
  · exact ⟨0,0,0,by omega,by omega,by omega,by simp [z]⟩
  · simp [z] at h

theorem boxOne : box a b 1 := by simpa using (boxConst bx (a:=a) (b:=b) 1)

theorem boxT {n i j k : ℤ} (x : -(a:ℤ) ≤ i ∧ i ≤ b) (y : -(a:ℤ) ≤ j ∧ j ≤ b)
    (z : -(a:ℤ) ≤ k ∧ k ≤ b) (t : i*m+j*d+k*p=n) : box a b (T n) := by
  rw [bx]
  intro u hu
  have h := Finsupp.mem_support_iff.mp hu
  by_cases e : n = u
  · exact ⟨i,j,k,x,y,z,t.trans e⟩
  · simp [e] at h

theorem boxAdd (h : box a b P) (g : box a b Q) : box a b (P+Q) := by
  rw [bx]
  intro n hn
  by_cases mem : n ∈ P.coeff.support
  · exact (bx _ _ _).mp h n mem
  apply (bx _ _ _).mp g
  have l := Finsupp.notMem_support_iff.mp mem
  simpa [Finsupp.mem_support_iff,l] using hn

theorem boxSub (h : box a b P) (g : box a b Q) : box a b (P-Q) := by
  rw [bx]
  intro n hn
  by_cases mem : n ∈ P.coeff.support
  · exact (bx _ _ _).mp h n mem
  apply (bx _ _ _).mp g
  have l := Finsupp.notMem_support_iff.mp mem
  simpa [Finsupp.mem_support_iff,l] using hn

theorem boxMul (h : box a b P) (g : box c e Q) :
    box (a+c) (b+e) (P*Q) := by
  rw [bx]
  intro n hn
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset P Q hn)
  obtain ⟨i,j,k,x1,x2,x3,u⟩ := (bx _ _ _).mp h x hx
  obtain ⟨l,v,w,y1,y2,y3,t⟩ := (bx _ _ _).mp g y hy
  exact ⟨i+l,j+v,k+w,by omega,by omega,by omega,by rw [← u,← t];ring⟩

theorem boxScale (x : ℂ) (h : box a b P) : box a b (C x*P) := by
  simpa using boxMul bx (boxConst bx (a:=0) (b:=0) x) h

theorem boxPower (h : box a b P) (n : ℕ) :
    box (n*a) (n*b) (P^n) := by
  induction n with
  | zero => rw [pow_zero];exact boxOne bx
  | succ n ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ];exact boxMul bx ih h

theorem boxSize (h : box a b P) : P.coeff.support.card ≤ (a+b+1)^3 := by
  let I := Icc (-(a:ℤ)) (b:ℤ)
  let f := fun x : ℤ × ℤ × ℤ => x.1*m+x.2.1*d+x.2.2*p
  have incl : P.coeff.support ⊆ (I ×ˢ I ×ˢ I).image f := by
    intro n hn
    obtain ⟨i,j,k,x,y,z,t⟩ := (bx _ _ _).mp h n hn
    exact mem_image.mpr ⟨(i,j,k),mem_product.mpr ⟨mem_Icc.mpr x,mem_product.mpr
      ⟨mem_Icc.mpr y,mem_Icc.mpr z⟩⟩,t⟩
  have card : I.card = a+b+1 := by unfold I;rw [Int.card_Icc];omega
  apply (card_le_card incl).trans
  apply card_image_le.trans
  rw [card_product,card_product,card]
  exact le_of_eq (by ring)
end

end StripEstimate

/- ## A dyadic estimate for Laurent polynomials -/
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate Pointwise

section
variable {m d p : ℤ} {box : ℕ → ℕ → (LaurentPolynomial ℂ) → Prop}
variable (bx : ∀ a b P, box a b P ↔
  ∀ n ∈ P.coeff.support, ∃ i j k : ℤ,
    (-(a:ℤ) ≤ i ∧ i ≤ b) ∧ (-(a:ℤ) ≤ j ∧ j ≤ b) ∧ (-(a:ℤ) ≤ k ∧ k ≤ b) ∧
    i*m+j*d+k*p = n)
include bx

variable {q : (LaurentPolynomial ℂ) → ℕ → (LaurentPolynomial ℂ)} (qzero : ∀ Z, q Z 0 = 1)
  (qstep : ∀ Z k, q Z (k+1) = q Z k * (1-C ((4:ℂ)^k)*Z*q Z k))
include qzero qstep

theorem q_support {Z : (LaurentPolynomial ℂ)} (hz : box 1 1 Z) (k : ℕ) :
    box (2^k-1) (2^k-1) (q Z k) := by
  induction k with
  | zero => rw [qzero]; exact boxOne bx
  | succ k ih =>
    rw [qstep]
    have pos : 0 < (2:ℕ)^k := by positivity
    have a := boxMul bx ih (boxSub bx (boxOne bx) (boxMul bx (boxScale bx ((4:ℂ)^k) hz) ih))
    rw [pow_succ]
    exact widen bx a (by omega) (by omega)

theorem k_support {F G U : (LaurentPolynomial ℂ)} (f : box 0 1 F)
    (g : box 1 0 G) (u : box 1 1 U) (k : ℕ) :
    ((C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2))).coeff.support.card ≤ (8*2^k)^3 := by
  have pos : 0 < (2:ℕ)^k := by positivity
  have a := boxScale bx ((4:ℂ)^k) (boxMul bx (boxMul bx g (boxPower bx u 3))
    (boxPower bx (q_support bx qzero qstep (boxMul bx f g) k) 2))
  exact (boxSize bx a).trans (Nat.pow_le_pow_left (by omega) 3)

end

section
variable {q : (LaurentPolynomial ℂ) → ℕ → (LaurentPolynomial ℂ)} (qzero : ∀ Z, q Z 0 = 1)
  (qstep : ∀ Z k, q Z (k+1) = q Z k * (1-C ((4:ℂ)^k)*Z*q Z k))
include qzero qstep

theorem q_eval (Z : (LaurentPolynomial ℂ)) (z : ℂˣ) (x : ℝ) (eq : eval₂ (RingHom.id ℂ) z Z = (x:ℂ)) (lo : 0 ≤ x) (hi : x ≤ 1)
    (k : ℕ) : ∃ y : ℝ, eval₂ (RingHom.id ℂ) z (q Z k) = (y:ℂ) ∧ 0 ≤ y ∧ y ≤ 1 ∧ 4^k*x*y ≤ 1 := by
  induction k with
  | zero => exact ⟨1, by simp [qzero,hi]⟩
  | succ k ih =>
    obtain ⟨y,ey,yl,yh,hy⟩ := ih
    refine ⟨y*(1-4^k*x*y),?_, mul_nonneg yl (sub_nonneg.mpr hy),?_,?_⟩
    · simp [qstep,ey,eq]
    · exact (mul_le_of_le_one_right yl (sub_le_self 1 (by positivity))).trans yh
    · rw [pow_succ]
      nlinarith only [sq_nonneg (1-2*4^k*x*y)]

theorem k_eval {F G U : (LaurentPolynomial ℂ)} (z : ℂˣ) (f : ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1)
    (g : eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F)) (u : ‖eval₂ (RingHom.id ℂ) z U‖ ≤ ‖eval₂ (RingHom.id ℂ) z F‖) (k : ℕ) :
    ‖eval₂ (RingHom.id ℂ) z ((C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2)))‖ ≤ 1/4^k ∧ ‖eval₂ (RingHom.id ℂ) z (U^3*q (F*G) k)‖ ≤ 1/4^k := by
  have a : ‖eval₂ (RingHom.id ℂ) z F‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (eval₂ (RingHom.id ℂ) z F)]
  have b : eval₂ (RingHom.id ℂ) z (F*G) = ((‖eval₂ (RingHom.id ℂ) z F‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul,g,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  obtain ⟨y,eq,yl,_,hy⟩ := q_eval qzero qstep (F*G) z _ b (sq_nonneg _) a k
  have yp : ‖(y:ℂ)‖ = y := by simp [abs_of_nonneg yl]
  have u3 := pow_le_pow_left₀ (norm_nonneg _) u 3
  constructor
  · rw [le_div_iff₀ (by positivity)]
    simp only [map_mul,map_pow,evC,eq,norm_mul,norm_pow,g,RCLike.norm_conj]
    rw [yp]
    have e : ‖(4:ℂ)‖=4 := by norm_num
    rw [e]
    calc
      _ ≤ 4^k * (‖eval₂ (RingHom.id ℂ) z F‖ * ‖eval₂ (RingHom.id ℂ) z F‖^3 * y^2) * 4^k := by gcongr
      _ = (4^k*‖eval₂ (RingHom.id ℂ) z F‖^2*y)^2 := by ring
      _ ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hy 2
  · rw [le_div_iff₀ (by positivity),map_mul,map_pow,eq,norm_mul,norm_pow,yp]
    calc
      _ ≤ ‖eval₂ (RingHom.id ℂ) z F‖^3*y*4^k := by gcongr
      _ = (4^k*‖eval₂ (RingHom.id ℂ) z F‖^2*y)*‖eval₂ (RingHom.id ℂ) z F‖ := by ring
      _ ≤ 1 := mul_le_one₀ hy (norm_nonneg _) f

end

section
variable {m d p : ℤ} {box : ℕ → ℕ → (LaurentPolynomial ℂ) → Prop}
variable (bx : ∀ a b P, box a b P ↔
  ∀ n ∈ P.coeff.support, ∃ i j k : ℤ,
    (-(a:ℤ) ≤ i ∧ i ≤ b) ∧ (-(a:ℤ) ≤ j ∧ j ≤ b) ∧ (-(a:ℤ) ≤ k ∧ k ≤ b) ∧
    i*m+j*d+k*p = n)
include bx

variable {q : (LaurentPolynomial ℂ) → ℕ → (LaurentPolynomial ℂ)} (qzero : ∀ Z, q Z 0 = 1)
  (qstep : ∀ Z k, q Z (k+1) = q Z k * (1-C ((4:ℂ)^k)*Z*q Z k))
include qzero qstep

theorem k_bound {F G U B : (LaurentPolynomial ℂ)} (f : box 0 1 F)
    (g : box 1 0 G) (u : box 1 1 U)
    (good : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F) ∧ ‖eval₂ (RingHom.id ℂ) z U‖ ≤ ‖eval₂ (RingHom.id ℂ) z F‖)
    (small : ∀ i, ‖(F*B).coeff i‖ ≤ 1) (k : ℕ) (n : ℤ) :
    ‖((C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2)) * (F*B)).coeff n‖ ≤ 24*(5/7:ℝ)^k := by
  have e := cost ((C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2))) (F*B) n (1/4^k) (fun z hz => by
    obtain ⟨e1,e2,e3⟩ := good z hz
    exact (k_eval qzero qstep z e1 e2 e3 k).1) small
  have a : (((C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2))).coeff.support.card:ℝ) ≤ (8*2^k)^3 := by exact_mod_cast k_support bx qzero qstep f g u k
  have h : ‖((C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2)) * (F*B)).coeff n‖^2 ≤ (24*(5/7:ℝ)^k)^2 := by
    calc
      _ ≤ (8*2^k)^3 * (1/4^k:ℝ)^2 := e.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))
      _ = 512 * (1/2:ℝ)^k := by
        rw [mul_pow,div_pow,one_pow,← pow_mul,← pow_mul, Nat.mul_comm k 3, Nat.mul_comm k 2,pow_mul,pow_mul]
        rw [mul_assoc,← inv_eq_one_div,← inv_pow,← mul_pow]
        norm_num
      _ ≤ 24^2 * ((5/7:ℝ)^2)^k := by gcongr <;> norm_num
      _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm 2 k,pow_mul]
  exact le_of_sq_le_sq h (by positivity)
theorem uniform {F G U B : (LaurentPolynomial ℂ)} (f : box 0 1 F)
    (g : box 1 0 G) (u : box 1 1 U)
    (good : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F) ∧ ‖eval₂ (RingHom.id ℂ) z U‖ ≤ ‖eval₂ (RingHom.id ℂ) z F‖)
    (small : ∀ i, ‖(F*B).coeff i‖ ≤ 1) (n : ℤ) :
    ‖(U^3*B).coeff n‖ ≤ 84 := by
  let V := U^3*B
  let W := fun k => (U^3*q (F*G) k)*B
  have inc (k : ℕ) : V - W (k+1) = V - W k + (C ((4:ℂ)^k) * (G * U^3 * (q (F*G) k)^2)) * (F*B) := by
    unfold W
    rw [qstep]
    ring
  have approx (k : ℕ) : ‖(V-W k).coeff n‖ ≤ 84*(1-(5/7:ℝ)^k) := by
    induction k with
    | zero => simp [V,W,qzero]
    | succ k ih =>
      rw [inc,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      apply (norm_add_le _ _).trans
      apply (add_le_add ih (k_bound bx qzero qstep f g u good small k n)).trans
      rw [pow_succ];exact le_of_eq (by ring)
  let M := ∑ i ∈ B.coeff.support, ‖B.coeff i‖
  have last (k : ℕ) : ‖(W k).coeff n‖ ≤ 1/4^k*M := by
    apply pointwise
    intro z hz
    obtain ⟨hf,hg,hu⟩ := good z hz
    unfold W
    rw [map_mul,norm_mul]
    exact mul_le_mul (k_eval qzero qstep z hf hg hu k).2 (ev_bound B z hz) (norm_nonneg _) (by positivity)
  change ‖V.coeff n‖ ≤ _
  by_contra! bigger
  have h : 0 < ‖V.coeff n‖ - 84 := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M/(‖V.coeff n‖-84)) (by norm_num : (1:ℝ)<4)
  have close : 1/4^k*M < ‖V.coeff n‖ - 84 := by
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    exact (div_lt_iff₀ h).mp hk
  have a := approx k
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at a
  have c := norm_sub_norm_le (V.coeff n) ((W k).coeff n)
  linarith only [c,a,(last k).trans_lt close,show (0:ℝ) ≤ (5/7:ℝ)^k by positivity]

theorem scaled {F G U B : (LaurentPolynomial ℂ)} (f : box 0 1 F)
    (g : box 1 0 G) (u : box 1 1 U) {H : ℝ} (pos : 0 < H)
    (good : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z F‖ ≤ H ∧ eval₂ (RingHom.id ℂ) z G = conj (eval₂ (RingHom.id ℂ) z F) ∧ ‖eval₂ (RingHom.id ℂ) z U‖ ≤ H*‖eval₂ (RingHom.id ℂ) z F‖)
    (small : ∀ i, ‖(F*B).coeff i‖ ≤ 1) (n : ℤ) :
    ‖(U^3*B).coeff n‖ ≤ 84*H^5 := by
  let x := (H:ℂ)⁻¹
  have hx : x * H = 1 := inv_mul_cancel₀ (by exact_mod_cast pos.ne')
  have hxx : x^6 * (H:ℂ) = x^5 := by rw [pow_succ,mul_assoc,hx,mul_one]
  have xn : ‖x‖ = H⁻¹ := by simp [x,abs_of_pos pos]
  have bh : C x * F * (C (H:ℂ) * B) = F*B := by
    rw [mul_mul_mul_comm,← map_mul,hx,map_one,one_mul]
  have p := uniform (B := C (H:ℂ) * B) bx qzero qstep
    (boxScale bx x f) (boxScale bx x g) (boxScale bx (x^2) u)
  have a :
      ∀ z : ℂˣ, ‖(z:ℂ)‖=1 →
        ‖eval₂ (RingHom.id ℂ) z (C x*F)‖ ≤ 1 ∧ eval₂ (RingHom.id ℂ) z (C x*G) = conj (eval₂ (RingHom.id ℂ) z (C x*F)) ∧
          ‖eval₂ (RingHom.id ℂ) z (C (x^2)*U)‖ ≤ ‖eval₂ (RingHom.id ℂ) z (C x*F)‖ := by
    intro z hz
    obtain ⟨hf,hg,hu⟩ := good z hz
    simp only [map_mul,evC,norm_mul,norm_pow,xn,hg]
    refine ⟨(inv_mul_le_iff₀ pos).mpr (by simpa using hf),?_,?_⟩
    · simp [x]
    · rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ pos).mpr hu) (by positivity)
  have l := p a (by rw [bh];exact small) n
  rw [mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul,← pow_mul,show 2*3=6 by decide,hxx,
    coeff_scalar,norm_mul,norm_pow,xn,inv_pow,inv_mul_le_iff₀ (by positivity)] at l
  rwa [mul_comm (84:ℝ)]

end

end StripEstimate

/- ## The four-term symbol and the boundary of the strip -/
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate Pointwise

theorem diff_square (a b : ℂ) (H : ℝ) (h : ‖a‖+‖b‖ ≤ H) :
    ‖a*conj a - b*conj b‖ ≤ H*‖a+b‖ := by
  rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have l := abs_norm_sub_norm_le a (-b)
  rw [norm_neg, sub_neg_eq_add] at l
  exact mul_le_mul h l (abs_nonneg _) ((by positivity : 0 ≤ ‖a‖+‖b‖).trans h)

section
variable {symbol : ℤ → ℤ → ℤ → ℂ → (LaurentPolynomial ℂ)} {mask : ℤ → ℤ → ℂ → (LaurentPolynomial ℂ)}
variable (raw : ∀ m d p s, symbol m d p s = (1-T d)+C s*(T p-T (p+m)))
variable (guardEq : ∀ m d s, mask m d s =
  (1-T d)*(1-T (-d)) - C ((‖s‖:ℂ)^2) * ((1-T m)*(1-T (-m))))

include raw guardEq

theorem on_circle (m d p : ℤ) (s : ℂ) (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    ‖eval₂ (RingHom.id ℂ) z (symbol m d p s)‖ ≤ 2+2*‖s‖ ∧
    eval₂ (RingHom.id ℂ) z (symbol (-m) (-d) (-p) (conj s)) = conj (eval₂ (RingHom.id ℂ) z (symbol m d p s)) ∧
    ‖eval₂ (RingHom.id ℂ) z (mask m d s)‖ ≤ (2+2*‖s‖)*‖eval₂ (RingHom.id ℂ) z (symbol m d p s)‖ := by
  let a := 1-(z:ℂ)^d
  let b := s*((z:ℂ)^p - (z:ℂ)^(p+m))
  have ha : ‖a‖ ≤ 2 := by
    unfold a
    exact (norm_sub_le _ _).trans (by simp [norm_zpow,hz];norm_num)
  have hb : ‖b‖ ≤ 2*‖s‖ := by
    unfold b
    rw [norm_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (by simp [norm_zpow,hz];norm_num)) (norm_nonneg _)
  have e : eval₂ (RingHom.id ℂ) z (symbol m d p s) = a+b := by simp [raw,a,b]
  rw [e]
  refine ⟨(norm_add_le _ _).trans (add_le_add ha hb),?_,?_⟩
  · simp only [raw,map_add,map_sub,map_one,evT,map_mul,evC,a,b,conjpow _ hz,neg_add]
  have eq : eval₂ (RingHom.id ℂ) z (mask m d s) = a*conj a - b*conj b := by
    have t : (z:ℂ)^p * conj ((z:ℂ)^p) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,hz,one_zpow,one_pow,Complex.ofReal_one]
    have g : b = s * (z:ℂ)^p * (1-(z:ℂ)^m) := by
      unfold b; rw [zpow_add₀ (Units.ne_zero z)];ring
    rw [g]
    simp only [guardEq,map_sub,map_mul,map_one,evT,evC,a]
    rw [show ((‖s‖:ℂ)^2) = s*conj s by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]]
    rw [← conjpow _ hz d, ← conjpow _ hz m]
    linear_combination (s*conj s*(1-(z:ℂ)^m)*(1-conj ((z:ℂ)^m))) * t
  rw [eq]
  exact diff_square a b _ (add_le_add ha hb)

theorem unscaled (m d p : ℤ) (s : ℂ) (B : (LaurentPolynomial ℂ))
    (small : ∀ i, ‖(symbol m d p s*B).coeff i‖ ≤ 1) (n : ℤ) :
    ‖((mask m d s)^3*B).coeff n‖ ≤ 84*(2+2*‖s‖)^5 := by
  let box := fun (a b : ℕ) (P : (LaurentPolynomial ℂ)) =>
    ∀ n ∈ P.coeff.support, ∃ i j k : ℤ,
      (-(a:ℤ) ≤ i ∧ i ≤ b) ∧ (-(a:ℤ) ≤ j ∧ j ≤ b) ∧ (-(a:ℤ) ≤ k ∧ k ≤ b) ∧
      i*m+j*d+k*p = n
  have bx : ∀ a b P, box a b P ↔
      ∀ n ∈ P.coeff.support, ∃ i j k : ℤ,
        (-(a:ℤ) ≤ i ∧ i ≤ b) ∧ (-(a:ℤ) ≤ j ∧ j ≤ b) ∧ (-(a:ℤ) ≤ k ∧ k ≤ b) ∧
        i*m+j*d+k*p = n := fun _ _ _ => Iff.rfl
  have a : box 0 1 (T d) := boxT bx (i:=0) (j:=1) (k:=0) (by omega) (by omega) (by omega) (by ring)
  have b : box 1 0 (T (-d)) := boxT bx (i:=0) (j:=-1) (k:=0) (by omega) (by omega) (by omega) (by ring)
  have c : box 0 1 (T m) := boxT bx (i:=1) (j:=0) (k:=0) (by omega) (by omega) (by omega) (by ring)
  have e : box 1 0 (T (-m)) := boxT bx (i:=-1) (j:=0) (k:=0) (by omega) (by omega) (by omega) (by ring)
  have f : box 0 1 (symbol m d p s) := by
    rw [raw]
    have v : box 0 1 (T p) := boxT bx (i:=0) (j:=0) (k:=1) (by omega) (by omega) (by omega) (by ring)
    have w : box 0 1 (T (p+m)) := boxT bx (i:=1) (j:=0) (k:=1) (by omega) (by omega) (by omega) (by ring)
    exact boxAdd bx (boxSub bx (boxOne bx) a) (boxScale bx s (boxSub bx v w))
  have g : box 1 0 (symbol (-m) (-d) (-p) (conj s)) := by
    rw [raw]
    have v : box 1 0 (T (-p)) := boxT bx (i:=0) (j:=0) (k:=-1) (by omega) (by omega) (by omega) (by ring)
    have w : box 1 0 (T (-p + -m)) := boxT bx (i:=-1) (j:=0) (k:=-1) (by omega) (by omega) (by omega) (by ring)
    exact boxAdd bx (boxSub bx (boxOne bx) b) (boxScale bx (conj s) (boxSub bx v w))
  have u : box 1 1 (mask m d s) := by
    rw [guardEq]
    exact boxSub bx (boxMul bx (boxSub bx (boxOne bx) a) (boxSub bx (boxOne bx) b))
      (boxScale bx _ (boxMul bx (boxSub bx (boxOne bx) c) (boxSub bx (boxOne bx) e)))
  let q := fun Z : (LaurentPolynomial ℂ) => Nat.rec (motive:=fun _ => (LaurentPolynomial ℂ)) 1
    (fun k v => v*(1-C ((4:ℂ)^k)*Z*v))
  have q0 : ∀ Z, q Z 0 = 1 := fun _ => rfl
  have qs : ∀ Z k, q Z (k+1) = q Z k * (1-C ((4:ℂ)^k)*Z*q Z k) := fun _ _ => rfl
  exact scaled bx q0 qs f g u (by positivity) (on_circle raw guardEq m d p s) small n

omit raw

theorem first (m d : ℤ) (s : ℂ) :
    T d * mask m d s =
      T d + T d - T (d+d) - 1 -
      C ((‖s‖:ℂ)^2) * (T d+T d - T (d+m) - T (d-m)) := by
  rw [guardEq]
  have back : (T d*T (-d) : (LaurentPolynomial ℂ)) = 1 := by rw [← T_add,add_neg_cancel,T_zero]
  have back' : (T m*T (-m) : (LaurentPolynomial ℂ)) = 1 := by rw [← T_add,add_neg_cancel,T_zero]
  rw [T_add d d,T_add d m,T_sub d m]
  linear_combination - (1 - (T d : (LaurentPolynomial ℂ))) * back -
    C ((‖s‖:ℂ)^2) * T d * back'

theorem first_at (m r n : ℤ) (s : ℂ) (B : (LaurentPolynomial ℂ))
    (low : ∀ j : ℤ, r-1 ≤ j → B.coeff (n-j*m) = 0) (hr : 2 ≤ r) :
    (T (r*m)*mask m (r*m) s * B).coeff n = -B.coeff n := by
  have e1 := low r (by omega)
  have e2 := low (r+r) (by omega)
  have e3 := low (r+1) (by omega)
  have e4 := low (r-1) le_rfl
  rw [add_mul] at e2
  rw [add_mul,one_mul] at e3
  rw [sub_mul,one_mul] at e4
  rw [first guardEq,sub_mul,sub_mul,sub_mul,add_mul,one_mul,mul_assoc,sub_mul,sub_mul,add_mul]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    Finsupp.add_apply,coeff_scalar,coeff_shift,e1,e2,e3,e4]
  ring

theorem power_at (m r n : ℤ) (s : ℂ) (B : (LaurentPolynomial ℂ)) (a : ℕ)
    (low : ∀ j : ℤ, r-1 ≤ j → B.coeff (n-j*m) = 0) (hr : 2 ≤ r) :
    ((T (r*m)*mask m (r*m) s)^a * B).coeff n = (-1:ℂ)^a * B.coeff n := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,first_at guardEq _ _ _ _ _ _ hr,ih n low,pow_succ]
    · ring
    · intro j hj
      rw [ih (n-j*m), low j hj, mul_zero]
      intro i hi
      rw [sub_sub,← add_mul]
      exact low _ (by omega)

include raw in
theorem early (m r p n : ℤ) (s : ℂ) (B : (LaurentPolynomial ℂ))
    (low : ∀ j : ℤ, r-1 ≤ j → B.coeff (n-j*m) = 0) (hr : 2 ≤ r)
    (small : ∀ i, ‖(symbol m (r*m) p s*B).coeff i‖ ≤ 1) :
    ‖B.coeff n‖ ≤ 84*(2+2*‖s‖)^5 := by
  have a := power_at guardEq m r n s B 3 low hr
  rw [mul_pow,T_pow,mul_assoc,coeff_shift] at a
  have h := unscaled raw guardEq m (r*m) p s B small (n-(↑(3:ℕ):ℤ)*(r*m))
  rw [a] at h
  norm_num at h
  exact h

end

end StripEstimate

/- ## Binomial growth and a large conjugate -/
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate Pointwise

theorem growth {s : ℂ} {u : ℕ → ℕ → ℂ} (origin : ∀ j ≤ 10, u 0 j = if 0 = j then 1 else 0)
    (left : ∀ k < 20, u (k+1) 0 = 1 - s*u k 0)
    (step : ∀ k < 20, ∀ j < 10, u (k+1) (j+1) = s*(u k j - u k (j+1)))
    (k : ℕ) (hk : k < 20) (j : ℕ) (hj : j ≤ 10) :
    u (k+1) j - u k j = (-s)^(k+1) * (-1:ℂ)^j * ((k+1).choose j:ℂ) := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => rw [left 0 (by omega),origin 0 (by omega)];norm_num
    | succ j =>
      rw [step 0 (by omega) j (by omega),origin j (by omega),origin (j+1) hj]
      cases j with
      | zero => norm_num
      | succ j =>
        rw [Nat.choose_eq_zero_of_lt (by omega : 0+1 < j+1+1)]
        simp
  | succ k ih =>
    cases j with
    | zero =>
      have a := ih (by omega) 0 (by omega)
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero,mul_one] at a ⊢
      rw [left (k+1) hk]
      calc
        _ = -s*(u (k+1) 0-u k 0) := by linear_combination -(left k (by omega))
        _ = _ := by rw [a,pow_succ' _ (k+1)]
    | succ j =>
      have a := ih (by omega) j (by omega)
      have b := ih (by omega) (j+1) hj
      rw [step (k+1) hk j (by omega)]
      calc
        _ = s*((u (k+1) j-u k j)-(u (k+1) (j+1)-u k (j+1))) := by
          linear_combination -(step k (by omega) j (by omega))
        _ = _ := by
          rw [a,b,Nat.choose_succ_succ (k+1) j,Nat.succ_eq_add_one,Nat.cast_add,pow_succ (-s) (k+1),pow_succ (-1:ℂ) j]
          ring

theorem conflict {s : ℂ} {u : ℕ → ℕ → ℂ} (origin : ∀ j ≤ 10, u 0 j = if 0 = j then 1 else 0)
    (left : ∀ k < 20, u (k+1) 0 = 1 - s*u k 0)
    (step : ∀ k < 20, ∀ j < 10, u (k+1) (j+1) = s*(u k j - u k (j+1))) (big : 1 ≤ ‖s‖)
    (cap : ∀ k ≤ 20, ‖u k 10‖ ≤ 84*(2+2*‖s‖)^5) : False := by
  have a := growth origin left step 19 (by decide) 10 (by decide)
  have e := norm_sub_le (u 20 10) (u 19 10)
  change u 20 10-u 19 10 = (-s)^20 * (-1:ℂ)^10 * (Nat.choose 20 10:ℂ) at a
  rw [a, show Nat.choose 20 10 = 184756 by decide] at e
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one] at e
  rw [show ‖(↑(184756:ℕ):ℂ)‖ = 184756 by norm_num] at e
  have cmp := add_le_add (cap 20 le_rfl) (cap 19 (by decide))
  have t1 : (2+2*‖s‖)^5 ≤ (4*‖s‖)^5 := by gcongr;linarith
  rw [mul_pow] at t1
  have t2 : ‖s‖^5 ≤ ‖s‖^20 := pow_le_pow_right₀ big (by decide)
  have pos : 0 < ‖s‖^5 := pow_pos (zero_lt_one.trans_le big) _
  linarith only [e,cmp,t1,t2,pos]

section
variable {symbol : ℤ → ℤ → ℤ → ℂ → (LaurentPolynomial ℂ)} {mask : ℤ → ℤ → ℂ → (LaurentPolynomial ℂ)}
variable (raw : ∀ m d p s, symbol m d p s = (1-T d)+C s*(T p-T (p+m)))
variable (guardEq : ∀ m d s, mask m d s =
  (1-T d)*(1-T (-d)) - C ((‖s‖:ℂ)^2) * ((1-T m)*(1-T (-m))))

include raw guardEq

theorem impossible {m p r : ℤ} (hr : 20 ≤ r) (s : ℂ) (big : 1 ≤ ‖s‖) (B : (LaurentPolynomial ℂ))
    (t : let u : ℕ → ℕ → ℂ := fun k j => B.coeff ((k:ℤ)*p+(j:ℤ)*m)
         (∀ j ≤ 10, u 0 j = if 0 = j then 1 else 0) ∧
         (∀ k < 20, u (k+1) 0 = 1 - s*u k 0) ∧
         (∀ k < 20, ∀ j < 10, u (k+1) (j+1) = s*(u k j - u k (j+1))))
    (neg : ∀ k : ℕ, k ≤ 20 → ∀ j : ℤ, 0 < j → B.coeff ((k:ℤ)*p-j*m) = 0)
    (small : ∀ i, ‖(symbol m (r*m) p s*B).coeff i‖ ≤ 1) : False := by
  apply conflict (u:=fun k j : ℕ => B.coeff ((k:ℤ)*p+(j:ℤ)*m)) t.1 t.2.1 t.2.2 big
  intro k hk
  apply early raw guardEq m r p _ s B _ (by omega) small
  intro j hj
  have e := neg k hk (j-10) (by omega)
  rw [show (k:ℤ)*p+(↑(10:ℕ):ℤ)*m - j*m = (k:ℤ)*p-(j-10)*m by push_cast;ring]
  exact e

end

open NumberField
open scoped IntermediateField NumberField

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Mathoverflow339137.mathoverflow_339137.R2.H1.lean#L180-L200 (via LTS Wiki)
/-- The nonzero integral norm compensates for an embedding strictly inside the unit disk. -/
theorem exists_large_embedding {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) (hne : x ≠ 0) (ι : K →ₐ[ℚ] ℂ) (hi : ‖ι x‖ < 1) :
    ∃ σ : K →ₐ[ℚ] ℂ, 1 < ‖σ x‖ := by
  classical
  by_contra! h
  let z : 𝓞 K := ⟨x, hx⟩
  have hz : z ≠ 0 := fun e => hne (congrArg Subtype.val e)
  have hnorm : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
    change (1 : ℝ) ≤ |(Algebra.norm ℚ (z : K) : ℝ)|
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hz)
  have hprod : (∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖) < 1 := by
    calc
      _ < ∏ _ : K →ₐ[ℚ] ℂ, (1 : ℝ) := Finset.prod_lt_prod
        (fun σ _ => norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr hne))
        (fun σ _ => h σ) ⟨ι, Finset.mem_univ _, hi⟩
      _ = 1 := by simp
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast,
    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs] at hprod
  exact (not_lt_of_ge hnorm) hprod

end StripEstimate

/- ## Transporting the coefficient equations -/
namespace StripEstimate
open LaurentPolynomial Finset
open scoped ComplexConjugate Pointwise

open Spaced NumberField
open scoped IntermediateField NumberField

section
variable {symbol : ℤ → ℤ → ℤ → ℂ → (LaurentPolynomial ℂ)} {mask : ℤ → ℤ → ℂ → (LaurentPolynomial ℂ)}
variable (raw : ∀ m d p s, symbol m d p s = (1-T d)+C s*(T p-T (p+m)))
include raw

theorem symbol_coeff (m d p n : ℤ) (s : ℂ) (B : (LaurentPolynomial ℂ)) :
    (symbol m d p s * B).coeff n =
      B.coeff n - B.coeff (n-d) + s*(B.coeff (n-p)-B.coeff (n-m-p)) := by
  rw [raw,add_mul,sub_mul,one_mul,mul_assoc,sub_mul]
  rw [show n-m-p = n-(p+m) by omega]
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    Finsupp.add_apply,coeff_scalar,coeff_shift]

end

section
variable {b : ℤ → ℝ} {r : ℕ} {m p : ℤ} {t : ℝ}
variable {row : (ℤ → ℝ) → ℝ → ℤ → ℝ}
variable (d :
    (∀ (f : ℤ → ℝ) (x : ℝ) (n : ℤ), row f x n =
      (∑ j ∈ range r, f (n - (j : ℤ) * m)) + x * f (n-p)) ∧
    2 ≤ r ∧ 0 < p ∧ p < m ∧ 0 < t ∧ t < 1 ∧ (∀ n, 0 ≤ b n) ∧
    (∀ n, n < 0 → b n = 0) ∧ b 0 = 1 ∧ (∀ n, row b t n = 0 ∨ row b t n = 1))
include d

theorem top (k : ℕ) (hk : k+1 ≤ r) :
    b ((↑(k+1:ℕ):ℤ)*p) = 1 - t*b ((k:ℤ)*p) := by
  have rule := d.1
  have l : 0 < r := by omega
  have c := full d (k+1) 0 hk l
  simp only [rule,Nat.cast_zero,zero_mul,add_zero] at c
  have just : (∑ j ∈ range r, b ((↑(k+1:ℕ):ℤ)*p-(j:ℤ)*m)) =
      b ((↑(k+1:ℕ):ℤ)*p) := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr l)]
    · simp
    · intro j hj nz
      obtain _|j := j
      · contradiction
      rw [Nat.cast_succ j,add_mul (j:ℤ) 1 m,one_mul,add_comm ((j:ℤ)*m),← sub_sub]
      exact (base d (k+1) hk).2 j (by have := mem_range.mp hj;omega)
  rw [just,show (↑(k+1:ℕ):ℤ)*p-p=(k:ℤ)*p by push_cast;ring] at c
  linarith only [c]

theorem left_empty (k : ℕ) (hk : k ≤ r) (j : ℤ) (hj : 0 < j) :
    b ((k:ℤ)*p-j*m) = 0 := by
  have ⟨_, _, pPos, firstGap, _, _, _, negative, _, _⟩ := And.intro d.1 d.2
  by_cases h : j ≤ (r:ℤ)
  · have a := (base d k hk).2 (j.toNat-1) (by omega)
    rw [show (↑(j.toNat-1:ℕ):ℤ) = j-1 by omega] at a
    convert a using 2
    ring
  apply negative
  apply sub_neg.mpr
  exact (mul_le_mul_of_nonneg_right (by omega : (k:ℤ) ≤ j) pPos.le).trans_lt
    (mul_lt_mul_of_pos_left firstGap hj)

theorem lift_values (K : IntermediateField ℚ ℝ) (ht : t ∈ K) (n : ℤ) : b n ∈ K := by
  have ⟨rule, lengthR, pPos, firstGap, _, _, _, negative, _, binary⟩ := And.intro d.1 d.2
  suffices aux : ∀ k : ℕ, ∀ i : ℤ, i < (k:ℤ) → b i ∈ K from aux (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [negative i (by omega)]
    exact K.zero_mem
  | succ k ih =>
    intro i hi
    have hm := pPos.trans firstGap
    have hp := pPos
    have hc : row b t i ∈ K := by
      rcases binary i with e|e
      · rw [e];exact K.zero_mem
      · rw [e];exact K.one_mem
    have hl (j : ℕ) : b (i-(↑(j+1:ℕ):ℤ)*m) ∈ K := by
      have z : 0 < (↑(j+1:ℕ):ℤ)*m := by positivity
      exact ih _ (by omega)
    have hpos : 1 ≤ r := by have := lengthR;omega
    have hsum : (∑ j ∈ range (r-1), b (i-(↑(j+1:ℕ):ℤ)*m)) ∈ K :=
      K.sum_mem fun j _ => hl j
    have a := K.sub_mem (K.sub_mem hc (K.mul_mem ht (ih (i-p) (by omega)))) hsum
    rw [rule] at a
    have expand := sum_range_succ' (fun j : ℕ => b (i-(j:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel hpos] at expand
    rw [add_sub_cancel_right,expand] at a
    simpa only [Nat.cast_zero,zero_mul,sub_zero,add_sub_cancel_left] using a

omit d in
theorem assemble {K : IntermediateField ℚ ℝ} (x : ℤ → K) (σ : K →ₐ[ℚ] ℂ) (M : ℤ)
    (hneg : ∀ n, n < 0 → x n = 0) (hlarge : ∀ n, M < n → x n = 0) :
    ∃ B : (LaurentPolynomial ℂ), ∀ n, B.coeff n = σ (x n) := by
  classical
  refine ⟨∑ i ∈ Icc 0 M, C (σ (x i))*T i, ?_⟩
  intro n
  simp only [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_ite_eq']
  split
  · rfl
  · next h =>
    rw [mem_Icc] at h
    rcases lt_or_ge n 0 with i|i
    · rw [hneg n i,map_zero]
    · rw [hlarge n (by omega),map_zero]

theorem choose_embedding (int : IsIntegral ℤ t) :
    ∃ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, 1 < ‖σ (IntermediateField.AdjoinSimple.gen ℚ t)‖ := by
  have ⟨_, _, _, _, tPos, tSmall, _, _, _, _⟩ := And.intro d.1 d.2
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional int.tower_top
  let _ : NumberField K := {}
  let ι := (Complex.ofRealHom.comp f).toRatAlgHom
  have hgen : IsIntegral ℤ u := (isIntegral_algebraMap_iff f.injective).mp int
  have hne : u ≠ 0 := fun e => tPos.ne' (by rw [← ht,e,map_zero])
  have hi : ‖ι u‖ < 1 := by
    change ‖(t:ℂ)‖ < 1
    simpa [Real.norm_eq_abs,abs_of_pos tPos] using tSmall
  exact exists_large_embedding u hgen hne ι hi

theorem no_long_strip
    (hr : 20 ≤ r) (int : IsIntegral ℤ t) (finite : ∃ M : ℤ, ∀ i, M < i → b i = 0) : False := by
  have ⟨_, _, _, _, _, _, _, negative, _, binary⟩ := And.intro d.1 d.2
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let x : ℤ → K := fun n => ⟨b n,lift_values d K u.property n⟩
  have realx (n : ℤ) : f (x n) = b n := rfl
  obtain ⟨σ,large⟩ := choose_embedding d int
  have zero (n : ℤ) (h : b n = 0) : x n = 0 := f.injective (by rw [realx,h,map_zero])
  obtain ⟨M,hM⟩ := finite
  obtain ⟨B,coeff⟩ := assemble x σ M (fun n hn => zero n (negative n hn)) (fun i hi => zero i (hM i hi))
  let symbol := fun (m d p : ℤ) (s : ℂ) => ((1-T d)+C s*(T p-T (p+m)) : (LaurentPolynomial ℂ))
  let mask := fun (m d : ℤ) (s : ℂ) =>
    ((1-T d)*(1-T (-d)) - C ((‖s‖:ℂ)^2) * ((1-T m)*(1-T (-m))) : (LaurentPolynomial ℂ))
  have raw : ∀ m d p s, symbol m d p s = (1-T d)+C s*(T p-T (p+m)) := fun _ _ _ _ => rfl
  have guardEq : ∀ m d s, mask m d s =
    (1-T d)*(1-T (-d)) - C ((‖s‖:ℂ)^2) * ((1-T m)*(1-T (-m))) := fun _ _ _ => rfl
  apply impossible raw guardEq (m:=m) (r:=(r:ℤ)) (p:=p) (by omega) (σ u) large.le B
  · refine ⟨?_,?_,?_⟩
    · intro j hj
      have e : x ((j:ℤ)*m) = if 0=j then 1 else 0 := by
        apply f.injective
        rw [realx, corner d j (by omega)]
        split <;> simp
      simp only [coeff,Nat.cast_zero,zero_mul,zero_add,e,apply_ite σ,map_one,map_zero]
    · intro k hk
      have e : x ((↑(k+1:ℕ):ℤ)*p) = 1 - u*x ((k:ℤ)*p) := by
        apply f.injective
        rw [realx,map_sub,map_one,map_mul,realx,ht]
        exact top d k (by omega)
      simp only [coeff,Nat.cast_zero,zero_mul,add_zero,e,map_sub,map_one,map_mul]
    · intro k hk j hj
      have e : x ((↑(k+1:ℕ):ℤ)*p+(↑(j+1:ℕ):ℤ)*m) =
          u*(x ((k:ℤ)*p+(j:ℤ)*m)-x ((k:ℤ)*p+(↑(j+1:ℕ):ℤ)*m)) := by
        apply f.injective
        rw [realx,map_mul,map_sub,realx,realx,ht]
        exact move d k j (by omega) (by omega)
      simp only [coeff,e,map_sub,map_mul]
  · intro k hk j hj
    rw [coeff,zero _ (left_empty d k (by omega) j hj),map_zero]
  · intro i
    let digit := fun n => if row b t n = 0 then (0:K) else 1
    have realDigit (n : ℤ) : f (digit n) = row b t n := by
      unfold digit
      rcases binary n with e|e <;> simp [e]
    have e : x i - x (i-(r:ℤ)*m) + u * (x (i-p)-x (i-m-p)) = digit i - digit (i-m) := by
      apply f.injective
      simp only [map_add,map_sub,map_mul,realx,ht,realDigit]
      linarith only [slide d i]
    rw [symbol_coeff raw,coeff,coeff,coeff,coeff]
    have l := congrArg σ e
    simp only [map_add,map_sub,map_mul] at l
    rw [l]
    unfold digit
    split_ifs <;> norm_num

end

end StripEstimate

/- Jumps, separated by at least four steps within each sign.
The total cost of two columns is 2(1+ρ³)/(1-ρ⁴)=235900/14127 for ρ=47/50. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem decreasing {u : ℝ} (hu : 0 < u) (top : u ≤ 1) {i j : ℤ} (le : i ≤ j) :
    u ^ j ≤ u ^ i := by
  have a : u ^ (j-i) ≤ 1 := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr le),zpow_natCast]
    exact pow_le_one₀ hu.le top
  rw [show j = j-i+i by omega, zpow_add₀ hu.ne']
  exact mul_le_of_le_one_left (by positivity) a

theorem packed {u : ℝ} (hu : 0 < u) (top : u ≤ 1) {m : ℤ}
    (scale : u^m=(47/50:ℝ)) (s : Finset ℤ) (f : ℤ → ℤ) (a : ℤ)
    (low : ∀ i ∈ s, a ≤ f i)
    (space : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + 4*m ≤ f j) :
    (∑ i ∈ s, u^(f i)) ≤ u^a / (1-(47/50:ℝ)^4) := by
  have den : 0 < 1-(47/50:ℝ)^4 := by norm_num
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      positivity
    let i := s.min' h
    have mem : i ∈ s := min'_mem s h
    have next (j : ℤ) (hj : j ∈ s.erase i) : f i + 4*m ≤ f j := by
      obtain ⟨ne,jm⟩ := mem_erase.mp hj
      exact space _ mem j jm (lt_of_le_of_ne (min'_le s j jm) ne.symm)
    have xs := ih _ (erase_ssubset mem) (f i + 4*m) next
      (fun l hl j hj => space l (mem_of_mem_erase hl) j (mem_of_mem_erase hj))
    rw [zpow_add₀ hu.ne',mul_comm 4,zpow_mul,scale,zpow_ofNat] at xs
    rw [← add_sum_erase s _ mem]
    refine (add_le_add_right xs _).trans ?_
    have hle := decreasing hu top (low i mem)
    rw [le_div_iff₀ den,add_mul,div_mul_cancel₀ _ den.ne']
    linarith only [hle]

namespace Runs
variable {c : ℤ → ℝ} {m : ℤ} (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → c (n+m) = 1 ∧ c (n+2*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → c (n-2*m) = 1 ∧ c (n-3*m) = 1)))
include d

theorem far {a b : ℤ} (eq : c a = c b) (xa : c a ≠ c (a-m)) (xb : c b ≠ c (b-m))
    (near : b=a+m ∨ b=a+2*m ∨ b=a+3*m) : False := by
  have nz (i : ℤ) (z : c i ≠ c (i-m)) (h : c i = 0) : c (i-m) = 1 :=
    (d.2.2.1 _).resolve_left (fun t => z (h.trans t.symm))
  have one (i : ℤ) (z : c i ≠ c (i-m)) (h : c i = 1) : c (i-m) = 0 :=
    (d.2.2.1 _).resolve_right (fun t => z (h.trans t.symm))
  rcases d.2.2.1 a with h | h
  · have hb : c b = 0 := eq.symm.trans h
    have j := nz _ xb hb
    obtain ⟨j2,j3⟩ := d.2.2.2.2 _ hb j
    rcases near with e|e|e
    · rw [show b-m=a by omega,h] at j;norm_num at j
    · rw [show b-2*m=a by omega,h] at j2;norm_num at j2
    · rw [show b-3*m=a by omega,h] at j3;norm_num at j3
  · have hb := one _ xb (eq.symm.trans h)
    obtain ⟨j2,j3⟩ := d.2.2.2.1 _ h (one _ xa h)
    rcases near with e|e|e
    · rw [show b-m=a by omega,h] at hb;norm_num at hb
    · rw [show b-m=a+m by omega,j2] at hb;norm_num at hb
    · rw [show b-m=a+2*m by omega,j3] at hb;norm_num at hb

end Runs

namespace Runs
variable {c : ℤ → ℝ} {m : ℤ} (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → c (n+m) = 1 ∧ c (n+2*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → c (n-2*m) = 1 ∧ c (n-3*m) = 1)))
include d
theorem spacing {a b i j n : ℤ} (eq : c a = c b) (xa : c a ≠ c (a-m)) (xb : c b ≠ c (b-m))
    (ia : a=n+i*m) (jb : b=n+j*m) (lt : i < j) : a+4*m ≤ b := by
  by_cases h : i+4 ≤ j
  · rw [ia,jb,add_assoc,← add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h d.1.le) _
  apply ((Runs.far d) eq xa xb _).elim
  rcases show j=i+1 ∨ j=i+2 ∨ j=i+3 by omega with rfl|rfl|rfl
  · left;rw [ia,jb];ring
  · right;left;rw [ia,jb];ring
  · right;right;rw [ia,jb];ring

theorem cost (n : ℤ) {u : ℝ} (hu : 0 < u) (top : u ≤ 1) (scale : u^m=(47/50:ℝ))
    (s : Finset ℤ) (active : ∀ i ∈ s, c (n+i*m) ≠ c (n+i*m-m)) :
    (∑ i ∈ s, u^(n+i*m)) ≤ (235900/14127:ℝ)/2 := by
  classical
  let f := fun i : ℤ => n+i*m
  let P := fun i : ℤ => c (f i) = 1
  have low (i) (h : c (f i) = 1) : 0 ≤ f i := by
    by_contra! neg
    exact zero_ne_one ((d.2.1 _ neg).symm.trans h)
  have rise := packed hu top scale (s.filter P) f 0
    (fun i h => low i (mem_filter.mp h).2) (by
      intro i hi j hj lt
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨e,g⟩ := mem_filter.mp hj
      exact (Runs.spacing d) (b.trans g.symm) (active i a) (active j e) rfl rfl lt)
  let S := s.filter (fun i => ¬ P i)
  have fall (i) (h : i ∈ S) : c (f i) = 0 :=
    (d.2.2.1 _).resolve_right (mem_filter.mp h).2
  have later (i) (h : i ∈ S) : 3*m ≤ f i := by
    have eq : c (f i-m) = 1 := (d.2.2.1 _).resolve_left
      (fun z => active i (mem_filter.mp h).1 ((fall i h).trans z.symm))
    have x := (d.2.2.2.2 _ (fall i h) eq).2
    by_contra! neg
    exact zero_ne_one ((d.2.1 _ (show f i-3*m<0 by omega)).symm.trans x)
  have ends := packed hu top scale S f (3*m) later (by
    intro i hi j hj lt
    exact (Runs.spacing d) ((fall i hi).trans (fall j hj).symm)
      (active i (mem_filter.mp hi).1) (active j (mem_filter.mp hj).1) rfl rfl lt)
  have both := add_le_add rise ends
  unfold S at both
  rw [sum_filter_add_sum_filter_not,zpow_zero,mul_comm 3,zpow_mul,scale,zpow_ofNat] at both
  refine both.trans ?_
  norm_num

theorem eval_cost (n : ℤ) {u : ℝ} (hu : 0 < u) (top : u ≤ 1) (scale : u^m=(47/50:ℝ))
    (P : (LaurentPolynomial ℂ)) (hp : ∀ i : ℤ, P.coeff i =
        ((u^(n+i*m):ℝ):ℂ) * ((c (n+i*m)-c (n+i*m-m):ℝ):ℂ))
    (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) : ‖eval₂ (RingHom.id ℂ) z P‖ ≤ (235900/14127:ℝ)/2 := by
  have act (i : ℤ) (hi : i ∈ P.coeff.support) : c (n+i*m) ≠ c (n+i*m-m) := by
    intro e
    apply Finsupp.mem_support_iff.mp hi
    rw [hp,e,sub_self,Complex.ofReal_zero,mul_zero]
  rw [expand]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans ((Runs.cost d) n hu top scale _ act))
  intro i _
  rw [norm_mul,norm_zpow,hz,one_zpow,mul_one,hp,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^(n+i*m))]
  apply mul_le_of_le_one_right (by positivity)
  rcases d.2.2.1 (n+i*m) with h|h <;> rcases d.2.2.1 (n+i*m-m) with g|g <;> norm_num [h,g]

end Runs

theorem paired (P : (LaurentPolynomial ℂ)) (M : ℝ)
    (h : ∀ z : ℂˣ, ‖(z:ℂ)‖=1 → ‖eval₂ (RingHom.id ℂ) z P‖^2 + ‖eval₂ (RingHom.id ℂ) (-z) P‖^2 ≤ 2*M^2) :
    (∑ i ∈ P.coeff.support, ‖P.coeff i‖^2) ≤ M^2 := by
  let s := P.coeff.support
  let f := fun a : ℤ × ℤ => a.1-a.2
  let g := fun a : ℤ × ℤ => P.coeff a.1 * conj (P.coeff a.2)
  let G := fun a => (g a + g a*(-1:ℂ)^f a)/2
  have eval (z : ℂˣ) (hz : ‖(z:ℂ)‖=1) :
      (∑ i ∈ s ×ˢ s, g i * (z:ℂ)^f i) = eval₂ (RingHom.id ℂ) z P * conj (eval₂ (RingHom.id ℂ) z P) := by
      rw [sum_product,expand,map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [g,f,map_mul,conjpow _ hz,zpow_sub₀ (Units.ne_zero z),zpow_neg,div_eq_mul_inv]
      ring
  have a : (∑ i ∈ s ×ˢ s, if f i = 0 then g i else 0).re ≤ M^2 := by
    have replace : (∑ i ∈ s ×ˢ s, if f i = 0 then g i else 0) =
        ∑ i ∈ s ×ˢ s, if f i = 0 then G i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases e : f i = 0
      · simp only [e,if_true,G,zpow_zero];ring
      simp [e]
    rw [replace]
    apply average
    intro z hz
    have e : (∑ i ∈ s ×ˢ s, G i * (z:ℂ)^f i) =
        ((∑ i ∈ s ×ˢ s, g i * (z:ℂ)^f i) + ∑ i ∈ s ×ˢ s, g i * ((↑(-z):ℂ))^f i)/2 := by
      rw [← sum_add_distrib,Finset.sum_div]
      apply sum_congr rfl
      intro i _
      unfold G
      rw [show (↑(-z):ℂ) = -1*(z:ℂ) by simp, mul_zpow]
      ring
    rw [e,eval z hz,eval (-z) (by simpa using hz),Complex.mul_conj,Complex.mul_conj,
      Complex.div_ofNat_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    linarith only [h z hz]
  rw [sum_product] at a
  have e (i : ℤ) (hi : i ∈ s) :
      (∑ j ∈ s, if f (i,j) = 0 then g (i,j) else 0) = ((‖P.coeff i‖^2 : ℝ):ℂ) := by
    simp [f,g,sub_eq_zero,hi,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl e, ← Complex.ofReal_sum, Complex.ofReal_re] at a
  exact a

theorem combine (x a b a' b' : ℝ) (hx : 0 ≤ x)
    (aa : a^2+a'^2 = 2*(1+(47/50:ℝ)^6)) (bb : b^2+b'^2 = 2*(1+(47/50:ℝ)^2)) :
    ((235900/14127:ℝ)*(a+x*b))^2 + ((235900/14127:ℝ)*(a'+x*b'))^2 ≤ 2*(22+23*x)^2 := by
  have cross : 2*(a*b+a'*b') ≤ (23/22)*(a^2+a'^2)+(22/23)*(b^2+b'^2) := by
    linarith only [sq_nonneg (23*a-22*b),sq_nonneg (23*a'-22*b')]
  have key := mul_le_mul_of_nonneg_left cross (mul_nonneg (sq_nonneg (235900/14127:ℝ)) hx)
  have l : (235900/14127:ℝ)^2*(1+(47/50:ℝ)^6) ≤ 22^2 := by norm_num
  have r : (235900/14127:ℝ)^2*(1+(47/50:ℝ)^2) ≤ 23^2 := by norm_num
  rw [aa,bb] at key
  rw [show ((235900/14127:ℝ)*(a+x*b))^2+((235900/14127:ℝ)*(a'+x*b'))^2 =
      (235900/14127:ℝ)^2*((a^2+a'^2)+x*(2*(a*b+a'*b'))+x^2*(b^2+b'^2)) by ring,aa,bb]
  linear_combination 2*l + 2*x^2*r + (46/22)*x*l + (44/23)*x*r + key

end ThreeUnits

/- Uniform energy estimate for weighted columns. The filter is (1-y)² H,
where y = (47/50)T and H is a translated difference of squared magnitudes. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem periodic_max {m : ℤ} (hm : 0 < m) (f : ℤ → ℝ) (period : Function.Periodic f m) :
    ∃ n : ℤ, ∀ j, f j ≤ f n := by
  obtain ⟨n,_,top⟩ := (Ico 0 m).exists_max_image f ⟨0,mem_Ico.mpr ⟨le_rfl,hm⟩⟩
  refine ⟨n,fun j => ?_⟩
  have e := period.zsmul (j/m) (j%m)
  rw [zsmul_eq_mul,Int.cast_id,mul_comm (j/m),Int.emod_add_mul_ediv] at e
  rw [e]
  exact top _ (mem_Ico.mpr ⟨Int.emod_nonneg j hm.ne',Int.emod_lt_of_pos _ hm⟩)

theorem peak {A w : ℂ} {m p : ℤ} (hm : 0 < m) (D : ℤ → ℂ)
    (per : ∀ n, ‖D (n+m)‖ = ‖D n‖)
    (eq : ∀ n, ‖A * D n - w * D (n-p)‖ ≤ (235900/14127:ℝ)) (n : ℤ) :
    |‖A‖-‖w‖| * ‖D n‖ ≤ (235900/14127:ℝ) := by
  obtain ⟨i,top⟩ := periodic_max hm (fun n => ‖D n‖) per
  refine (mul_le_mul_of_nonneg_left (top n) (abs_nonneg _)).trans ?_
  have diff (j : ℤ) : |‖A‖*‖D j‖ - ‖w‖*‖D (j-p)‖| ≤ (235900/14127:ℝ) := by
    rw [← norm_mul,← norm_mul]
    exact (abs_norm_sub_norm_le _ _).trans (eq j)
  rcases le_total ‖w‖ ‖A‖ with ge|le
  · rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    linarith only [(le_abs_self _).trans (diff i),
      mul_le_mul_of_nonneg_left (top (i-p)) (norm_nonneg w)]
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    have v := (neg_le_abs _).trans (diff (i+p))
    rw [add_sub_cancel_right] at v
    linarith only [v,mul_le_mul_of_nonneg_left (top (i+p)) (norm_nonneg A)]

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
include yEq geoEq HEq

theorem circle (x : ℝ) (z : ℂˣ) (hz : ‖(z:ℂ)‖=1) :
    ‖eval₂ (RingHom.id ℂ) z (H x)‖ = |‖eval₂ (RingHom.id ℂ) z geo‖^2-x^2| := by
  have unit : (z:ℂ)*conj (z:ℂ)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
  have rev : eval₂ (RingHom.id ℂ) z (C (((47/50:ℝ):ℂ)^2)+y+T 2) = (z:ℂ)^2*conj (eval₂ (RingHom.id ℂ) z geo) := by
    simp only [geoEq,yEq,map_add,map_one,map_mul,map_pow,evC,evT,zpow_ofNat,
      Complex.conj_ofReal]
    linear_combination - ((47/50:ℝ):ℂ) * ((z:ℂ) + ((47/50:ℝ):ℂ)*((z:ℂ)*conj (z:ℂ)+1)) * unit
  rw [HEq,map_sub,map_mul,rev,map_mul,evC,evT,zpow_ofNat]
  rw [show eval₂ (RingHom.id ℂ) z geo*((z:ℂ)^2*conj (eval₂ (RingHom.id ℂ) z geo))-(x:ℂ)^2*(z:ℂ)^2 =
      (z:ℂ)^2*(eval₂ (RingHom.id ℂ) z geo*conj (eval₂ (RingHom.id ℂ) z geo)-(x:ℂ)^2) by ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_mul,norm_pow,hz,one_pow,one_mul,← Complex.ofReal_pow,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
include yEq geoEq HEq FEq

theorem pointwise (P : (LaurentPolynomial ℂ)) (x : ℝ) (hx : 0 ≤ x) (z : ℂˣ) (hz : ‖(z:ℂ)‖=1)
    (bound : |‖eval₂ (RingHom.id ℂ) z geo‖-x| * ‖eval₂ (RingHom.id ℂ) z ((1-y)*P)‖ ≤ (235900/14127:ℝ)) :
    ‖eval₂ (RingHom.id ℂ) z (F x*P)‖ ≤ (235900/14127:ℝ) * (‖1-(eval₂ (RingHom.id ℂ) z y)^3‖+x*‖1-eval₂ (RingHom.id ℂ) z y‖) := by
  rw [show F x*P = (1-y)*H x*((1-y)*P) by rw [FEq];ring,
    map_mul,map_mul,norm_mul,norm_mul,(circle yEq geoEq HEq) _ z hz,sq_sub_sq,abs_mul,
    abs_of_nonneg (show 0 ≤ ‖eval₂ (RingHom.id ℂ) z geo‖+x by positivity)]
  have c : eval₂ (RingHom.id ℂ) z (1-y)*eval₂ (RingHom.id ℂ) z geo=1-(eval₂ (RingHom.id ℂ) z y)^3 := by
    simp only [geoEq,map_sub,map_add,map_one,map_pow]
    ring
  rw [← c,norm_mul,show 1-eval₂ (RingHom.id ℂ) z y=eval₂ (RingHom.id ℂ) z (1-y) by simp]
  linarith only [mul_le_mul_of_nonneg_right bound
    (show 0 ≤ ‖eval₂ (RingHom.id ℂ) z (1-y)‖ * (‖eval₂ (RingHom.id ℂ) z geo‖+x) by positivity)]

theorem finite_bound {m p : ℤ} (hm : 0 < m) (w : ℂ) (D : ℤ → (LaurentPolynomial ℂ))
    (period : ∀ n, D (n+m) = T (-1)*D n)
    (jump : ∀ n (z : ℂˣ), ‖(z:ℂ)‖ = 1 →
      ‖eval₂ (RingHom.id ℂ) z ((1-y)*(geo*D n-C w*D (n-p)))‖ ≤ (235900/14127:ℝ)) (n : ℤ) :
    let P := F ‖w‖*D n
    (∑ i ∈ P.coeff.support, ‖P.coeff i‖^2) ≤ (22+23*‖w‖)^2 := by
  have one (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
      ‖eval₂ (RingHom.id ℂ) z (F ‖w‖ * D n)‖ ≤ (235900/14127:ℝ)*(‖1-(eval₂ (RingHom.id ℂ) z y)^3‖+‖w‖*‖1-eval₂ (RingHom.id ℂ) z y‖) := by
    apply (pointwise yEq geoEq HEq FEq) _ _ (norm_nonneg _) z hz
    apply peak (p:=p) (A:=eval₂ (RingHom.id ℂ) z geo) (w:=w) hm (fun n => eval₂ (RingHom.id ℂ) z ((1-y)*D n)) _ _ n
    · intro j
      rw [period,show (1-y)*(T (-1)*D j)=T (-1)*((1-y)*D j) by ring,
        map_mul,evT,norm_mul,norm_zpow,hz,one_zpow,one_mul]
    · intro j
      have e := jump j z hz
      simp only [map_mul,map_sub,evC] at e ⊢
      convert e using 2
      ring
  apply paired
  intro z hz
  have zz : eval₂ (RingHom.id ℂ) (-z) y = -eval₂ (RingHom.id ℂ) z y := by simp [yEq]
  have mag : ‖eval₂ (RingHom.id ℂ) z y‖ = (47/50:ℝ) := by
    simp [yEq,hz]
  have left := one z hz
  have right := one (-z) (by simpa using hz)
  rw [zz,show (-eval₂ (RingHom.id ℂ) z y)^3 = -(eval₂ (RingHom.id ℂ) z y)^3 by ring,sub_neg_eq_add,sub_neg_eq_add] at right
  have a := parallelogram_law_with_norm ℂ (1:ℂ) ((eval₂ (RingHom.id ℂ) z y)^3)
  have b := parallelogram_law_with_norm ℂ (1:ℂ) (eval₂ (RingHom.id ℂ) z y)
  rw [norm_one,one_pow,norm_pow,mag,← pow_mul] at a
  rw [norm_one,one_pow,mag] at b
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) left 2)
    (pow_le_pow_left₀ (norm_nonneg _) right 2)).trans ?_
  exact combine _ _ _ _ _ (norm_nonneg w) ((add_comm _ _).trans a) ((add_comm _ _).trans b)

end

theorem scale_exists (m : ℤ) (mp : 0 < m) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u^m=(47/50:ℝ) := by
  lift m to ℕ using mp.le
  have h : m ≠ 0 := by omega
  have hr : 0 < (47/50:ℝ) := by norm_num
  exact ⟨(47/50:ℝ) ^ (m:ℝ)⁻¹, by positivity,
    Real.rpow_le_one hr.le (by norm_num) (by positivity),
    (zpow_natCast _ m).trans (Real.rpow_inv_natCast_pow hr.le h)⟩

theorem columns {m : ℤ} (mp : 0 < m) (u : ℝ) (b : ℤ → ℂ)
    (neg : ∀ i < 0, b i = 0) (M : ℤ) (fin : ∀ i > M, b i = 0) :
    ∃ B : ℤ → (LaurentPolynomial ℂ), ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m) := by
  let g (n i : ℤ) := ((u^(n+i*m):ℝ):ℂ) * b (n+i*m)
  refine ⟨fun n => ∑ i ∈ Icc (-|n|) (|M|+|n|), C (g n i)*T i, ?_⟩
  intro n i
  change (∑ j ∈ Icc (-|n|) (|M|+|n|), C (g n j)*T j).coeff i = g n i
  simp only [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_ite_eq']
  split
  · rfl
  · next h =>
    rw [mem_Icc] at h
    have h1 := le_abs_self n
    have h2 := neg_le_abs n
    have h3 := abs_nonneg n
    have h4 := le_abs_self M
    have h5 := abs_nonneg M
    unfold g
    by_cases f : i < -|n|
    · have z := mul_le_mul_of_nonpos_left (show (1:ℤ) ≤ m by omega) (show i ≤ 0 by omega)
      rw [neg _ (by omega),mul_zero]
    · have z := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ m by omega) (show 0 ≤ i by omega)
      rw [fin _ (by omega),mul_zero]

variable {u : ℝ} {m : ℤ} {b : ℤ → ℂ} {B : ℤ → (LaurentPolynomial ℂ)}

theorem Cols.shift (bcol : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m)) (n : ℤ) : B (n+m) = T (-1)*B n := by
  ext i
  rw [coeff_shift,bcol,bcol,show n+m+i*m=n+(i- -1)*m by ring]

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
include yEq

theorem Cols.diff (bcol : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m)) (hu : 0 < u) (scale : u^m = (47/50:ℝ)) (n i : ℤ) :
    ((1-y)*B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*(b (n+i*m)-b (n+i*m-m)) := by
  rw [sub_mul,one_mul,yEq,mul_assoc,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    coeff_scalar,coeff_shift,bcol,bcol,show n+(i-1)*m=n+i*m-m by ring,mul_sub]
  have e : (47/50:ℝ)*u^(n+i*m-m) = u^(n+i*m) := by
    rw [← scale,← zpow_add₀ hu.ne',add_sub_cancel]
  rw [← mul_assoc,← Complex.ofReal_mul,e]

end

theorem Cols.horizontal (bcol : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m)) (hu : 0 < u) (p : ℤ) :
    ∀ n i, ((fun n => B n-C ((u^p:ℝ):ℂ)*B (n-p)) n).coeff i = ((u^(n+i*m):ℝ):ℂ)*(fun i => b i-b (i-p)) (n+i*m) := by
  intro n i
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,bcol,bcol,
    show n-p+i*m=n+i*m-p by omega,← mul_assoc,← Complex.ofReal_mul,
    ← zpow_add₀ hu.ne',show p+(n+i*m-p)=n+i*m by omega,mul_sub]

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
include yEq geoEq

theorem Cols.product (bcol : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m)) (hu : 0 < u) (scale : u^m = (47/50:ℝ))
    (p : ℤ) (w : ℂ) : ∀ n i, ((fun n => geo*B n - C (((u^p:ℝ):ℂ)*w)*B (n-p)) n).coeff i = ((u^(n+i*m):ℝ):ℂ)*(fun i => b i + b (i-m) + b (i-2*m) - w*b (i-p)) (n+i*m) := by
  intro n i
  dsimp only
  rw [geoEq,add_mul,add_mul,one_mul,yEq,mul_pow,← map_pow,T_pow,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_assoc,mul_assoc,
    coeff_scalar,coeff_scalar,coeff_scalar,coeff_shift,coeff_shift,bcol,bcol,bcol,bcol]
  simp only [Nat.cast_ofNat,mul_one]
  rw [show n-p+i*m=n+i*m-p by omega,
    show n+(i-1)*m=n+i*m-m by ring,show n+(i-2)*m=n+i*m-2*m by ring]
  have eq (a : ℤ) :
      ((u^a:ℝ):ℂ)*((u^(n+i*m-a):ℝ):ℂ)=((u^(n+i*m):ℝ):ℂ) := by
    rw [← Complex.ofReal_mul,← zpow_add₀ hu.ne',show a+(n+i*m-a)=n+i*m by omega]
  have d := eq m
  have e := eq (2*m)
  rw [scale] at d
  rw [mul_comm 2 m,zpow_mul,scale,zpow_ofNat,Complex.ofReal_pow,mul_comm m 2] at e
  linear_combination b (n+i*m-m)*d + b (n+i*m-2*m)*e - w*b (n+i*m-p)*eq p

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
include yEq geoEq HEq FEq

theorem global {m p : ℤ} {u : ℝ} {w : ℂ} {b : ℤ → ℂ} {c : ℤ → ℝ}
    (pp : 0 < p) (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → c (n+m) = 1 ∧ c (n+2*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → c (n-2*m) = 1 ∧ c (n-3*m) = 1))) (fin : ∃ M : ℤ, ∀ i > M, c i = 0) (hu : 0 < u) (top : u ≤ 1) (scale : u^m = (47/50:ℝ))
    (eq : ∀ i, b i+b (i-m)+b (i-2*m)-w*b (i-p) = (c i:ℂ))
    {D : ℤ → (LaurentPolynomial ℂ)} (dc : ∀ n i, (D n).coeff i = ((u^(n+i*m):ℝ):ℂ)*(fun i => b i-b (i-p)) (n+i*m))
    (n : ℤ) (I : Finset ℤ) :
    let x := u^p * ‖w‖
    (∑ i ∈ I, ‖(F x * D n).coeff i‖^2) ≤ (22+23*x)^2 := by
  let z := ((u^p:ℝ):ℂ)
  let V (n : ℤ) := geo*D n-C (z*w)*D (n-p)
  have vc : ∀ n i, (V n).coeff i = ((u^(n+i*m):ℝ):ℂ)*(fun k => (c k:ℂ)-(c (k-p):ℂ)) (n+i*m) := by
    have h := Cols.product (b:=fun i => b i-b (i-p)) (B:=D) yEq geoEq dc hu scale p w
    have t : (fun i => b i-b (i-p)+(b (i-m)-b (i-m-p))+(b (i-2*m)-b (i-2*m-p))-
        w*(b (i-p)-b (i-p-p))) = (fun k => (c k:ℂ)-(c (k-p):ℂ)) := by
      funext i
      rw [← eq i,← eq (i-p),show i-p-m=i-m-p by omega,show i-p-2*m=i-2*m-p by omega]
      ring
    rw [← t]
    exact h
  obtain ⟨M,tail⟩ := fin
  obtain ⟨A,ac⟩ := columns d.1 u (fun k => (c k:ℂ)) (fun i h => by simp [d.2.1 i h]) M
    (fun i h => by simp [tail i h])
  have jump (k : ℤ) (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) : ‖eval₂ (RingHom.id ℂ) a ((1-y)*V k)‖ ≤ (235900/14127:ℝ) := by
    let cut (n : ℤ) := (1-y)*A n
    have bound (n : ℤ) : ‖eval₂ (RingHom.id ℂ) a (cut n)‖ ≤ (235900/14127:ℝ)/2 :=
      (Runs.eval_cost d) n hu top scale (cut n) (by
        intro i
        unfold cut
        rw [Cols.diff (b:=fun i => (c i:ℂ)) yEq ac hu scale,Complex.ofReal_sub]) a ha
    have sep : V k = A k-C z*A (k-p) := by
      ext i
      exact (vc k i).trans ((Cols.horizontal (b:=fun i => (c i:ℂ)) ac hu p k i).symm)
    rw [sep,mul_sub,show (1-y)*(C z*A (k-p))=C z*((1-y)*A (k-p)) by ring,
      map_sub,map_mul (eval₂ (RingHom.id ℂ) a) (C z),evC]
    have zn : ‖z‖ ≤ 1 := by
      unfold z
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^p)]
      simpa using decreasing hu top pp.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (bound k) ((mul_le_of_le_one_left (norm_nonneg (eval₂ (RingHom.id ℂ) a (cut (k-p)))) zn).trans
      (bound (k-p)))).trans (add_halves (235900/14127:ℝ)).le
  have aux := finite_bound (p:=p) yEq geoEq HEq FEq d.1 (z*w) D (Cols.shift (b:=fun i => b i-b (i-p)) (u:=u) dc) jump n
  have ne : ‖z*w‖ = u^p*‖w‖ := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^p)]
  rw [ne] at aux
  let W := F (u^p*‖w‖)*D n
  change ∑ i ∈ I, ‖W.coeff i‖^2 ≤ _
  have z0 : (∑ i ∈ I, ‖W.coeff i‖^2) = ∑ i ∈ I ∩ W.coeff.support, ‖W.coeff i‖^2 := by
    symm
    apply sum_subset inter_subset_left
    intro i hi hn
    have out : i ∉ W.coeff.support := fun he => hn (mem_inter.mpr ⟨hi,he⟩)
    simp [Finsupp.notMem_support_iff.mp out]
  rw [z0]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun i _ _ => sq_nonneg ‖W.coeff i‖)).trans aux

end

end ThreeUnits

/- Weighted Cauchy-Schwarz and the two dual certificates. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem monotone_cost {x y : ℝ} (hy : 0 < y) (le : y ≤ x) (j : ℕ) (hj : 1 ≤ j) :
    (22+23*x)/x^j ≤ (22+23*y)/y^j := by
  have h := hy.trans_le le
  have l : y^j ≤ x^j := by gcongr
  have t : x*y^j ≤ y*x^j := by
    obtain _|k := j
    · omega
    rw [pow_succ,pow_succ,mul_left_comm x (y^k),mul_left_comm y (x^k),mul_comm x y]
    gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [l,t]

section
variable {test : (ℤ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (testEq : ∀ A a b c d e, test A a b c d e = a*A 4+b*A 5+c*A 6+d*A 7+e*A 8)
variable {cost : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (costEq : ∀ a b c d e, cost a b c d e = (a/(47/50:ℝ)^4)^2+(b/(47/50:ℝ)^5)^2+(c/(47/50:ℝ)^6)^2+(d/(47/50:ℝ)^7)^2+(e/(47/50:ℝ)^8)^2)
variable {budget : (ℤ → ℝ) → ℝ} (budgetEq : ∀ A, budget A = ((47/50:ℝ)^4*A 4)^2+((47/50:ℝ)^5*A 5)^2+((47/50:ℝ)^6*A 6)^2+((47/50:ℝ)^7*A 7)^2+((47/50:ℝ)^8*A 8)^2)
include testEq costEq budgetEq

theorem dual (A : ℤ → ℝ) (a b c d e : ℝ) :
    test A a b c d e ≤ Real.sqrt (cost a b c d e)*Real.sqrt (budget A) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    ![a/(47/50:ℝ)^4,b/(47/50:ℝ)^5,c/(47/50:ℝ)^6,d/(47/50:ℝ)^7,e/(47/50:ℝ)^8]
    ![(47/50:ℝ)^4*A 4,(47/50:ℝ)^5*A 5,(47/50:ℝ)^6*A 6,(47/50:ℝ)^7*A 7,(47/50:ℝ)^8*A 8]
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  have join (u v : ℝ) (i : ℕ) : u/(47/50:ℝ)^i*((47/50:ℝ)^i*v) = u*v := by
    have hr : 0 < (47/50:ℝ) := by norm_num
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero i hr.ne')]
  rw [testEq,costEq,budgetEq]
  simpa only [join,add_assoc] using h

theorem test_bound {A : ℤ → ℝ} {x y : ℝ} (hy : 0 < y) (le : y ≤ x)
    (j : ℕ) (hj : 1 ≤ j) (bound : budget A ≤ ((22+23*x)/x^j)^2)
    (a b c d e M : ℝ) (m : 0 ≤ M) (val : cost a b c d e ≤ M^2) :
    test A a b c d e ≤ M*((22+23*y)/y^j) := by
  have h := hy.trans_le le
  refine ((dual testEq costEq budgetEq) A a b c d e).trans (mul_le_mul ?_ ?_ (by positivity) m)
  · exact (Real.sqrt_le_iff).mpr ⟨m,val⟩
  · exact ((Real.sqrt_le_iff).mpr ⟨by positivity,bound⟩).trans (monotone_cost hy le j hj)

end

namespace Witness

section
variable {test : (ℤ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (testEq : ∀ A a b c d e, test A a b c d e = a*A 4+b*A 5+c*A 6+d*A 7+e*A 8)
variable {step : (ℤ → ℝ) → ℤ → ℝ} (stepEq : ∀ A i, step A i = A i + A (i-1) + A (i-2))
include testEq stepEq

variable {budget : (ℤ → ℝ) → ℝ}
variable {U : ℕ → ℤ → ℝ} {x : ℝ} (d : (
    (∀ j, 1 ≤ j → j ≤ 11 → U j (-1) = 0) ∧
    (∀ j, 1 ≤ j → j ≤ 11 → U j (-2) = 0) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 11 → ∀ i : ℤ, 0 ≤ i → i ≤ 8 →
    step (U j) i = U (j-1) i) ∧
    (step (U 1) 0 = (47/50:ℝ)^2) ∧
    (step (U 1) 1 = 1-(47/50:ℝ)^2) ∧
    (step (U 1) 2 = (1-(47/50:ℝ)^2-x^2)/(47/50:ℝ)^2) ∧
    (∀ j, 1 ≤ j → j ≤ 11 → budget (U j) ≤ ((22+23*x)/x^j)^2)))
include d

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7200000 in
theorem id1 :
    test (U 1) 698 1480 1016 (-1096) 256 +
    test (U 9) 814 (-384) 768 (-1424) (-432) +
    test (U 11) 2272 (-1136) (-760) 824 176 =
    1464788*(47/50:ℝ)^2 - 638384*(1-(47/50:ℝ)^2) + 114680*((1-(47/50:ℝ)^2-x^2)/(47/50:ℝ)^2) := by
  simp only [testEq]
  linear_combination (norm := (norm_num [stepEq]; ring))
    176 * d.2.2.1 11 (by decide) (by decide) 8 (by decide) (by decide) +
    648 * d.2.2.1 11 (by decide) (by decide) 7 (by decide) (by decide) +
    (-1584) * d.2.2.1 11 (by decide) (by decide) 6 (by decide) (by decide) +
    (-200) * d.2.2.1 11 (by decide) (by decide) 5 (by decide) (by decide) +
    4056 * d.2.2.1 11 (by decide) (by decide) 4 (by decide) (by decide) +
    (-3856) * d.2.2.1 11 (by decide) (by decide) 3 (by decide) (by decide) +
    (-200) * d.2.2.1 11 (by decide) (by decide) 2 (by decide) (by decide) +
    4056 * d.2.2.1 11 (by decide) (by decide) 1 (by decide) (by decide) +
    (-3856) * d.2.2.1 11 (by decide) (by decide) 0 (by decide) (by decide) +
    (-200) * d.1 11 (by decide) (by decide) +
    3856 * d.2.1 11 (by decide) (by decide) +
    176 * d.2.2.1 10 (by decide) (by decide) 8 (by decide) (by decide) +
    472 * d.2.2.1 10 (by decide) (by decide) 7 (by decide) (by decide) +
    (-2232) * d.2.2.1 10 (by decide) (by decide) 6 (by decide) (by decide) +
    1560 * d.2.2.1 10 (by decide) (by decide) 5 (by decide) (by decide) +
    4728 * d.2.2.1 10 (by decide) (by decide) 4 (by decide) (by decide) +
    (-10144) * d.2.2.1 10 (by decide) (by decide) 3 (by decide) (by decide) +
    5216 * d.2.2.1 10 (by decide) (by decide) 2 (by decide) (by decide) +
    8984 * d.2.2.1 10 (by decide) (by decide) 1 (by decide) (by decide) +
    (-18056) * d.2.2.1 10 (by decide) (by decide) 0 (by decide) (by decide) +
    9072 * d.1 10 (by decide) (by decide) +
    18056 * d.2.1 10 (by decide) (by decide) +
    (-256) * d.2.2.1 9 (by decide) (by decide) 8 (by decide) (by decide) +
    (-696) * d.2.2.1 9 (by decide) (by decide) 7 (by decide) (by decide) +
    (-512) * d.2.2.1 9 (by decide) (by decide) 6 (by decide) (by decide) +
    2384 * d.2.2.1 9 (by decide) (by decide) 5 (by decide) (by decide) +
    3670 * d.2.2.1 9 (by decide) (by decide) 4 (by decide) (by decide) +
    (-16198) * d.2.2.1 9 (by decide) (by decide) 3 (by decide) (by decide) +
    17744 * d.2.2.1 9 (by decide) (by decide) 2 (by decide) (by decide) +
    7438 * d.2.2.1 9 (by decide) (by decide) 1 (by decide) (by decide) +
    (-43238) * d.2.2.1 9 (by decide) (by decide) 0 (by decide) (by decide) +
    35800 * d.1 9 (by decide) (by decide) +
    43238 * d.2.1 9 (by decide) (by decide) +
    (-256) * d.2.2.1 8 (by decide) (by decide) 8 (by decide) (by decide) +
    (-440) * d.2.2.1 8 (by decide) (by decide) 7 (by decide) (by decide) +
    184 * d.2.2.1 8 (by decide) (by decide) 6 (by decide) (by decide) +
    2640 * d.2.2.1 8 (by decide) (by decide) 5 (by decide) (by decide) +
    846 * d.2.2.1 8 (by decide) (by decide) 4 (by decide) (by decide) +
    (-19684) * d.2.2.1 8 (by decide) (by decide) 3 (by decide) (by decide) +
    36582 * d.2.2.1 8 (by decide) (by decide) 2 (by decide) (by decide) +
    (-9460) * d.2.2.1 8 (by decide) (by decide) 1 (by decide) (by decide) +
    (-70360) * d.2.2.1 8 (by decide) (by decide) 0 (by decide) (by decide) +
    79820 * d.1 8 (by decide) (by decide) +
    70360 * d.2.1 8 (by decide) (by decide) +
    (-256) * d.2.2.1 7 (by decide) (by decide) 8 (by decide) (by decide) +
    (-184) * d.2.2.1 7 (by decide) (by decide) 7 (by decide) (by decide) +
    624 * d.2.2.1 7 (by decide) (by decide) 6 (by decide) (by decide) +
    2200 * d.2.2.1 7 (by decide) (by decide) 5 (by decide) (by decide) +
    (-1978) * d.2.2.1 7 (by decide) (by decide) 4 (by decide) (by decide) +
    (-19906) * d.2.2.1 7 (by decide) (by decide) 3 (by decide) (by decide) +
    58466 * d.2.2.1 7 (by decide) (by decide) 2 (by decide) (by decide) +
    (-48020) * d.2.2.1 7 (by decide) (by decide) 1 (by decide) (by decide) +
    (-80806) * d.2.2.1 7 (by decide) (by decide) 0 (by decide) (by decide) +
    128826 * d.1 7 (by decide) (by decide) +
    80806 * d.2.1 7 (by decide) (by decide) +
    (-256) * d.2.2.1 6 (by decide) (by decide) 8 (by decide) (by decide) +
    72 * d.2.2.1 6 (by decide) (by decide) 7 (by decide) (by decide) +
    808 * d.2.2.1 6 (by decide) (by decide) 6 (by decide) (by decide) +
    1320 * d.2.2.1 6 (by decide) (by decide) 5 (by decide) (by decide) +
    (-4106) * d.2.2.1 6 (by decide) (by decide) 4 (by decide) (by decide) +
    (-17120) * d.2.2.1 6 (by decide) (by decide) 3 (by decide) (by decide) +
    79692 * d.2.2.1 6 (by decide) (by decide) 2 (by decide) (by decide) +
    (-110592) * d.2.2.1 6 (by decide) (by decide) 1 (by decide) (by decide) +
    (-49906) * d.2.2.1 6 (by decide) (by decide) 0 (by decide) (by decide) +
    160498 * d.1 6 (by decide) (by decide) +
    49906 * d.2.1 6 (by decide) (by decide) +
    (-256) * d.2.2.1 5 (by decide) (by decide) 8 (by decide) (by decide) +
    328 * d.2.2.1 5 (by decide) (by decide) 7 (by decide) (by decide) +
    736 * d.2.2.1 5 (by decide) (by decide) 6 (by decide) (by decide) +
    256 * d.2.2.1 5 (by decide) (by decide) 5 (by decide) (by decide) +
    (-5098) * d.2.2.1 5 (by decide) (by decide) 4 (by decide) (by decide) +
    (-12278) * d.2.2.1 5 (by decide) (by decide) 3 (by decide) (by decide) +
    97068 * d.2.2.1 5 (by decide) (by decide) 2 (by decide) (by decide) +
    (-195382) * d.2.2.1 5 (by decide) (by decide) 1 (by decide) (by decide) +
    48408 * d.2.2.1 5 (by decide) (by decide) 0 (by decide) (by decide) +
    146974 * d.1 5 (by decide) (by decide) +
    (-48408) * d.2.1 5 (by decide) (by decide) +
    (-256) * d.2.2.1 4 (by decide) (by decide) 8 (by decide) (by decide) +
    584 * d.2.2.1 4 (by decide) (by decide) 7 (by decide) (by decide) +
    408 * d.2.2.1 4 (by decide) (by decide) 6 (by decide) (by decide) +
    (-736) * d.2.2.1 4 (by decide) (by decide) 5 (by decide) (by decide) +
    (-4770) * d.2.2.1 4 (by decide) (by decide) 4 (by decide) (by decide) +
    (-6772) * d.2.2.1 4 (by decide) (by decide) 3 (by decide) (by decide) +
    108610 * d.2.2.1 4 (by decide) (by decide) 2 (by decide) (by decide) +
    (-297220) * d.2.2.1 4 (by decide) (by decide) 1 (by decide) (by decide) +
    237018 * d.2.2.1 4 (by decide) (by decide) 0 (by decide) (by decide) +
    60202 * d.1 4 (by decide) (by decide) +
    (-237018) * d.2.1 4 (by decide) (by decide) +
    (-256) * d.2.2.1 3 (by decide) (by decide) 8 (by decide) (by decide) +
    840 * d.2.2.1 3 (by decide) (by decide) 7 (by decide) (by decide) +
    (-176) * d.2.2.1 3 (by decide) (by decide) 6 (by decide) (by decide) +
    (-1400) * d.2.2.1 3 (by decide) (by decide) 5 (by decide) (by decide) +
    (-3194) * d.2.2.1 3 (by decide) (by decide) 4 (by decide) (by decide) +
    (-2178) * d.2.2.1 3 (by decide) (by decide) 3 (by decide) (by decide) +
    113982 * d.2.2.1 3 (by decide) (by decide) 2 (by decide) (by decide) +
    (-409024) * d.2.2.1 3 (by decide) (by decide) 1 (by decide) (by decide) +
    532060 * d.2.2.1 3 (by decide) (by decide) 0 (by decide) (by decide) +
    (-123036) * d.1 3 (by decide) (by decide) +
    (-532060) * d.2.1 3 (by decide) (by decide) +
    (-256) * d.2.2.1 2 (by decide) (by decide) 8 (by decide) (by decide) +
    1096 * d.2.2.1 2 (by decide) (by decide) 7 (by decide) (by decide) +
    (-1016) * d.2.2.1 2 (by decide) (by decide) 6 (by decide) (by decide) +
    (-1480) * d.2.2.1 2 (by decide) (by decide) 5 (by decide) (by decide) +
    (-698) * d.2.2.1 2 (by decide) (by decide) 4 (by decide) (by decide) +
    114680 * d.2.2.1 2 (by decide) (by decide) 2 (by decide) (by decide) +
    (-523704) * d.2.2.1 2 (by decide) (by decide) 1 (by decide) (by decide) +
    941084 * d.2.2.1 2 (by decide) (by decide) 0 (by decide) (by decide) +
    (-417380) * d.1 2 (by decide) (by decide) +
    (-941084) * d.2.1 2 (by decide) (by decide) +
    114680 * d.2.2.2.2.2.1 +
    (-638384) * d.2.2.2.2.1 +
    1464788 * d.2.2.2.1 +
    (-826404) * d.1 1 (by decide) (by decide) +
    (-1464788) * d.2.1 1 (by decide) (by decide)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7200000 in
theorem id2 :
    test (U 4) (-5184) (-1175) 4440 (-2265) 345 +
    test (U 9) 979 (-2785) 2745 1110 (-480) +
    test (U 11) 2565 1875 (-1770) (-300) 135 =
    564555*(47/50:ℝ)^2 - 81150*(1-(47/50:ℝ)^2) := by
  simp only [testEq]
  linear_combination (norm := (norm_num [stepEq]; ring))
    135 * d.2.2.1 11 (by decide) (by decide) 8 (by decide) (by decide) +
    (-435) * d.2.2.1 11 (by decide) (by decide) 7 (by decide) (by decide) +
    (-1470) * d.2.2.1 11 (by decide) (by decide) 6 (by decide) (by decide) +
    3780 * d.2.2.1 11 (by decide) (by decide) 5 (by decide) (by decide) +
    255 * d.2.2.1 11 (by decide) (by decide) 4 (by decide) (by decide) +
    (-4035) * d.2.2.1 11 (by decide) (by decide) 3 (by decide) (by decide) +
    3780 * d.2.2.1 11 (by decide) (by decide) 2 (by decide) (by decide) +
    255 * d.2.2.1 11 (by decide) (by decide) 1 (by decide) (by decide) +
    (-4035) * d.2.2.1 11 (by decide) (by decide) 0 (by decide) (by decide) +
    3780 * d.1 11 (by decide) (by decide) +
    4035 * d.2.1 11 (by decide) (by decide) +
    135 * d.2.2.1 10 (by decide) (by decide) 8 (by decide) (by decide) +
    (-570) * d.2.2.1 10 (by decide) (by decide) 7 (by decide) (by decide) +
    (-1035) * d.2.2.1 10 (by decide) (by decide) 6 (by decide) (by decide) +
    5385 * d.2.2.1 10 (by decide) (by decide) 5 (by decide) (by decide) +
    (-4095) * d.2.2.1 10 (by decide) (by decide) 4 (by decide) (by decide) +
    (-5325) * d.2.2.1 10 (by decide) (by decide) 3 (by decide) (by decide) +
    13200 * d.2.2.1 10 (by decide) (by decide) 2 (by decide) (by decide) +
    (-7620) * d.2.2.1 10 (by decide) (by decide) 1 (by decide) (by decide) +
    (-9615) * d.2.2.1 10 (by decide) (by decide) 0 (by decide) (by decide) +
    17235 * d.1 10 (by decide) (by decide) +
    9615 * d.2.1 10 (by decide) (by decide) +
    (-345) * d.2.2.1 9 (by decide) (by decide) 8 (by decide) (by decide) +
    885 * d.2.2.1 9 (by decide) (by decide) 7 (by decide) (by decide) +
    1170 * d.2.2.1 9 (by decide) (by decide) 6 (by decide) (by decide) +
    545 * d.2.2.1 9 (by decide) (by decide) 5 (by decide) (by decide) +
    (-4831) * d.2.2.1 9 (by decide) (by decide) 4 (by decide) (by decide) +
    (-1039) * d.2.2.1 9 (by decide) (by decide) 3 (by decide) (by decide) +
    19070 * d.2.2.1 9 (by decide) (by decide) 2 (by decide) (by decide) +
    (-25651) * d.2.2.1 9 (by decide) (by decide) 1 (by decide) (by decide) +
    (-3034) * d.2.2.1 9 (by decide) (by decide) 0 (by decide) (by decide) +
    28685 * d.1 9 (by decide) (by decide) +
    3034 * d.2.1 9 (by decide) (by decide) +
    (-345) * d.2.2.1 8 (by decide) (by decide) 8 (by decide) (by decide) +
    1230 * d.2.2.1 8 (by decide) (by decide) 7 (by decide) (by decide) +
    285 * d.2.2.1 8 (by decide) (by decide) 6 (by decide) (by decide) +
    (-970) * d.2.2.1 8 (by decide) (by decide) 5 (by decide) (by decide) +
    (-4146) * d.2.2.1 8 (by decide) (by decide) 4 (by decide) (by decide) +
    4077 * d.2.2.1 8 (by decide) (by decide) 3 (by decide) (by decide) +
    19139 * d.2.2.1 8 (by decide) (by decide) 2 (by decide) (by decide) +
    (-48867) * d.2.2.1 8 (by decide) (by decide) 1 (by decide) (by decide) +
    26694 * d.2.2.1 8 (by decide) (by decide) 0 (by decide) (by decide) +
    22173 * d.1 8 (by decide) (by decide) +
    (-26694) * d.2.1 8 (by decide) (by decide) +
    (-345) * d.2.2.1 7 (by decide) (by decide) 8 (by decide) (by decide) +
    1575 * d.2.2.1 7 (by decide) (by decide) 7 (by decide) (by decide) +
    (-945) * d.2.2.1 7 (by decide) (by decide) 6 (by decide) (by decide) +
    (-1600) * d.2.2.1 7 (by decide) (by decide) 5 (by decide) (by decide) +
    (-1601) * d.2.2.1 7 (by decide) (by decide) 4 (by decide) (by decide) +
    7278 * d.2.2.1 7 (by decide) (by decide) 3 (by decide) (by decide) +
    13462 * d.2.2.1 7 (by decide) (by decide) 2 (by decide) (by decide) +
    (-69607) * d.2.2.1 7 (by decide) (by decide) 1 (by decide) (by decide) +
    82839 * d.2.2.1 7 (by decide) (by decide) 0 (by decide) (by decide) +
    (-13232) * d.1 7 (by decide) (by decide) +
    (-82839) * d.2.1 7 (by decide) (by decide) +
    (-345) * d.2.2.1 6 (by decide) (by decide) 8 (by decide) (by decide) +
    1920 * d.2.2.1 6 (by decide) (by decide) 7 (by decide) (by decide) +
    (-2520) * d.2.2.1 6 (by decide) (by decide) 6 (by decide) (by decide) +
    (-1000) * d.2.2.1 6 (by decide) (by decide) 5 (by decide) (by decide) +
    1919 * d.2.2.1 6 (by decide) (by decide) 4 (by decide) (by decide) +
    6359 * d.2.2.1 6 (by decide) (by decide) 3 (by decide) (by decide) +
    5184 * d.2.2.1 6 (by decide) (by decide) 2 (by decide) (by decide) +
    (-81150) * d.2.2.1 6 (by decide) (by decide) 1 (by decide) (by decide) +
    158805 * d.2.2.1 6 (by decide) (by decide) 0 (by decide) (by decide) +
    (-77655) * d.1 6 (by decide) (by decide) +
    (-158805) * d.2.1 6 (by decide) (by decide) +
    (-345) * d.2.2.1 5 (by decide) (by decide) 8 (by decide) (by decide) +
    2265 * d.2.2.1 5 (by decide) (by decide) 7 (by decide) (by decide) +
    (-4440) * d.2.2.1 5 (by decide) (by decide) 6 (by decide) (by decide) +
    1175 * d.2.2.1 5 (by decide) (by decide) 5 (by decide) (by decide) +
    5184 * d.2.2.1 5 (by decide) (by decide) 4 (by decide) (by decide) +
    (-81150) * d.2.2.1 5 (by decide) (by decide) 1 (by decide) (by decide) +
    239955 * d.2.2.1 5 (by decide) (by decide) 0 (by decide) (by decide) +
    (-158805) * d.1 5 (by decide) (by decide) +
    (-239955) * d.2.1 5 (by decide) (by decide) +
    (-81150) * d.2.2.1 4 (by decide) (by decide) 1 (by decide) (by decide) +
    321105 * d.2.2.1 4 (by decide) (by decide) 0 (by decide) (by decide) +
    (-239955) * d.1 4 (by decide) (by decide) +
    (-321105) * d.2.1 4 (by decide) (by decide) +
    (-81150) * d.2.2.1 3 (by decide) (by decide) 1 (by decide) (by decide) +
    402255 * d.2.2.1 3 (by decide) (by decide) 0 (by decide) (by decide) +
    (-321105) * d.1 3 (by decide) (by decide) +
    (-402255) * d.2.1 3 (by decide) (by decide) +
    (-81150) * d.2.2.1 2 (by decide) (by decide) 1 (by decide) (by decide) +
    483405 * d.2.2.1 2 (by decide) (by decide) 0 (by decide) (by decide) +
    (-402255) * d.1 2 (by decide) (by decide) +
    (-483405) * d.2.1 2 (by decide) (by decide) +
    (-81150) * d.2.2.2.2.1 +
    564555 * d.2.2.2.1 +
    (-483405) * d.1 1 (by decide) (by decide) +
    (-564555) * d.2.1 1 (by decide) (by decide)

end

section
variable {test : (ℤ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (testEq : ∀ A a b c d e, test A a b c d e = a*A 4+b*A 5+c*A 6+d*A 7+e*A 8)
variable {cost : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (costEq : ∀ a b c d e, cost a b c d e = (a/(47/50:ℝ)^4)^2+(b/(47/50:ℝ)^5)^2+(c/(47/50:ℝ)^6)^2+(d/(47/50:ℝ)^7)^2+(e/(47/50:ℝ)^8)^2)
variable {budget : (ℤ → ℝ) → ℝ} (budgetEq : ∀ A, budget A = ((47/50:ℝ)^4*A 4)^2+((47/50:ℝ)^5*A 5)^2+((47/50:ℝ)^6*A 6)^2+((47/50:ℝ)^7*A 7)^2+((47/50:ℝ)^8*A 8)^2)
variable {step : (ℤ → ℝ) → ℤ → ℝ} (stepEq : ∀ A i, step A i = A i + A (i-1) + A (i-2))
include testEq costEq budgetEq stepEq

variable {U : ℕ → ℤ → ℝ} {x : ℝ} (d : (
    (∀ j, 1 ≤ j → j ≤ 11 → U j (-1) = 0) ∧
    (∀ j, 1 ≤ j → j ≤ 11 → U j (-2) = 0) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 11 → ∀ i : ℤ, 0 ≤ i → i ≤ 8 →
    step (U j) i = U (j-1) i) ∧
    (step (U 1) 0 = (47/50:ℝ)^2) ∧
    (step (U 1) 1 = 1-(47/50:ℝ)^2) ∧
    (step (U 1) 2 = (1-(47/50:ℝ)^2-x^2)/(47/50:ℝ)^2) ∧
    (∀ j, 1 ≤ j → j ≤ 11 → budget (U j) ≤ ((22+23*x)/x^j)^2)))
include d

theorem low (hx : (47/50:ℝ) ≤ x) (sm : x ≤ 7/5) : False := by
  have hr : 0 < (47/50:ℝ) := by norm_num
  have a := (test_bound testEq costEq budgetEq) hr hx 1 (by decide) (d.2.2.2.2.2.2 1 (by decide) (by decide))
    698 1480 1016 (-1096) 256 3173 (by norm_num) (by norm_num [costEq])
  have b := (test_bound testEq costEq budgetEq) hr hx 9 (by decide) (d.2.2.2.2.2.2 9 (by decide) (by decide))
    814 (-384) 768 (-1424) (-432) 2816 (by norm_num) (by norm_num [costEq])
  have c := (test_bound testEq costEq budgetEq) hr hx 11 (by decide) (d.2.2.2.2.2.2 11 (by decide) (by decide))
    2272 (-1136) (-760) 824 176 3712 (by norm_num) (by norm_num [costEq])
  have upper := add_le_add (add_le_add a b) c
  rw [id1 testEq stepEq d] at upper
  have sq := pow_le_pow_left₀ (hr.le.trans hx) sm 2
  norm_num at upper
  linarith only [sq,upper]

theorem large (big : 7/5 ≤ x) : False := by
  have hr : (0:ℝ) < 7/5 := by norm_num
  have a := (test_bound testEq costEq budgetEq) hr big 4 (by decide) (d.2.2.2.2.2.2 4 (by decide) (by decide))
    (-5184) (-1175) 4440 (-2265) 345 10031 (by norm_num) (by norm_num [costEq])
  have b := (test_bound testEq costEq budgetEq) hr big 9 (by decide) (d.2.2.2.2.2.2 9 (by decide) (by decide))
    979 (-2785) 2745 1110 (-480) 7500 (by norm_num) (by norm_num [costEq])
  have c := (test_bound testEq costEq budgetEq) hr big 11 (by decide) (d.2.2.2.2.2.2 11 (by decide) (by decide))
    2565 1875 (-1770) (-300) 135 7500 (by norm_num) (by norm_num [costEq])
  have upper := add_le_add (add_le_add a b) c
  rw [id2 testEq stepEq d] at upper
  norm_num at upper

theorem conflict (hx : (47/50:ℝ) ≤ x) : False := by
  rcases le_total x (7/5) with h|h
  · exact low testEq costEq budgetEq stepEq d hx h
  · exact large testEq costEq budgetEq stepEq d h

end

end Witness

end ThreeUnits

/- Restriction to a window, normalization and the first three entries. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
include yEq geoEq

theorem coord (B : (LaurentPolynomial ℂ)) (i : ℤ) : (geo*B).coeff i =
    B.coeff i + ((47/50:ℝ):ℂ)*B.coeff (i-1) + ((47/50:ℝ):ℂ)^2*B.coeff (i-2) := by
  rw [geoEq,add_mul,add_mul,one_mul,yEq,mul_pow,← map_pow,T_pow]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_assoc,coeff_scalar,
    coeff_shift,Nat.cast_ofNat,mul_one]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
include yEq geoEq HEq FEq

theorem filter_eq (x : ℝ) :
    F x = C (((47/50:ℝ):ℂ)^2) +
      C (((47/50:ℝ):ℂ)-((47/50:ℝ):ℂ)^3)*T 1 +
      C (1-((47/50:ℝ):ℂ)^2-(x:ℂ)^2)*T 2 +
      C (-((47/50:ℝ):ℂ)-((47/50:ℝ):ℂ)^5+2*((47/50:ℝ):ℂ)*(x:ℂ)^2)*T 3 +
      C (-((47/50:ℝ):ℂ)^4+((47/50:ℝ):ℂ)^6-((47/50:ℝ):ℂ)^2*(x:ℂ)^2)*T 4 +
      C (-((47/50:ℝ):ℂ)^3+((47/50:ℝ):ℂ)^5)*T 5 +
      C (((47/50:ℝ):ℂ)^4)*T 6 := by
  have t (n : ℕ) : (T (n:ℤ) : (LaurentPolynomial ℂ)) = T 1 ^ n := by rw [T_pow,mul_one]
  rw [FEq,HEq,geoEq,yEq]
  rw [show (T 2:(LaurentPolynomial ℂ))=T 1^2 from t 2, show (T 3:(LaurentPolynomial ℂ))=T 1^3 from t 3, show (T 4:(LaurentPolynomial ℂ))=T 1^4 from t 4,
      show (T 5:(LaurentPolynomial ℂ))=T 1^5 from t 5,show (T 6:(LaurentPolynomial ℂ))=T 1^6 from t 6]
  simp only [map_pow,map_add,map_neg,map_one,map_sub,map_mul,map_ofNat]
  ring

theorem act (x : ℝ) (B : (LaurentPolynomial ℂ)) (i : ℤ) :
    (F x*B).coeff i = ((47/50:ℝ):ℂ)^2*B.coeff i +
      (((47/50:ℝ):ℂ)-((47/50:ℝ):ℂ)^3)*B.coeff (i-1) +
      (1-((47/50:ℝ):ℂ)^2-(x:ℂ)^2)*B.coeff (i-2) +
      (-((47/50:ℝ):ℂ)-((47/50:ℝ):ℂ)^5+2*((47/50:ℝ):ℂ)*(x:ℂ)^2)*B.coeff (i-3) +
      (-((47/50:ℝ):ℂ)^4+((47/50:ℝ):ℂ)^6-((47/50:ℝ):ℂ)^2*(x:ℂ)^2)*B.coeff (i-4) +
      (-((47/50:ℝ):ℂ)^3+((47/50:ℝ):ℂ)^5)*B.coeff (i-5) +
      ((47/50:ℝ):ℂ)^4*B.coeff (i-6) := by
  rw [(filter_eq yEq geoEq HEq FEq)]
  simp only [add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_assoc,coeff_scalar,coeff_shift]

theorem local_eq (x : ℝ) (P Q : (LaurentPolynomial ℂ)) (i : ℤ)
    (eq : ∀ j, i-6 ≤ j → j ≤ i → P.coeff j = Q.coeff j) :
    (F x*P).coeff i = (F x*Q).coeff i := by
  rw [(act yEq geoEq HEq FEq),(act yEq geoEq HEq FEq)]
  rw [eq i (by omega) le_rfl, eq (i-1) (by omega) (by omega),eq (i-2) (by omega) (by omega),
    eq (i-3) (by omega) (by omega),eq (i-4) (by omega) (by omega),eq (i-5) (by omega) (by omega),
    eq (i-6) le_rfl (by omega)]

theorem filter_zero (x : ℝ) (P : (LaurentPolynomial ℂ)) (neg : ∀ i < 0, P.coeff i = 0) :
    ∀ i < 0, (F x*P).coeff i = 0 := by
  intro i hi
  rw [(local_eq yEq geoEq HEq FEq) x P 0 i (fun j _ l => by simp [neg j (l.trans_lt hi)]),mul_zero]
  simp

end

section
variable {clip : ℂ → ℕ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (clipEq : ∀ z j P, clip z j P = ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i)
include clipEq

theorem clip_at (z : ℂ) (j : ℕ) (P : (LaurentPolynomial ℂ)) (i : ℤ) :
    (clip z j P).coeff i = if i ∈ Icc (0:ℤ) 8 then P.coeff i / z^j else 0 := by
  simp only [clipEq,← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finset.sum_ite_eq']

theorem clip_ok (z : ℂ) (j : ℕ) (P : (LaurentPolynomial ℂ)) (neg : P.coeff (-2) = 0 ∧ P.coeff (-1) = 0)
    (i : ℤ) (lo : -2 ≤ i) (hi : i ≤ 8) : (clip z j P).coeff i = P.coeff i / z^j := by
  rw [(clip_at clipEq)]
  split
  · rfl
  · next h =>
    rw [mem_Icc] at h
    rcases show i = -2 ∨ i = -1 by omega with rfl|rfl <;> simp [neg]

theorem clip_neg (z : ℂ) (j : ℕ) (P : (LaurentPolynomial ℂ)) (i : ℤ) (lo : i < 0) : (clip z j P).coeff i = 0 := by
  rw [(clip_at clipEq),if_neg (by simp [mem_Icc,not_le.mpr lo])]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
include yEq geoEq

theorem geo_neg (P : (LaurentPolynomial ℂ)) (neg : ∀ i < 0, P.coeff i = 0) (i : ℤ) (hi : i < 0) :
    (geo*P).coeff i = 0 := by
  rw [(coord yEq geoEq),neg _ hi,neg (i-1) (by omega),neg (i-2) (by omega)]
  ring

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {clip : ℂ → ℕ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (clipEq : ∀ z j P, clip z j P = ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i)
include yEq geoEq clipEq

theorem clip_geo (z : ℂ) (j : ℕ) (P : (LaurentPolynomial ℂ)) (neg : P.coeff (-2) = 0 ∧ P.coeff (-1) = 0)
    (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 8) :
    (geo*clip z j P).coeff i = (geo*P).coeff i / z^j := by
  rw [(coord yEq geoEq),(coord yEq geoEq),(clip_ok clipEq) _ _ _ neg i (by omega) hi,(clip_ok clipEq) _ _ _ neg (i-1) (by omega) (by omega),
    (clip_ok clipEq) _ _ _ neg (i-2) (by omega) (by omega)]
  ring

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
variable {clip : ℂ → ℕ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (clipEq : ∀ z j P, clip z j P = ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i)
include yEq geoEq HEq FEq clipEq

theorem clip_F (x : ℝ) (z : ℂ) (j : ℕ) (P : (LaurentPolynomial ℂ)) (neg : P.coeff (-2) = 0 ∧ P.coeff (-1) = 0)
    (i : ℤ) (lo : 4 ≤ i) (hi : i ≤ 8) :
    (F x*clip z j P).coeff i = (F x*P).coeff i / z^j := by
  have same (a : ℤ) (h : i-6 ≤ a) (k : a ≤ i) :
      (clip z j P).coeff a = (C ((z^j)⁻¹)*P).coeff a := by
    rw [(clip_ok clipEq) z j P neg a (by omega) (by omega),coeff_scalar,div_eq_inv_mul]
  rw [(local_eq yEq geoEq HEq FEq) _ _ _ _ same,mul_left_comm,coeff_scalar,div_eq_inv_mul]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {readRow : (LaurentPolynomial ℂ) → ℤ → ℝ} (readRowEq : ∀ P i, readRow P i = (P.coeff i).re/(47/50:ℝ)^i)
variable {step : (ℤ → ℝ) → ℤ → ℝ} (stepEq : ∀ A i, step A i = A i + A (i-1) + A (i-2))
include yEq geoEq readRowEq stepEq

theorem read_geo (P : (LaurentPolynomial ℂ)) (i : ℤ) :
    step (readRow P) i = readRow (geo*P) i := by
  have hr : 0 < (47/50:ℝ) := by norm_num
  simp only [stepEq,readRowEq]
  rw [(coord yEq geoEq),Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,zpow_sub₀ hr.ne',zpow_sub₀ hr.ne',zpow_one,zpow_ofNat]
  field_simp

end

section
variable {readRow : (LaurentPolynomial ℂ) → ℤ → ℝ} (readRowEq : ∀ P i, readRow P i = (P.coeff i).re/(47/50:ℝ)^i)
include readRowEq

theorem read_zero (P : (LaurentPolynomial ℂ)) (i : ℤ) (h : P.coeff i=0) : readRow P i=0 := by
  simp [readRowEq,h]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
variable {clip : ℂ → ℕ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (clipEq : ∀ z j P, clip z j P = ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i)
variable {readRow : (LaurentPolynomial ℂ) → ℤ → ℝ} (readRowEq : ∀ P i, readRow P i = (P.coeff i).re/(47/50:ℝ)^i)
variable {budget : (ℤ → ℝ) → ℝ} (budgetEq : ∀ A, budget A = ((47/50:ℝ)^4*A 4)^2+((47/50:ℝ)^5*A 5)^2+((47/50:ℝ)^6*A 6)^2+((47/50:ℝ)^7*A 7)^2+((47/50:ℝ)^8*A 8)^2)
include yEq geoEq HEq FEq clipEq readRowEq budgetEq

theorem read_cap (z : ℂ) (j : ℕ) (P : (LaurentPolynomial ℂ)) (neg : P.coeff (-2) = 0 ∧ P.coeff (-1) = 0)
    (mass : (∑ i ∈ ({4,5,6,7,8}:Finset ℤ), ‖(F ‖z‖ * P).coeff i‖^2) ≤ (22+23*‖z‖)^2) :
    budget (readRow (F ‖z‖*clip z j P)) ≤ ((22+23*‖z‖)/‖z‖^j)^2 := by
  let Q := F ‖z‖*clip z j P
  have bound (i : ℤ) (hi : i ∈ ({4,5,6,7,8}:Finset ℤ)) : ((47/50:ℝ)^i*readRow Q i)^2 ≤
      ‖(F ‖z‖*P).coeff i‖^2/(‖z‖^j)^2 := by
    have pos : 0 < (47/50:ℝ) := by norm_num
    rw [readRowEq,mul_div_cancel₀ _ (by positivity : (47/50:ℝ)^i ≠ 0)]
    have l := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (Q.coeff i)) 2
    rw [sq_abs] at l
    apply l.trans
    simp only [mem_insert,mem_singleton] at hi
    unfold Q
    rw [(clip_F yEq geoEq HEq FEq clipEq) _ _ _ _ neg i (by omega) (by omega),norm_div,norm_pow,div_pow]
  have h := sum_le_sum bound
  rw [← Finset.sum_div] at h
  rw [div_pow]
  apply le_trans _ (div_le_div_of_nonneg_right mass (sq_nonneg _))
  refine le_trans ?_ h
  change budget (readRow Q) ≤ _
  simp [budgetEq,add_assoc]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
variable {readRow : (LaurentPolynomial ℂ) → ℤ → ℝ} (readRowEq : ∀ P i, readRow P i = (P.coeff i).re/(47/50:ℝ)^i)
include yEq geoEq HEq FEq readRowEq

theorem start (x : ℝ) (A : (LaurentPolynomial ℂ)) (neg : ∀ i < 0, A.coeff i=0)
    (init : A.coeff 0=1) (a : A.coeff 1=0) (b : A.coeff 2=0) :
    readRow (F x*A) 0=(47/50:ℝ)^2 ∧ readRow (F x*A) 1=1-(47/50:ℝ)^2 ∧
    readRow (F x*A) 2=(1-(47/50:ℝ)^2-x^2)/(47/50:ℝ)^2 := by
  have z1 := neg (-1) (by decide)
  have z2 := neg (-2) (by decide)
  have z3 := neg (-3) (by decide)
  have z4 := neg (-4) (by decide)
  have z5 := neg (-5) (by decide)
  have z6 := neg (-6) (by decide)
  simp only [readRowEq]
  rw [(act yEq geoEq HEq FEq),(act yEq geoEq HEq FEq),(act yEq geoEq HEq FEq)]
  norm_num [init,a,b,z1,z2,z3,z4,z5,z6,← Complex.ofReal_pow,← Complex.ofReal_sub]

end

section
variable {y : (LaurentPolynomial ℂ)} (yEq : y = C ((47/50:ℝ):ℂ)*T 1)
variable {geo : (LaurentPolynomial ℂ)} (geoEq : geo = 1+y+y^2)
variable {H : ℝ → (LaurentPolynomial ℂ)} (HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2)
variable {F : ℝ → (LaurentPolynomial ℂ)} (FEq : ∀ x, F x = (1-y)^2*H x)
variable {clip : ℂ → ℕ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ)} (clipEq : ∀ z j P, clip z j P = ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i)
variable {readRow : (LaurentPolynomial ℂ) → ℤ → ℝ} (readRowEq : ∀ P i, readRow P i = (P.coeff i).re/(47/50:ℝ)^i)
variable {budget : (ℤ → ℝ) → ℝ} (budgetEq : ∀ A, budget A = ((47/50:ℝ)^4*A 4)^2+((47/50:ℝ)^5*A 5)^2+((47/50:ℝ)^6*A 6)^2+((47/50:ℝ)^7*A 7)^2+((47/50:ℝ)^8*A 8)^2)
include yEq geoEq HEq FEq clipEq readRowEq budgetEq

theorem Nine.false_of_large {D : ℕ → (LaurentPolynomial ℂ)} {z : ℂ} (d : (
    (∀ j, 1 ≤ j → j ≤ 11 → (D j).coeff (-2)=0 ∧ (D j).coeff (-1)=0) ∧
    (∀ i : ℤ, 0 ≤ i → i ≤ 2 → (geo*D 1).coeff i = if i=0 then z else 0) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 11 → ∀ i : ℤ, 0 ≤ i → i ≤ 8 →
    (geo*D j).coeff i = z*(D (j-1)).coeff i) ∧
    (∀ j, 1 ≤ j → j ≤ 11 → (∑ i ∈ ({4,5,6,7,8}:Finset ℤ), ‖(F ‖z‖ * D j).coeff i‖^2) ≤ (22+23*‖z‖)^2))) (big : (47/50:ℝ) ≤ ‖z‖) : False := by
  let test : (ℤ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun A a b c d e => a*A 4+b*A 5+c*A 6+d*A 7+e*A 8
  have testEq : ∀ A a b c d e, test A a b c d e = a*A 4+b*A 5+c*A 6+d*A 7+e*A 8 := fun _ _ _ _ _ _ => rfl
  let cost : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e => (a/(47/50:ℝ)^4)^2+(b/(47/50:ℝ)^5)^2+(c/(47/50:ℝ)^6)^2+(d/(47/50:ℝ)^7)^2+(e/(47/50:ℝ)^8)^2
  have costEq : ∀ a b c d e, cost a b c d e = (a/(47/50:ℝ)^4)^2+(b/(47/50:ℝ)^5)^2+(c/(47/50:ℝ)^6)^2+(d/(47/50:ℝ)^7)^2+(e/(47/50:ℝ)^8)^2 := fun _ _ _ _ _ => rfl
  let step : (ℤ → ℝ) → ℤ → ℝ := fun A i => A i + A (i-1) + A (i-2)
  have stepEq : ∀ A i, step A i = A i + A (i-1) + A (i-2) := fun _ _ => rfl
  have nz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) big)
  let A (j : ℕ) := clip z j (D j)
  let B (j : ℕ) := F ‖z‖*A j
  have neg (j : ℕ) : ∀ i < 0, (A j).coeff i = 0 := (clip_neg clipEq) z j (D j)
  have ofirst (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ 2) :
      (geo*A 1).coeff i = if i=0 then 1 else 0 := by
    rw [(clip_geo yEq geoEq clipEq) _ _ _ (d.1 1 le_rfl (by decide)) _ lo (by omega),d.2.1 i lo hi,pow_one]
    split
    · exact div_self nz
    · exact zero_div z
  have ini := (start yEq geoEq HEq FEq readRowEq) ‖z‖ (geo*A 1) ((geo_neg yEq geoEq) _ (neg 1)) (ofirst 0 le_rfl (by decide))
    (ofirst 1 (by decide) (by decide)) (ofirst 2 (by decide) le_rfl)
  have stepB (j : ℕ) (i : ℤ) :
      step (readRow (B j)) i = readRow (F ‖z‖*(geo*A j)) i := by
    rw [(read_geo yEq geoEq readRowEq stepEq),show geo*B j=F ‖z‖*(geo*A j) by unfold B;ring]
  refine Witness.conflict (U:=fun j => readRow (B j)) (x:=‖z‖) testEq costEq budgetEq stepEq ?_ big
  refine ⟨fun j _ _ => (read_zero readRowEq) _ _ ((filter_zero yEq geoEq HEq FEq) _ _ (neg j) _ (by decide)),
    fun j _ _ => (read_zero readRowEq) _ _ ((filter_zero yEq geoEq HEq FEq) _ _ (neg j) _ (by decide)), ?_,
    (stepB 1 0).trans ini.1,(stepB 1 1).trans ini.2.1,(stepB 1 2).trans ini.2.2,
    fun j lo hi => (read_cap yEq geoEq HEq FEq clipEq readRowEq budgetEq) _ _ _ (d.1 _ lo hi) (d.2.2.2 _ lo hi)⟩
  intro j lo hi i ip it
  rw [stepB,readRowEq,readRowEq]
  have same (k : ℤ) (_kl : i-6 ≤ k) (ki : k ≤ i) :
      (geo*A j).coeff k = (A (j-1)).coeff k := by
    by_cases kn : k<0
    · rw [(geo_neg yEq geoEq) _ (neg j) k kn, neg _ _ kn]
    unfold A
    rw [(clip_geo yEq geoEq clipEq) _ _ _ (d.1 j (by omega) hi) _ (by omega) (by omega),
      d.2.2.1 j lo hi k (by omega) (by omega),(clip_ok clipEq) _ _ _ (d.1 _ (by omega) (by omega)) k
        (by omega) (by omega),show z^j=z*z^(j-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    exact mul_div_mul_left _ _ nz
  rw [(local_eq yEq geoEq HEq FEq) _ _ _ _ same]

end

end ThreeUnits

/- Eleven steps at the origin are impossible. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem no_rectangle {m p : ℤ} {w : ℂ} {b : ℤ → ℂ} {c : ℤ → ℝ}
    (pp : 0 < p) (pm : p < m) (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → c (n+m) = 1 ∧ c (n+2*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → c (n-2*m) = 1 ∧ c (n-3*m) = 1))) (fin : ∃ M : ℤ, ∀ i > M, c i = 0)
    (neg : ∀ i < 0, b i = 0) (endb : ∃ M : ℤ, ∀ i > M, b i = 0)
    (eq : ∀ i, b i+b (i-m)+b (i-2*m)-w*b (i-p) = (c i:ℂ))
    (big : 1 ≤ ‖w‖) (box : (
    (∀ j : ℕ, j ≤ 11 → ∀ i : ℤ, -2 ≤ i → i < 0 → b (j*p+i*m) = 0) ∧
    (∀ i : ℤ, 0 ≤ i → i ≤ 2 → c (i*m)=1 ∧
    b (i*m)-b (i*m-p) = if i=0 then 1 else 0) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 11 → ∀ i : ℤ, 0 ≤ i → i ≤ 8 → c (j*p+i*m)=1))) : False := by
  let y : (LaurentPolynomial ℂ) := C ((47/50:ℝ):ℂ)*T 1
  have yEq : y = C ((47/50:ℝ):ℂ)*T 1 := rfl
  let geo : (LaurentPolynomial ℂ) := 1+y+y^2
  have geoEq : geo = 1+y+y^2 := rfl
  let H : ℝ → (LaurentPolynomial ℂ) := fun x => geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2
  have HEq : ∀ x, H x = geo * (C (((47/50:ℝ):ℂ)^2)+y+T 2)-C ((x:ℂ)^2)*T 2 := fun _ => rfl
  let F : ℝ → (LaurentPolynomial ℂ) := fun x => (1-y)^2*H x
  have FEq : ∀ x, F x = (1-y)^2*H x := fun _ => rfl
  let clip : ℂ → ℕ → (LaurentPolynomial ℂ) → (LaurentPolynomial ℂ) := fun z j P => ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i
  have clipEq : ∀ z j P, clip z j P = ∑ i ∈ Icc (0:ℤ) 8, C (P.coeff i / z^j)*T i := fun _ _ _ => rfl
  let readRow : (LaurentPolynomial ℂ) → ℤ → ℝ := fun P i => (P.coeff i).re/(47/50:ℝ)^i
  have readRowEq : ∀ P i, readRow P i = (P.coeff i).re/(47/50:ℝ)^i := fun _ _ => rfl
  let budget : (ℤ → ℝ) → ℝ := fun A => ((47/50:ℝ)^4*A 4)^2+((47/50:ℝ)^5*A 5)^2+((47/50:ℝ)^6*A 6)^2+((47/50:ℝ)^7*A 7)^2+((47/50:ℝ)^8*A 8)^2
  have budgetEq : ∀ A, budget A = ((47/50:ℝ)^4*A 4)^2+((47/50:ℝ)^5*A 5)^2+((47/50:ℝ)^6*A 6)^2+((47/50:ℝ)^7*A 7)^2+((47/50:ℝ)^8*A 8)^2 := fun _ => rfl
  obtain ⟨u,hu,top,scale⟩ := scale_exists m d.1
  obtain ⟨M,tail⟩ := endb
  obtain ⟨D,dc⟩ := columns d.1 u (fun k => b k-b (k-p))
    (fun i hi => by rw [neg i hi,neg (i-p) (by omega),sub_zero])
    (M+p) (fun i hi => by rw [tail i (by omega),tail (i-p) (by omega),sub_zero])
  let z := ((u^p:ℝ):ℂ)*w
  have zn : ‖z‖=u^p*‖w‖ := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^p)]
  have high : (47/50:ℝ) ≤ ‖z‖ := by
    rw [zn,← scale]
    exact (decreasing hu top pm.le).trans (le_mul_of_one_le_right (by positivity) big)
  have move (j : ℕ) (hj : 1 ≤ j) (jt : j ≤ 11) (i : ℤ) (ip : 0 ≤ i) (it : i ≤ 8)
      (prev : c ((↑(j-1:ℕ):ℤ)*p+i*m) = 1) :
      (geo*D (j*p)).coeff i = z*(D ((↑(j-1:ℕ):ℤ)*p)).coeff i := by
    have col := Cols.product (b:=fun i => b i-b (i-p)) (B:=D) yEq geoEq dc hu scale p w (j*p) i
    let a := (j:ℤ)*p+i*m
    have id : (↑(j-1:ℕ):ℤ)*p=(j:ℤ)*p-p := by rw [Nat.cast_sub hj,Nat.cast_one,sub_mul,one_mul]
    have ea : c a = 1 := box.2.2 j hj jt i ip it
    have eb : c (a-p) = 1 := by unfold a;rw [id] at prev; rwa [add_sub_right_comm]
    have delta : b a-b (a-p)+(b (a-m)-b (a-m-p))+(b (a-2*m)-b (a-2*m-p))-
        w*(b (a-p)-b (a-p-p)) = 0 := by
      have e := eq a
      have f := eq (a-p)
      rw [ea,Complex.ofReal_one] at e
      rw [eb,Complex.ofReal_one,show a-p-m=a-m-p by omega,show a-p-2*m=a-2*m-p by omega] at f
      linear_combination e-f
    dsimp only at col
    rw [delta,mul_zero,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar] at col
    rw [id]
    exact sub_eq_zero.mp col
  refine Nine.false_of_large (D:=fun j => D (j*p)) (z:=z) yEq geoEq HEq FEq clipEq readRowEq budgetEq ?_ high
  · refine ⟨?_,?_,?_,?_⟩
    · intro j lo hi
      have e (i : ℤ) (a : -2 ≤ i) (b' : i < 0) : (D (j*p)).coeff i = 0 := by
        rw [dc]
        have id : (j:ℤ)*p+i*m-p=(↑(j-1:ℕ):ℤ)*p+i*m := by
          rw [Nat.cast_sub lo,Nat.cast_one,sub_mul,one_mul,add_sub_right_comm]
        rw [id,box.1 _ hi _ a b',box.1 (j-1) (by omega) _ a b',sub_zero,mul_zero]
      exact ⟨e _ le_rfl (by decide),e _ (by decide) (by decide)⟩
    · intro i lo hi
      obtain ⟨a,b0⟩ := box.2.1 i lo hi
      have t := move 1 le_rfl (by decide) i lo (by omega) (by simpa using a)
      rw [t,dc]
      simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add,b0]
      by_cases zi : i=0 <;> simp [zi]
    · exact fun j lo hi i ip it => move j (by omega) hi i ip it
        (box.2.2 (j-1) (by omega) (by omega) i ip it)
    · intro j _ _
      rw [zn]
      exact global yEq geoEq HEq FEq pp d fin hu top scale eq dc _ ({4,5,6,7,8}:Finset ℤ)

end ThreeUnits

/- The first nine rows and positivity across a strip. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem nine_rows {a b c : ℤ → ℝ} {t : ℝ} (lt : 0 < t) (ht : 3*t < 1)
    (old : (
    (1-t ≤ a 0) ∧
    (a 1 ≤ t) ∧
    ((a 0 = 1 ∧ a 1 = 0) ∨ (1-2*t ≤ a 3 ∧ a 4 ≤ 2*t)))) (nn : ∀ i, 0 ≤ a i) (le : ∀ i, a i ≤ 1)
    (pair : a 4+a 5 ≤ 1) (pos : ∀ i, 0 ≤ b i)
    (z1 : b (-1) = 0) (z2 : b (-2) = 0)
    (bit : ∀ i, c i = 0 ∨ c i = 1)
    (eq : ∀ i, c i = b i + b (i-1) + b (i-2) + t*a i) :
    (
    (1-t ≤ b 0) ∧
    (b 1 ≤ t) ∧
    ((b 0 = 1 ∧ b 1 = 0) ∨ (1-2*t ≤ b 3 ∧ b 4 ≤ 2*t))) ∧ ∀ i : ℤ, 0 ≤ i → i ≤ 8 → c i = 1 := by
  have covered (i : ℤ) (p : 0 < b i ∨ 0 < b (i-1) ∨ 0 < b (i-2) ∨ 0 < a i) : c i = 1 := by
    apply (bit i).resolve_left
    intro z
    have h := mul_nonneg lt.le (nn i)
    have w := pos (i-1)
    have y := pos (i-2)
    have x := pos i
    have e := eq i
    rcases p with p|p|p|p
    · linarith only [z,e,h,p,w,y]
    · linarith only [z,e,h,p,x,y]
    · linarith only [z,e,h,p,w,x]
    · linarith only [z,e,mul_pos lt p,w,y,x]
  have slide (i : ℤ) (h : c i=1) (g : c (i-1)=1) :
      b i = b (i-3)+t*(a (i-1)-a i) := by
    have f := eq (i-1)
    rw [show i-1-1=i-2 by omega,show i-1-2=i-3 by omega] at f
    linarith only [eq i,f,h,g]
  have c0 := covered 0 (.inr (.inr (.inr (by linarith only [ht,old.1]))))
  have b0 : b 0 = 1-t*a 0 := by
    have f := eq 0
    norm_num [z1,z2] at f
    linarith only [f,c0]
  have p0 : 1-t ≤ b 0 := by linarith only [b0,mul_le_of_le_one_right lt.le (le 0)]
  have q0 : 0 < b 0 := by linarith only [p0,ht]
  have c1 := covered 1 (.inr (.inl q0))
  have c2 := covered 2 (.inr (.inr (.inl q0)))
  have b1 := slide 1 c1 c0
  norm_num [z2] at b1
  have p1 : t*(1-2*t) ≤ b 1 := by
    linarith only [b1,mul_le_mul_of_nonneg_left old.1 lt.le,
      mul_le_mul_of_nonneg_left old.2.1 lt.le]
  have u1 : b 1 ≤ t := by
    linarith only [b1,mul_le_of_le_one_right lt.le (le 0),mul_nonneg lt.le (nn 1)]
  have q1 : 0 < b 1 := lt_of_lt_of_le (mul_pos lt (by linarith only [ht])) p1
  have c3 := covered 3 (.inr (.inr (.inl q1)))
  have b3 := slide 3 c3 c2
  norm_num at b3
  have p3 : 1-2*t ≤ b 3 := by
    linarith only [b3,p0,mul_nonneg lt.le (nn 2),mul_le_of_le_one_right lt.le (le 3)]
  have q3 : 0 < b 3 := by linarith only [p3,ht]
  have c4 := covered 4 (.inr (.inl q3))
  have c5 := covered 5 (.inr (.inr (.inl q3)))
  have b4 := slide 4 c4 c3
  have b5 := slide 5 c5 c4
  norm_num at b4 b5
  have up4 : b 4 ≤ 2*t := by
    linarith only [b4,u1,mul_le_of_le_one_right lt.le (le 3),mul_nonneg lt.le (nn 4)]
  have c6 : c 6 = 1 := by
    apply covered 6
    rcases old.2.2 with ⟨f,g⟩ | ⟨f,g⟩
    · rw [f,g] at b1
      have h : 0 < b 4 + b 5 := by
        linarith only [b4,b5,b1,lt,pos 2,pos 5,mul_nonneg lt.le (nn 3),
          mul_le_mul_of_nonneg_left pair lt.le]
      rcases lt_or_ge 0 (b 4) with a4|a4
      · exact .inr (.inr (.inl a4))
      exact .inr (.inl (show 0 < b 5 by linarith only [h,a4]))
    · have h : 0 < b 4 := by
        linarith only [b4,p1,mul_le_mul_of_nonneg_left f lt.le,mul_le_mul_of_nonneg_left g lt.le,
          mul_pos lt (sub_pos.mpr ht)]
      exact .inr (.inr (.inl h))
  have b6 := slide 6 c6 c5
  norm_num at b6
  have q6 : 0 < b 6 := by
    linarith only [b6,p3,ht,mul_nonneg lt.le (nn 5),mul_le_of_le_one_right lt.le (le 6)]
  have c7 := covered 7 (.inr (.inl q6))
  have c8 := covered 8 (.inr (.inr (.inl q6)))
  refine ⟨⟨p0,u1,.inr ⟨p3,up4⟩⟩,?_⟩
  intro i hi ti
  interval_cases i <;> assumption

namespace Rule
variable {m p : ℤ} {t : ℝ} {b c : ℤ → ℝ} (d : (
    (0 < p) ∧
    (p < m) ∧
    (0 < t) ∧
    (3*t < 1) ∧
    (∀ n, 0 ≤ b n) ∧
    (∀ n < 0, b n = 0) ∧
    (b 0 = 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = b n + b (n-m) + b (n-2*m) + t*b (n-p))))
include d

theorem mp : 0 < m := d.1.trans d.2.1

theorem upper (n : ℤ) : c n ≤ 1 := by rcases d.2.2.2.2.2.2.2.1 n with h|h <;> simp [h]

theorem pair (n : ℤ) : b n+b (n-m) ≤ 1 := by
  linarith only [(Rule.upper d) n,d.2.2.2.2.2.2.2.2 n,d.2.2.2.2.1 (n-2*m),mul_nonneg d.2.2.1.le (d.2.2.2.2.1 (n-p))]

theorem le (n : ℤ) : b n ≤ 1 := by linarith only [(Rule.pair d) n,d.2.2.2.2.1 (n-m)]

theorem active (n : ℤ) (pos : 0 < b n ∨ 0 < b (n-m) ∨ 0 < b (n-2*m)) : c n = 1 := by
  apply (d.2.2.2.2.2.2.2.1 n).resolve_left
  intro z
  rcases pos with h|h|h <;>
    linarith only [h,z,d.2.2.2.2.2.2.2.2 n,d.2.2.2.2.1 n,d.2.2.2.2.1 (n-m),d.2.2.2.2.1 (n-2*m),mul_nonneg d.2.2.1.le (d.2.2.2.2.1 (n-p))]

theorem from_unit (n : ℤ) (h : c n=1) : 0 < b n ∨ 0 < b (n-m) ∨ 0 < b (n-2*m) := by
  by_contra! z
  linarith only [d.2.2.2.2.2.2.2.2 n,h,z.1,z.2.1,z.2.2,d.2.2.2.1,mul_le_of_le_one_right d.2.2.1.le ((Rule.le d) (n-p))]

theorem runs : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → c (n+m) = 1 ∧ c (n+2*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → c (n-2*m) = 1 ∧ c (n-3*m) = 1)) := by
  refine ⟨(Rule.mp d),?_,d.2.2.2.2.2.2.2.1,?_,?_⟩
  · intro n hn
    have pp := d.1
    have pm := (Rule.mp d)
    rw [d.2.2.2.2.2.2.2.2 n,d.2.2.2.2.2.1 _ hn,d.2.2.2.2.2.1 (n-m) (by omega),d.2.2.2.2.2.1 (n-2*m) (by omega),
        d.2.2.2.2.2.1 (n-p) (by omega)]
    ring
  · intro n on off
    have pos : 0 < b n := by
      rcases (Rule.from_unit d) n on with h|h|h
      · exact h
      · exact (zero_ne_one (off.symm.trans ((Rule.active d) _ (.inl h)))).elim
      · rw [show n-2*m=n-m-m by omega] at h
        exact (zero_ne_one (off.symm.trans ((Rule.active d) _ (.inr (.inl h))))).elim
    exact ⟨(Rule.active d) _ (.inr (.inl (by rwa [add_sub_cancel_right]))),
      (Rule.active d) _ (.inr (.inr (by rwa [add_sub_cancel_right])))⟩
  · intro n off on
    have pos : 0 < b (n-3*m) := by
      rcases (Rule.from_unit d) _ on with h|h|h
      · exact (zero_ne_one (off.symm.trans ((Rule.active d) _ (.inr (.inl h))))).elim
      · rw [show n-m-m=n-2*m by omega] at h
        exact (zero_ne_one (off.symm.trans ((Rule.active d) _ (.inr (.inr h))))).elim
      · rwa [show n-m-2*m=n-3*m by omega] at h
    exact ⟨(Rule.active d) _ (.inr (.inl (by rwa [show n-2*m-m=n-3*m by omega]))),
      (Rule.active d) _ (.inl pos)⟩

theorem corner : b m = 0 ∧ b (2*m)=0 ∧ b (m-p)=0 ∧ b (2*m-p)=0 := by
  have f := d.2.2.2.2.2.2.2.2 m
  have g := d.2.2.2.2.2.2.2.2 (2*m)
  rw [sub_self,d.2.2.2.2.2.2.1] at f
  rw [sub_self,d.2.2.2.2.2.2.1,show 2*m-m=m by omega] at g
  have l : b m+t*b (m-p) ≤ 0 := by linarith only [(Rule.upper d) m,f,d.2.2.2.2.1 (m-2*m)]
  have r : b (2*m)+t*b (2*m-p) ≤ 0 := by linarith only [(Rule.upper d) (2*m),g,d.2.2.2.2.1 m]
  have aux (u v : ℤ) (h : b u+t*b v ≤ 0) : b u=0 ∧ b v=0 := by
    constructor
    · linarith only [h,d.2.2.2.2.1 u,mul_nonneg d.2.2.1.le (d.2.2.2.2.1 v)]
    · exact le_antisymm (le_of_not_gt (fun e => by
        linarith only [h,d.2.2.2.2.1 u,mul_pos d.2.2.1 e])) (d.2.2.2.2.1 v)
  exact ⟨(aux _ _ l).1,(aux _ _ r).1,(aux _ _ l).2,(aux _ _ r).2⟩

theorem step_empty (n : ℤ) (small : n-p<3*m) (a : b (n-p-m)=0)
    (pos : 0 < b (n-p)) :
    0 < b n ∧ b (n-m)=0 ∧ b (n-2*m)=0 := by
  have h := (Rule.mp d)
  have pm := d.2.1
  have g : b (n-3*m)=0 ∨ b (n-3*m)=1 := by
    have eq := d.2.2.2.2.2.2.2.2 (n-3*m)
    rw [d.2.2.2.2.2.1 (n-3*m-m) (by omega),d.2.2.2.2.2.1 (n-3*m-2*m) (by omega),
        d.2.2.2.2.2.1 (n-3*m-p) (by omega)] at eq
    simpa [eq] using d.2.2.2.2.2.2.2.1 (n-3*m)
  have s : b (n-m)+b (n-2*m)<1 := by
    linarith only [d.2.2.2.2.2.2.2.2 n,d.2.2.2.2.1 n,(Rule.upper d) n,mul_pos d.2.2.1 pos]
  have e := d.2.2.2.2.2.2.2.2 (n-m)
  rw [show n-m-m=n-2*m by omega,show n-m-2*m=n-3*m by omega,
    show n-m-p=n-p-m by omega,a,mul_zero,add_zero] at e
  have zero : b (n-m)+b (n-2*m)=0 := by
    rcases d.2.2.2.2.2.2.2.1 (n-m) with z|z <;> rcases g with f|f <;>
      linarith only [s,z,e,f,d.2.2.2.2.1 (n-m),d.2.2.2.2.1 (n-2*m)]
  have on := (d.2.2.2.2.2.2.2.1 n).resolve_left (fun f => by
    linarith only [f,d.2.2.2.2.2.2.2.2 n,d.2.2.2.2.1 n,zero,mul_pos d.2.2.1 pos])
  exact ⟨by linarith only [d.2.2.2.2.2.2.2.2 n,on,zero,mul_le_of_le_one_right d.2.2.1.le ((Rule.le d) (n-p)),d.2.2.2.1],
    by linarith only [zero,d.2.2.2.2.1 (n-m),d.2.2.2.2.1 (n-2*m)],
    by linarith only [zero,d.2.2.2.2.1 (n-m),d.2.2.2.2.1 (n-2*m)]⟩
end Rule

namespace Rule
variable {m p : ℤ} {t : ℝ} {b c : ℤ → ℝ} (d : (
    (0 < p) ∧
    (p < m) ∧
    (0 < t) ∧
    (3*t < 1) ∧
    (∀ n, 0 ≤ b n) ∧
    (∀ n < 0, b n = 0) ∧
    (b 0 = 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = b n + b (n-m) + b (n-2*m) + t*b (n-p))))
include d

theorem clean (far : 10*p < 3*m) (j : ℕ) (hj : j ≤ 11) :
    0 < b (j*p) ∧ b (j*p-m) = 0 ∧ b (j*p-2*m) = 0 := by
  induction j with
  | zero =>
    have := (Rule.mp d)
    simp only [Nat.cast_zero,zero_mul,d.2.2.2.2.2.2.1]
    exact ⟨zero_lt_one,d.2.2.2.2.2.1 _ (by omega),d.2.2.2.2.2.1 _ (by omega)⟩
  | succ j ih =>
    obtain ⟨pos,a,_⟩ := ih (by omega)
    have eq : (↑(j+1:ℕ):ℤ)*p-p=j*p := by push_cast;ring
    apply (Rule.step_empty d) _ _ (by rw [eq];exact a) (by rw [eq];exact pos)
    rw [eq]
    exact (mul_le_mul_of_nonneg_right (by omega : (j:ℤ) ≤ 10) d.1.le).trans_lt far

theorem fill (empty : ∀ j : ℕ, j ≤ 11 → b (j*p-m)=0 ∧ b (j*p-2*m)=0)
    (j : ℕ) (hj : j ≤ 11) :
    (let a : ℤ → ℝ := fun i => b (j*p+i*m)
     (
    (1-t ≤ a 0) ∧
    (a 1 ≤ t) ∧
    ((a 0 = 1 ∧ a 1 = 0) ∨ (1-2*t ≤ a 3 ∧ a 4 ≤ 2*t)))) ∧
    (1 ≤ j → ∀ i : ℤ, 0 ≤ i → i ≤ 8 → c (j*p+i*m)=1) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add]
    have pos := d.2.2.1
    refine ⟨⟨?_,?_,.inl ⟨?_,?_⟩⟩,by omega⟩ <;> simp [d.2.2.2.2.2.2.1,(Rule.corner d).1,pos.le]
  | succ j ih =>
    have old := (ih (by omega)).1
    let n : ℤ := (↑(j+1:ℕ):ℤ)*p
    obtain ⟨a,g⟩ := empty (j+1) hj
    have step : n-p=j*p := by unfold n;push_cast;ring
    have pair : b (j*p+4*m)+b (j*p+5*m) ≤ 1 := by
      have r := (Rule.pair d) (j*p+5*m)
      rw [show (j:ℤ)*p+5*m-m=j*p+4*m by ring, add_comm] at r
      exact r
    have rule (i : ℤ) : c (n+i*m) = b (n+i*m) + b (n+(i-1)*m) +
        b (n+(i-2)*m)+t*b (j*p+i*m) := by
      rw [d.2.2.2.2.2.2.2.2,show n+i*m-p=n-p+i*m by ring,step,
        show n+i*m-m=n+(i-1)*m by ring,show n+i*m-2*m=n+(i-2)*m by ring]
    have x := nine_rows (b:=fun i => b (n+i*m)) (c:=fun i => c (n+i*m))
      d.2.2.1 d.2.2.2.1 old (fun _ => d.2.2.2.2.1 _) (fun _ => (Rule.le d) _) pair (fun _ => d.2.2.2.2.1 _)
      (by rw [show n+ -1*m=n-m by ring];exact a)
      (by rw [show n+ -2*m=n-2*m by ring];exact g) (fun _ => d.2.2.2.2.2.2.2.1 _) rule
    exact ⟨x.1,fun _ => x.2⟩

theorem rect (empty : ∀ j : ℕ, j ≤ 11 → b (j*p-m)=0 ∧ b (j*p-2*m)=0)
    {B : ℤ → ℂ} (zero : ∀ i, b i=0 → B i=0) (one : B 0=1) :
    (
    (∀ j : ℕ, j ≤ 11 → ∀ i : ℤ, -2 ≤ i → i < 0 → B (j*p+i*m) = 0) ∧
    (∀ i : ℤ, 0 ≤ i → i ≤ 2 → c (i*m)=1 ∧
    B (i*m)-B (i*m-p) = if i=0 then 1 else 0) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 11 → ∀ i : ℤ, 0 ≤ i → i ≤ 8 → c (j*p+i*m)=1)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj i lo hi
    rcases show i = -2 ∨ i = -1 by omega with rfl|rfl
    · rw [show (j:ℤ)*p+ -2*m=j*p-2*m by ring]
      exact zero _ (empty _ hj).2
    rw [show (j:ℤ)*p+ -1*m=j*p-m by ring]
    exact zero _ (empty _ hj).1
  · intro i lo hi
    obtain ⟨a,g,h,l⟩ := (Rule.corner d)
    have q : 0 < b 0 := by rw [d.2.2.2.2.2.2.1];norm_num
    have q0 := (Rule.active d) 0 (.inl q)
    have q1 := (Rule.active d) m (.inr (.inl (by rwa [sub_self])))
    have q2 := (Rule.active d) (2*m) (.inr (.inr (by rwa [sub_self])))
    have e : B (-p) = 0 := zero _ (d.2.2.2.2.2.1 _ (neg_neg_of_pos d.1))
    interval_cases i <;> norm_num [q0,q1,q2,e,one,zero _ a,zero _ g,zero _ h,zero _ l]
  · exact fun j lo hi => ((Rule.fill d) empty j hi).2 lo

end Rule

end ThreeUnits

/- Apply a large embedding and use the lower boundary condition. -/
namespace ThreeUnits
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open Spaced
open scoped IntermediateField

theorem first_gap {b : ℤ → ℝ} {m p : ℤ} {t : ℝ}
    {row : (ℤ → ℝ) → ℝ → ℤ → ℝ}
    (d :
    (∀ (f : ℤ → ℝ) (x : ℝ) (n : ℤ), row f x n =
      (∑ j ∈ range 3, f (n - (j : ℤ) * m)) + x * f (n-p)) ∧
    2 ≤ (3:ℕ) ∧ 0 < p ∧ p < m ∧ 0 < t ∧ t < 1 ∧ (∀ n, 0 ≤ b n) ∧
    (∀ n, n < 0 → b n = 0) ∧ b 0 = 1 ∧ (∀ n, row b t n = 0 ∨ row b t n = 1))
    (int : IsIntegral ℤ t) (strict : 3*t < 1) (finite : ∃ M : ℤ, ∀ i, M < i → b i=0) :
    ¬ (∀ j : ℕ, j ≤ 11 → b (j*p-m)=0 ∧ b (j*p-2*m)=0) ∧ 3*m ≤ 10*p := by
  have ⟨rule,_,pp,pm,lo,_,nn,neg,init,bit⟩ := And.intro d.1 d.2
  let c := row b t
  have o (i : ℤ) : c i = b i+b (i-m)+b (i-2*m)+t*b (i-p) := by
    simp [c,rule,sum_range_succ]
  have q : (
    (0 < p) ∧
    (p < m) ∧
    (0 < t) ∧
    (3*t < 1) ∧
    (∀ n, 0 ≤ b n) ∧
    (∀ n < 0, b n = 0) ∧
    (b 0 = 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = b n + b (n-m) + b (n-2*m) + t*b (n-p))) := ⟨pp,pm,lo,strict,nn,neg,init,bit,o⟩
  have h : ¬ (∀ j : ℕ, j ≤ 11 → b (j*p-m)=0 ∧ b (j*p-2*m)=0) := by
    intro empty
    let K := ℚ⟮t⟯
    let u : K := IntermediateField.AdjoinSimple.gen ℚ t
    let f := algebraMap K ℝ
    have ht : f u = t := rfl
    let x : ℤ → K := fun n => ⟨b n,lift_values d K u.property n⟩
    have realx (n : ℤ) : f (x n) = b n := rfl
    obtain ⟨σ,large⟩ := choose_embedding d int
    let B (n : ℤ) := σ (x n)
    have zero (n : ℤ) (e : b n=0) : B n=0 := by
      have z : x n=0 := f.injective (by rw [realx,e,map_zero])
      unfold B;rw [z,map_zero]
    have one : B 0=1 := by
      have z : x 0=1 := f.injective (by rw [realx,init,map_one])
      unfold B;rw [z,map_one]
    have recB (i : ℤ) : B i+B (i-m)+B (i-2*m)-(-σ u)*B (i-p) = (c i:ℂ) := by
      let y : K := if c i=0 then 0 else 1
      have fy : f y = c i := by
        unfold y
        rcases q.2.2.2.2.2.2.2.1 i with z|z <;> simp [z]
      have sy : σ y = (c i:ℂ) := by
        unfold y
        rcases q.2.2.2.2.2.2.2.1 i with z|z <;> simp [z]
      have a : x i+x (i-m)+x (i-2*m)+u*x (i-p)=y := by
        apply f.injective
        simp only [map_add,map_mul,realx,ht,fy]
        exact (o i).symm
      unfold B
      simpa only [map_add,map_mul,sy,neg_mul,sub_neg_eq_add] using congrArg σ a
    obtain ⟨M,last⟩ := finite
    have tail : ∃ T, ∀ i > T, c i=0 := by
      refine ⟨M+2*m,?_⟩
      intro i hi
      have mp := (Rule.mp q)
      rw [o,last i (by omega),last (i-m) (by omega),last (i-2*m) (by omega),last (i-p) (by omega)]
      ring
    exact no_rectangle pp pm (Rule.runs q) tail (fun i hi => zero _ (neg i hi))
      ⟨M,fun i hi => zero _ (last i hi)⟩ recB (by rw [norm_neg];exact large.le)
      ((Rule.rect q) empty zero one)
  exact ⟨h,le_of_not_gt (fun far => h (fun j hj => ((Rule.clean q) far j hj).2))⟩

end ThreeUnits

/- Every occupied position is covered by at least one ordinary summand. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem slide (n : ℤ) : c n + b (n - (r:ℤ)*m) + t*b (n-m-p) =
    c (n-m) + b n + t*b (n-p) := by
  have h := sum_range_succ (fun j : ℕ => b (n-(j:ℤ)*m)) r
  rw [sum_range_succ' _ r] at h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero] at h
  have g (i : ℕ) : n-((i:ℤ)+1)*m = n-m-(i:ℤ)*m := by ring
  simp_rw [g] at h
  rw [d.2.2.2.2.2.2.2.2.2,d.2.2.2.2.2.2.2.2.2]
  linarith only [h]

theorem lower (n : ℤ) (i : ℕ) (below : i < r) :
    b (n-(i:ℤ)*m) + t*b (n-p) ≤ c n := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  rw [row]
  exact add_le_add_left (single_le_sum (f:=fun j : ℕ => b (n - (j:ℤ)*m))
    (fun j _ => nn _) (mem_range.mpr below)) _

theorem cap (n : ℤ) : b n ≤ 1 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have h := lower d n 0 hr
  simp only [Nat.cast_zero,zero_mul,sub_zero] at h
  rcases bit n with e | e <;> linarith only [h,e,mul_nonneg lo.le (nn (n-p))]

theorem on {n : ℤ} (h : 0 < b n) (i : ℤ) (a : 0 ≤ i) (l : i < r) : c (n+i*m) = 1 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have f := lower d (n+i*m) i.toNat (by omega)
  rw [Int.toNat_of_nonneg a,add_sub_cancel_right] at f
  exact (bit _).resolve_left (by intro e;linarith only [h,f,e,mul_nonneg lo.le (nn (n+i*m-p))])

theorem cover (n : ℤ) (h : c n=1) : ∃ i : ℤ, 0 ≤ i ∧ i < r ∧ 0 < b (n-i*m) := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  by_contra! no
  have z : ∀ j ∈ range r, b (n-(j:ℤ)*m)=0 :=
    fun j hj => le_antisymm (no j (by omega) (by have := mem_range.mp hj;omega)) (nn _)
  rw [row,sum_eq_zero z,zero_add] at h
  linarith only [h,hi,mul_le_of_le_one_right lo.le (cap d (n-p))]

theorem runs :
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < (r:ℤ) → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ (r:ℤ) → c (n-i*m) = 1) := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  refine ⟨mp,?_,bit,?_,?_⟩
  · intro n hn
    rcases bit n with z|o
    · exact z
    obtain ⟨i,a,_,h⟩ := cover d _ o
    rw [neg _ (by have := mul_nonneg a mp.le;omega)] at h
    exact (lt_irrefl _ h).elim
  · intro n h z j a l
    obtain ⟨i,u,v,s⟩ := cover d _ h
    have k : i=0 := by
      by_contra e
      have g := on d s (i-1) (by omega) (by omega)
      rw [show n-i*m+(i-1)*m=n-m by ring,z] at g
      exact zero_ne_one g
    subst i
    simp only [zero_mul,sub_zero] at s
    exact on d s j a l
  · intro n z h j a l
    obtain ⟨i,u,v,s⟩ := cover d _ h
    have k : i=(r:ℤ)-1 := by
      by_contra e
      have g := on d s (i+1) (by omega) (by omega)
      rw [show n-m-i*m+(i+1)*m=n by ring,z] at g
      exact zero_ne_one g
    subst i
    have g := on d s ((r:ℤ)-j) (by omega) (by omega)
    rw [show n-m-((r:ℤ)-1)*m+((r:ℤ)-j)*m=n-j*m by ring] at g
    exact g

end WideStrip

/- Send the coefficients of the cofactor to a large complex embedding. -/
namespace WideStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open scoped IntermediateField NumberField
variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem lift_values (K : IntermediateField ℚ ℝ) (ht : t ∈ K) (n : ℤ) : b n ∈ K := by
  have ⟨lengthR, pPos, hm, _, _, _, negative, _, binary, rule⟩ := And.intro d.1 d.2
  suffices aux : ∀ k : ℕ, ∀ i : ℤ, i < (k:ℤ) → b i ∈ K from aux (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [negative i (by omega)]
    exact K.zero_mem
  | succ k ih =>
    intro i hi
    have hp := pPos
    have hc : c i ∈ K := by
      rcases binary i with e|e
      · rw [e];exact K.zero_mem
      · rw [e];exact K.one_mem
    have hl (j : ℕ) : b (i-(↑(j+1:ℕ):ℤ)*m) ∈ K := by
      have z : 0 < (↑(j+1:ℕ):ℤ)*m := by positivity
      exact ih _ (by omega)
    have hpos : 1 ≤ r := by have := lengthR;omega
    have hsum : (∑ j ∈ range (r-1), b (i-(↑(j+1:ℕ):ℤ)*m)) ∈ K :=
      K.sum_mem fun j _ => hl j
    have a := K.sub_mem (K.sub_mem hc (K.mul_mem ht (ih (i-p) (by omega)))) hsum
    rw [rule] at a
    have expand := sum_range_succ' (fun j : ℕ => b (i-(j:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel hpos] at expand
    rw [add_sub_cancel_right,expand] at a
    simpa only [Nat.cast_zero,zero_mul,sub_zero,add_sub_cancel_left] using a

theorem choose_embedding (int : IsIntegral ℤ t) :
    ∃ σ : ℚ⟮t⟯ →ₐ[ℚ] ℂ, 1 < ‖σ (IntermediateField.AdjoinSimple.gen ℚ t)‖ := by
  have ⟨_, _, _, tPos, tSmall, _, _, _, _, _⟩ := And.intro d.1 d.2
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional int.tower_top
  let _ : NumberField K := {}
  let ι := (Complex.ofRealHom.comp f).toRatAlgHom
  have hgen : IsIntegral ℤ u := (isIntegral_algebraMap_iff f.injective).mp int
  have hne : u ≠ 0 := fun e => tPos.ne' (by rw [← ht,e,map_zero])
  have hi : ‖ι u‖ < 1 := by
    change ‖(t:ℂ)‖ < 1
    simpa [Real.norm_eq_abs,abs_of_pos tPos] using tSmall
  exact exists_large_embedding u hgen hne ι hi

end WideStrip

/- The interval of exposed coefficients at a change in the lowest occupied row. -/
namespace Across
open Finset

variable {a b c : ℤ → ℝ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
    (∀ n, 0 ≤ a n) ∧ (∀ n, a n ≤ 1) ∧
    (∀ n, (∑ i ∈ range r, a (n+(i:ℤ))) ≤ 1) ∧
    (∀ n, 0 ≤ b n) ∧ (∀ n, b n ≤ 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = (∑ i ∈ range r, b (n-(i:ℤ))) + t*a n))
include d

theorem slide (n : ℤ) :
    c n + b (n-r) + t*a (n-1) = c (n-1) + b n + t*a n := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  have h := sum_range_succ (fun j : ℕ => b (n-(j:ℤ))) r
  rw [sum_range_succ' _ r] at h
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero] at h
  have g (i : ℕ) : n-((i:ℤ)+1) = n-1-(i:ℤ) := by omega
  simp_rw [g] at h
  rw [row,row]
  linarith only [h]

theorem lower (n i : ℤ) (le : i ≤ n) (lt : n < i+r) : b i + t*a n ≤ c n := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  have h := single_le_sum (s:=range r) (f:=fun j : ℕ => b (n-(j:ℤ)))
    (fun j _ => bn _) (mem_range.mpr (show (n-i).toNat < r by omega))
  rw [Int.toNat_of_nonneg (by omega),sub_sub_cancel] at h
  rw [row]
  exact add_le_add_left h _

theorem covers {i : ℤ} (h : 0 < b i) {n : ℤ} (le : i ≤ n) (lt : n < i+r) :
    c n = 1 := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  exact (bit _).resolve_left (by
    intro e
    linarith only [e,lower d n i le lt,mul_nonneg lo.le (an n),h])

theorem exposed {s v : ℤ} (old : ∀ i < s, a i=0) (base : ∀ i < v, b i=0)
    (n : ℤ) (h : n < s) : b n=0 ∨ b n=1 := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  suffices aux : ∀ k : ℕ, ∀ i : ℤ, i < s → i < v+k → b i=0 ∨ b i=1 from
    aux ((n-v).toNat+1) n h (by omega)
  intro k
  induction k with
  | zero => intro j _ hj; exact Or.inl (base _ (by omega))
  | succ k ih =>
    intro j hj ht
    have e := slide d j
    rw [old _ (by omega),old _ hj,mul_zero,add_zero,add_zero] at e
    rcases ih (j-r) (by omega) (by omega) with f|f <;>
      rcases bit j with g|g <;> rcases bit (j-1) with u|u <;>
        (first | exact Or.inl (by linarith only [e,f,g,u,bn j,bl j])
               | exact Or.inr (by linarith only [e,f,g,u,bn j,bl j]))

theorem ground {s v : ℤ} (old : ∀ i < s, a i=0) (base : ∀ i < v, b i=0)
    (pos : 0 < a s) :
    b s = 1-t*a s ∧ 0 < b s ∧ ∀ i, s-r < i → i < s → b i=0 := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  have f := lower d s s le_rfl (by omega)
  have m : c s=1 := (bit s).resolve_left (by
    intro e
    linarith only [e,f,mul_pos lo pos,bn s])
  have e := slide d s
  rw [old _ (by omega),mul_zero,add_zero,m] at e
  have q : b s=1-t*a s := by
    rcases exposed d old base (s-r) (by omega) with z|z <;>
      rcases bit (s-1) with y|y <;> linarith only [f,e,z,y,m,bn s,mul_pos lo pos]
  refine ⟨q,by linarith only [q,hi,mul_le_of_le_one_right lo.le (al s)],?_⟩
  intro i a1 a2
  exact (exposed d old base i a2).resolve_right (by
    intro h
    linarith only [lower d s i a2.le (by omega),m,h,mul_pos lo pos])

end Across

/- Residue sums in an interval of consecutive product ones. -/
namespace Across
open Finset

variable {a b c : ℤ → ℝ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
    (∀ n, 0 ≤ a n) ∧ (∀ n, a n ≤ 1) ∧
    (∀ n, (∑ i ∈ range r, a (n+(i:ℤ))) ≤ 1) ∧
    (∀ n, 0 ≤ b n) ∧ (∀ n, b n ≤ 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = (∑ i ∈ range r, b (n-(i:ℤ))) + t*a n))
include d

theorem residue {s : ℤ} (vac : ∀ i, s-r < i → i < s → b i=0)
    (k : ℕ) (full : ∀ i, s ≤ i → i < s+((k:ℤ)+1)*r → c i=1)
    (j : ℤ) (jp : 0 < j) (jl : j < r) :
    b (s+(k:ℤ)*r+j) = t*((∑ i ∈ range (k+1), a (s+(i:ℤ)*r+(j-1))) -
                         ∑ i ∈ range (k+1), a (s+(i:ℤ)*r+j)) := by
  induction k with
  | zero =>
    have e := slide d (s+j)
    simp only [Nat.cast_zero,zero_add,one_mul] at full
    rw [full _ (by omega) (by omega),vac _ (by omega) (by omega),
      full _ (by omega) (by omega),show s+j-1=s+(j-1) by omega] at e
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,sum_range_one]
    linarith only [e]
  | succ k ih =>
    have rp : 0 < r := d.1
    have hx : ((↑(k+1:ℕ):ℤ)+1)*r=((k:ℤ)+1)*r+r := by push_cast;ring
    rw [hx] at full
    have pre := ih (fun i hl hu => full _ hl (by omega))
    let n : ℤ := s+(↑(k+1:ℕ):ℤ)*r+j
    have en : n=s+((k:ℤ)+1)*r+j := by unfold n;rw [Nat.cast_succ]
    have ge : 0 ≤ ((k:ℤ)+1)*r := by positivity
    have e := slide d n
    rw [full _ (by omega) (by omega),full _ (by omega) (by omega),
        show n-r=s+(k:ℤ)*r+j by rw [en];ring,pre,
        show n-1=s+(↑(k+1:ℕ):ℤ)*r+(j-1) by unfold n;ring] at e
    rw [sum_range_succ _ (k+1),sum_range_succ _ (k+1)]
    unfold n at e
    linarith only [e]

theorem next_digit {s : ℤ} (vac : ∀ i, s-r < i → i < s → b i=0)
    (k : ℕ) (full : ∀ i, s ≤ i → i < s+((k:ℤ)+1)*r → c i=1)
    (large : (k:ℝ)+1 < (r:ℝ)*a s) : c (s+((k:ℤ)+1)*r)=1 := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  apply (bit _).resolve_left
  intro off
  let f (j : ℕ) := ∑ i ∈ range (k+1), a (s+(i:ℤ)*r+(j:ℤ))
  have eq (j : ℕ) (hj : j < r) : f j = f 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      apply Eq.trans _ (ih (by omega))
      have z : b (s+(k:ℤ)*r+(↑(j+1:ℕ):ℤ))=0 := by
        by_contra ne
        have m := covers d (lt_of_le_of_ne (bn _) (Ne.symm ne))
          (n:=s+((k:ℤ)+1)*r) (by rw [add_mul,one_mul];omega) (by rw [add_mul,one_mul];omega)
        exact zero_ne_one (off.symm.trans m)
      have e := residue d vac k full (j+1:ℕ) (by omega) (by omega)
      rw [z,show (↑(j+1:ℕ):ℤ)-1=(j:ℤ) by omega] at e
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left lo.ne')).symm
  have le : a s ≤ f 0 := by
    have e := single_le_sum (s:=range (k+1)) (f:=fun i : ℕ => a (s+(i:ℤ)*r+(↑(0:ℕ):ℤ)))
      (fun i _ => an _) (mem_range.mpr (by omega : 0 < k+1))
    simpa only [Nat.cast_zero,zero_mul,add_zero,f] using e
  have g : (∑ j ∈ range r, f j) ≤ ((k:ℝ)+1) := by
    unfold f
    rw [sum_comm]
    refine (sum_le_sum (s:=range (k+1)) (fun i _ => mass (s+(i:ℤ)*r))).trans ?_
    simp
  rw [sum_congr rfl (fun j hj => eq j (mem_range.mp hj)),sum_const,card_range,nsmul_eq_mul] at g
  exact large.not_ge ((mul_le_mul_of_nonneg_left le (Nat.cast_nonneg r)).trans g)

end Across

/- Forcing a rectangle of consecutive digits across a single transition. -/
namespace Across
open Finset

variable {a b c : ℤ → ℝ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
    (∀ n, 0 ≤ a n) ∧ (∀ n, a n ≤ 1) ∧
    (∀ n, (∑ i ∈ range r, a (n+(i:ℤ))) ≤ 1) ∧
    (∀ n, 0 ≤ b n) ∧ (∀ n, b n ≤ 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = (∑ i ∈ range r, b (n-(i:ℤ))) + t*a n))
include d

theorem rectangle {s v : ℤ} (old : ∀ i < s, a i=0) (base : ∀ i < v, b i=0)
    (great : 1-t ≤ a s) (length : 21 ≤ r) (thin : 3*t ≤ 1)
    {H : ℕ} (height : H ≤ 8) (small : (H:ℝ)*t < 1) :
    ∀ n, s ≤ n → n < s+(H:ℤ)*r → c n=1 := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  obtain ⟨q,pos,vac⟩ := ground d old base (by linarith only [great,thin])
  have aux (k : ℕ) (hk : k < H) :
      1-((k:ℝ)+1)*t ≤ b (s+(k:ℤ)*r) ∧
      ∀ n, s ≤ n → n < s+((k:ℤ)+1)*r → c n=1 := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,one_mul]
      exact ⟨by linarith only [q,mul_le_of_le_one_right lo.le (al s)],fun _ l h => covers d pos l h⟩
    | succ k ih =>
      obtain ⟨a0,full⟩ := ih (by omega)
      have lower : (k:ℝ)+1 < (r:ℝ)*a s := by
        have k1 : (k:ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
        have r1 : (21:ℝ) ≤ r := by exact_mod_cast length
        have f := mul_le_mul_of_nonneg_right r1 (an s)
        linarith only [f,k1,great,thin]
      let m : ℤ := s+((k:ℤ)+1)*r
      have one : c m=1 := next_digit d vac k full lower
      have ma : s ≤ s+(k:ℤ)*r := le_add_of_nonneg_right (by positivity)
      have e : m=s+(k:ℤ)*r+r := by unfold m;ring
      have g := slide d m
      rw [one,full (m-1) (by omega) (by unfold m;omega),show m-r=s+(k:ℤ)*r by omega] at g
      have lb : 1-((↑(k+1:ℕ):ℝ)+1)*t ≤ b m := by
        rw [Nat.cast_succ]
        linarith only [a0,g,mul_nonneg lo.le (an (m-1)),mul_le_of_le_one_right lo.le (al m)]
      have pk : 0 < b m := by
        have h : (↑(k+1:ℕ):ℝ)+1 ≤ H := by exact_mod_cast hk
        linarith only [lb,small,mul_le_mul_of_nonneg_right h lo.le]
      rw [Nat.cast_succ]
      refine ⟨by simpa [m] using lb,?_⟩
      intro n hl hu
      by_cases lt : n < m
      · exact full n hl lt
      apply covers d pk (by omega)
      rw [Nat.cast_succ,add_mul ((k:ℤ)+1),one_mul] at hu
      unfold m
      omega
  intro n hl hu
  have hp : 0 < H := by
    by_contra! z
    rw [show H=0 by omega,Nat.cast_zero,zero_mul,add_zero] at hu
    omega
  exact (aux (H-1) (by omega)).2 n hl (by rwa [show (↑(H-1:ℕ):ℤ)+1=H by omega])

theorem ascend {s : ℤ} (vac : ∀ i, s-r < i → i < s → b i=0)
    (k : ℕ) (full : ∀ i, s ≤ i → i < s+((k:ℤ)+1)*r → c i=1)
    (j : ℤ) (jp : 0 < j) (jl : j < r)
    (pos : 0 < a (s+(k:ℤ)*r+j)) (pred : a (s+(k:ℤ)*r+j-1)=0) :
    ∃ l : ℕ, l < k ∧ 0 < a (s+(l:ℤ)*r+(j-1)) := by
  have ⟨hr,lo,hi,an,al,mass,bn,bl,bit,row⟩ := And.intro d.1 d.2
  have e := residue d vac k full j jp jl
  have le := bn (s+(k:ℤ)*r+j)
  rw [e] at le
  have ge := sub_nonneg.mp (nonneg_of_mul_nonneg_right le lo)
  have z := single_le_sum (s:=range (k+1)) (f:=fun l : ℕ => a (s+(l:ℤ)*r+j))
    (fun _ _ => an _) (mem_range.mpr (show k < k+1 by omega))
  have pos' := pos.trans_le (z.trans ge)
  rw [sum_range_succ,show s+(k:ℤ)*r+(j-1)=s+(k:ℤ)*r+j-1 by omega,pred,add_zero] at pos'
  by_contra! no
  exact pos'.not_ge (sum_nonpos (fun i hi' => no i (mem_range.mp hi')))

end Across

/- An occupied offset j needs a positive predecessor at offset j−1 in a strictly earlier block. -/
namespace Across
open Finset

variable {a b c : ℤ → ℝ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
    (∀ n, 0 ≤ a n) ∧ (∀ n, a n ≤ 1) ∧
    (∀ n, (∑ i ∈ range r, a (n+(i:ℤ))) ≤ 1) ∧
    (∀ n, 0 ≤ b n) ∧ (∀ n, b n ≤ 1) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = (∑ i ∈ range r, b (n-(i:ℤ))) + t*a n))
include d

theorem offset {s v : ℤ} (old : ∀ i < s, a i=0) (base : ∀ i < v, b i=0)
    (great : 1-t ≤ a s) (length : 21 ≤ r) (thin : 3*t ≤ 1)
    {H : ℕ} (height : H ≤ 8) (small : (H:ℝ)*t < 1)
    (n : ℤ) (ns : s ≤ n) (nh : n < s+(H:ℤ)*r)
    (gap : ∀ i, s < i → i ≤ n → 0 < a i → a (i-1)=0)
    (pos : 0 < a n) :
    ∃ k j : ℤ, 0 ≤ k ∧ 0 ≤ j ∧ j ≤ k ∧ n=s+k*r+j := by
  have rp : 0 < (r:ℤ) := by omega
  have vac := (ground d old base (by linarith only [great,thin])).2.2
  have all := rectangle d old base great length thin height small
  have aux (k : ℕ) (kh : k < H) (j : ℤ) (jl : 0 ≤ j) (ju : j < r)
      (upper : s+(k:ℤ)*r+j ≤ n) (hit : 0 < a (s+(k:ℤ)*r+j)) : j ≤ k := by
    induction k using Nat.strong_induction_on generalizing j with
    | h k ih =>
      by_cases z : j=0
      · omega
      have kr := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ H by omega) rp.le
      have full i u (w : i < s+((k:ℤ)+1)*r) : c i=1 := all i u (by omega)
      have pred := gap _ (by have : 0 ≤ (k:ℤ)*r := by positivity
                             omega) upper hit
      obtain ⟨l,lk,on⟩ := ascend d vac k full j (by omega) ju hit pred
      have le := mul_le_mul_of_nonneg_right (show (l:ℤ) ≤ k by omega) rp.le
      have f := ih l lk (by omega) (j-1) (by omega) (by omega) (by omega) on
      omega
  let k : ℤ := (n-s)/r
  let j : ℤ := (n-s)%r
  have jl := Int.emod_nonneg (n-s) rp.ne'
  have ju := Int.emod_lt_of_pos (n-s) rp
  have kl : 0 ≤ k := Int.ediv_nonneg (by omega) rp.le
  have e : n=s+k*r+j := by
    unfold k j
    rw [mul_comm ((n-s)/(r:ℤ))]
    have := Int.emod_add_mul_ediv (n-s) r
    omega
  have kh : k < (H:ℤ) := by
    by_contra! le
    have := mul_le_mul_of_nonneg_right le rp.le
    unfold j at e
    omega
  have g := aux k.toNat (by omega) j jl ju (by rw [Int.toNat_of_nonneg kl];exact e.ge)
    (by rw [Int.toNat_of_nonneg kl,← e];exact pos)
  rw [Int.toNat_of_nonneg kl] at g
  exact ⟨k,j,kl,jl,g,e⟩

end Across

/- Apply the offset estimate to each exposed interval and its upper endpoint. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem nonpos (j : ℕ) : s j ≤ 0 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  induction j with
  | zero => exact start.le
  | succ j ih => exact (mono j).trans ih

theorem hit (j : ℕ) : 0 < b j (s j) := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  linarith only [large j,thin]

theorem near {j : ℕ} {i : ℤ} (pos : 0 < b j i) (prev : b j (i-1)=1) : False := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have h := (step j).2.2.2.2.2.1 (i-1)
  have k := sum_range_succ' (fun l : ℕ => b j (i-1+l)) (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at k
  rw [k,Nat.cast_zero,add_zero,prev] at h
  have a := single_le_sum (s:=range (r-1)) (f:=fun l : ℕ => b j (i-1+(↑(l+1:ℕ):ℤ)))
    (fun _ _ => (step j).2.2.2.1 _) (mem_range.mpr (by omega : 0 < r-1))
  rw [show i-1+(↑(0+1:ℕ):ℤ)=i by norm_num] at a
  linarith only [h,a,pos]

theorem expose_offset {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (size : -(s (j+1)) < (H:ℤ)*r)
    (i : ℤ) (le : i ≤ s j) (pos : 0 < b (j+1) i) :
    ∃ k u : ℤ, 0 ≤ k ∧ 0 ≤ u ∧ u ≤ k ∧ i=s (j+1)+k*r+u := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have low : s (j+1) ≤ i := by
    by_contra! lt
    exact pos.ne' (zero _ _ lt)
  have high := nonpos d j
  refine offset (step (j+1)) (zero _) (zero _) (large _) len thin hh small i low (by omega) ?_ pos
  intro l _ li on
  exact (exposed (step j) (zero j) (zero (j+1)) (l-1) (by omega)).resolve_right
    (near d on)

theorem staircase {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ) < 2*H) :
    ∃ k u : ℤ, 0 ≤ k ∧ 0 ≤ u ∧ u ≤ k ∧ -s j=k*r+u := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  induction j with
  | zero =>
    exact ⟨0,0,le_rfl,le_rfl,le_rfl,by simp [start]⟩
  | succ j ih =>
    obtain ⟨k,u,kl,ul,uk,e⟩ := ih (by omega)
    have h := ht (j+1)
    have g := mul_le_mul_of_nonneg_right lt.le (show (0:ℤ)≤r by omega)
    rw [mul_assoc] at g
    rw [mul_sub,mul_one] at h
    obtain ⟨l,v,ll,vl,vl',f⟩ := expose_offset d hh small j (by omega) (s j) le_rfl
      (ground (step j) (zero j) (zero (j+1)) (hit d j)).2.1
    refine ⟨k+l,u+v,by omega,by omega,by omega,?_⟩
    rw [add_mul];omega

end Across

/- No jump can reach these rows, even in the blocks below the initial reference row. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem bounded_bottom {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ)+1 < 2*H) :
    ∃ k u : ℤ, 0 ≤ k ∧ 0 ≤ u ∧ u ≤ k ∧ -s (j+1)=k*r+u ∧ 2*k < j+1 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  obtain ⟨k,u,kl,ul,uk,e⟩ := staircase d hh small (j+1) (by omega)
  refine ⟨k,u,kl,ul,uk,e,?_⟩
  by_contra! h
  have g := mul_le_mul_of_nonneg_right h (show (0:ℤ) ≤ r by omega)
  rw [mul_assoc] at g
  have f := ht (j+1)
  rw [Nat.cast_succ,mul_sub,mul_one,e] at f
  omega

theorem off {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ)+1 < 2*H)
    (y q : ℤ) (yp : 0 < y) (yt : y ≤ 13) (yl : (j:ℤ)+1 ≤ 2*y+4)
    (le : y-q*r ≤ s j) : b (j+1) (y-q*r)=0 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have rp : 0 < (r:ℤ) := by omega
  obtain ⟨k,u,kl,ul,uk,e,cap⟩ := bounded_bottom d hh small j lt
  have pl : k+1 ≤ (H:ℤ) := by omega
  have hp := mul_le_mul_of_nonneg_right pl rp.le
  rw [add_mul,one_mul] at hp
  have v0 := nonpos d j
  have ht' := ht j
  have g := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 2*H-2 by omega) rp.le
  rw [sub_mul,mul_assoc] at g
  rw [mul_sub,mul_one] at ht'
  have qq : 0 < q := by
    by_contra! h
    have h0 := mul_le_mul_of_nonneg_right h rp.le
    rw [zero_mul] at h0
    omega
  have ne : y-q*r ≠ s j := by
    intro eq
    obtain ⟨b0,w,_,wl,wb,z⟩ := staircase d hh small j (by omega)
    have wb' : b0 < (H:ℤ) := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right h rp.le
      omega
    have cmp := mul_le_mul_of_nonneg_right (show b0+1 ≤ q by
      by_contra! h
      have := mul_le_mul_of_nonneg_right (show q ≤ b0 by omega) rp.le
      omega) rp.le
    rw [add_mul,one_mul] at cmp
    omega
  by_contra nz
  have pos : 0 < b (j+1) (y-q*r) := lt_of_le_of_ne ((step j).2.2.2.2.2.2.1 _) (Ne.symm nz)
  have sep : y-q*r ≤ s j-r := by
    by_contra! gt
    exact nz ((ground (step j) (zero j) (zero (j+1)) (hit d j)).2.2 _ gt (lt_of_le_of_ne le ne))
  have q2 : 2 ≤ q := by
    by_contra! h
    rw [show q=1 by omega,one_mul] at sep
    omega
  obtain ⟨a,w,al,wl,wa,z⟩ := expose_offset d hh small j (by omega) _ le pos
  have ka : a+q ≤ k := by
    by_contra! bad
    have atLeast := mul_le_mul_of_nonneg_right (show k+1 ≤ a+q by omega) rp.le
    rw [add_mul,one_mul,add_mul] at atLeast
    omega
  have cmp := mul_le_mul_of_nonneg_right ka rp.le
  rw [add_mul] at cmp
  omega

theorem smooth {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ)+1 < 2*H)
    (y q : ℤ) (yp : 0 < y) (yt : y ≤ 13) (yl : (j:ℤ)+1 ≤ 2*y+4)
    (qn : 0 ≤ q) : c (j+1) (y-q*r) = c (j+1) (y-q*r-1) := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have rp : 0 < (r:ℤ) := by omega
  have ge := mul_nonneg qn rp.le
  have g := mul_le_mul_of_nonneg_right (show (j:ℤ) ≤ 2*H-2 by omega) rp.le
  rw [sub_mul,mul_assoc] at g
  have u := ht j
  rw [mul_sub,mul_one] at u
  by_cases le : y-q*r ≤ s j
  · have a := off d hh small j lt y q yp yt yl le
    have b0 := off d hh small j lt y (q+1) yp yt yl (by rw [add_mul,one_mul];omega)
    rw [show y-(q+1)*r=y-q*r-r by ring] at b0
    have pred := zero j (y-q*r-1) (by omega)
    have val := slide (step j) (y-q*r)
    rw [b0,a,pred] at val
    rcases le.eq_or_lt with eq|ne
    · rw [eq] at a
      exact ((ground (step j) (zero j) (zero (j+1)) (hit d j)).2.1.ne' a).elim
    · rw [zero j _ ne] at val
      linarith only [val]
  · have pre := rectangle (step j) (zero j) (zero (j+1)) (large j) len thin hh small
    rw [pre _ (by omega) (by omega),pre _ (by omega) (by omega)]

end Across

/- Disappearance of the lower layers near the high diagonals. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem move {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ)+1 < 2*H)
    (y q : ℤ) (yp : 0 < y) (yt : y ≤ 13) (yl : (j:ℤ)+1 ≤ 2*y+4) (qn : 0 ≤ q) :
    b (j+1) (y-q*r) = b (j+1) (y-(q+1)*r) + t*(b j (y-1-q*r) - b j (y-q*r)) := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have e := slide (step j) (y-q*r)
  rw [smooth d hh small j lt y q yp yt yl qn,
    show y-q*r-1 = y-1-q*r by omega,show y-q*r-r=y-(q+1)*r by ring] at e
  linarith only [e]

theorem zero_layer {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ) < 2*H) (y q : ℤ) (yp : 0 ≤ y) (yt : y ≤ 13)
    (qp : 1 ≤ q) (yl : (j:ℤ) ≤ y+4) (edge : (j:ℤ) ≤ y+2*q) :
    b j (y-q*r) = 0 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have rp : 0 < (r:ℤ) := by omega
  induction j generalizing y q with
  | zero =>
    apply zero
    have g := mul_le_mul_of_nonneg_right qp rp.le
    rw [one_mul] at g
    rw [start]
    omega
  | succ j ih =>
    have g := ht (j+1)
    rw [mul_sub,mul_one] at g
    by_cases z : y=0
    · apply zero
      have a := mul_le_mul_of_nonneg_right (show (↑(j+1:ℕ):ℤ) ≤ 2*q by omega) rp.le
      rw [mul_assoc] at a
      omega
    have same (u : ℤ) (qu : q ≤ u) : b (j+1) (y-u*r) = b (j+1) (y-(u+1)*r) := by
      rw [move d hh small j (by omega) y u (by omega) yt (by omega) (by omega),
          ih (by omega) (y-1) u (by omega) (by omega) (by omega) (by omega) (by omega),
          ih (by omega) y u yp yt (by omega) (by omega) (by omega)]
      ring
    have repeat_eq (k : ℕ) : b (j+1) (y-q*r) = b (j+1) (y-(q+k)*r) := by
      induction k with
      | zero => simp
      | succ k inner =>
        rw [inner,same (q+k) (by omega),Nat.cast_succ,add_assoc]
    rw [repeat_eq (j+1)]
    apply zero
    have a := mul_le_mul_of_nonneg_right qp rp.le
    rw [one_mul] at a
    have p : (0:ℤ) ≤ (↑(j+1:ℕ):ℤ)*r := by positivity
    rw [add_mul]
    omega

theorem high {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j : ℕ) (lt : (j:ℤ)+1 < 2*H)
    (i : ℤ) (pos : 0 < i) (top : i ≤ 13) (near : (j:ℤ) ≤ i+1) :
    b (j+1) i = t*(b j (i-1)-b j i) := by
  have z := zero_layer d hh small (j+1) (by omega) i 1 pos.le top le_rfl (by omega) (by omega)
  have g := move d hh small j lt i 0 pos top (by omega) le_rfl
  simpa only [zero_mul,sub_zero,zero_add,z] using g

end Across

/- The first three columns at zero give the initial bound on the fractional term. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem initial (i : ℤ) (ip : 0 < i) (it : i < r) : b 0 i=0 := by
  have ⟨len,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have h := (step 0).2.2.2.2.2.1 0
  have nn := (step 0).2.2.2.1
  have k := sum_range_succ' (fun l : ℕ => b 0 (0+l)) (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at k
  rw [k,Nat.cast_zero,add_zero,unit] at h
  have a := single_le_sum (s:=range (r-1)) (f:=fun l : ℕ => b 0 (0+(↑(l+1:ℕ):ℤ)))
    (fun _ _ => nn _) (mem_range.mpr (show i.toNat-1<r-1 by omega))
  rw [show (0:ℤ)+↑(i.toNat-1+1:ℕ)=i by omega] at a
  linarith only [a,h,nn i]

theorem first_two (j : ℕ) (small : j ≤ 2) : s j = 0 := by
  have ⟨len,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  induction j with
  | zero => exact start
  | succ j ih =>
    have f := ih (by omega)
    have g := ht (j+1)
    have u := mono j
    have h := mul_le_mul_of_nonneg_right (show (↑(j+1:ℕ):ℤ) ≤ 2 by omega)
      (show (0:ℤ) ≤ (r:ℤ)-1 by omega)
    have pos (i : ℕ) : 0 < b i (s i) := by linarith only [large i,(step i).2.2.1]
    by_contra z
    exact (pos (j+1)).ne' ((ground (step j) (zero j) (zero (j+1)) (pos j)).2.2 _ (by omega)
      (by omega))

theorem first_three (j : ℕ) (small : j ≤ 2) :
    b (j+1) 0 = 1-t*b j 0 ∧
    ∀ i : ℤ, 0 < i → i < r → b (j+1) i = t*(b j (i-1)-b j i) := by
  have ⟨len,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have pos : 0 < b j (s j) := by linarith only [large j,(step j).2.2.1]
  have e := ground (step j) (zero j) (zero (j+1)) pos
  rw [first_two d j small] at e
  refine ⟨e.1,?_⟩
  intro i ip it
  have h := slide (step j) i
  rw [covers (step j) e.2.1 ip.le (by omega),e.2.2 (i-r) (by omega) (by omega),
      covers (step j) e.2.1 (by omega) (by omega)] at h
  linarith only [h]

theorem third : 3*t ≤ 1 := by
  have ⟨len,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  obtain ⟨a1,u1⟩ := first_three d 0 (by decide)
  have u := u1 1 (by decide) (by omega)
  have v := u1 2 (by decide) (by omega)
  have w := (first_three d 1 (by decide)).2 1 (by decide) (by omega)
  have x := (first_three d 1 (by decide)).2 2 (by decide) (by omega)
  have y := (first_three d 2 (by decide)).2 2 (by decide) (by omega)
  norm_num only [show (1:ℤ)-1=0 by decide,show (2:ℤ)-1=1 by decide] at u v w x y
  rw [x,w,v,u,a1,initial d 2 (by decide) (by omega),initial d 1 (by decide) (by omega),unit] at y
  have z : 0 ≤ b (2+1) 2 := (step 3).2.2.2.1 _
  rw [y] at z
  have pos := (step 3).2.1
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith only [z]

end Across

/- Bootstrap the two leading diagonals until eight blocks of product ones are forced. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem diagonal {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (j i : ℕ) (lt : (j:ℤ) < 2*H) (le : j ≤ i) (top : i ≤ 13) :
    b j i = if j=i then t^j else 0 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have raw : 21 ≤ r ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)) :=
    ⟨len,start,unit,ht,mono,zero,large,step⟩
  induction j generalizing i with
  | zero =>
    split
    · next h => subst i;simpa using unit
    · next h => exact initial raw _ (by omega) (by omega)
  | succ j ih =>
    obtain _|i := i
    · omega
    rw [high d hh small j (by omega) _ (by omega) (by omega) (by omega),
      show (↑(i+1:ℕ):ℤ)-1=i by omega,
      ih i (by omega) (by omega) (by omega),ih (i+1) (by omega) (by omega) top,
      if_neg (by omega : j ≠ i+1)]
    by_cases z : j=i
    · simp [z,pow_succ,mul_comm]
    · simp [z]

theorem second {H : ℕ} (hh : H ≤ 8) (small : (H:ℝ)*t < 1)
    (k : ℕ) (lt : (k:ℤ)+1 < 2*H) (top : k ≤ 13) :
    b (k+1) k = t^k*(1-((k:ℝ)+1)*t) := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have raw : 21 ≤ r ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)) :=
    ⟨len,start,unit,ht,mono,zero,large,step⟩
  induction k with
  | zero =>
    simpa [unit] using (first_three raw 0 (by decide)).1
  | succ k ih =>
    rw [high d hh small (k+1) (by omega) _ (by omega) (by omega) (by omega),
      show (↑(k+1:ℕ):ℤ)-1=k by omega,ih (by omega) (by omega),
      diagonal d hh small (k+1) (k+1) (by omega) le_rfl top,if_pos rfl,
      Nat.cast_succ,pow_succ]
    ring

theorem bootstrap (ne : ∀ k : ℕ, 3 ≤ k → (k:ℝ)*t ≠ 1) :
    8*t < 1 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have pos := (step 0).2.1
  have aux (k : ℕ) (h : k+3 ≤ 8) : ((↑(k+3:ℕ):ℝ))*t < 1 := by
    induction k with
    | zero =>
      apply lt_of_le_of_ne _ (ne _ (by omega))
      norm_num
      exact thin
    | succ k ih =>
      have f := ih (by omega)
      have e := second d (by omega) f (k+3) (by omega) (by omega)
      have g := (step (k+3+1)).2.2.2.1 (↑(k+3:ℕ):ℤ)
      rw [e] at g
      have h1 := nonneg_of_mul_nonneg_right g (by positivity)
      apply lt_of_le_of_ne _ (ne _ (by omega))
      rw [show k+1+3=k+3+1 by omega,Nat.cast_succ]
      exact sub_nonneg.mp h1
  simpa using aux 5 (by decide)

end Across

/- Diagonal entries with the first correction caused by a change at column three. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem two_behind (small : 8*t < 1) (k : ℕ) (top : k ≤ 12) :
    b (k+2) k = t^k * (1-((k:ℝ)+1)*t+((k:ℝ)+1)*((k:ℝ)+2)/2*t^2) := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have raw : 21 ≤ r ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)) :=
    ⟨len,start,unit,ht,mono,zero,large,step⟩
  have h : ((8:ℕ):ℝ)*t < 1 := by simpa using small
  induction k with
  | zero =>
    rw [Nat.cast_zero,(first_three raw 1 (by decide)).1,(first_three raw 0 (by decide)).1,unit]
    norm_num
    ring
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,
      high d le_rfl h (k+2) (by omega) _ (by omega) (by omega) (by omega),
      show (↑(k+1:ℕ):ℤ)-1=k by omega,ih (by omega),
      show k+2=k+1+1 by omega,second d le_rfl h (k+1) (by omega) (by omega)]
    push_cast
    ring

theorem first_lower (small : 8*t < 1) (k : ℕ) (top : k ≤ 12) :
    b (k+3) ((k:ℤ)-r) = t^k*b 3 (-(r:ℤ)) := by
  have h : ((8:ℕ):ℝ)*t < 1 := by simpa using small
  induction k with
  | zero => simp
  | succ k ih =>
    have e := move d le_rfl h (k+3) (by omega) (k+1:ℕ) 1 (by omega) (by omega)
      (by omega) (by decide)
    have z := zero_layer d le_rfl h (k+3+1) (by omega) (k+1:ℕ) (1+1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
    have f := zero_layer d le_rfl h (k+3) (by omega) (k+1:ℕ) 1
      (by omega) (by omega) le_rfl (by omega) (by omega)
    rw [z,f,one_mul,show (↑(k+1:ℕ):ℤ)-1=k by omega,ih (by omega)] at e
    rw [show k+1+3=k+3+1 by omega,e,pow_succ]
    ring

theorem one_lower (small : 8*t < 1) (k : ℕ) (top : k ≤ 11) :
    b (k+4) ((k:ℤ)-r) =
      t^k*(b 4 (-(r:ℤ))-(k:ℝ)*t*b 3 (-(r:ℤ))) := by
  have h : ((8:ℕ):ℝ)*t < 1 := by simpa using small
  induction k with
  | zero => simp
  | succ k ih =>
    have e := move d le_rfl h (k+4) (by omega) (k+1:ℕ) 1 (by omega) (by omega)
      (by omega) (by decide)
    have z := zero_layer d le_rfl h (k+4+1) (by omega) (k+1:ℕ) (1+1)
      (by omega) (by omega) (by decide) (by omega) (by omega)
    rw [z,one_mul,show (↑(k+1:ℕ):ℤ)-1=k by omega,ih (by omega),
        show k+4=k+1+3 by omega,first_lower d small (k+1) (by omega)] at e
    rw [show k+1+4=k+1+3+1 by omega,e,Nat.cast_succ,pow_succ]
    ring

set_option maxHeartbeats 800000 in
theorem three_behind (small : 8*t < 1) (k : ℕ) (top : k ≤ 12) :
    b (k+3) k = t^k * (1-((k:ℝ)+1)*t+((k:ℝ)+1)*((k:ℝ)+2)/2*t^2
        -((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)/6*t^3+(k:ℝ)*b 3 (-(r:ℤ))) := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have raw : 21 ≤ r ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)) :=
    ⟨len,start,unit,ht,mono,zero,large,step⟩
  have h : ((8:ℕ):ℝ)*t < 1 := by simpa using small
  induction k with
  | zero =>
    rw [Nat.cast_zero,(first_three raw 2 (by decide)).1,(first_three raw 1 (by decide)).1,
      (first_three raw 0 (by decide)).1,unit]
    norm_num
    ring
  | succ k ih =>
    have e := move d le_rfl h (k+3) (by omega) (k+1:ℕ) 0 (by omega) (by omega) (by omega) le_rfl
    rw [zero_mul,sub_zero,zero_add,one_mul,sub_zero,
        show (↑(k+1:ℕ):ℤ)-1=k by omega,ih (by omega),
        show k+3+1=k+1+3 by omega,first_lower d small (k+1) (by omega),
        show k+3=k+1+2 by omega,two_behind d small (k+1) (by omega)] at e
    rw [e]
    push_cast
    ring

end Across

/- Only four binary parameters enter the five coefficients of interest. -/
namespace Across
open Finset

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem witness (ne : ∀ k : ℕ, 3 ≤ k → (k:ℝ)*t ≠ 1) :
    ∃ A E G U V : ℝ, (A=0 ∨ A=1) ∧ (G=0 ∨ G=1) ∧ (U=0 ∨ U=1) ∧ (V=0 ∨ V=1) ∧
    E = U-V+t*(G-A) ∧
    b 15 12-b 14 12 = t^12*(12*A-455*t^3) ∧
    b 15 (12-r)-b 14 (12-r) = t^12*A ∧
    b 15 (11-r)-b 14 (11-r) = t^11*(E-(1+11*t)*A) ∧
    b 15 (13-r)-b 14 (13-r) = 0 ∧
    b 15 (12-r-r)-b 14 (12-r-r) = 0 := by
  have ⟨len,thin,start,unit,ht,mono,zero,large,step⟩ := And.intro d.1 d.2
  have raw : 21 ≤ r ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)) :=
    ⟨len,start,unit,ht,mono,zero,large,step⟩
  have small := bootstrap d ne
  have h : ((8:ℕ):ℝ)*t < 1 := by simpa using small
  have s2 := first_two raw 2 le_rfl
  have exp := exposed (step 2) (zero 2) (zero 3)
  have bit := (step 3).2.2.2.2.2.2.2.2.1
  refine ⟨b 3 (-(r:ℤ)),b 4 (-(r:ℤ)),b 3 (-(r:ℤ)-1),c 4 (-(r:ℤ)),c 4 (-(r:ℤ)-1),
    exp _ (by omega),exp _ (by omega),bit _,bit _,?_,?_,?_,?_,?_,?_⟩
  · have z := zero_layer d le_rfl h 4 (by decide) 0 2 le_rfl (by decide) (by decide)
      (by decide) (by decide)
    rw [show (0:ℤ)-2*r= -(r:ℤ)-r by ring] at z
    have u := slide (step 3) (-(r:ℤ))
    change c 4 (-(r:ℤ)) + b 4 (-(r:ℤ)-r)+t*b 3 (-(r:ℤ)-1) = _ at u
    rw [z] at u
    linarith only [u]
  · have p := three_behind d small 12 le_rfl
    have q := two_behind d small 12 le_rfl
    norm_num at p q
    rw [p,q]
    ring
  · have p := first_lower d small 12 le_rfl
    have q := zero_layer d le_rfl h 14 (by decide) 12 1 (by decide) (by decide) le_rfl
      (by decide) (by decide)
    norm_num at p q
    rw [p,q,sub_zero]
  · have p := one_lower d small 11 le_rfl
    have q := first_lower d small 11 (by decide)
    norm_num at p q
    rw [p,q]
    ring
  · have p := zero_layer d le_rfl h 15 (by decide) 13 1 (by decide) le_rfl le_rfl (by decide) (by decide)
    have q := zero_layer d le_rfl h 14 (by decide) 13 1 (by decide) le_rfl le_rfl (by decide) (by decide)
    rw [one_mul] at p q
    rw [p,q,sub_zero]
  · have p := zero_layer d le_rfl h 15 (by decide) 12 2 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have q := zero_layer d le_rfl h 14 (by decide) 12 2 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [show (12:ℤ)-r-r = 12-2*r by ring,p,q,sub_zero]

end Across

/- Estimates for a progression of arbitrary length. We take the column radius
so that a full block has weight 9/10. A run of ones contains a full block. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open ThreeUnits in
theorem packed {u : ℝ} (hu : 0 < u) (top : u ≤ 1) {m r : ℤ}
    (scale : u^(r*m)=(9/10:ℝ)) (s : Finset ℤ) (f : ℤ → ℤ) (a : ℤ)
    (low : ∀ i ∈ s, a ≤ f i)
    (space : ∀ i ∈ s, ∀ j ∈ s, i < j → f i + r*m ≤ f j) :
    (∑ i ∈ s, u^(f i)) ≤ u^a / (1-(9/10:ℝ)) := by
  have den : 0 < 1-(9/10:ℝ) := by norm_num
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      positivity
    let i := s.min' h
    have mem : i ∈ s := min'_mem s h
    have next (j : ℤ) (hj : j ∈ s.erase i) : f i + r*m ≤ f j := by
      obtain ⟨ne,jm⟩ := mem_erase.mp hj
      exact space _ mem j jm (lt_of_le_of_ne (min'_le s j jm) ne.symm)
    have xs := ih _ (erase_ssubset mem) (f i + r*m) next
      (fun l hl j hj => space l (mem_of_mem_erase hl) j (mem_of_mem_erase hj))
    rw [zpow_add₀ hu.ne',scale] at xs
    rw [← add_sum_erase s _ mem]
    refine (add_le_add_right xs _).trans ?_
    have hle := decreasing hu top (low i mem)
    rw [le_div_iff₀ den,add_mul,div_mul_cancel₀ _ den.ne']
    linarith only [hle]

variable {c : ℤ → ℝ} {m r : ℤ} (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < r → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ r → c (n-i*m) = 1)))
include d

theorem spacing {a b i j n : ℤ} (eq : c a = c b) (xa : c a ≠ c (a-m)) (xb : c b ≠ c (b-m))
    (ia : a=n+i*m) (jb : b=n+j*m) (lt : i < j) : a+r*m ≤ b := by
  by_cases h : i+r ≤ j
  · rw [ia,jb,add_assoc,← add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right h d.1.le) _
  exfalso
  rcases d.2.2.1 a with e|e
  · have z := eq.symm.trans e
    have q := (d.2.2.1 _).resolve_left (fun t => xb (z.trans t.symm))
    have y := d.2.2.2.2 _ z q (j-i) (by omega) (by omega)
    rw [show b-(j-i)*m=a by rw [ia,jb];ring,e] at y
    exact zero_ne_one y
  · have q := (d.2.2.1 _).resolve_right (fun t => xa (e.trans t.symm))
    have y := d.2.2.2.1 _ e q (j-i-1) (by omega) (by omega)
    rw [show a+(j-i-1)*m=b-m by rw [ia,jb];ring] at y
    exact xb ((eq.symm.trans e).trans y.symm)

theorem cost (hr : 0 < r) (n : ℤ) {u : ℝ} (hu : 0 < u) (top : u ≤ 1) (scale : u^(r*m)=(9/10:ℝ))
    (s : Finset ℤ) (active : ∀ i ∈ s, c (n+i*m) ≠ c (n+i*m-m)) :
    (∑ i ∈ s, u^(n+i*m)) ≤ (38:ℝ)/2 := by
  classical
  let f := fun i : ℤ => n+i*m
  let P := fun i : ℤ => c (f i) = 1
  have low (i) (h : c (f i) = 1) : 0 ≤ f i := by
    by_contra! neg
    exact zero_ne_one ((d.2.1 _ neg).symm.trans h)
  have rise := packed hu top scale (s.filter P) f 0
    (fun i h => low i (mem_filter.mp h).2) (by
      intro i hi j hj lt
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨e,g⟩ := mem_filter.mp hj
      exact (spacing d) (b.trans g.symm) (active i a) (active j e) rfl rfl lt)
  let S := s.filter (fun i => ¬ P i)
  have fall (i) (h : i ∈ S) : c (f i) = 0 :=
    (d.2.2.1 _).resolve_right (mem_filter.mp h).2
  have later (i) (h : i ∈ S) : r*m ≤ f i := by
    have eq : c (f i-m) = 1 := (d.2.2.1 _).resolve_left
      (fun z => active i (mem_filter.mp h).1 ((fall i h).trans z.symm))
    have x := d.2.2.2.2 _ (fall i h) eq r hr le_rfl
    by_contra! neg
    exact zero_ne_one ((d.2.1 _ (show f i-r*m<0 by omega)).symm.trans x)
  have ends := packed hu top scale S f (r*m) later (by
    intro i hi j hj lt
    exact (spacing d) ((fall i hi).trans (fall j hj).symm)
      (active i (mem_filter.mp hi).1) (active j (mem_filter.mp hj).1) rfl rfl lt)
  have both := add_le_add rise ends
  unfold S at both
  rw [sum_filter_add_sum_filter_not,zpow_zero,scale] at both
  refine both.trans ?_
  norm_num

theorem eval_cost (hr : 0 < r) (n : ℤ) {u : ℝ} (hu : 0 < u) (top : u ≤ 1) (scale : u^(r*m)=(9/10:ℝ))
    (P : (LaurentPolynomial ℂ)) (hp : ∀ i : ℤ, P.coeff i =
        ((u^(n+i*m):ℝ):ℂ) * ((c (n+i*m)-c (n+i*m-m):ℝ):ℂ))
    (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) : ‖eval₂ (RingHom.id ℂ) z P‖ ≤ (38:ℝ)/2 := by
  have act (i : ℤ) (hi : i ∈ P.coeff.support) : c (n+i*m) ≠ c (n+i*m-m) := by
    intro e
    apply Finsupp.mem_support_iff.mp hi
    rw [hp,e,sub_self,Complex.ofReal_zero,mul_zero]
  rw [expand]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans ((cost d) hr n hu top scale _ act))
  intro i _
  rw [norm_mul,norm_zpow,hz,one_zpow,mul_one,hp,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^(n+i*m))]
  apply mul_le_of_le_one_right (by positivity)
  rcases d.2.2.1 (n+i*m) with h|h <;> rcases d.2.2.1 (n+i*m-m) with g|g <;> norm_num [h,g]

end DeepStrip

/- A filter supported at the five shifts 0, r-1, r, r+1 and 2r. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem peak {A w : ℂ} {m p : ℤ} (hm : 0 < m) (D : ℤ → ℂ)
    (per : ∀ n, ‖D (n+m)‖ = ‖D n‖)
    (eq : ∀ n, ‖A * D n - w * D (n-p)‖ ≤ (38:ℝ)) (n : ℤ) :
    |‖A‖-‖w‖| * ‖D n‖ ≤ (38:ℝ) := by
  obtain ⟨i,top⟩ := ThreeUnits.periodic_max hm (fun n => ‖D n‖) per
  refine (mul_le_mul_of_nonneg_left (top n) (abs_nonneg _)).trans ?_
  have diff (j : ℤ) : |‖A‖*‖D j‖ - ‖w‖*‖D (j-p)‖| ≤ (38:ℝ) := by
    rw [← norm_mul,← norm_mul]
    exact (abs_norm_sub_norm_le _ _).trans (eq j)
  rcases le_total ‖w‖ ‖A‖ with ge|le
  · rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    linarith only [(le_abs_self _).trans (diff i),
      mul_le_mul_of_nonneg_left (top (i-p)) (norm_nonneg w)]
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]
    have v := (neg_le_abs _).trans (diff (i+p))
    rw [add_sub_cancel_right] at v
    linarith only [v,mul_le_mul_of_nonneg_left (top (i+p)) (norm_nonneg A)]

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((9/10:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((9/10:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem value (z : ℂˣ) (hz : ‖(z:ℂ)‖ = 1) :
    let E := eval₂ (RingHom.id ℂ) z
    ‖E K‖ = (9/10:ℝ) * |‖E (1-Z)‖^2-(x*‖E (1-Y)‖)^2| := by
  let E := eval₂ (RingHom.id ℂ) z
  have hZ : ‖E Z‖ = (9/10:ℝ) := by
    unfold E
    rw [zEq,map_mul,evC,evT,norm_mul,norm_zpow,hz,one_zpow,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<9/10)]
  have hW : E (1-W) = conj (E (1-Y)) := by
    unfold E
    rw [wEq,yEq,map_sub,map_sub,map_one,map_mul,map_mul,evC,evT,evT,map_sub,map_one,
        map_mul,Complex.conj_ofReal,conjpow _ hz]
  have hA : E (C (((9/10:ℝ):ℂ)^2)-Z) = -E Z * conj (E (1-Z)) := by
    have v : E Z * conj (E Z) = (((9/10:ℝ):ℂ)^2) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hZ,Complex.ofReal_pow]
    have eq : E (C (((9/10:ℝ):ℂ)^2)) = (((9/10:ℝ):ℂ)^2) := evC _ _
    rw [map_sub,eq,map_sub,map_one,map_sub,map_one,← v]
    ring
  have h : E K = -E Z * ((‖E (1-Z)‖^2 - (x*‖E (1-Y)‖)^2:ℝ):ℂ) := by
    rw [kEq,map_add,map_mul,hA,map_mul,hW,map_mul,map_mul,
      show E (C ((x:ℂ)^2))=(x:ℂ)^2 from evC _ _,
      mul_pow,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow x,
      ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj,← Complex.mul_conj]
    ring
  change ‖E K‖ = _
  rw [h,norm_mul,norm_neg,hZ,Complex.norm_real,Real.norm_eq_abs]

end DeepStrip

/- Energy bound obtained at a maximizing column or its immediate successor. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((9/10:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((9/10:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem bound {m p : ℤ} (hm : 0 < m) (a : ℂ) (ha : ‖a‖ = x)
    (hp : 0 < ρ) (ht : ρ ≤ 1) (D : ℤ → LaurentPolynomial ℂ)
    (period : ∀ n, D (n+m) = T (-1)*D n)
    (jump : ∀ n (z : ℂˣ), ‖(z:ℂ)‖ = 1 →
      ‖eval₂ (RingHom.id ℂ) z ((1-Z)*D n-C a*((1-Y)*D (n-p)))‖ ≤ (38:ℝ))
    (n : ℤ) (I : Finset ℤ) :
    (∑ i ∈ I, ‖(K*D n).coeff i‖^2) ≤ ((9/10)*(38)*(19/10+2*x))^2 := by
  have hx := (norm_nonneg _).trans_eq ha
  let P := K*D n
  have z0 : (∑ i ∈ I, ‖P.coeff i‖^2) = ∑ i ∈ I ∩ P.coeff.support, ‖P.coeff i‖^2 := by
    symm
    apply sum_subset inter_subset_left
    intro i hi hn
    have out : i ∉ P.coeff.support := fun he => hn (mem_inter.mpr ⟨hi,he⟩)
    simp [Finsupp.notMem_support_iff.mp out]
  change ∑ i ∈ I, ‖P.coeff i‖^2 ≤ _
  rw [z0]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun i _ _ => sq_nonneg ‖P.coeff i‖)).trans (energy P _ ?_)
  intro z hz
  let E := eval₂ (RingHom.id ℂ) z
  have h := peak (p:=p) (A:=E (1-Z)) (w:=a*E (1-Y)) hm (fun j => E (D j)) (by
    intro j
    unfold E
    rw [period,map_mul,evT,norm_mul,norm_zpow,hz,one_zpow,one_mul]) (by
    intro j
    have e := jump j z hz
    rw [map_sub,map_mul,map_mul,evC,map_mul] at e
    rw [mul_assoc]
    exact e) n
  rw [norm_mul a,ha] at h
  have hz1 : ‖E (1-Z)‖ ≤ 19/10 := by
    rw [map_sub,map_one]
    apply (norm_sub_le _ _).trans
    unfold E
    rw [zEq,map_mul,evT,evC,norm_mul,norm_zpow,hz]
    norm_num
  have hz2 : ‖E (1-Y)‖ ≤ 2 := by
    rw [map_sub,map_one]
    apply (norm_sub_le _ _).trans
    unfold E
    rw [yEq,map_mul,evT,evC,norm_mul,norm_zpow,hz,one_zpow,norm_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hp,mul_one]
    linarith only [ht]
  have l := mul_le_mul_of_nonneg_left hz2 hx
  have e := value zEq yEq wEq kEq z hz
  change ‖E K‖ = _ at e
  change ‖E (K*D n)‖ ≤ _
  rw [map_mul,norm_mul,e,sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖E (1-Z)‖+x*‖E (1-Y)‖ by positivity)]
  have g : ‖E (1-Z)‖+x*‖E (1-Y)‖ ≤ 19/10+2*x := by linarith only [hz1,l]
  have t := mul_le_mul h g (by positivity) (by norm_num)
  linarith only [t]
end DeepStrip

/- Form the weighted horizontal differences as finite Laurent polynomials. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem shift {m : ℤ} {u : ℝ} (hu : 0 < u)
    {b : ℤ → ℂ} {B : ℤ → LaurentPolynomial ℂ}
    (bc : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m))
    (r n i : ℤ) :
    ((1-C ((u^(r*m):ℝ):ℂ)*T r)*B n).coeff i =
    ((u^(n+i*m):ℝ):ℂ)*(b (n+i*m)-b (n+i*m-r*m)) := by
  rw [sub_mul,one_mul,mul_assoc,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    coeff_scalar,coeff_shift,bc,bc,show n+(i-r)*m=n+i*m-r*m by ring,mul_sub,
    ← mul_assoc,← Complex.ofReal_mul,← zpow_add₀ hu.ne',add_sub_cancel]

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((9/10:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((9/10:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem column {m p : ℤ} {u : ℝ} {w : ℂ} {b : ℤ → ℂ} {c : ℤ → ℝ}
    (pp : 0 < p) (hr : 0 < r) (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < r → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ r → c (n-i*m) = 1)))
    (hu : 0 < u) (top : u ≤ 1) (scale : u^(r*m) = 9/10)
    (yy : ρ=u^m) (xx : x=u^p*‖w‖)
    (eq : ∀ i, b i - b (i-r*m) - w*(b (i-p)-b (i-p-m)) = ((c i - c (i-m):ℝ):ℂ))
    {B : ℤ → LaurentPolynomial ℂ}
    (bc : ∀ n i, (B n).coeff i = ((u^(n+i*m):ℝ):ℂ)*b (n+i*m))
    (n : ℤ) (I : Finset ℤ) :
    let D := B n-C ((u^p:ℝ):ℂ)*B (n-p)
    (∑ i ∈ I, ‖(K*D).coeff i‖^2) ≤ ((9/10)*(38)*(19/10+2*x))^2 := by
  let q := ((u^p:ℝ):ℂ)
  let D (j : ℤ) := B j-C q*B (j-p)
  let V (j : ℤ) := (1-Z)*B j-C (q*w)*((1-Y)*B (j-p))
  have hz : ‖q‖ = u^p := by
    unfold q
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < u^p)]
  have one (j : ℤ) (z : ℂˣ) (h : ‖(z:ℂ)‖=1) : ‖eval₂ (RingHom.id ℂ) z (V j)‖ ≤ (38:ℝ)/2 := by
    apply eval_cost d hr j hu top scale _ _ z h
    intro i
    have hZ := shift hu bc r j i
    have hY := shift hu bc 1 (j-p) i
    rw [scale,← zEq] at hZ
    rw [one_mul,← yy,← yEq,show j-p+i*m=j+i*m-p by omega] at hY
    unfold V
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,hZ,hY,← eq]
    have e : q * ((u^(j+i*m-p):ℝ):ℂ) = ((u^(j+i*m):ℝ):ℂ) := by
      unfold q
      rw [← Complex.ofReal_mul,← zpow_add₀ hu.ne',show p+(j+i*m-p)=j+i*m by omega]
    rw [show q*w*(((u^(j+i*m-p):ℝ):ℂ)*(b (j+i*m-p)-b (j+i*m-p-m)))=
      (q*((u^(j+i*m-p):ℝ):ℂ))*(w*(b (j+i*m-p)-b (j+i*m-p-m))) by ring,e]
    ring
  refine bound zEq yEq wEq kEq (p:=p) d.1 (q*w) (by rw [norm_mul,hz,xx]) (by rw [yy]; positivity)
    (by rw [yy];simpa using ThreeUnits.decreasing hu top d.1.le)
    D (ThreeUnits.Cols.shift (b:=fun i => b i-b (i-p)) (u:=u) (ThreeUnits.Cols.horizontal bc hu p)) ?_ n I
  intro j z h
  rw [show (1-Z)*D j - C (q*w)*((1-Y)*D (j-p)) = V j-C q*V (j-p) by unfold D V;ring,
    map_sub,map_mul (eval₂ (RingHom.id ℂ) z) (C q),evC]
  have q1 : ‖q‖ ≤ 1 := by rw [hz];simpa using ThreeUnits.decreasing hu top pp.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (one j z h) ((mul_le_of_le_one_left (norm_nonneg _) q1).trans
      (one (j-p) z h))).trans (add_halves (38:ℝ)).le

end DeepStrip

/- A bound for row 12 with two nonzero lower-layer errors. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {Z Y W K : LaurentPolynomial ℂ} {r : ℤ} {ρ x : ℝ}
    (zEq : Z = C (((9/10:ℝ):ℂ))*T r)
    (yEq : Y = C (ρ:ℂ)*T 1)
    (wEq : W = C (ρ:ℂ)*T (-1))
    (kEq : K = (1-Z)*(C (((9/10:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W))
include zEq yEq wEq kEq

theorem read (P : LaurentPolynomial ℂ)
    (c : P.coeff (13-r) = 0) (d : P.coeff (12-r-r) = 0) :
    (K*P).coeff 12 = (((9/10:ℝ):ℂ)^2)*P.coeff 12 +
      ((9/10:ℝ):ℂ)*((x^2*(1+ρ^2)-(1+(9/10)^2):ℝ):ℂ)*P.coeff (12-r) -
      ((9/10:ℝ):ℂ)*(ρ:ℂ)*(x:ℂ)^2*P.coeff (11-r) := by
  rw [kEq,add_mul,mul_assoc,mul_assoc (C _ * Z * _),mul_assoc (C _ * Z),
      mul_assoc (C ((x:ℂ)^2))]
  simp only [zEq,yEq,wEq,sub_mul,one_mul,mul_assoc,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_scalar,coeff_shift,
    sub_neg_eq_add,show (12:ℤ)-r+1=13-r by omega,
    show (12:ℤ)-r-1=11-r by omega,show (11:ℤ)-r+1=12-r by omega,c,d]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem collision (P : LaurentPolynomial ℂ)
    {R : ℝ} (big : 1 ≤ R) (xp : 0 ≤ x) (le : x ≤ R) (hp : 0 < ρ) (ht : ρ ≤ 1)
    (a : 184*R^15 ≤ ‖P.coeff 12‖)
    (b : ‖P.coeff (12-r)‖ ≤ R^12)
    (e : ‖P.coeff (11-r)‖ ≤ 15*R^12)
    (c : P.coeff (13-r) = 0) (d : P.coeff (12-r-r) = 0)
    (cap : ‖(K*P).coeff 12‖^2 ≤ ((9/10:ℝ)*38*(19/10+2*x))^2) : False := by
  have rp : 0 < R := zero_lt_one.trans_le big
  let h : ℝ := x^2*(1+ρ^2)-(1+(9/10)^2)
  let U : ℂ := (((9/10:ℝ):ℂ)^2)*P.coeff 12
  let V : ℂ := ((9/10:ℝ):ℂ)*(h:ℂ)*P.coeff (12-r)
  let J : ℂ := ((9/10:ℝ):ℂ)*(ρ:ℂ)*(x:ℂ)^2*P.coeff (11-r)
  have lt : R ≤ R^15 := by simpa using pow_le_pow_right₀ big (show 1 ≤ 15 by decide)
  have rt : R^14 ≤ R^15 := pow_le_pow_right₀ big (by decide)
  have rs : 1 ≤ R^2 := one_le_pow₀ big
  have xs := pow_le_pow_left₀ xp le 2
  have hs : |h| ≤ 2*R^2 := by
    have y : ρ^2 ≤ 1 := pow_le_one₀ hp.le ht
    have z := mul_le_mul xs (add_le_add_right y (1:ℝ)) (by positivity) (sq_nonneg R)
    unfold h
    apply abs_le.mpr
    constructor
    · linarith only [rs,show 0 ≤ x^2*(1+ρ^2) by positivity]
    · linarith only [z]
  have na : ‖((9/10:ℝ):ℂ)‖=9/10 := by norm_num
  have lower : (9/10:ℝ)^2*184*R^15 ≤ ‖U‖ := by
    unfold U
    rw [norm_mul,norm_pow,na,mul_assoc]
    exact mul_le_mul_of_nonneg_left a (by norm_num)
  have v : ‖V‖ ≤ (9/10:ℝ)*2*R^14 := by
    unfold V
    rw [norm_mul,norm_mul,na,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ 9/10*(2*R^2)*R^12 := by gcongr
      _ = _ := by ring
  have y : ‖J‖ ≤ (9/10:ℝ)*15*R^14 := by
    unfold J
    rw [norm_mul,norm_mul,norm_mul,na,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg xp]
    calc
      _ ≤ 9/10*1*R^2*(15*R^12) := by gcongr
      _ = _ := by ring
  have upper := le_of_sq_le_sq cap (by positivity)
  rw [read zEq yEq wEq kEq P c d] at upper
  change ‖U+V-J‖ ≤ _ at upper
  have u : ‖U‖ ≤ ‖U+V-J‖+‖J‖+‖V‖ := by
    have s := norm_sub_le (U+V-J+J) V
    have g := norm_add_le (U+V-J) J
    rw [show U+V-J+J-V=U by ring] at s
    linarith only [s,g]
  linarith only [u,upper,lower,v,y,rt,lt,big,le]

end DeepStrip

/- Choose the absolute radius and pass to the weighted coefficients. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem radius {m p r : ℤ} (hm : 0 < m) (hr : 21 ≤ r) (far : 2*p ≤ r*m) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u^(r*m)=9/10 ∧ 497/500 ≤ u^m ∧ 237/250 ≤ u^p := by
  have hp : 0 < r*m := mul_pos (by omega) hm
  have rad (n : ℤ) (gt : 0 < n) : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ u^n=9/10 := by
    lift n to ℕ using gt.le
    have h : n ≠ 0 := by omega
    have pos : (0:ℝ)<9/10 := by norm_num
    exact ⟨(9/10:ℝ) ^ (n:ℝ)⁻¹, by positivity,
      Real.rpow_le_one pos.le (by norm_num) (by positivity),
      (zpow_natCast _ n).trans (Real.rpow_inv_natCast_pow pos.le h)⟩
  obtain ⟨u,hu,ht,a⟩ := rad _ hp
  refine ⟨u,hu,ht,a,?_,?_⟩
  · have s := ThreeUnits.decreasing hu ht (mul_le_mul_of_nonneg_right hr hm.le)
    rw [a,mul_comm 21 m,zpow_mul,zpow_ofNat] at s
    exact le_of_not_gt (fun h => (show (497/500:ℝ)^21 < 9/10 by norm_num).not_ge
      (s.trans (pow_le_pow_left₀ (by positivity) h.le _)))
  · have s := ThreeUnits.decreasing hu ht far
    rw [a,mul_comm 2 p,zpow_mul,zpow_ofNat] at s
    exact le_of_not_gt (fun h => (show (237/250:ℝ)^2 < 9/10 by norm_num).not_ge
      (s.trans (pow_le_pow_left₀ (by positivity) h.le _)))

theorem obstruction {m p r : ℤ} {z : ℂ} {b : ℤ → ℂ} {c : ℤ → ℝ}
    (pp : 0 < p) (hr : 21 ≤ r) (far : 2*p ≤ r*m) (d : (
    (0 < m) ∧
    (∀ n < 0, c n = 0) ∧
    (∀ n, c n = 0 ∨ c n = 1) ∧
    (∀ n, c n = 1 → c (n-m) = 0 → ∀ i : ℤ, 0 ≤ i → i < r → c (n+i*m) = 1) ∧
    (∀ n, c n = 0 → c (n-m) = 1 → ∀ i : ℤ, 0 < i → i ≤ r → c (n-i*m) = 1)))
    (big : 1 ≤ ‖z‖) (neg : ∀ i < 0, b i = 0) (fin : ∃ M : ℤ, ∀ i > M, b i = 0)
    (eq : ∀ i, b i - b (i-r*m) - (-z)*(b (i-p)-b (i-p-m)) = ((c i - c (i-m):ℝ):ℂ))
    (rows : let b := fun j i : ℤ => b (j*p+i*m)
      (443:ℝ)*‖z‖^15 ≤ ‖b 15 12-b 14 12‖ ∧
      ‖b 15 (12-r)-b 14 (12-r)‖ ≤ ‖z‖^12 ∧
      ‖b 15 (11-r)-b 14 (11-r)‖ ≤ 15*‖z‖^12 ∧
      b 15 (13-r)-b 14 (13-r) = 0 ∧
      b 15 (12-r-r)-b 14 (12-r-r) = 0) :
    False := by
  obtain ⟨M,hM⟩ := fin
  obtain ⟨u,hu,top,scale,hy,hq⟩ := radius d.1 hr far
  obtain ⟨B,bc⟩ := ThreeUnits.columns d.1 u b neg M hM
  let ρ := u^m
  let x := u^p*‖-z‖
  let Z : LaurentPolynomial ℂ := C (((9/10:ℝ):ℂ))*T r
  let Y : LaurentPolynomial ℂ := C (ρ:ℂ)*T 1
  let W : LaurentPolynomial ℂ := C (ρ:ℂ)*T (-1)
  let K := (1-Z)*(C (((9/10:ℝ):ℂ)^2)-Z) + C ((x:ℂ)^2)*Z*(1-Y)*(1-W)
  let D := B (15*p) - C ((u^p:ℝ):ℂ)*B (15*p-p)
  have dc (i : ℤ) : D.coeff i = ((u^(15*p+i*m):ℝ):ℂ)*(b (15*p+i*m)-b (14*p+i*m)) := by
    have g := ThreeUnits.Cols.horizontal bc hu p (15*p) i
    dsimp only at g
    rw [show 15*p+i*m-p=14*p+i*m by omega] at g
    exact g
  have ht : ρ ≤ 1 := by unfold ρ;simpa using ThreeUnits.decreasing hu top d.1.le
  have hp : 0 < ρ := by unfold ρ;positivity
  have xp : 0 ≤ x := by unfold x;positivity
  have xz : x ≤ ‖z‖ := by
    unfold x
    rw [norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using ThreeUnits.decreasing hu top pp.le)
  have val := column (K:=K) (Z:=Z) (Y:=Y) (W:=W) (ρ:=ρ) (x:=x) rfl rfl rfl rfl pp
    (by omega) d hu top scale rfl rfl eq bc (15*p) {12}
  dsimp only at rows
  obtain ⟨a,b1,b2,e,g⟩ := rows
  refine collision (K:=K) (Z:=Z) (Y:=Y) (W:=W) (ρ:=ρ) (x:=x) rfl rfl rfl rfl
    D big xp xz hp ht ?_ ?_ ?_ (by rw [dc,e,mul_zero]) (by rw [dc,g,mul_zero])
    (by simpa only [sum_singleton] using val)
  · rw [dc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<u^(15*p+12*m)),
        zpow_add₀ hu.ne',mul_comm 15 p,zpow_mul,zpow_ofNat,mul_comm 12 m,zpow_mul,zpow_ofNat]
    calc
      _ ≤ ((237/250:ℝ)^15*(497/500)^12)*(443*‖z‖^15) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by gcongr; simpa only [mul_comm 15 p,mul_comm 12 m] using a
  · rw [dc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<u^(15*p+(12-r)*m))]
    by_cases h : 0 ≤ 15*p+(12-r)*m
    · exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using ThreeUnits.decreasing hu top h)).trans b1
    rw [neg _ (by omega),neg _ (by omega),sub_self,norm_zero,mul_zero]
    positivity
  · rw [dc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0<u^(15*p+(11-r)*m))]
    by_cases h : 0 ≤ 15*p+(11-r)*m
    · exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using ThreeUnits.decreasing hu top h)).trans b2
    rw [neg _ (by omega),neg _ (by omega),sub_self,norm_zero,mul_zero]
    positivity

end DeepStrip

/- Numerical consequences of the four binary parameters at a large embedding. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

theorem embedded {A E G U V z : ℂ} (big : 1 ≤ ‖z‖) (a : A=0 ∨ A=1)
    (g : G=0 ∨ G=1) (u : U=0 ∨ U=1) (v : V=0 ∨ V=1) (eq : E=U-V+z*(G-A)) :
    443*‖z‖^15 ≤ ‖z^12*(12*A-455*z^3)‖ ∧
    ‖z^12*A‖ ≤ ‖z‖^12 ∧ ‖z^11*(E-(1+11*z)*A)‖ ≤ 15*‖z‖^12 := by
  have ha : ‖A‖ ≤ 1 := by rcases a with h|h <;> simp [h]
  have he : ‖E‖ ≤ 2*‖z‖ := by
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h₁ : ‖U-V‖ ≤ 1 := by rcases u with h|h <;> rcases v with k|k <;> simp [h,k]
    have h₂ : ‖G-A‖ ≤ 1 := by rcases g with h|h <;> rcases a with k|k <;> simp [h,k]
    linarith only [h₁,big,mul_le_of_le_one_right (norm_nonneg z) h₂]
  refine ⟨?_,?_,?_⟩
  · have small : ‖(12:ℂ)*A‖ ≤ 12 := by rw [norm_mul];norm_num;linarith
    have hn := norm_sub_norm_le (455*z^3) (12*A)
    rw [norm_sub_rev,norm_mul,norm_pow,show ‖(455:ℂ)‖=455 by norm_num] at hn
    have hb : 443*‖z‖^3 ≤ ‖12*A-455*z^3‖ := by
      linarith only [hn,small,one_le_pow₀ (n:=3) big]
    rw [norm_mul,norm_pow,show 443*‖z‖^15=‖z‖^12*(443*‖z‖^3) by ring]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) ha
  · have h : ‖1+11*z‖ ≤ 12*‖z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_mul,show ‖(11:ℂ)‖=11 by norm_num]
      linarith only [big]
    rw [norm_mul,norm_pow,show 15*‖z‖^12=‖z‖^11*(15*‖z‖) by ring]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    rw [norm_mul]
    linarith only [big,he,(mul_le_of_le_one_right (norm_nonneg (1+11*z)) ha).trans h]

end DeepStrip

/- Transfer the five exceptional coefficients to the chosen embedding. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {b c : ℕ → ℤ → ℝ} {s : ℕ → ℤ} {r : ℕ} {t : ℝ}
    (d : 21 ≤ r ∧ 3*t ≤ 1 ∧ (s 0=0) ∧ (b 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → b j i=0) ∧
    (∀ j, 1-t ≤ b j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b j n) ∧ (∀ n, b j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, b j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ b (j+1) n) ∧ (∀ n, b (j+1) n ≤ 1) ∧
      (∀ n, c (j+1) n = 0 ∨ c (j+1) n = 1) ∧
      (∀ n, c (j+1) n = (∑ i ∈ range r, b (j+1) (n-(i:ℤ))) + t*b j n)))
include d

theorem transfer {K : Type} [Field K] [Algebra ℚ K]
    (ne : ∀ k : ℕ, 3 ≤ k → (k:ℝ)*t ≠ 1)
    (f : K →+* ℝ) (σ : K →ₐ[ℚ] ℂ) (u : K) (y : ℕ → ℤ → K)
    (fu : f u=t) (fy : ∀ j i, f (y j i) = b j i) (big : 1 ≤ ‖σ u‖) :
    let z := σ u
    let B := fun j i => σ (y j i)
    (443:ℝ)*‖z‖^15 ≤ ‖B 15 12-B 14 12‖ ∧
    ‖B 15 (12-r)-B 14 (12-r)‖ ≤ ‖z‖^12 ∧
    ‖B 15 (11-r)-B 14 (11-r)‖ ≤ 15*‖z‖^12 ∧
    B 15 (13-r)-B 14 (13-r) = 0 ∧
    B 15 (12-r-r)-B 14 (12-r-r) = 0 := by
  obtain ⟨A,E,G,U,V,a,g,w,v,eq,h₁,h₂,h₃,h₄,h₅⟩ := Across.witness d ne
  let L (x : ℝ) : K := if x=0 then 0 else 1
  have lf (x : ℝ) (h : x=0 ∨ x=1) : f (L x)=x := by
    rcases h with h|h <;> simp [L,h]
  have ls (x : ℝ) : σ (L x)=0 ∨ σ (L x)=1 := by
    unfold L
    split <;> simp
  let e := L U-L V+u*(L G-L A)
  have fe : f e=E := by
    simp only [e,map_add,map_sub,map_mul,lf _ a,lf _ g,lf _ w,lf _ v,fu,eq]
  have move (i : ℤ) (k : K) (h : b 15 i - b 14 i=f k) :
      σ (y 15 i)-σ (y 14 i)=σ k := by
    have h' : y 15 i-y 14 i=k := f.injective (by rw [map_sub,fy,fy,h])
    rw [← map_sub,h']
  have main := move 12 (u^12*(12*L A-455*u^3)) (by
    simpa only [map_mul,map_sub,map_pow,map_ofNat,fu,lf _ a] using h₁)
  have second := move (12-r) (u^12*L A) (by
    simpa only [map_mul,map_pow,fu,lf _ a] using h₂)
  have third := move (11-r) (u^11*(e-(1+11*u)*L A)) (by
    simpa only [map_mul,map_add,map_one,map_sub,map_pow,map_ofNat,fu,lf _ a,fe] using h₃)
  simp only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat] at main second third
  dsimp only
  rw [main,second,third,move (13-r) 0 (by rw [h₄,map_zero]),
    move (12-r-r) 0 (by rw [h₅,map_zero]),map_zero]
  obtain ⟨v₁,v₂,v₃⟩ := embedded (E:=σ e) big (ls A) (ls G) (ls U) (ls V)
    (by simp only [e,map_add,map_sub,map_mul])
  exact ⟨v₁,v₂,v₃,rfl,rfl⟩

end DeepStrip

/- Construct the relative columns even when the exponents have several representations. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open WideStrip

theorem reflect_span {r : ℕ} (hr : 0 < r) (m : ℤ) (a : ℤ → ℝ) :
    (∑ i ∈ range r, a (((r:ℤ)-1)*m-(i:ℤ)*m)) = ∑ i ∈ range r, a ((i:ℤ)*m) := by
  rw [← sum_range_reflect (fun i : ℕ => a ((i:ℤ)*m))]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ r-1),Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_mul ((r:ℤ)-1)]

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem ahead (n : ℤ) : (∑ i ∈ range r, b (n+(i:ℤ)*m)) ≤ 1 := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  let k := n+((r:ℤ)-1)*m
  have h := row k
  have v : c k ≤ 1 := by rcases bit k with e|e <;> linarith only [e]
  rw [← reflect_span hr m (fun i => b (n+i))]
  simp only [← add_sub_assoc]
  exact (le_add_of_nonneg_right (mul_nonneg lo.le (nn (k-p)))).trans (h.ge.trans v)

theorem next_row (n : ℤ) (h : 0 < b n) :
    ∃ i : ℤ, 0 ≤ i ∧ 0 < b (n+p-i*m) := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have v := lower d (n+p) 0 hr
  simp only [Nat.cast_zero,zero_mul,sub_zero,add_sub_cancel_right] at v
  have q := (bit (n+p)).resolve_left (by
    intro e
    linarith only [v,nn (n+p),mul_pos lo h,e])
  obtain ⟨i,ip,_,hi⟩ := cover d _ q
  exact ⟨i,ip,hi⟩

theorem bottoms (j : ℕ) :
    ∃ s : ℤ, 0 < b ((j:ℤ)*p+s*m) ∧ ∀ i : ℤ, 0 < b ((j:ℤ)*p+i*m) → s ≤ i := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  apply Int.exists_least_of_bdd
  · refine ⟨-((j:ℤ)*p),?_⟩
    intro i h
    by_contra! bad
    have hn : i < 0 := by
      have hn : 0 ≤ (j:ℤ)*p := by positivity
      omega
    have f := mul_le_mul_of_nonpos_left (by omega : (1:ℤ) ≤ m) hn.le
    exact h.ne' (neg _ (by linarith))
  · induction j with
    | zero => exact ⟨0,by simp [init]⟩
    | succ j ih =>
      obtain ⟨k,h⟩ := ih
      obtain ⟨i,_,hi⟩ := next_row d _ h
      refine ⟨k-i,?_⟩
      convert hi using 2
      push_cast
      ring

end DeepStrip

/- Height and positivity at the first occupied row. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open WideStrip
variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem lattice (len : 21 ≤ r) (far : 2*p ≤ ((r:ℤ)-1)*m) :
    let B := fun (j : ℕ) (i : ℤ) => b ((j:ℤ)*p+i*m)
    let C' := fun (j : ℕ) (i : ℤ) => c ((j:ℤ)*p+i*m)
    ∃ s : ℕ → ℤ, 21 ≤ r ∧ (s 0=0) ∧ (B 0 0=1) ∧
    (∀ j, (2:ℤ)*(-s j) ≤ (j:ℤ)*((r:ℤ)-1)) ∧
    (∀ j, s (j+1) ≤ s j) ∧
    (∀ j i, i < s j → B j i=0) ∧
    (∀ j, 1-t ≤ B j (s j)) ∧
    (∀ j, (0 < r) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ B j n) ∧ (∀ n, B j n ≤ 1) ∧
      (∀ n, (∑ i ∈ range r, B j (n+(i:ℤ))) ≤ 1) ∧
      (∀ n, 0 ≤ B (j+1) n) ∧ (∀ n, B (j+1) n ≤ 1) ∧
      (∀ n, C' (j+1) n = 0 ∨ C' (j+1) n = 1) ∧
      (∀ n, C' (j+1) n = (∑ i ∈ range r, B (j+1) (n-(i:ℤ))) + t*B j n)) := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  let B := fun (j : ℕ) (i : ℤ) => b ((j:ℤ)*p+i*m)
  let C' := fun (j : ℕ) (i : ℤ) => c ((j:ℤ)*p+i*m)
  choose s pos least using bottoms d
  have start : B 0 0=1 := by simp [B,init]
  have index (j : ℕ) : 0 ≤ (j:ℤ)*p+s j*m := by
    by_contra! bad
    exact (pos j).ne' (neg _ bad)
  have s0 : s 0=0 := by
    have z := index 0
    simp only [Nat.cast_zero,zero_mul,zero_add] at z
    exact le_antisymm (least 0 0 (show 0 < B 0 0 by rw [start];norm_num))
      (le_of_mul_le_mul_right (by rwa [zero_mul]) mp)
  have z (j : ℕ) (i : ℤ) (lt : i < s j) : B j i=0 := by
    exact le_antisymm (not_lt.mp (fun a => lt.not_ge (least j i a))) (nn _)
  have recu (j : ℕ) (n : ℤ) :
      C' (j+1) n = (∑ i ∈ range r, B (j+1) (n-(i:ℤ))) + t*B j n := by
    unfold B C'
    rw [row]
    simp only [sub_mul,← add_sub_assoc]
    rw [show (↑(j+1:ℕ):ℤ)*p+n*m-p = (j:ℤ)*p+n*m by push_cast;ring]
  refine ⟨s,len,s0,start,?_,?_,z,?_,?_⟩
  · intro j
    apply le_of_mul_le_mul_right _ mp
    linarith only [index j,mul_le_mul_of_nonneg_left far (Int.natCast_nonneg j)]
  · intro j
    obtain ⟨i,ip,h⟩ := next_row d _ (pos j)
    refine (least (j+1) (s j-i) ?_).trans (by omega)
    convert h using 2
    push_cast
    ring
  · intro j
    cases j with
    | zero => change 1-t ≤ B 0 (s 0);rw [s0,start];linarith only [lo]
    | succ j =>
      let n := s (j+1)
      have c1 : C' (j+1) n = 1 := by
        simpa only [zero_mul,add_zero] using WideStrip.on d (pos (j+1)) 0 le_rfl (by omega)
      rw [recu,sum_eq_single 0] at c1
      · rw [Nat.cast_zero,sub_zero] at c1
        change 1-t ≤ B (j+1) n
        have cap' : B j n ≤ 1 := cap d _
        linarith only [c1,mul_le_of_le_one_right lo.le cap']
      · intro i _ ne
        exact z (j+1) _ (by unfold n;omega)
      · exact fun h => (h (mem_range.mpr hr)).elim
  · intro j
    refine ⟨hr,lo,hi,fun _ => nn _,fun _ => cap d _,?_,fun _ => nn _,fun _ => cap d _,
      fun _ => bit _,recu j⟩
    intro n
    simp only [add_mul,← add_assoc]
    exact ahead d _

end DeepStrip

/- A progression covering the lower half of the possible positions. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

open WideStrip
open scoped IntermediateField NumberField
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1018-L1034 (via LTS Wiki)
private theorem irr_of_integral {t : ℝ} (pos : 0 < t) (small : t < 1)
    (integ : IsIntegral ℤ t) : Irrational t := by
  rintro ⟨q,hq⟩
  let emb : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have z : IsIntegral ℤ (emb q) := by
    change IsIntegral ℤ (q:ℝ)
    rwa [hq]
  have iq := (isIntegral_algHom_iff emb (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp z
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change (i:ℚ) = q at hi
  have e : (i:ℝ) = t := by rw [← hq, ← hi];simp
  rw [← e] at pos small
  have x : 0 < i := by exact_mod_cast pos
  have y : i < 1 := by exact_mod_cast small
  omega

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem half (len : 21 ≤ r) (far : 2*p ≤ ((r:ℤ)-1)*m) (int : IsIntegral ℤ t)
    (finite : ∃ M : ℤ, ∀ i > M, b i=0) : False := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  have ne (k : ℕ) (ge : 3 ≤ k) : (k:ℝ)*t ≠ 1 := by
    intro e
    apply (irr_of_integral lo hi int).ne_rat (1/(k:ℚ))
    push_cast
    exact (eq_div_iff (by positivity : (k:ℝ) ≠ 0)).mpr ((mul_comm _ _).trans e)
  let K := ℚ⟮t⟯
  let u : K := IntermediateField.AdjoinSimple.gen ℚ t
  let f := algebraMap K ℝ
  have ht : f u = t := rfl
  let x : ℤ → K := fun n => ⟨b n,lift_values d K u.property n⟩
  have realx (n : ℤ) : f (x n) = b n := rfl
  obtain ⟨σ,large⟩ := choose_embedding d int
  let B (n : ℤ) := σ (x n)
  have zero (n : ℤ) (e : b n=0) : B n=0 := by
    have z : x n=0 := f.injective (by rw [realx,e,map_zero])
    unfold B;rw [z,map_zero]
  obtain ⟨M,last⟩ := finite
  refine DeepStrip.obstruction (z:=σ u) (b:=B) pp (by omega) (by rw [sub_mul,one_mul] at far;omega)
    (runs d) large.le (fun i h => zero i (neg i h)) ⟨M,fun i h => zero i (last i h)⟩ ?_ ?_
  · intro i
    let y (n : ℤ) : K := if c n=0 then 0 else 1
    have fy (n : ℤ) : f (y n) = c n := by
      unfold y
      rcases bit n with z|z <;> simp [z]
    have sy (n : ℤ) : σ (y n) = (c n:ℂ) := by
      unfold y
      rcases bit n with z|z <;> simp [z]
    have a : x i-x (i-r*m)+u*(x (i-p)-x (i-p-m))=y i-y (i-m) := by
      apply f.injective
      simp only [map_add,map_sub,map_mul,realx,ht,fy,show i-p-m=i-m-p by omega]
      linarith only [slide d i]
    unfold B
    simpa only [map_add,map_mul,map_sub,sy,neg_mul,sub_neg_eq_add,Complex.ofReal_sub] using congrArg σ a
  · obtain ⟨s,h⟩ := lattice d len far
    let B' := fun (j : ℕ) (i : ℤ) => b ((j:ℤ)*p+i*m)
    let C' := fun (j : ℕ) (i : ℤ) => c ((j:ℤ)*p+i*m)
    have raw := And.intro h.1 (And.intro (Across.third (b:=B') (c:=C') h) h.2)
    have hx := transfer (b:=B') (c:=C') raw ne f σ u (fun j i => x ((j:ℤ)*p+i*m)) ht (fun _ _ => rfl) large.le
    simpa only [Nat.cast_ofNat] using hx

end DeepStrip

/- Handle a fractional term at the top or beyond and reflect the upper half. -/
namespace DeepStrip
open Finset LaurentPolynomial StripEstimate
open scoped ComplexConjugate Pointwise

variable {b c : ℤ → ℝ} {m p : ℤ} {r : ℕ} {t : ℝ}
    (d : (0 < r) ∧ (0 < p) ∧ (0 < m) ∧ (0 < t) ∧ (t < 1) ∧
      (∀ n, 0 ≤ b n) ∧ (∀ n < 0, b n=0) ∧ (b 0=1) ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n = (∑ j ∈ range r, b (n-(j:ℤ)*m))+t*b (n-p)))
include d

theorem both (len : 21 ≤ r) (int : p < ((r:ℤ)-1)*m → IsIntegral ℤ t)
    (finite : ∃ M : ℤ, ∀ i > M, b i=0) : False := by
  have ⟨hr,pp,mp,lo,hi,nn,neg,init,bit,row⟩ := And.intro d.1 d.2
  let D := ((r:ℤ)-1)*m
  obtain ⟨N,fin⟩ := finite
  obtain ⟨M,hM,last⟩ := Int.exists_greatest_of_bdd (P:=fun i => 0 < b i)
    ⟨N,fun i h => le_of_not_gt (fun bad => h.ne' (fin i bad))⟩ ⟨0,by rw [init];norm_num⟩
  have out (i : ℤ) (h : M < i) : b i=0 :=
    le_antisymm (not_lt.mp (fun e => h.not_ge (last i e))) (nn i)
  have below : p < D := by
    rcases lt_trichotomy p D with h|h|h
    · exact h
    · have q := WideStrip.lower d p (r-1) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,show ((r:ℤ)-1)*m=p from h.symm,
          sub_self,init] at q
      rcases bit p with v|v <;> linarith only [v,q,lo]
    · have v := bit (M+p)
      rw [row,sum_eq_zero,zero_add,add_sub_cancel_right] at v
      · rcases v with e|e
        · exact ((mul_pos lo hM).ne' e).elim
        · linarith only [e,hi,mul_le_of_le_one_right lo.le (WideStrip.cap d M)]
      · intro j hj
        have := mem_range.mp hj
        have hle : (j:ℤ)*m ≤ D := mul_le_mul_of_nonneg_right (by omega) mp.le
        exact out _ (by omega)
  by_cases low : 2*p ≤ D
  · exact half d len low (int below) ⟨M,out⟩
  let B (n : ℤ) := b (M-n)
  let C' (n : ℤ) := c (M+D-n)
  have back (n : ℤ) :
      C' n = (∑ i ∈ range r, B (n-(i:ℤ)*m))+t*B (n-(D-p)) := by
    unfold B C'
    rw [row,show M+D-n-p = M-(n-(D-p)) by omega]
    congr 1
    refine Eq.trans ?_ ((reflect_span hr m (fun k => b (M-(n-k)))).trans rfl)
    refine sum_congr rfl ?_
    intro i _
    unfold D
    congr 1
    ring
  have first : B 0=1 := by
    have z (i : ℤ) (h : i < 0) : B i=0 := out _ (by omega)
    have bit' : C' 0=0 ∨ C' 0=1 := bit _
    rw [back,sum_eq_single 0] at bit'
    · simp only [Nat.cast_zero,zero_mul,sub_zero,z (0-(D-p)) (by omega),mul_zero,add_zero] at bit'
      exact bit'.resolve_left (by simpa only [B,sub_zero] using hM.ne')
    · intro i _ ne
      have h : 0 < (i:ℤ)*m := by positivity
      exact z _ (by omega)
    · exact fun h => (h (mem_range.mpr hr)).elim
  exact half (r:=r) (p:=D-p) (m:=m) (b:=B) (c:=C') (t:=t)
    ⟨hr,by omega,mp,lo,hi,fun _ => nn _,fun i h => out _ (by omega),first,fun _ => bit _,back⟩
    len (by change 2*(D-p) ≤ D;omega) (int below) ⟨M,fun i h => neg _ (by omega)⟩

end DeepStrip

/- Polynomial statement. There is no imposed bound on the degree or
number of terms of the second factor. -/
namespace DeepStrip
open Polynomial Finset

private theorem integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have liftsZ : P * Q ∈ lifts (algebraMap ℤ ℝ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases binary i with e|e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp liftsZ
  have rm : R.Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff.mpr (by rw [hR];exact hp.mul hq)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ rm hp _ n
  rw [hR]
  exact dvd_mul_right _ _

private theorem leading {r m p : ℕ} (hr : 21 ≤ r) (mp : 0 < m) (far : p < (r-1)*m)
    (t : ℝ) : ((∑ j ∈ range r, (X:ℝ[X])^(j*m))+C t*X^p).Monic := by
  let D := (r-1)*m
  have pd : p < D := far
  apply monic_of_natDegree_le_of_coeff_eq_one D
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [natDegree_X_pow]
      exact Nat.mul_le_mul_right _ (by have := mem_range.mp hi;omega)
    · exact (natDegree_C_mul_le _ _).trans (by simpa using pd.le)
  · have eq (i : ℕ) : D=i*m ↔ i=r-1 := by
      unfold D
      rw [Nat.mul_right_cancel_iff mp,eq_comm]
    simp only [coeff_add,finsetSum_coeff,coeff_X_pow,eq,Finset.sum_ite_eq',
      coeff_C_mul,if_neg pd.ne',mul_zero,add_zero]
    simp [show r-1<r by omega]

private theorem digits (Q : ℝ[X]) (r m p u : ℕ) (t : ℝ)
    (below : ∀ k < u, Q.coeff k = 0)
    (binary : ∀ k, (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 0 ∨
      (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 1) (n : ℤ) :
    let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff (u+i.toNat)
    let z := (∑ j ∈ range r, b (n - (j:ℤ)*m)) + t * b (n-p)
    z = 0 ∨ z = 1 := by
  let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff (u+i.toNat)
  change (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p) = 0 ∨
    (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p) = 1
  by_cases neg : n < 0
  · left
    have z (i : ℕ) : b (n-(i:ℤ)) = 0 := if_pos (by omega)
    simp only [← Nat.cast_mul,z,sum_const_zero,mul_zero,add_zero]
  have formula (i : ℕ) : (X^i*Q).coeff (u+n.toNat) = b (n-(i:ℤ)) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | apply below;omega | congr 1;omega
  have e := binary (u+n.toNat)
  rw [add_mul, Finset.sum_mul, mul_assoc, coeff_add, finsetSum_coeff,coeff_C_mul] at e
  simpa only [formula,Nat.cast_mul] using e

theorem no_long_progression {m p r : ℕ} (hr : 21 ≤ r) (mp : 0 < m)
    {t : ℝ} (lo : 0 < t) (hi : t < 1) (Q : ℝ[X]) (q : Q ≠ 0)
    (nn : ∀ n, 0 ≤ Q.coeff n)
    (binary : ∀ k, (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 0 ∨
      (((∑ j ∈ range r, X^(j*m))+C t*X^p)*Q).coeff k = 1) : False := by
  let P : ℝ[X] := (∑ j ∈ range r, X^(j*m))+C t*X^p
  have monic (far : p < (r-1)*m) : Q.Monic := by
    have hp : P.Monic := leading hr mp far t
    have z : (P*Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (mul_ne_zero hp.ne_zero q)
    have y : (P*Q).leadingCoeff = 1 := (binary (P*Q).natDegree).resolve_left z
    rw [leadingCoeff_mul,hp.leadingCoeff,one_mul] at y
    exact y
  have pp : 0 < p := by
    by_contra! e
    have hz : p=0 := by omega
    have pd : p < (r-1)*m := by rw [hz];exact Nat.mul_pos (by omega) mp
    have unit : Q.coeff Q.natDegree = 1 := (monic pd).leadingCoeff
    have pos (i : ℕ) (_ : i ∈ range r) : 0 ≤ ((X:ℝ[X])^(i*m)*Q).coeff Q.natDegree := by
      rw [coeff_X_pow_mul']
      split
      · exact nn _
      · exact le_rfl
    have a := single_le_sum pos (mem_range.mpr (show 0 < r by omega))
    simp only [zero_mul,pow_zero,one_mul,unit] at a
    have z := binary Q.natDegree
    rw [hz,pow_zero,mul_one,add_mul,Finset.sum_mul,coeff_add,finsetSum_coeff,coeff_C_mul,
      unit,mul_one] at z
    rcases z with h|h <;> linarith only [lo,h,a]
  have it (far : (p:ℤ) < ((r:ℤ)-1)*m) : IsIntegral ℤ t := by
    have pd : p < (r-1)*m := by
      rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ r)] at far
      exact_mod_cast far
    have hp : P.Monic := leading hr mp pd t
    have hq := monic pd
    have e := integral hp hq binary p
    have a : IsIntegral ℤ ((∑ j ∈ range r, (X:ℝ[X])^(j*m)).coeff p) := by
      rw [finsetSum_coeff]
      apply IsIntegral.sum
      intro i _
      rw [coeff_X_pow]
      split
      · exact isIntegral_one
      · exact isIntegral_zero
    unfold P at e
    rw [coeff_add,coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at e
    simpa using e.sub a
  have qn : Q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using q)
  let u := Q.support.min' qn
  have mem : u ∈ Q.support := min'_mem _ _
  have below (k) (ku : k < u) : Q.coeff k = 0 := by
    by_contra z
    exact (not_le_of_gt ku) (min'_le _ _ (Polynomial.mem_support_iff.mpr z))
  let b : ℤ → ℝ := fun n => if n < 0 then 0 else Q.coeff (u+n.toNat)
  let c (n : ℤ) := (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p)
  have nonneg : ∀ n, 0 ≤ b n := by
    intro n;unfold b;split
    · exact le_rfl
    · exact nn _
  have neg : ∀ n, n < 0 → b n = 0 := fun n i => if_pos i
  have bit (n) : c n = 0 ∨ c n = 1 := digits Q r m p u t below binary n
  have init : b 0 = 1 := by
    have e := bit 0
    have k (j : ℕ) (_ : j ∈ range (r-1)) : b (0-(↑(j+1:ℕ):ℤ)*m) = 0 :=
      neg _ (by have : (0:ℤ)<(↑(j+1:ℕ):ℤ)*m := by positivity
                omega)
    have sum := sum_range_succ' (fun i : ℕ => b (0-(i:ℤ)*m)) (r-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r),sum_eq_zero k] at sum
    unfold c at e
    simp only [sum,neg (0-p) (by omega),Nat.cast_zero,zero_mul,sub_zero,mul_zero,zero_add,add_zero] at e
    exact e.resolve_left (by simpa [b] using Polynomial.mem_support_iff.mp mem)
  have finite : ∃ M : ℤ, ∀ n, M < n → b n = 0 := by
    refine ⟨Q.natDegree, ?_⟩
    intro i hi'
    have h0 : ¬ i < 0 := by omega
    simp only [b,h0,if_false]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  exact both (b:=b) (c:=c) (m:=m) (p:=p)
    ⟨by omega,by omega,by omega,lo,hi,nonneg,neg,init,bit,fun _ => rfl⟩ hr it finite
end DeepStrip

/- Weighted diameter of a finite sequence, with an extra zero placed at the preferred end. -/
namespace WeightedDigits
open Finset


variable {b : ℤ → ℂ} {T : Finset ℤ} {z : ℤ} {x : ℝ} {l : ℤ → ℤ}
    (hx : 0 < x) (zt : z ∈ T) (bz : b z=0)
    (nz : b 0≠0) (stay : ∀ n, b n ≠ 0 → n ∈ T ∧ l z ≤ l n ∧ x^n ≤ x^z)
include hx zt bz nz stay

theorem diameter :
    ∃ i ∈ T, ∃ j ∈ T, let M := min (x^i) (x^j)*‖b i-b j‖
      0 < M ∧
      (∀ v w : ℤ, min (x^v) (x^w)*‖b v-b w‖ ≤ M) ∧
      (∀ v w : ℤ, max (l v) (l w) < max (l i) (l j) →
        min (x^v) (x^w)*‖b v-b w‖ < M) := by
  classical
  let D (a : ℤ × ℤ) := min (x^a.1) (x^a.2)*‖b a.1-b a.2‖
  let H (a : ℤ × ℤ) := max (l a.1) (l a.2)
  let S := T ×ˢ T
  have zero : (0,z) ∈ S := mem_product.mpr ⟨(stay 0 nz).1,zt⟩
  obtain ⟨a,am,ha⟩ := exists_max_image S D ⟨_,zero⟩
  have h0 : 0 < D (0,z) := by
    simp only [D,bz,sub_zero]
    exact mul_pos (lt_min (by positivity) (by positivity)) (norm_pos_iff.mpr nz)
  have ma : a ∈ S.filter (fun k => D k=D a) := mem_filter.mpr ⟨am,rfl⟩
  obtain ⟨⟨i,j⟩,mem,least⟩ := exists_min_image _ H ⟨_,ma⟩
  obtain ⟨ij,eq⟩ := mem_filter.mp mem
  have pos := h0.trans_le (ha _ zero)
  have lt (p : ℤ × ℤ) (pm : p ∈ S) (less : H p < H (i,j)) : D p < D a :=
    lt_of_le_of_ne (ha p pm) (fun e => less.not_ge (least p (mem_filter.mpr ⟨pm,e⟩)))
  have reduce (v w : ℤ) (h : b v ≠ 0) : ∃ p ∈ S, H p ≤ H (v,w) ∧ D (v,w) ≤ D p := by
    have ⟨vt,vh,vx⟩ := stay v h
    by_cases e : b w=0
    · refine ⟨(v,z),mem_product.mpr ⟨vt,zt⟩,?_,?_⟩
      · exact max_le (le_max_left _ _) (vh.trans (le_max_left _ _))
      · simp only [D,bz,e,min_eq_left vx]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    · exact ⟨(v,w),mem_product.mpr ⟨vt,(stay w e).1⟩,le_rfl,le_rfl⟩
  have both (v w : ℤ) : D (v,w) ≤ D a ∧ (H (v,w) < H (i,j) → D (v,w) < D a) := by
    by_cases hv : b v=0
    · by_cases hw : b w=0
      · have e : D (v,w)=0 := by simp [D,hv,hw]
        rw [e]
        exact ⟨pos.le,fun _ => pos⟩
      obtain ⟨p,pm,ph,pd⟩ := reduce w v hw
      rw [show D (v,w)=D (w,v) by simp only [D,min_comm (x^v),norm_sub_rev (b v)],
          show H (v,w)=H (w,v) by simp only [H,max_comm]]
      exact ⟨pd.trans (ha _ pm),fun h => pd.trans_lt (lt p pm (ph.trans_lt h))⟩
    obtain ⟨p,pm,ph,pd⟩ := reduce v w hv
    exact ⟨pd.trans (ha _ pm),fun h => pd.trans_lt (lt p pm (ph.trans_lt h))⟩
  rw [← eq] at pos both
  exact ⟨i,(mem_product.mp ij).1,j,(mem_product.mp ij).2,pos,
    fun v w => (both v w).1,fun v w => (both v w).2⟩

end WeightedDigits

/- Subtract two product rows attaining the maximum. One shift improves the estimate strictly. -/
namespace WeightedDigits
open Finset


variable {b : ℤ → ℂ} {T : Finset ℤ} {z : ℤ} {x : ℝ} {l : ℤ → ℤ}
    (hx : 0 < x) (zt : z ∈ T) (bz : b z=0)
    (nz : b 0≠0) (stay : ∀ n, b n ≠ 0 → n ∈ T ∧ l z ≤ l n ∧ x^n ≤ x^z)
include hx zt bz nz stay

theorem obstacle {a : ℕ → ℂ} {S : Finset ℕ} {p : ℕ} (pm : p ∈ S)
    (rule : ∀ n ∈ T, ∑ k ∈ S, a k*b (n+((p:ℤ)-k)) = 1)
    (add : ∀ i j, l (i+j)=l i+l j)
    (edge : ∃ k ∈ S, a k≠0 ∧ l ((p:ℤ)-k)<0) :
    ‖a p‖*x^p < ∑ k ∈ S.erase p, ‖a k‖*x^k := by
  obtain ⟨i,it,j,jt,best⟩ := diameter hx zt bz nz stay
  dsimp only at best
  obtain ⟨pos,most,less⟩ := best
  let W := min (x^i) (x^j)
  let M := W*‖b i-b j‖
  let F (k : ℕ) := a k*(b (i+((p:ℤ)-k))-b (j+((p:ℤ)-k)))
  let H (k : ℕ) := x^p*W*‖F k‖
  let D (k : ℕ) := ‖a k‖*x^k
  have eq (k : ℕ) :
      H k = D k * (min (x^(i+((p:ℤ)-k))) (x^(j+((p:ℤ)-k))) *
        ‖b (i+((p:ℤ)-k))-b (j+((p:ℤ)-k))‖) := by
    have aux (n : ℤ) : x^p*x^n = x^k*x^(n+((p:ℤ)-k)) := by
      rw [← zpow_natCast,← zpow_natCast x k,← zpow_add₀ hx.ne',← zpow_add₀ hx.ne']
      congr 1
      omega
    have shift : x^p*W = x^k * min (x^(i+((p:ℤ)-k))) (x^(j+((p:ℤ)-k))) := by
      unfold W
      rw [mul_min_of_nonneg _ _ (by positivity),mul_min_of_nonneg _ _ (by positivity),aux i,aux j]
    unfold H D F
    rw [shift,norm_mul]
    ring
  have sum : ∑ k ∈ S, F k = 0 := by
    simp only [F,mul_sub,sum_sub_distrib,rule i it,rule j jt,sub_self]
  rw [← add_sum_erase S F pm] at sum
  have le : H p ≤ ∑ k ∈ S.erase p, H k := by
    unfold H
    rw [← Finset.mul_sum,eq_neg_of_add_eq_zero_left sum,norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by unfold W;positivity)
  have gap : (∑ k ∈ S.erase p, H k) < ∑ k ∈ S.erase p, D k * M := by
    apply Finset.sum_lt_sum
    · intro k _
      rw [eq]
      exact mul_le_mul_of_nonneg_left (most _ _) (by unfold D;positivity)
    · obtain ⟨k,km,a0,back⟩ := edge
      have ne : k ≠ p := by
        rintro rfl
        rw [sub_self] at back
        have e := add 0 0
        rw [zero_add] at e
        omega
      refine ⟨k,mem_erase.mpr ⟨ne,km⟩,?_⟩
      rw [eq]
      apply mul_lt_mul_of_pos_left _ (by unfold D;positivity)
      apply less
      rw [add,add]
      omega
  have e : H p=D p*M := by rw [eq,sub_self,add_zero,add_zero]
  rw [e] at le
  rw [← Finset.sum_mul] at gap
  exact lt_of_mul_lt_mul_right (le.trans_lt gap) pos.le

end WeightedDigits

/- Pick the lower or upper endpoint according to the radius. -/
namespace WeightedDigits
open Finset


theorem radius {a : ℕ → ℂ} {S : Finset ℕ} {b : ℤ → ℂ} {p d : ℕ} {L : ℤ}
    (pp : 0 < p) (pd : p < d) (sm : 0 ∈ S) (pm : p ∈ S) (dm : d ∈ S)
    (a0 : a 0 ≠ 0) (ad : a d ≠ 0) (b0 : b 0 ≠ 0)
    (supp : ∀ n, b n ≠ 0 → 0 ≤ n ∧ n ≤ L)
    (rule : ∀ n, b n ≠ 0 ∨ n= -(p:ℤ) ∨ n=L+d-p →
      ∑ k ∈ S, a k*b (n+((p:ℤ)-k))=1)
    {x : ℝ} (hx : 0 < x) :
    ‖a p‖*x^p < ∑ k ∈ S.erase p, ‖a k‖*x^k := by
  classical
  let T := insert (-(p:ℤ)) (insert (L+d-p) ((Icc 0 L).filter (fun i => b i≠0)))
  have good (n) (h : b n≠0) : n ∈ T :=
    mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr (supp n h),h⟩))
  have rules (n) (h : n ∈ T) : ∑ k ∈ S, a k*b (n+((p:ℤ)-k))=1 := by
    apply rule
    simp only [T,mem_insert,mem_filter] at h
    tauto
  rcases le_total x 1 with top|base
  · have z : -(p:ℤ) ∈ T := mem_insert_self _ _
    have bz : b (-(p:ℤ))=0 := by
      by_contra ne
      have := supp _ ne
      omega
    refine obstacle (l:=fun j => j) hx z bz b0 ?_ pm rules (fun _ _ => rfl)
      ⟨d,dm,ad,by omega⟩
    intro n h
    have := supp n h
    refine ⟨good n h,by omega,?_⟩
    have low : 0 ≤ n+(p:ℤ) := by omega
    have v : x^(n+(p:ℤ)) ≤ 1 := by
      rw [← Int.toNat_of_nonneg low,zpow_natCast]
      exact pow_le_one₀ hx.le top
    rw [show n=n+(p:ℤ)+ -p by omega,zpow_add₀ hx.ne']
    exact mul_le_of_le_one_left (by positivity) v
  · have z : L+d-p ∈ T := mem_insert_of_mem (mem_insert_self _ _)
    have bz : b (L+d-p)=0 := by
      by_contra ne
      have := supp _ ne
      omega
    refine obstacle (l:=fun j => -j) hx z bz b0 ?_ pm rules (by intros;omega)
      ⟨0,sm,a0,by dsimp;omega⟩
    intro n h
    have := supp n h
    refine ⟨good n h,by omega,?_⟩
    have low : 0 ≤ L+d-p-n := by omega
    have v : 1 ≤ x^(L+d-p-n) := by
      rw [← Int.toNat_of_nonneg low,zpow_natCast]
      exact one_le_pow₀ base
    have eq : x^(L+d-p)=x^n*x^(L+d-p-n) := by
      rw [← zpow_add₀ hx.ne']
      congr 1
      omega
    rw [eq]
    exact le_mul_of_one_le_right (by positivity) v

end WeightedDigits

/- No interior monomial can dominate, even after a change of radius. -/
namespace WeightedDigits
open Finset


open Polynomial

theorem balance {P Q : ℂ[X]} (p0 : 0 ∈ P.support) (q0 : 0 ∈ Q.support)
    (full : ∀ i ∈ P.support, ∀ j ∈ Q.support, (P*Q).coeff (i+j)=1)
    {p d : ℕ} (pm : p ∈ P.support) (dm : d ∈ P.support)
    (pp : 0 < p) (pd : p < d) {x : ℝ} (hx : 0 < x) :
    ‖P.coeff p‖*x^p < ∑ k ∈ P.support.erase p, ‖P.coeff k‖*x^k := by
  let b (n : ℤ) : ℂ := if n < 0 then 0 else Q.coeff n.toNat
  have nz : Q≠0 := by
    rintro rfl
    simp at q0
  have active (n : ℤ) (h : b n≠0) : 0 ≤ n ∧ n.toNat ∈ Q.support := by
    have pos : 0 ≤ n := le_of_not_gt (fun e => h (if_pos e))
    exact ⟨pos,Polynomial.mem_support_iff.mpr (by simpa [b,not_lt_of_ge pos] using h)⟩
  have supp (n : ℤ) (h : b n≠0) : 0 ≤ n ∧ n ≤ Q.natDegree := by
    obtain ⟨pos,mem⟩ := active _ h
    have := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp mem)
    omega
  have start : b 0≠0 := by simpa [b] using Polynomial.mem_support_iff.mp q0
  refine radius pp pd p0 pm dm (Polynomial.mem_support_iff.mp p0)
    (Polynomial.mem_support_iff.mp dm) start supp ?_ hx
  intro n h
  obtain ⟨u,hu,v,hv,rel⟩ : ∃ u ∈ P.support, ∃ v ∈ Q.support, n+p=↑(u+v:ℕ) := by
    rcases h with h|h|h
    · obtain ⟨pos,mem⟩ := active _ h
      exact ⟨p,pm,n.toNat,mem,by omega⟩
    · exact ⟨0,p0,0,q0,by omega⟩
    · exact ⟨d,dm,Q.natDegree,natDegree_mem_support_of_nonzero nz,by omega⟩
  have eq (k : ℕ) : ((X:ℂ[X])^k*Q).coeff (u+v) = b (n+((p:ℤ)-k)) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | congr 1;omega
  apply Eq.trans _ (full u hu v hv)
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [Finset.sum_mul,finsetSum_coeff,mul_assoc,coeff_C_mul,eq]

end WeightedDigits

/- The product is binary in every embedding. Positivity ensures that no sum of support indices disappears. -/
namespace WeightedDigits
open Finset


open Polynomial

variable {P Q : ℝ[X]} (hp : P.Monic) (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
    (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (bit : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
include hp p0 q0 pn qn bit

theorem all_embeddings {K : Type} [Field K] (f : K →+* ℝ) (U : K[X]) (lift : U.map f=P)
    (σ : K →+* ℂ) {p : ℕ} (pm : p ∈ P.support) (pp : 0 < p) (pd : p < P.natDegree)
    {x : ℝ} (hx : 0 < x) :
    ‖σ (U.coeff p)‖*x^p < ∑ k ∈ P.support.erase p, ‖σ (U.coeff k)‖*x^k := by
  have li : P*Q ∈ lifts f := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases bit i with e|e
    · exact ⟨0,by simp [e]⟩
    · exact ⟨1,by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp li
  have mon : U.Monic := f.injective.monic_map_iff.mpr (by rw [lift];exact hp)
  let V := R /ₘ U
  have hv : V.map f=Q := by
    unfold V
    rw [map_divByMonic f mon,lift,hR,mul_divByMonic_cancel_left _ hp]
  have us : (U.map σ).support=P.support := by
    rw [← lift,support_map_of_injective _ σ.injective,support_map_of_injective _ f.injective]
  have vs : (V.map σ).support=Q.support := by
    rw [← hv,support_map_of_injective _ σ.injective,support_map_of_injective _ f.injective]
  have active (i) (hi : i ∈ (U.map σ).support) (j) (hj : j ∈ (V.map σ).support) :
      (U.map σ*V.map σ).coeff (i+j)=1 := by
    rw [us] at hi
    rw [vs] at hj
    have a := lt_of_le_of_ne (pn i) (Polynomial.mem_support_iff.mp hi).symm
    have b := lt_of_le_of_ne (qn j) (Polynomial.mem_support_iff.mp hj).symm
    have h : 0 < (P*Q).coeff (i+j) := by
      rw [coeff_mul]
      exact (mul_pos a b).trans_le
        (single_le_sum (f:=fun u : ℕ × ℕ => P.coeff u.1 * Q.coeff u.2)
          (fun _ _ => mul_nonneg (pn _) (qn _))
          (show (i,j) ∈ antidiagonal (i+j) by simp))
    have e : (U*V).coeff (i+j)=1 := by
      apply f.injective
      rw [← coeff_map,Polynomial.map_mul,lift,hv,map_one]
      exact (bit _).resolve_left h.ne'
    rw [← Polynomial.map_mul,coeff_map,e,map_one]
  have h := balance (P:=U.map σ) (Q:=V.map σ)
    (by rw [us,Polynomial.mem_support_iff,p0];norm_num)
    (by rw [vs,Polynomial.mem_support_iff,q0];norm_num) active
    (by rwa [us]) (by rw [us];exact natDegree_mem_support_of_nonzero hp.ne_zero) pp pd hx
  simpa only [us,coeff_map] using h

end WeightedDigits

open Polynomial Mathoverflow339137

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L739-L743 (via LTS Wiki)
private theorem bit {P : ℝ[X]} (binary : IsZeroOne P) (n : ℕ) :
    P.coeff n = 0 ∨ P.coeff n = 1 := by
  by_cases zero : P.coeff n = 0
  · exact Or.inl zero
  · exact Or.inr (mem_singleton.mp (binary (coeff_mem_coeffs zero)))

private theorem integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : IsZeroOne (P*Q)) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have liftsZ : P * Q ∈ lifts (algebraMap ℤ ℝ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases bit binary i with e|e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp liftsZ
  have rm : R.Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff.mpr (by rw [hR];exact hp.mul hq)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ rm hp _ n
  rw [hR]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1018-L1034 (via LTS Wiki)
private theorem irr_of_integral {t : ℝ} (pos : 0 < t) (small : t < 1)
    (integ : IsIntegral ℤ t) : Irrational t := by
  rintro ⟨q,hq⟩
  let emb : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have z : IsIntegral ℤ (emb q) := by
    change IsIntegral ℤ (q:ℝ)
    rwa [hq]
  have iq := (isIntegral_algHom_iff emb (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp z
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change (i:ℚ) = q at hi
  have e : (i:ℝ) = t := by rw [← hq, ← hi];simp
  rw [← e] at pos small
  have x : 0 < i := by exact_mod_cast pos
  have y : i < 1 := by exact_mod_cast small
  omega

/- Three ordinary positions and one fractional term in the first gap. -/
namespace ThreeMarks


variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem cap (i : ℤ) : b i+t*b (i-p)+b (i-m)+b (i-d) ≤ 1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  rw [← row]
  rcases bit i with e|e <;> linarith only [e]

theorem top (i : ℤ) : b i ≤ 1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  linarith only [cap h i,mul_nonneg tp.le (nn (i-p)),nn (i-m),nn (i-d)]

theorem filled (i : ℤ) (on : 0 < b i ∨ 0 < b (i-p) ∨ 0 < b (i-m) ∨ 0 < b (i-d)) :
    b i+t*b (i-p)+b (i-m)+b (i-d)=1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  rw [← row]
  refine (bit i).resolve_left ?_
  rw [row]
  have a := mul_nonneg tp.le (nn (i-p))
  rcases on with e|e|e|e
  · linarith only [e,a,nn (i-m),nn (i-d)]
  · linarith only [mul_pos tp e,nn i,nn (i-m),nn (i-d)]
  · linarith only [e,a,nn i,nn (i-d)]
  · linarith only [e,a,nn i,nn (i-m)]

theorem off (i : ℤ) (lt : b i+t*b (i-p)+b (i-m)+b (i-d) < 1) :
    b i=0 ∧ b (i-p)=0 ∧ b (i-m)=0 ∧ b (i-d)=0 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  have q : ¬ (0 < b i ∨ 0 < b (i-p) ∨ 0 < b (i-m) ∨ 0 < b (i-d)) :=
    fun u => lt.ne (filled h i u)
  push Not at q
  exact ⟨le_antisymm q.1 (nn _),le_antisymm q.2.1 (nn _),
    le_antisymm q.2.2.1 (nn _),le_antisymm q.2.2.2 (nn _)⟩

theorem early (i : ℤ) (lt : i < p) : b i=0 ∨ b i=1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  have z := bit i
  rwa [row,neg _ (by omega : i-p<0),neg _ (by omega : i-m<0),neg _ (by omega : i-d<0),
      mul_zero,add_zero,add_zero,add_zero] at z

theorem first (i : ℤ) (lt : i < p) (u : b i < 1) : b i=0 :=
  (early h i lt).resolve_right u.ne

theorem below (i : ℤ) (lt : i < 2*p) (u : b i < 1-t) : b i=0 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  by_contra n
  have pos := (nn i).lt_of_ne (Ne.symm n)
  have a := filled h i (Or.inl pos)
  have f := mul_nonneg tp.le (nn (i-p))
  have w := first h (i-m) (by omega) (by linarith only [a,f,pos,nn (i-d)])
  have y := first h (i-d) (by omega) (by linarith only [a,f,pos,nn (i-m)])
  linarith only [u,a,w,y,mul_le_of_le_one_right tp.le (top h (i-p))]

theorem skip (i : ℤ) (lt : i < 2*p) (z : b (i-p)=0) (u : b i<1) : b i=0 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  by_contra n
  have pos := (nn i).lt_of_ne (Ne.symm n)
  have a := filled h i (Or.inl pos)
  rw [z,mul_zero] at a
  have w := first h (i-m) (by omega) (by linarith only [a,pos,nn (i-d)])
  have y := first h (i-d) (by omega) (by linarith only [a,pos,nn (i-m)])
  linarith only [u,a,w,y]

end ThreeMarks

/- The first two multiples of p and their translates by m. -/
namespace ThreeMarks

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem seeds :
    b m=0 ∧ b d=0 ∧ b p=1-t ∧ b (p+m)=t ∧ b (p+m-d)=0 ∧
    b (2*p)=1-t+t^2 ∧ b (2*p-m)=0 ∧ b (2*p-d)=0 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  have bm : b m=0 := by
    have a := cap h m
    rw [sub_self,start] at a
    linarith only [nn m,nn (m-d),mul_nonneg tp.le (nn (m-p)),a]
  have bd : b d=0 := by
    have a := cap h d
    rw [sub_self,start] at a
    linarith only [nn d,nn (d-m),mul_nonneg tp.le (nn (d-p)),a]
  have bp : b p=1-t := by
    have a := filled h p (Or.inr (Or.inl (by rw [sub_self,start];norm_num)))
    rw [sub_self,start,neg _ (by omega : p-m<0),neg _ (by omega : p-d<0)] at a
    linarith only [a]
  have pf : 0 < b p := by linarith only [bp,ts]
  have a := filled h (p+m) (Or.inr (Or.inr (Or.inl (by rwa [add_sub_cancel_right]))))
  rw [add_sub_cancel_left,add_sub_cancel_right,bm,bp] at a
  have z := first h (p+m-d) (by omega) (by linarith only [a,nn (p+m),ts])
  have q := filled h (2*p) (Or.inr (Or.inl (by rwa [show 2*p-p=p by omega])))
  rw [show 2*p-p=p by omega] at q
  have v := mul_pos tp pf
  have x := first h (2*p-m) (by omega) (by linarith only [q,v,nn (2*p),nn (2*p-d)])
  have y := first h (2*p-d) (by omega) (by linarith only [q,v,nn (2*p),nn (2*p-m)])
  rw [bp] at q
  exact ⟨bm,bd,bp,by linarith only [a,z],z,by linarith only [q,x,y],x,y⟩

theorem second :
    2*t<1 ∧ b (2*p+m)=t-2*t^2 ∧ 0 < b (2*p+m) ∧ b (2*p+m-d)=0 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,_,a,_,v,_,_⟩ := seeds h
  have y := filled h (2*p+m)
    (Or.inr (Or.inl (by rwa [show 2*p+m-p=p+m by omega,a])))
  rw [show 2*p+m-p=p+m by omega,a,add_sub_cancel_right,v] at y
  have gt : 2*t<1 := by
    apply lt_of_le_of_ne _ nt
    by_contra! e
    linarith only [mul_lt_mul_of_pos_right e tp,nn (2*p+m),nn (2*p+m-d),y]
  have zero := below h (2*p+m-d) (by omega)
    (by linarith only [y,nn (2*p+m),sq_nonneg t,gt])
  have e : b (2*p+m)=t-2*t^2 := by linarith only [zero,y]
  exact ⟨gt,e,by linarith only [e,mul_lt_mul_of_pos_right gt tp],zero⟩

theorem diff : p+m ≠ d := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  intro eq
  have a := (seeds h).2.2.2.1
  rw [eq,(seeds h).2.1] at a
  exact tp.ne a

end ThreeMarks

/- A quadratic lower bound forces the coefficient two m-steps on and one d-step back. -/
namespace ThreeMarks

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem other :
    b (p+d) ≤ t ∧ b (2*p+d) ≤ t-t^2-t*b (p+d) ∧
    b (p+m+d)+t*b (m+d)+b (p+d)+t=1 ∧
    (d < p+m → b (p+d)=t) := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,bd,bp,a,_,v,_,_⟩ := seeds h
  have i := filled h (p+d) (Or.inr (Or.inr (Or.inr (by
    rw [add_sub_cancel_right,bp];linarith only [ts]))))
  rw [add_sub_cancel_left,bd,add_sub_cancel_right,bp] at i
  have j := cap h (2*p+d)
  rw [show 2*p+d-p=p+d by omega,add_sub_cancel_right,v] at j
  have y := filled h (p+m+d) (Or.inr (Or.inr (Or.inr (by rwa [add_sub_cancel_right,a]))))
  rw [show p+m+d-p=m+d by omega,show p+m+d-m=p+d by omega,add_sub_cancel_right,a] at y
  refine ⟨by linarith only [i,nn (p+d-m)],by linarith only [j,nn (2*p+d-m)],y,?_⟩
  intro sm
  have z := below h (p+d-m) (by omega)
    (by linarith only [i,nn (p+d),(second h).1])
  linarith only [i,z]

theorem cross :
    b (p+2*m) + t*b (2*m) + t + b (p+2*m-d)=1 ∧
    b (2*p+2*m) + t*b (p+2*m) + (t-2*t^2) + b (2*p+2*m-d)=1 ∧
    b (2*p+m+d) + t*b (p+m+d) + b (2*p+d) + (t-2*t^2)=1 ∧
    b (2*p+2*m+d) + t*b (p+2*m+d) + b (2*p+m+d) + b (2*p+2*m) ≤ 1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  have a := (seeds h).2.2.2.1
  obtain ⟨_,v,vp,_⟩ := second h
  have x := filled h (p+2*m) (Or.inr (Or.inr (Or.inl (by
    rwa [show p+2*m-m=p+m by omega,a]))))
  rw [add_sub_cancel_left,show p+2*m-m=p+m by omega,a] at x
  have y := filled h (2*p+2*m) (Or.inr (Or.inr (Or.inl (by
    rwa [show 2*p+2*m-m=2*p+m by omega]))))
  rw [show 2*p+2*m-p=p+2*m by omega,show 2*p+2*m-m=2*p+m by omega,v] at y
  have u := filled h (2*p+m+d) (Or.inr (Or.inr (Or.inr (by rwa [add_sub_cancel_right]))))
  rw [show 2*p+m+d-p=p+m+d by omega,show 2*p+m+d-m=2*p+d by omega,
    add_sub_cancel_right,v] at u
  have z := cap h (2*p+2*m+d)
  rw [show 2*p+2*m+d-p=p+2*m+d by omega,show 2*p+2*m+d-m=2*p+m+d by omega,
    add_sub_cancel_right] at z
  exact ⟨x,y,u,z⟩

theorem positive :
    1-5*t+7*t^2+2*t*b (p+d) ≤ b (2*p+2*m-d) ∧ 0 < b (2*p+2*m-d) := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,z,w,_⟩ := other h
  obtain ⟨x,y,u,v⟩ := cross h
  have l : b (p+m+d) ≤ 1-b (p+d)-t := by
    linarith only [w,mul_nonneg tp.le (nn (m+d))]
  have r : b (p+2*m) ≤ 1-t := by
    linarith only [x,mul_nonneg tp.le (nn (2*m)),nn (p+2*m-d)]
  have f : 1-5*t+7*t^2+2*t*b (p+d) ≤ b (2*p+2*m-d) := by
    linarith only [z,y,u,v,mul_le_mul_of_nonneg_left l tp.le,mul_le_mul_of_nonneg_left r tp.le,
      nn (2*p+2*m+d),mul_nonneg tp.le (nn (p+2*m+d))]
  exact ⟨f,by linarith only [f,mul_nonneg tp.le (nn (p+d)),sq_nonneg (14*t-5)]⟩

end ThreeMarks

/- The unit at 2m-d forces the next three coefficients in its neighborhood. -/
namespace ThreeMarks

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem level :
    b (2*p+2*m-2*d)=0 ∧ b (2*p+2*m-d)+t*b (p+2*m-d)=1 ∧ 0 < b (p+2*m-d) := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨gt,v,vp,w⟩ := second h
  obtain ⟨low,pos⟩ := positive h
  have a := filled h (2*p+2*m-d) (Or.inl pos)
  rw [show 2*p+2*m-d-p=p+2*m-d by omega,show 2*p+2*m-d-m=2*p+m-d by omega,w,
     show 2*p+2*m-d-d=2*p+2*m-2*d by omega] at a
  have z : b (2*p+2*m-2*d)=0 := by
    rcases lt_or_gt_of_ne (diff h) with big|small
    · exact neg _ (by omega)
    rw [(other h).2.2.2 small] at low
    apply below h _ (by omega)
    linarith only [low,a,mul_nonneg tp.le (nn (p+2*m-d)),sq_pos_of_ne_zero (sub_ne_zero.mpr nu)]
  rw [z,add_zero,add_zero] at a
  refine ⟨z,a,?_⟩
  have y := (cross h).2.1
  by_contra! e
  linarith only [a,y,v,vp,mul_nonneg tp.le (nn (p+2*m)),nn (2*p+2*m),
    mul_nonpos_of_nonneg_of_nonpos tp.le e]

theorem force :
    b (2*m-d)=1 ∧ b (p+2*m-d)=1-t ∧ b (2*p+2*m-d)=1-t+t^2 ∧
    b (p+2*m)=0 ∧ b (2*m)=0 ∧ b (2*p+2*m)=t^2 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,_,_,zero,_,_,_⟩ := seeds h
  obtain ⟨_,eq,pos⟩ := level h
  obtain ⟨l,r,_,_⟩ := cross h
  have a := filled h (p+2*m-d) (Or.inl pos)
  rw [show p+2*m-d-p=2*m-d by omega,show p+2*m-d-m=p+m-d by omega,zero,
      show p+2*m-d-d=p+2*m-2*d by omega,add_zero] at a
  have z := first h (p+2*m-2*d) (by omega)
    (by linarith only [pos,a,mul_nonneg tp.le (nn (2*m-d))])
  have y : b (2*m-d)=1 := by
    apply le_antisymm (top h _)
    apply le_of_mul_le_mul_left _ tp
    linarith only [z,a,l,nn (p+2*m),mul_nonneg tp.le (nn (2*m))]
  rw [y] at a
  have k : b (p+2*m-d)=1-t := by linarith only [a,z]
  have f : b (p+2*m)=0 := by
    linarith only [l,k,nn (p+2*m),mul_nonneg tp.le (nn (2*m))]
  have g : b (2*m)=0 := by
    apply le_antisymm _ (nn _)
    apply le_of_mul_le_mul_left _ tp
    linarith only [l,k,f]
  rw [k] at eq
  rw [f] at r
  exact ⟨y,k,by linarith only [eq],f,g,by linarith only [eq,r]⟩

theorem span : d ≤ 2*m := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  by_contra! e
  have a := (force h).1
  rw [neg _ (by omega)] at a
  norm_num at a

end ThreeMarks

/- The third power gives the stronger bound one third when the final gap is longer than p. -/
namespace ThreeMarks

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem third : b (3*p)=1-t*(1-t+t^2) := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,_,_,_,u,z,y⟩ := seeds h
  have v := filled h (3*p) (Or.inr (Or.inl (by
    rw [show 3*p-p=2*p by omega,u];linarith only [ts,sq_nonneg t])))
  rw [show 3*p-p=2*p by omega,u] at v
  have pos := mul_pos tp (by linarith only [ts,sq_nonneg t] : 0<1-t+t^2)
  have l := skip h (3*p-m) (by omega)
    (by rwa [show 3*p-m-p=2*p-m by omega])
    (by linarith only [v,pos,nn (3*p),nn (3*p-d)])
  have r := skip h (3*p-d) (by omega)
    (by rwa [show 3*p-d-p=2*p-d by omega])
    (by linarith only [v,pos,nn (3*p),nn (3*p-m)])
  linarith only [v,l,r]

theorem wide (big : p+m < d) : 3*t<1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,e,pos,z⟩ := second h
  obtain ⟨_,_,a,_,_,w⟩ := force h
  have v := filled h (3*p+m) (Or.inr (Or.inl (by rwa [show 3*p+m-p=2*p+m by omega])))
  rw [show 3*p+m-p=2*p+m by omega,add_sub_cancel_right] at v
  have f := skip h (3*p+m-d) (by omega)
    (by rwa [show 3*p+m-d-p=2*p+m-d by omega])
    (by linarith only [v,mul_pos tp pos,nn (3*p+m),nn (3*p)])
  have j := filled h (3*p+2*m-d) (Or.inr (Or.inl (by
    rw [show 3*p+2*m-d-p=2*p+2*m-d by omega];exact (positive h).2)))
  rw [show 3*p+2*m-d-p=2*p+2*m-d by omega,
    show 3*p+2*m-d-m=3*p+m-d by omega,f,add_zero] at j
  have k := first h (3*p+2*m-d-d) (by omega)
    (by linarith only [j,mul_pos tp (positive h).2,nn (3*p+2*m-d)])
  rw [k,a] at j
  rw [e,third h,f] at v
  have q := cap h (3*p+2*m)
  rw [show 3*p+2*m-p=2*p+2*m by omega,w,show 3*p+2*m-m=3*p+m by omega] at q
  apply lt_of_le_of_ne _ nu
  by_contra! bad
  linarith only [j,v,q,nn (3*p+2*m),mul_lt_mul_of_pos_right bad (sq_pos_of_pos tp)]

end ThreeMarks

/- If the last gap is shorter, compare the two contributions one p-step below neighboring ordinary rows. -/
namespace ThreeMarks

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem narrow (small : d < p+m) : 8*t ≤ 3 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  by_contra! bad
  obtain ⟨bm,bd,_,_,_,_,_,_⟩ := seeds h
  obtain ⟨gt,_,_,_⟩ := second h
  obtain ⟨_,_,_,x,z,a⟩ := force h
  obtain ⟨_,y,w,e⟩ := other h
  obtain ⟨_,_,v,q⟩ := cross h
  have k := e small
  rw [k] at w y
  rw [a] at q
  have y0 : b (p+m+d) ≤ 1-2*t := by
    linarith only [w,mul_nonneg tp.le (nn (m+d))]
  have lim : b (p+2*m+d) ≤ 3-7*t := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [q,v,y,mul_le_mul_of_nonneg_left y0 tp.le,nn (2*p+2*m+d)]
  have row0 := off h (p+2*m+d) (by
    rw [show p+2*m+d-p=2*m+d by omega,show p+2*m+d-m=p+m+d by omega,add_sub_cancel_right,x]
    linarith only [lim,bad,y0,mul_le_of_le_one_right tp.le (top h (2*m+d))])
  rw [show p+2*m+d-p=2*m+d by omega,show p+2*m+d-m=p+m+d by omega] at row0
  obtain ⟨_,l0,v0,_⟩ := row0
  rw [v0] at w
  have yes : 0 < b (m+d) := pos_of_mul_pos_right (by linarith only [w,gt] :
    0 < t*b (m+d)) tp.le
  have g := filled h (m+d) (Or.inl yes)
  rw [add_sub_cancel_left,add_sub_cancel_right,bm,bd] at g
  have f := filled h (2*m+d) (Or.inr (Or.inr (Or.inl (by
    rwa [show 2*m+d-m=m+d by omega]))))
  rw [l0,show 2*m+d-m=m+d by omega,add_sub_cancel_right,z] at f
  have r := cap h (2*m+d-p)
  rw [show 2*m+d-p-m=m+d-p by omega] at r
  have u : b (2*m+d-p)+b (m+d-p) ≤ 1 := by
    linarith only [r,mul_nonneg tp.le (nn (2*m+d-p-p)),nn (2*m+d-p-d)]
  have j := mul_le_mul_of_nonneg_left u (sq_nonneg t)
  have thin := mul_lt_mul_of_pos_right gt tp
  linarith only [j,congrArg (t * ·) g,congrArg (t * ·) f,w,thin,bad]

theorem upper : 8*t ≤ 3 := by
  rcases lt_or_gt_of_ne (diff h) with a|a
  · linarith only [wide h a]
  · exact narrow h a

end ThreeMarks

/- Three ordinary positions and one fractional term in the second gap. -/
namespace FarTerm


variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < m ∧ m < p ∧ p < d ∧ 2*m < d ∧ 0 < t ∧ 2*t < 1 ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem cap (i : ℤ) : b i+t*b (i-p)+b (i-m)+b (i-d) ≤ 1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  rw [← row]
  rcases bit i with e|e <;> linarith only [e]

theorem top (i : ℤ) : b i ≤ 1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  linarith only [cap h i,mul_nonneg tp.le (nn (i-p)),nn (i-m),nn (i-d)]

theorem filled (i : ℤ) (on : 0 < b i ∨ 0 < b (i-p) ∨ 0 < b (i-m) ∨ 0 < b (i-d)) :
    b i+t*b (i-p)+b (i-m)+b (i-d)=1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  rw [← row]
  refine (bit i).resolve_left ?_
  rw [row]
  have a := mul_nonneg tp.le (nn (i-p))
  rcases on with e|e|e|e
  · linarith only [e,a,nn (i-m),nn (i-d)]
  · linarith only [mul_pos tp e,nn i,nn (i-m),nn (i-d)]
  · linarith only [e,a,nn i,nn (i-d)]
  · linarith only [e,a,nn i,nn (i-m)]

theorem off (i : ℤ) (lt : b i+t*b (i-p)+b (i-m)+b (i-d) < 1) :
    b i=0 ∧ b (i-p)=0 ∧ b (i-m)=0 ∧ b (i-d)=0 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  have q : ¬ (0 < b i ∨ 0 < b (i-p) ∨ 0 < b (i-m) ∨ 0 < b (i-d)) :=
    fun u => lt.ne (filled h i u)
  push Not at q
  exact ⟨le_antisymm q.1 (nn _),le_antisymm q.2.1 (nn _),
    le_antisymm q.2.2.1 (nn _),le_antisymm q.2.2.2 (nn _)⟩

theorem early (i : ℤ) (lt : i < p) : b i=0 ∨ b i=1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  suffices ∀ k : ℕ, ∀ j : ℤ, j < (k:ℤ) → j < p → b j=0 ∨ b j=1 from
    this (i.toNat+1) i (by omega) lt
  intro k
  induction k with
  | zero =>
    intro j hj _
    exact Or.inl (neg j (by omega))
  | succ k ih =>
    intro j hj jp
    have z := bit j
    rw [row,neg (j-p) (by omega),neg (j-d) (by omega),mul_zero,add_zero,add_zero] at z
    rcases ih (j-m) (by omega) (by omega) with e|e
    · rwa [e,add_zero] at z
    left
    rcases z with v|v <;> linarith only [v,e,nn j]

theorem first (i : ℤ) (lt : i < p) (u : b i < 1) : b i=0 :=
  (early h i lt).resolve_right u.ne

end FarTerm

/- Compare neighboring rows first at m and then at m+p. -/
namespace FarTerm

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < m ∧ m < p ∧ p < d ∧ 2*m < d ∧ 0 < t ∧ 2*t < 1 ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem initial : b m=0 ∧ b d=0 ∧ b p=1-t ∧ b (p-m)=0 ∧ b (p+m)=t ∧
    b (p+m-d)=0 ∧ b (p+2*m-d)=0 ∧ b (p+d) ≤ t := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  have bm : b m=0 := by
    have u := cap h m
    rw [sub_self,start] at u
    linarith only [u,nn m,nn (m-d),mul_nonneg tp.le (nn (m-p))]
  have bd : b d=0 := by
    have u := cap h d
    rw [sub_self,start] at u
    linarith only [u,nn d,nn (d-m),mul_nonneg tp.le (nn (d-p))]
  have a := filled h p (Or.inr (Or.inl (by rw [sub_self,start];norm_num)))
  rw [sub_self,start,neg _ (by omega : p-d<0)] at a
  have z := first h (p-m) (by omega) (by linarith only [a,tp,nn p])
  have bp : b p=1-t := by linarith only [a,z]
  have pos : 0 < b p := by linarith only [bp,ts]
  have j := filled h (p+m) (Or.inr (Or.inr (Or.inl (by rwa [add_sub_cancel_right]))))
  rw [add_sub_cancel_left,bm,add_sub_cancel_right,bp] at j
  have y := first h (p+m-d) (by omega) (by linarith only [j,ts,nn (p+m)])
  have eq : b (p+m)=t := by linarith only [j,y]
  have f := cap h (p+2*m)
  rw [show p+2*m-m=p+m by omega,eq] at f
  have w := first h (p+2*m-d) (by omega)
    (by linarith only [f,tp,nn (p+2*m),mul_nonneg tp.le (nn (p+2*m-p))])
  have r := cap h (p+d)
  rw [add_sub_cancel_right,bp] at r
  exact ⟨bm,bd,bp,z,eq,y,w,
    by linarith only [r,nn (p+d-m),mul_nonneg tp.le (nn (p+d-p))]⟩

theorem start_rows : b (p+2*m)+t*b (2*m)+t=1 ∧
    b (p+m+d)+t*b (m+d)+b (p+d)+t=1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,_,_,e,_,z,_⟩ := initial h
  have l := filled h (p+2*m) (Or.inr (Or.inr (Or.inl (by
    rwa [show p+2*m-m=p+m by omega,e]))))
  have r := filled h (p+m+d) (Or.inr (Or.inr (Or.inr (by rwa [add_sub_cancel_right,e]))))
  rw [add_sub_cancel_left,show p+2*m-m=p+m by omega,e,z,add_zero] at l
  rw [show p+m+d-p=m+d by omega,show p+m+d-m=p+d by omega,add_sub_cancel_right,e] at r
  exact ⟨l,r⟩

theorem quarter : 1 ≤ 4*t := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,_,_,_,_,_,e⟩ := initial h
  obtain ⟨l,r⟩ := start_rows h
  have adj (i : ℤ) : b (i+m)+b (i+d) ≤ 1 := by
    have a := cap h (i+m+d)
    rw [show i+m+d-m=i+d by omega,add_sub_cancel_right] at a
    linarith only [a,nn (i+m+d),mul_nonneg tp.le (nn (i+m+d-p))]
  have u := adj m
  have v := adj (p+m)
  rw [← two_mul] at u
  rw [show p+m+m=p+2*m by omega] at v
  linarith only [l,r,e,v,mul_le_mul_of_nonneg_left u tp.le]

end FarTerm

/- Below the second multiple the last translate contributes only binary terms. -/
namespace FarTerm

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < m ∧ m < p ∧ p < d ∧ 2*m < d ∧ 0 < t ∧ 2*t < 1 ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem sealed :
    b (2*p-d)=0 ∧ b (2*p+m-d)=0 ∧ b (2*p+2*m-d)=0 ∧
    b (2*p)=1-t+t^2-b (2*p-m) ∧ b (2*p+m)=t-2*t^2+b (2*p-m) ∧
    0 < b (2*p+m) := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,e,_,u,y,w,_⟩ := initial h
  have f := filled h (2*p) (Or.inr (Or.inl (by
    rw [show 2*p-p=p by omega,e];linarith only [ts])))
  rw [show 2*p-p=p by omega,e] at f
  have z := first h (2*p-d) (by omega)
    (by linarith only [f,nn (2*p),nn (2*p-m),
      mul_pos tp (show 0 < 1-t by linarith only [ts])])
  have a := filled h (2*p+m) (Or.inr (Or.inl (by rwa [show 2*p+m-p=p+m by omega,u])))
  rw [show 2*p+m-p=p+m by omega,u,add_sub_cancel_right] at a
  have j : b (2*p+m-d)=0 := by
    by_contra ne
    have pos := (nn _).lt_of_ne (Ne.symm ne)
    have i := filled h (2*p+m-d) (Or.inl pos)
    rw [show 2*p+m-d-p=p+m-d by omega,y,show 2*p+m-d-m=2*p-d by omega,z,mul_zero] at i
    have q := first h (2*p+m-d-d) (by omega) (by linarith only [i,pos])
    linarith only [a,i,q,nn (2*p+m),nn (2*p),mul_pos tp tp]
  have b0 : b (2*p)=1-t+t^2-b (2*p-m) := by linarith only [f,z]
  have b1 : b (2*p+m)=t-2*t^2+b (2*p-m) := by linarith only [a,j,b0]
  have pos : 0 < b (2*p+m) := by
    linarith only [b1,nn (2*p-m),mul_lt_mul_of_pos_right ts tp]
  refine ⟨z,j,?_,b0,b1,pos⟩
  by_contra ne
  have r := (nn _).lt_of_ne (Ne.symm ne)
  have i := filled h (2*p+2*m-d) (Or.inl r)
  rw [show 2*p+2*m-d-p=p+2*m-d by omega,w,
      show 2*p+2*m-d-m=2*p+m-d by omega,j,mul_zero] at i
  have q := first h (2*p+2*m-d-d) (by omega) (by linarith only [i,r])
  have k := cap h (2*p+2*m)
  rw [show 2*p+2*m-m=2*p+m by omega] at k
  linarith only [k,i,q,pos,nn (2*p+2*m),mul_nonneg tp.le (nn (2*p+2*m-p))]

end FarTerm

/- The coefficient at 2p-m is strictly between zero and one. Some earlier unit must supply it. -/
namespace FarTerm

variable {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < m ∧ m < p ∧ p < d ∧ 2*m < d ∧ 0 < t ∧ 2*t < 1 ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
include h

theorem lower :
    1-4*t+5*t^2+t*b (p+d) ≤ 3*b (2*p-m) ∧ 0 < b (2*p-m) ∧ b (2*p-m)<1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨_,_,z,u,v,pos⟩ := sealed h
  have l := filled h (2*p+2*m) (Or.inr (Or.inr (Or.inl (by
    rwa [show 2*p+2*m-m=2*p+m by omega]))))
  rw [show 2*p+2*m-p=p+2*m by omega,show 2*p+2*m-m=2*p+m by omega,z] at l
  have r := filled h (2*p+m+d) (Or.inr (Or.inr (Or.inr (by rwa [add_sub_cancel_right]))))
  rw [show 2*p+m+d-p=p+m+d by omega,show 2*p+m+d-m=2*p+d by omega,
    add_sub_cancel_right] at r
  have y := cap h (2*p+d)
  rw [show 2*p+d-p=p+d by omega,add_sub_cancel_right] at y
  have a := cap h (2*p+2*m+d)
  rw [show 2*p+2*m+d-m=2*p+m+d by omega,add_sub_cancel_right] at a
  have x := cap h (p+2*m+d)
  rw [show p+2*m+d-m=p+m+d by omega,add_sub_cancel_right] at x
  have sum : b (p+2*m) + b (p+m+d) ≤ 1 := by
    linarith only [x,nn (p+2*m+d),mul_nonneg tp.le (nn (p+2*m+d-p))]
  have strong : 1-4*t+5*t^2+t*b (p+d) ≤ 3*b (2*p-m) := by
    linarith only [u,v,l,r,y,a,nn (2*p+2*m+d),mul_nonneg tp.le (nn (2*p+2*m+d-p)),
      nn (2*p+d-m),mul_le_mul_of_nonneg_left sum tp.le]
  refine ⟨strong,?_,?_⟩
  · linarith only [strong,sq_nonneg (5*t-2),mul_nonneg tp.le (nn (p+d))]
  · linarith only [u,nn (2*p),mul_lt_mul_of_pos_right ts tp,tp]

theorem earlier :
    ∃ k : ℕ, 2 ≤ k ∧ (k:ℤ)*m ≤ p ∧ b (p-(k:ℤ)*m)=1 := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  by_contra! no
  have z (k : ℕ) (hk : 1 ≤ k) : b (p-(k:ℤ)*m)=0 := by
    rcases eq_or_lt_of_le hk with rfl|gt
    · rw [Nat.cast_one,one_mul];exact (initial h).2.2.2.1
    by_cases hi : (k:ℤ)*m ≤ p
    · have kp : 0 < (k:ℤ)*m := by positivity
      exact (early h (p-(k:ℤ)*m) (by omega)).resolve_right (no k gt hi)
    exact neg _ (by omega)
  have binary (n : ℕ) (k : ℕ) (hk : 1 ≤ k) (ht : 2*p-(k:ℤ)*m < n) :
      b (2*p-(k:ℤ)*m)=0 ∨ b (2*p-(k:ℤ)*m)=1 := by
    induction n generalizing k with
    | zero => exact Or.inl (neg _ (by omega))
    | succ n ih =>
      have w := ih (k+1) (by omega) (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul];omega)
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub] at w
      have y := bit (2*p-(k:ℤ)*m)
      rw [row,show 2*p-(k:ℤ)*m-p=p-(k:ℤ)*m by omega,z k hk,mul_zero,add_zero] at y
      have kp : 0 < (k:ℤ)*m := by positivity
      have hi := early h (2*p-(k:ℤ)*m-d) (by omega)
      rcases w with a|a <;> rcases hi with e|e <;> rw [a,e] at y
      · simpa only [add_zero] using y
      all_goals left;rcases y with y|y <;> linarith only [y,nn (2*p-(k:ℤ)*m)]
  have y := binary (2*p).toNat 1 le_rfl (by norm_num;omega)
  rw [Nat.cast_one,one_mul] at y
  exact y.elim (lower h).2.1.ne' (lower h).2.2.ne

theorem gap : 2*m ≤ p := by
  have ⟨mp,pm,md,high,tp,ts,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  obtain ⟨k,hk,le,_⟩ := earlier h
  exact (mul_le_mul_of_nonneg_right (show (2:ℤ)≤k by omega) mp.le).trans le

end FarTerm

/- Compare the two ends of a finite sequence when the gaps are unequal. -/
namespace FarTerm

theorem reflected {b c : ℤ → ℝ} {p m d L : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
    (endval : b L=1) (supp : ∀ i > L, b i=0) (short : d < 2*m) :
    1 ≤ 4*t ∧ p+d-m < m ∧
    ∃ k : ℕ, 2 ≤ k ∧ (k:ℤ)*(d-m) ≤ d-p ∧ d-p-(k:ℤ)*(d-m) ≤ L ∧
      b (L-(d-p-(k:ℤ)*(d-m)))=1 := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  let B := fun n => b (L-n)
  let C := fun n => c (L+d-n)
  have r : 0 < d-m ∧ d-m < d-p ∧ d-p < d ∧ 2*(d-m) < d ∧ 0 < t ∧ 2*t < 1 ∧
      (∀ i, 0 ≤ B i) ∧ (∀ i < 0, B i = 0) ∧ B 0=1 ∧
      (∀ n, C n=0 ∨ C n=1) ∧
      (∀ n, C n=B n+t*B (n-(d-p))+B (n-(d-m))+B (n-d)) := by
    refine ⟨by omega,by omega,by omega,by omega,tp,(ThreeMarks.second h).1,
      fun _ => nn _,fun i hi => supp _ (by omega),by simpa only [B,sub_zero] using endval,
      fun _ => bit _,?_⟩
    intro n
    unfold B C
    rw [row,show L+d-n=L-(n-d) by omega,show L-(n-d)-p=L-(n-(d-p)) by omega,
      show L-(n-d)-m=L-(n-(d-m)) by omega,show L-(n-d)-d=L-n by omega]
    ring
  have a := gap r
  have neq : p ≠ 2*m-d := by
    intro e
    have v := (ThreeMarks.force h).1
    rw [← e,(ThreeMarks.seeds h).2.2.1] at v
    linarith only [v,tp]
  obtain ⟨k,hk,le,u⟩ := earlier r
  refine ⟨quarter r,by omega,k,hk,le,?_,u⟩
  by_contra! bad
  unfold B at u
  rw [neg _ (by omega)] at u
  norm_num at u

end FarTerm

/- Exact interval certificates for the unequal gaps.
An endpoint is a natural numerator in units of 10⁻⁴. The two tests are
for zero and one respectively. All rounding is checked by cross products. -/
namespace DigitBoxes


theorem both {r q x : ℝ} {u a : ℕ}
    (p : (u:ℝ) ≤ 10000*r) (s : (a:ℝ) ≤ 10000*x) (e : q=r*x) :
    ((u*a:ℕ):ℝ) ≤ 100000000*q := by
  rw [Nat.cast_mul,e]
  linarith only [mul_le_mul p s (Nat.cast_nonneg a) ((Nat.cast_nonneg u).trans p)]

theorem both' {r q x : ℝ} {u a : ℕ}
    (p : 10000*r ≤ (u:ℝ)) (s : 10000*x ≤ (a:ℝ))
    (rp : 0 < r) (e : q=r*x) :
    100000000*q ≤ ((u*a:ℕ):ℝ) := by
  rw [Nat.cast_mul,e]
  linarith only [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 10000*r),
    mul_le_mul_of_nonneg_right p (Nat.cast_nonneg a : 0 ≤ (a:ℝ))]

theorem project {r q x y z w : ℝ} {R S Q T : ℕ}
    (rp : 0 < r) (qp : 0 < q)
    (rr : (((R:ℕ):ℝ) ≤ 10000*r ∧ 10000*r ≤ ((S:ℕ):ℝ)))
    (qq : (((Q:ℕ):ℝ) ≤ 10000*q ∧ 10000*q ≤ ((T:ℕ):ℝ)))
    (digit : r*x+q*y+z+w=0 ∨ r*x+q*y+z+w=1)
    {A B C D : List (ℕ × ℕ)}
    (hx : (∃ a ∈ A, (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2))
    (hy : (∃ a ∈ B, (a.1:ℝ) ≤ 10000*y ∧ 10000*y ≤ a.2))
    (hz : (∃ a ∈ C, (a.1:ℝ) ≤ 10000*z ∧ 10000*z ≤ a.2))
    (hw : (∃ a ∈ D, (a.1:ℝ) ≤ 10000*w ∧ 10000*w ≤ a.2))
    (E : List (ℕ × ℕ))
    (cert : (A.all fun a => B.all fun b => C.all fun c => D.all fun d =>
      let l := Q*b.1 + 10000*(c.1 + d.1)
      let h := T*b.2 + 10000*(c.2 + d.2)
      let m := R*a.1 + l
      let n := S*a.2 + h
      (decide (0 < m) || E.any fun e => e.1 == 0) &&
      (decide (100000000 < m) || decide (n < 100000000) ||
        E.any fun e =>
          (decide (e.1 ≤ a.1) || decide (S*e.1 + h ≤ 100000000)) &&
          (decide (a.2 ≤ e.2) || decide (100000000 ≤ R*e.2 + l)))) = true) :
    (∃ a ∈ E, (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) := by
  obtain ⟨a,am,al,ah⟩ := hx
  obtain ⟨b,bm,bl,bh⟩ := hy
  obtain ⟨c,cm,cl,ch⟩ := hz
  obtain ⟨d,dm,dl,dh⟩ := hw
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert a am) b bm) c cm) d dm
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at check
  let l := Q*b.1 + 10000*(c.1 + d.1)
  let h := T*b.2 + 10000*(c.2 + d.2)
  have lo : (l:ℝ) ≤ 100000000*(q*y+z+w) := by
    have u := both qq.1 bl rfl
    unfold l
    rw [Nat.cast_add,Nat.cast_mul 10000,Nat.cast_add]
    norm_num only [Nat.cast_ofNat]
    linarith only [u,cl,dl]
  have hi : 100000000*(q*y+z+w) ≤ (h:ℝ) := by
    have u := both' qq.2 bh qp rfl
    unfold h
    rw [Nat.cast_add,Nat.cast_mul 10000,Nat.cast_add]
    norm_num only [Nat.cast_ofNat]
    linarith only [u,ch,dh]
  have low := both rr.1 al rfl
  have high := both' rr.2 ah rp rfl
  rcases digit with bit|bit
  · rcases check.1 with ng|⟨e,em,el⟩
    · have n : (0:ℝ) < ((R*a.1+l:ℕ):ℝ) := by exact_mod_cast ng
      rw [Nat.cast_add] at n
      linarith only [bit,n,lo,low]
    have k : x=0 := by
      have g : 0 ≤ 10000*x := (Nat.cast_nonneg a.1).trans al
      by_contra ne
      have u : 0 < x := lt_of_le_of_ne (by linarith only [g]) (Ne.symm ne)
      linarith only [mul_pos rp u,bit,lo,Nat.cast_nonneg l (α:=ℝ)]
    exact ⟨e,em,by simp [k,el]⟩
  rcases check.2 with (big|small)|⟨e,em,le,ge⟩
  · have n : (100000000:ℝ) < ((R*a.1+l:ℕ):ℝ) := by exact_mod_cast big
    rw [Nat.cast_add] at n
    linarith only [bit,n,lo,low]
  · have n : ((S*a.2+h:ℕ):ℝ) < 100000000 := by exact_mod_cast small
    rw [Nat.cast_add] at n
    linarith only [bit,n,hi,high]
  refine ⟨e,em,?_,?_⟩
  · rcases le with u|u
    · exact le_trans (Nat.cast_le.mpr u) al
    have n : ((S*e.1+h:ℕ):ℝ) ≤ 100000000 := by exact_mod_cast u
    rw [Nat.cast_add,Nat.cast_mul] at n
    apply le_of_mul_le_mul_left _ rp
    linarith only [bit,n,hi,mul_le_mul_of_nonneg_right rr.2 (Nat.cast_nonneg e.1 : 0 ≤ (e.1:ℝ))]
  · rcases ge with u|u
    · exact le_trans ah (Nat.cast_le.mpr u)
    have n : (100000000:ℝ) ≤ ((R*e.2+l:ℕ):ℝ) := by exact_mod_cast u
    rw [Nat.cast_add,Nat.cast_mul] at n
    apply le_of_mul_le_mul_left _ rp
    linarith only [bit,n,lo,mul_le_mul_of_nonneg_right rr.1 (Nat.cast_nonneg e.2 : 0 ≤ (e.2:ℝ))]




theorem rule0 {t x y z w : ℝ} {U V : ℕ} (tp : 0 < t)
    (lim : (((U:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((V:ℕ):ℝ)))
    (digit : (x+t*y+z+w=0 ∨ x+t*y+z+w=1))
    {A B C D : List (ℕ × ℕ)}
    (hx : (∃ a ∈ A, (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2))
    (hy : (∃ a ∈ B, (a.1:ℝ) ≤ 10000*y ∧ 10000*y ≤ a.2))
    (hz : (∃ a ∈ C, (a.1:ℝ) ≤ 10000*z ∧ 10000*z ≤ a.2))
    (hw : (∃ a ∈ D, (a.1:ℝ) ≤ 10000*w ∧ 10000*w ≤ a.2))
    (E : List (ℕ × ℕ))
    (cert : (A.all fun a => B.all fun b => C.all fun c => D.all fun d =>
      let l := U*b.1 + 10000*(c.1 + d.1)
      let h := V*b.2 + 10000*(c.2 + d.2)
      let m := 10000*a.1 + l
      let n := 10000*a.2 + h
      (decide (0 < m) || E.any fun e => e.1 == 0) &&
      (decide (100000000 < m) || decide (n < 100000000) ||
        E.any fun e =>
          (decide (e.1 ≤ a.1) || decide (10000*e.1 + h ≤ 100000000)) &&
          (decide (a.2 ≤ e.2) || decide (100000000 ≤ 10000*e.2 + l)))) = true) :
    (∃ a ∈ E, (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) := by
  exact project (R:=10000) (S:=10000) (Q:=U) (T:=V)
    (r:=1) (q:=t)
    one_pos tp (by norm_num) lim (by simpa only [one_mul] using digit) hx hy hz hw E cert

theorem rule1 {t x y z w : ℝ} {U V : ℕ} (tp : 0 < t)
    (lim : (((U:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((V:ℕ):ℝ)))
    (digit : (y+t*x+z+w=0 ∨ y+t*x+z+w=1))
    {A B C D : List (ℕ × ℕ)}
    (hx : (∃ a ∈ A, (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2))
    (hy : (∃ a ∈ B, (a.1:ℝ) ≤ 10000*y ∧ 10000*y ≤ a.2))
    (hz : (∃ a ∈ C, (a.1:ℝ) ≤ 10000*z ∧ 10000*z ≤ a.2))
    (hw : (∃ a ∈ D, (a.1:ℝ) ≤ 10000*w ∧ 10000*w ≤ a.2))
    (E : List (ℕ × ℕ))
    (cert : (A.all fun a => B.all fun b => C.all fun c => D.all fun d =>
      let l := 10000*b.1 + 10000*(c.1 + d.1)
      let h := 10000*b.2 + 10000*(c.2 + d.2)
      let m := U*a.1 + l
      let n := V*a.2 + h
      (decide (0 < m) || E.any fun e => e.1 == 0) &&
      (decide (100000000 < m) || decide (n < 100000000) ||
        E.any fun e =>
          (decide (e.1 ≤ a.1) || decide (V*e.1 + h ≤ 100000000)) &&
          (decide (a.2 ≤ e.2) || decide (100000000 ≤ U*e.2 + l)))) = true) :
    (∃ a ∈ E, (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) := by
  exact project (R:=U) (S:=V) (Q:=10000) (T:=10000)
    (r:=t) (q:=1)
    tp one_pos lim (by norm_num) (by simpa only [one_mul,add_comm (t*x) y] using digit) hx hy hz hw E cert

theorem swap2 {x y z w t : ℝ}
    (h : x+t*y+z+w=0 ∨ x+t*y+z+w=1) : z+t*y+x+w=0 ∨ z+t*y+x+w=1 := by
  rwa [show z+t*y+x+w=x+t*y+z+w by ring]

theorem swap3 {x y z w t : ℝ}
    (h : x+t*y+z+w=0 ∨ x+t*y+z+w=1) : w+t*y+z+x=0 ∨ w+t*y+z+x=1 := by
  rwa [show w+t*y+z+x=x+t*y+z+w by ring]

theorem divide {x : ℝ} {i j : ℕ × ℕ}
    (h : (∃ a ∈ [i,j], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2))
    (f : (∃ a ∈ [i], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) → False)
    (g : (∃ a ∈ [j], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) → False) :
    False := by
  obtain ⟨a,u,v⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl
  · exact f ⟨_,List.mem_singleton_self _,v⟩
  · exact g ⟨_,List.mem_singleton_self _,v⟩

theorem empty_box {x : ℝ} (h : (∃ a ∈ ([] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2)) : False := by
  obtain ⟨a,u,_⟩ := h
  exact List.not_mem_nil u


theorem divide3 {x : ℝ} {i j k : ℕ × ℕ}
    (h : (∃ a ∈ [i,j,k], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2))
    (f : (∃ a ∈ [i], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) → False)
    (g : (∃ a ∈ [j], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) → False)
    (r : (∃ a ∈ [k], (a.1:ℝ) ≤ 10000*x ∧ 10000*x ≤ a.2) → False) :
    False := by
  obtain ⟨a,u,v⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl
  · exact f ⟨_,List.mem_singleton_self _,v⟩
  · exact g ⟨_,List.mem_singleton_self _,v⟩
  · exact r ⟨_,List.mem_singleton_self _,v⟩

end DigitBoxes

/- Lifting to triples. The coordinates are translated by six to be nonnegative.
It is legitimate to give two different triples the same coefficient. -/
namespace DigitBoxes

theorem small {p m d : ℤ} (hp : 0 < p) (hm : m < d) (hs : p+d-m < m)
    (i j k n : ℕ)
    (sign : (decide (i+j+k ≤ 18+n) && decide (j+k ≤ 12) && decide (j+2*k ≤ 18) &&
      decide (i+j+k+(j+k)+(j+2*k) < 48+n))=true) :
    ((i:ℤ)-6)*p+((j:ℤ)-6)*m+((k:ℤ)-6)*d < (n:ℤ)*p := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at sign
  have a := mul_nonpos_of_nonpos_of_nonneg
    (show (i:ℤ)+j+k-18-n ≤ 0 by omega) (show 0 ≤ p-1 by omega)
  have b := mul_nonpos_of_nonpos_of_nonneg
    (show (j:ℤ)+k-12 ≤ 0 by omega) (show 0 ≤ m-(d-m)-p-1 by omega)
  have c := mul_nonpos_of_nonpos_of_nonneg
    (show (j:ℤ)+2*k-18 ≤ 0 by omega) (show 0 ≤ d-m-1 by omega)
  have e : (i:ℤ)+j+k+(j+k)+(j+2*k)<48+n := by omega
  linarith only [a,b,c,e]

theorem lift {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
    (hs : p+d-m < m)
    (solve : ∀
    (B : ℕ → ℕ → ℕ → ℝ)
    (_ : (∃ a ∈ ([(10000,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 6 6 6) ∧ 10000*(B 6 6 6) ≤ a.2))
    (_ : ∀ i j k, (∃ a ∈ ([(0,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B i j k) ∧ 10000*(B i j k) ≤ a.2))
    (_ : ∀ i j k, (decide (i+j+k ≤ 19) && decide (j+k ≤ 12) && decide (j+2*k ≤ 18) && decide (i+j+k+(j+k)+(j+2*k) < 49)) = true →
      (∃ a ∈ ([(0,0),(10000,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B i j k) ∧ 10000*(B i j k) ≤ a.2))
    (_ : ∀ i j k, (decide (i+j+k ≤ 18) && decide (j+k ≤ 12) && decide (j+2*k ≤ 18) && decide (i+j+k+(j+k)+(j+2*k) < 48)) = true →
      (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B i j k) ∧ 10000*(B i j k) ≤ a.2))
    (_ : ∀ i j k : ℕ, (B (i+1) (j+1) (k+1)+t*B i (j+1) (k+1)+B (i+1) j (k+1)+B (i+1) (j+1) k=0 ∨ B (i+1) (j+1) (k+1)+t*B i (j+1) (k+1)+B (i+1) j (k+1)+B (i+1) (j+1) k=1))
    (_ : (∃ a ∈ ([(10000,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 6 8 5) ∧ 10000*(B 6 8 5) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 6 7 6) ∧ 10000*(B 6 7 6) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 6 6 7) ∧ 10000*(B 6 6 7) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 6 8 6) ∧ 10000*(B 6 8 6) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 7 8 6) ∧ 10000*(B 7 8 6) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 8 6 5) ∧ 10000*(B 8 6 5) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 8 5 6) ∧ 10000*(B 8 5 6) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 8 7 5) ∧ 10000*(B 8 7 5) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 7 7 5) ∧ 10000*(B 7 7 5) ≤ a.2))
    (_ : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(B 8 8 4) ∧ 10000*(B 8 8 4) ≤ a.2)), False) :
    False := by
  have ⟨pp,pm,md,tp,ts,nt,nu,nn,neg,start,bit,row⟩ := And.intro h.1 h.2
  let N (i j k : ℕ) := ((i:ℤ)-6)*p+((j:ℤ)-6)*m+((k:ℤ)-6)*d
  obtain ⟨s0,s1,_,_,s4,_,s6,s7⟩ := ThreeMarks.seeds h
  have b3 := (ThreeMarks.second h).2.2.2
  obtain ⟨f0,_,_,f3,f4,_⟩ := ThreeMarks.force h
  have v := (ThreeMarks.level h).1
  refine solve (fun i j k => b (N i j k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [N,start]
  · intro i j k
    refine ⟨_,List.mem_singleton_self _,?_⟩
    norm_num only [Nat.cast_zero,Nat.cast_ofNat]
    constructor
    · linarith only [nn (N i j k)]
    · linarith only [ThreeMarks.top h (N i j k)]
  · intro i j k z
    have u : N i j k < p := by simpa only [Nat.cast_one,one_mul] using small pp md hs i j k 1 z
    rcases ThreeMarks.early h _ u with e|e
    · refine ⟨(0,0),by simp,?_⟩
      norm_num [e]
    · refine ⟨(10000,10000),by simp,?_⟩
      norm_num [e]
  · intro i j k z
    have u : N i j k < 0 := by simpa only [Nat.cast_zero,zero_mul] using small pp md hs i j k 0 z
    norm_num [neg _ u]
  · intro i j k
    have v := bit (N (i+1) (j+1) (k+1))
    rwa [row,
      show N (i+1) (j+1) (k+1)-p=N i (j+1) (k+1) by unfold N;push_cast;ring,
      show N (i+1) (j+1) (k+1)-m=N (i+1) j (k+1) by unfold N;push_cast;ring,
      show N (i+1) (j+1) (k+1)-d=N (i+1) (j+1) k by unfold N;push_cast;ring] at v
  · rw [show N 6 8 5=2*m-d by unfold N;push_cast;ring,f0]
    norm_num
  · rw [show N 6 7 6=m by unfold N;push_cast;ring,s0]
    norm_num
  · rw [show N 6 6 7=d by unfold N;push_cast;ring,s1]
    norm_num
  · rw [show N 6 8 6=2*m by unfold N;push_cast;ring,f4]
    norm_num
  · rw [show N 7 8 6=p+2*m by unfold N;push_cast;ring,f3]
    norm_num
  · rw [show N 8 6 5=2*p-d by unfold N;push_cast;ring,s7]
    norm_num
  · rw [show N 8 5 6=2*p-m by unfold N;push_cast;ring,s6]
    norm_num
  · rw [show N 8 7 5=2*p+m-d by unfold N;push_cast;ring,b3]
    norm_num
  · rw [show N 7 7 5=p+m-d by unfold N;push_cast;ring,s4]
    norm_num
  · rw [show N 8 8 4=2*p+2*m-2*d by unfold N;push_cast;ring,v]
    norm_num

end DigitBoxes

namespace DigitBoxes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem certificates {t : ℝ} (tp : 0 < t) (low : 1 ≤ 4*t) (high : 8*t ≤ 3)
    (b : ℕ → ℕ → ℕ → ℝ)
    (unit0 : (∃ a ∈ ([(10000,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 6 6 6) ∧ 10000*(b 6 6 6) ≤ a.2))
    (free : ∀ i j k, (∃ a ∈ ([(0,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b i j k) ∧ 10000*(b i j k) ≤ a.2))
    (early : ∀ i j k, (decide (i+j+k ≤ 19) && decide (j+k ≤ 12) && decide (j+2*k ≤ 18) && decide (i+j+k+(j+k)+(j+2*k) < 49)) = true →
      (∃ a ∈ ([(0,0),(10000,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b i j k) ∧ 10000*(b i j k) ≤ a.2))
    (neg : ∀ i j k, (decide (i+j+k ≤ 18) && decide (j+k ≤ 12) && decide (j+2*k ≤ 18) && decide (i+j+k+(j+k)+(j+2*k) < 48)) = true →
      (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b i j k) ∧ 10000*(b i j k) ≤ a.2))
    (bit : ∀ i j k : ℕ, (b (i+1) (j+1) (k+1)+t*b i (j+1) (k+1)+b (i+1) j (k+1)+b (i+1) (j+1) k=0 ∨ b (i+1) (j+1) (k+1)+t*b i (j+1) (k+1)+b (i+1) j (k+1)+b (i+1) (j+1) k=1))
    (s0 : (∃ a ∈ ([(10000,10000)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 6 8 5) ∧ 10000*(b 6 8 5) ≤ a.2))
    (s1 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 6 7 6) ∧ 10000*(b 6 7 6) ≤ a.2))
    (s2 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 6 6 7) ∧ 10000*(b 6 6 7) ≤ a.2))
    (s3 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 6 8 6) ∧ 10000*(b 6 8 6) ≤ a.2))
    (s4 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 7 8 6) ∧ 10000*(b 7 8 6) ≤ a.2))
    (s5 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 8 6 5) ∧ 10000*(b 8 6 5) ≤ a.2))
    (s6 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 8 5 6) ∧ 10000*(b 8 5 6) ≤ a.2))
    (s7 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 8 7 5) ∧ 10000*(b 8 7 5) ≤ a.2))
    (s8 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 7 7 5) ∧ 10000*(b 7 7 5) ≤ a.2))
    (s9 : (∃ a ∈ ([(0,0)] : List (ℕ × ℕ)), (a.1:ℝ) ≤ 10000*(b 8 8 4) ∧ 10000*(b 8 8 4) ≤ a.2)) : False :=
  have a0 := free 4 3 8
  have a1 := free 4 4 8
  have a2 := free 4 5 8
  have a3 := free 4 7 7
  have a4 := free 4 7 8
  have a5 := free 4 8 7
  have a6 := free 4 9 6
  have a7 := neg 5 2 8 rfl
  have a8 := neg 5 3 7 rfl
  have a9 := free 5 3 8
  have a10 := neg 5 4 7 rfl
  have a11 := free 5 4 8
  have a12 := free 5 5 7
  have a13 := free 5 5 8
  have a14 := free 5 5 9
  have a15 := free 5 6 7
  have a16 := free 5 6 8
  have a17 := free 5 7 6
  have a18 := free 5 7 7
  have a19 := free 5 7 8
  have a20 := free 5 7 9
  have a21 := free 5 8 6
  have a22 := free 5 8 7
  have a23 := free 5 8 8
  have a24 := free 5 9 5
  have a25 := free 5 9 6
  have a26 := free 5 9 7
  have a27 := neg 6 2 8 rfl
  have a28 := neg 6 3 7 rfl
  have a29 := free 6 3 8
  have a30 := neg 6 4 7 rfl
  have a31 := free 6 4 8
  have a32 := free 6 4 9
  have a33 := neg 6 5 6 rfl
  have a34 := free 6 5 7
  have a35 := free 6 5 8
  have a36 := free 6 5 9
  have a37 := free 6 6 8
  have a38 := free 6 6 9
  have a39 := neg 6 7 5 rfl
  have a40 := free 6 7 7
  have a41 := free 6 7 8
  have a42 := free 6 7 9
  have a43 := free 6 8 7
  have a44 := free 6 8 8
  have a45 := free 6 8 9
  have a46 := free 6 9 4
  have a47 := free 6 9 5
  have a48 := free 6 9 6
  have a49 := free 6 9 7
  have a50 := free 6 9 8
  have a51 := free 7 1 9
  have a52 := neg 7 2 8 rfl
  have a53 := neg 7 3 7 rfl
  have a54 := free 7 3 8
  have a55 := free 7 3 9
  have a56 := neg 7 4 7 rfl
  have a57 := free 7 4 8
  have a58 := free 7 4 9
  have a59 := neg 7 5 6 rfl
  have a60 := free 7 5 7
  have a61 := free 7 5 8
  have a62 := free 7 5 9
  have a63 := neg 7 6 5 rfl
  have a64 := free 7 6 6
  have a65 := free 7 6 7
  have a66 := free 7 6 8
  have a67 := free 7 6 9
  have a68 := free 7 7 6
  have a69 := free 7 7 7
  have a70 := free 7 7 8
  have a71 := free 7 7 9
  have a72 := early 7 8 4 rfl
  have a73 := free 7 8 5
  have a74 := free 7 8 7
  have a75 := free 7 8 8
  have a76 := free 7 8 9
  have a77 := early 7 9 3 rfl
  have a78 := free 7 9 4
  have a79 := free 7 9 5
  have a80 := free 7 9 6
  have a81 := free 7 9 7
  have a82 := free 7 9 8
  have a83 := neg 8 0 9 rfl
  have a84 := neg 8 1 8 rfl
  have a85 := free 8 1 9
  have a86 := neg 8 2 8 rfl
  have a87 := free 8 2 9
  have a88 := neg 8 3 7 rfl
  have a89 := free 8 3 8
  have a90 := free 8 3 9
  have a91 := early 8 4 7 rfl
  have a92 := free 8 4 8
  have a93 := free 8 4 9
  have a94 := free 8 5 7
  have a95 := free 8 5 8
  have a96 := free 8 5 9
  have a97 := free 8 6 6
  have a98 := free 8 6 7
  have a99 := free 8 6 8
  have a100 := free 8 6 9
  have a101 := early 8 7 4 rfl
  have a102 := free 8 7 6
  have a103 := free 8 7 7
  have a104 := free 8 7 8
  have a105 := free 8 7 9
  have a106 := early 8 8 3 rfl
  have a107 := free 8 8 5
  have a108 := free 8 8 6
  have a109 := free 8 8 7
  have a110 := free 8 8 8
  have a111 := free 8 8 9
  have a112 := early 8 9 2 rfl
  have a113 := free 8 9 3
  have a114 := free 8 9 4
  have a115 := free 8 9 5
  have a116 := free 8 9 6
  have a117 := free 8 9 7
  have a118 := free 8 9 8
  have a119 := neg 9 0 9 rfl
  have a120 := neg 9 1 8 rfl
  have a121 := free 9 1 9
  have a122 := early 9 2 8 rfl
  have a123 := free 9 2 9
  have a124 := early 9 3 7 rfl
  have a125 := free 9 3 8
  have a126 := free 9 3 9
  have a127 := early 9 4 6 rfl
  have a128 := free 9 4 7
  have a129 := free 9 4 8
  have a130 := free 9 4 9
  have a131 := early 9 5 5 rfl
  have a132 := free 9 5 6
  have a133 := free 9 5 7
  have a134 := free 9 5 8
  have a135 := free 9 5 9
  have a136 := early 9 6 4 rfl
  have a137 := free 9 6 5
  have a138 := free 9 6 6
  have a139 := free 9 6 7
  have a140 := free 9 6 8
  have a141 := free 9 6 9
  have a142 := early 9 7 3 rfl
  have a143 := free 9 7 4
  have a144 := free 9 7 5
  have a145 := free 9 7 6
  have a146 := free 9 7 7
  have a147 := free 9 7 8
  have a148 := early 9 8 2 rfl
  have a149 := free 9 8 3
  have a150 := free 9 8 4
  have a151 := free 9 8 5
  have a152 := free 9 8 6
  have a153 := free 9 8 7
  have a154 := early 9 9 1 rfl
  have a155 := free 9 9 2
  have a156 := free 9 9 3
  have a157 := free 9 9 4
  have a158 := free 9 9 5
  have a159 := free 9 9 6
  have a160 := free 9 9 7
  have a161 := early 10 0 9 rfl
  have a162 := early 10 1 8 rfl
  have a163 := free 10 1 9
  have a164 := early 10 2 7 rfl
  have a165 := free 10 2 8
  have a166 := free 10 2 9
  have a167 := early 10 3 6 rfl
  have a168 := free 10 3 7
  have a169 := free 10 3 8
  have a170 := free 10 3 9
  have a171 := early 10 4 5 rfl
  have a172 := free 10 4 6
  have a173 := free 10 4 7
  have a174 := free 10 4 8
  have a175 := free 10 4 9
  have a176 := early 10 5 4 rfl
  have a177 := free 10 5 5
  have a178 := free 10 5 6
  have a179 := free 10 5 7
  have a180 := free 10 5 8
  have a181 := free 10 5 9
  have a182 := early 10 6 3 rfl
  have a183 := free 10 6 4
  have a184 := free 10 6 5
  have a185 := free 10 6 6
  have a186 := free 10 6 7
  have a187 := free 10 6 8
  have a188 := free 10 6 9
  have a189 := early 10 7 2 rfl
  have a190 := free 10 7 3
  have a191 := free 10 7 4
  have a192 := free 10 7 5
  have a193 := free 10 7 6
  have a194 := free 10 7 7
  have a195 := free 10 7 8
  have a196 := early 10 8 1 rfl
  have a197 := free 10 8 2
  have a198 := free 10 8 3
  have a199 := free 10 8 4
  have a200 := free 10 8 5
  have a201 := free 10 8 6
  have a202 := free 10 8 7
  have a203 := early 10 9 0 rfl
  have a204 := free 10 9 1
  have a205 := free 10 9 2
  have a206 := free 10 9 3
  have a207 := free 10 9 4
  have a208 := free 10 9 5
  have a209 := free 10 9 6
  have a210 := early 11 1 7 rfl
  have a211 := early 11 2 6 rfl
  have a212 := free 11 2 7
  have a213 := early 11 3 5 rfl
  have a214 := free 11 3 6
  have a215 := free 11 3 7
  have a216 := early 11 4 4 rfl
  have a217 := free 11 4 5
  have a218 := free 11 4 6
  have a219 := free 11 4 7
  have a220 := early 11 5 3 rfl
  have a221 := free 11 5 4
  have a222 := free 11 5 5
  have a223 := free 11 5 6
  have a224 := free 11 5 7
  have a225 := early 11 6 2 rfl
  have a226 := free 11 6 3
  have a227 := free 11 6 4
  have a228 := free 11 6 5
  have a229 := free 11 6 6
  have a230 := free 11 6 7
  have a231 := early 11 7 1 rfl
  have a232 := free 11 7 2
  have a233 := free 11 7 3
  have a234 := free 11 7 4
  have a235 := free 11 7 5
  have a236 := free 11 7 6
  have a237 := early 11 8 0 rfl
  have a238 := free 11 8 1
  have a239 := free 11 8 2
  have a240 := free 11 8 3
  have a241 := free 11 8 4
  have a242 := free 11 8 5
  have a243 := free 11 8 6
  have box0 : (((2500:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((2575:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(7425,7500),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(7425,7500),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(7425,7500),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(7425,7500),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 8 8 2) a156 b2 b1 b0 [(0,2575),(7425,8144),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(7425,7500)] rfl
    have b7 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(7425,10000)] rfl
    have b8 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 8 7 3) a150 s9 b3 b1 [(0,0),(2500,2575),(10000,10000)] rfl
    have b10 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b11 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(7425,10000)] rfl
    have b12 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(7425,7500)] rfl
    have b13 := rule0 tp lim (bit 7 5 5) a97 b6 s6 s5 [(8068,8144)] rfl
    have b14 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(7425,7500),(10000,10000)] rfl
    have b15 := rule0 tp lim (bit 8 6 4) a144 s7 b4 b3 [(0,0),(2500,2575),(10000,10000)] rfl
    have b16 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b17 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b18 := rule0 tp lim (bit 6 6 5) a68 s1 b6 s8 [(2500,2575)] rfl
    have b19 := rule0 tp lim (bit 7 4 6) a94 b11 a91 s6 [(0,0),(7425,8144),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 7 7 4) a107 b12 s7 s9 [(8068,8144)] rfl
    have b21 := rule0 tp lim (bit 8 5 5) a138 b13 b8 b4 [(7902,7983)] rfl
    have b22 := rule0 tp lim (bit 4 6 6) a18 a3 b16 b10 [(0,0),(7425,10000)] rfl
    have b23 := rule0 tp lim (bit 6 5 6) a65 s2 b11 b6 [(2500,2575)] rfl
    have b24 := rule0 tp lim (bit 6 8 4) a79 b17 b12 b7 [(2500,2575)] rfl
    have b25 := rule0 tp lim (swap3 (bit 6 8 4)) b7 a47 b12 a79 [(0,0)] rfl
    have b26 := rule0 tp lim (bit 7 6 5) a102 b18 b13 s7 [(1192,1307)] rfl
    have b27 := rule0 tp lim (swap3 (bit 8 7 4)) b9 b20 a144 a151 [(0,0),(2500,2575)] rfl
    have b28 := rule0 tp lim (bit 5 6 6) a40 b22 s2 s1 [(0,0),(7425,8144),(10000,10000)] rfl
    have b29 := rule0 tp lim (bit 7 5 6) a98 b23 b19 b13 [(1192,1307)] rfl
    have b30 := rule0 tp lim (swap2 (bit 7 5 6)) b19 a65 a98 b13 [(0,0)] rfl
    have b31 := rule0 tp lim (swap3 (bit 7 8 4)) a114 b24 b20 a115 [(0,1307)] rfl
    have b32 := rule0 tp lim (bit 8 6 5) a145 b26 b21 b15 [(1680,1800)] rfl
    have b33 := rule0 tp lim (swap3 (bit 8 6 5)) b15 a102 b21 a145 [(0,0)] rfl
    have b34 := rule0 tp lim (bit 5 8 5) a48 a25 s3 b17 [(0,0),(7425,10000)] rfl
    have b35 := rule0 tp lim (bit 6 6 6) a69 b28 b23 b18 [(2275,2500),(2752,3144),(4850,5000)] rfl
    have b36 := rule0 tp lim (bit 7 7 5) a108 s4 b26 b20 [(549,740)] rfl
    have b37 := rule0 tp lim (bit 6 8 5) a80 b34 s4 b24 [(4850,5644),(7425,7500)] rfl
    have b38 := rule0 tp lim (bit 6 7 6) a74 a43 b35 s4 [(2425,7725)] rfl
    have b39 := rule0 tp lim (swap2 (bit 6 8 6)) b38 a49 a81 b37 [(2425,5150)] rfl
    have b40 := rule0 tp lim (bit 7 8 3) b31 b25 s9 b2 [(0,0)] rfl
    have b41 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b4 b33 [(0,0),(10000,10000)] rfl
    have b42 := rule0 tp lim (bit 8 8 3) a157 b40 b9 b5 [(0,75),(1856,2575),(4850,10000)] rfl
    have b43 := rule0 tp lim (bit 8 4 6) a133 b30 b14 b8 [(0,0),(2500,2575),(10000,10000)] rfl
    have b44 := rule0 tp lim (bit 8 7 4) a151 b20 b33 b9 [(5327,5483),(7902,7983)] rfl
    have b45 := rule0 tp lim (bit 7 8 4) a115 b24 b20 b40 [(1192,1307)] rfl
    have b46 := rule0 tp lim (bit 8 5 6) a139 b29 b43 b21 [(1680,1800)] rfl
    have b47 := rule0 tp lim (swap3 (bit 8 8 4)) b42 a115 b44 a158 [(0,75),(1856,2575)] rfl
    have b48 := rule0 tp lim (bit 7 8 5) a116 b37 b36 b45 [(6021,6403),(6499,7047)] rfl
    divide3 b35
      (fun b49 =>
        have b50 := rule1 tp lim (bit 6 6 6) b28 b49 b23 b18 [(10000,10000)] rfl
        have b51 := rule1 tp lim (bit 6 7 6) a43 b39 b49 s4 [(9126,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b51 a22 b50 s3 [] rfl))
      (fun b53 =>
        have b54 := rule1 tp lim (bit 6 6 6) b28 b53 b23 b18 [(7425,8144)] rfl
        have b55 := rule1 tp lim (bit 6 7 6) a43 b39 b53 s4 [(6625,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b55 a22 b54 s3 [] rfl))
      (fun b57 =>
        have b58 := rule1 tp lim (bit 6 6 6) b28 b57 b23 b18 [(0,0)] rfl
        have b59 := rule0 tp lim (bit 7 6 6) a103 b57 b29 b26 [(6098,6404)] rfl
        have b60 := rule0 tp lim (bit 5 7 6) a43 a22 b58 s3 [(0,0),(7425,10000)] rfl
        have b61 := rule0 tp lim (bit 8 6 6) a146 b59 b46 b32 [(4750,5116)] rfl
        have b62 := rule0 tp lim (bit 7 7 6) a109 b39 b59 b36 [(1529,2747)] rfl
        have b63 := rule0 tp lim (bit 6 7 6) a74 b60 b57 s4 [(2425,3294),(5000,5150)] rfl
        divide b27
          (fun b64 =>
            have b65 := rule0 tp lim (bit 8 7 4) a151 b20 b33 b64 [(7902,7983)] rfl
            have b66 := rule0 tp lim (bit 8 8 4) a158 b45 b65 a157 [(0,1800)] rfl
            have b67 := rule0 tp lim (bit 8 7 5) a152 b36 b32 b65 [(26,281)] rfl
            have b68 := rule0 tp lim (bit 8 8 5) a159 b48 b67 b66 [(6104,8469)] rfl
            have b69 := rule0 tp lim (bit 8 7 6) a153 b62 b61 b67 [(3895,4842)] rfl
            have b70 := rule1 tp lim (bit 8 8 6) a117 a160 b69 b68 [(0,4)] rfl
            have b71 := rule0 tp lim (swap2 (bit 8 8 6)) b69 a117 a160 b68 [(3895,3896)] rfl
            have b72 := rule0 tp lim (swap3 (bit 8 8 6)) b68 a117 b69 a160 [(6104,6105)] rfl
            have b73 := rule1 tp lim (bit 8 7 6) b62 b71 b61 b67 [(2745,2747)] rfl
            have b74 := rule1 tp lim (bit 8 8 5) b48 b72 b67 b66 [(7044,7047)] rfl
            have b75 := rule1 tp lim (bit 7 7 6) b63 b73 b59 b36 [(2425,2432)] rfl
            have b76 := rule1 tp lim (bit 7 8 6) a81 b70 b73 b74 [(784,844)] rfl
            have b77 := rule1 tp lim (bit 6 7 6) a43 b75 b57 s4 [(9972,10000)] rfl
            have b78 := rule1 tp lim (bit 6 8 6) a49 b76 b63 b37 [(846,7764)] rfl
            empty_box (rule0 tp lim (bit 5 8 6) b78 a26 b77 a48 [] rfl))
          (fun b80 =>
            have b81 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b41 b80 [(7425,7500)] rfl
            have b82 := rule0 tp lim (swap3 (bit 8 8 3)) a156 b31 b80 b47 [(4513,5644),(7013,7500)] rfl
            empty_box (rule0 tp lim (bit 8 8 2) b82 a113 b81 a155 [] rfl)))
  have box1 : (((2575:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((2650:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(7350,7425),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(7350,7425),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(7350,7425),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(7350,7425),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 8 8 2) a156 b2 b1 b0 [(0,2650),(7350,8108),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(7350,7425)] rfl
    have b7 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(7350,10000)] rfl
    have b8 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 8 7 3) a150 s9 b3 b1 [(0,0),(2575,2650),(10000,10000)] rfl
    have b10 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b11 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(7350,10000)] rfl
    have b12 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(7350,7425)] rfl
    have b13 := rule0 tp lim (bit 7 5 5) a97 b6 s6 s5 [(8032,8108)] rfl
    have b14 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(7350,7425),(10000,10000)] rfl
    have b15 := rule0 tp lim (bit 8 6 4) a144 s7 b4 b3 [(0,0),(2575,2650),(10000,10000)] rfl
    have b16 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b17 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b18 := rule0 tp lim (bit 6 6 5) a68 s1 b6 s8 [(2575,2650)] rfl
    have b19 := rule0 tp lim (bit 7 4 6) a94 b11 a91 s6 [(0,0),(7350,8108),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 7 7 4) a107 b12 s7 s9 [(8032,8108)] rfl
    have b21 := rule0 tp lim (bit 8 5 5) a138 b13 b8 b4 [(7851,7932)] rfl
    have b22 := rule0 tp lim (bit 4 6 6) a18 a3 b16 b10 [(0,0),(7350,10000)] rfl
    have b23 := rule0 tp lim (bit 6 5 6) a65 s2 b11 b6 [(2575,2650)] rfl
    have b24 := rule0 tp lim (bit 6 8 4) a79 b17 b12 b7 [(2575,2650)] rfl
    have b25 := rule0 tp lim (swap3 (bit 6 8 4)) b7 a47 b12 a79 [(0,0)] rfl
    have b26 := rule0 tp lim (bit 7 6 5) a102 b18 b13 s7 [(1189,1305)] rfl
    have b27 := rule0 tp lim (swap3 (bit 8 7 4)) b9 b20 a144 a151 [(0,0),(2575,2650)] rfl
    have b28 := rule0 tp lim (bit 5 6 6) a40 b22 s2 s1 [(0,0),(7350,8108),(10000,10000)] rfl
    have b29 := rule0 tp lim (bit 7 5 6) a98 b23 b19 b13 [(1189,1305)] rfl
    have b30 := rule0 tp lim (swap2 (bit 7 5 6)) b19 a65 a98 b13 [(0,0)] rfl
    have b31 := rule0 tp lim (swap3 (bit 7 8 4)) a114 b24 b20 a115 [(0,1305)] rfl
    have b32 := rule0 tp lim (bit 8 6 5) a145 b26 b21 b15 [(1722,1843)] rfl
    have b33 := rule0 tp lim (swap3 (bit 8 6 5)) b15 a102 b21 a145 [(0,0)] rfl
    have b34 := rule0 tp lim (bit 6 6 6) a69 b28 b23 b18 [(2050,2275),(2551,2958),(4700,4850)] rfl
    have b35 := rule0 tp lim (bit 7 7 5) a108 s4 b26 b20 [(587,779)] rfl
    have b36 := rule0 tp lim (bit 6 8 5) a80 a48 s4 b24 [(4700,7425)] rfl
    have b37 := rule0 tp lim (bit 6 7 6) a74 a43 b34 s4 [(2500,7950)] rfl
    have b38 := rule0 tp lim (swap2 (bit 6 8 6)) b37 a49 a81 b36 [(2500,5300)] rfl
    have b39 := rule0 tp lim (bit 7 8 3) b31 b25 s9 b2 [(0,0)] rfl
    have b40 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b4 b33 [(0,0),(10000,10000)] rfl
    have b41 := rule0 tp lim (bit 8 8 3) a157 b39 b9 b5 [(0,75),(1892,2650),(4700,10000)] rfl
    have b42 := rule0 tp lim (bit 8 4 6) a133 b30 b14 b8 [(0,0),(2575,2650),(10000,10000)] rfl
    have b43 := rule0 tp lim (bit 8 7 4) a151 b20 b33 b9 [(5201,5357),(7851,7932)] rfl
    have b44 := rule0 tp lim (bit 7 8 4) a115 b24 b20 b39 [(1189,1305)] rfl
    have b45 := rule0 tp lim (bit 8 5 6) a139 b29 b42 b21 [(1722,1843)] rfl
    have b46 := rule0 tp lim (swap3 (bit 8 8 4)) b41 b44 b43 a158 [(0,75),(1892,2650)] rfl
    have b47 := rule0 tp lim (bit 7 8 5) a116 b36 b35 b44 [(5948,7014)] rfl
    divide3 b34
      (fun b48 =>
        have b49 := rule1 tp lim (bit 6 6 6) b28 b48 b23 b18 [(10000,10000)] rfl
        have b50 := rule1 tp lim (bit 6 7 6) a43 b38 b48 s4 [(9150,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b50 a22 b49 s3 [] rfl))
      (fun b52 =>
        have b53 := rule1 tp lim (bit 6 6 6) b28 b52 b23 b18 [(7350,8108)] rfl
        have b54 := rule1 tp lim (bit 6 7 6) a43 b38 b52 s4 [(6573,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b54 a22 b53 s3 [] rfl))
      (fun b56 =>
        have b57 := rule0 tp lim (bit 7 6 6) a103 b56 b29 b26 [(6104,6412)] rfl
        have b58 := rule0 tp lim (bit 8 6 6) a146 b57 b45 b32 [(4614,4985)] rfl
        have b59 := rule0 tp lim (bit 7 7 6) a109 b38 b57 b35 [(1404,2666)] rfl
        divide b27
          (fun b60 =>
            have b61 := rule0 tp lim (bit 8 7 4) a151 b20 b33 b60 [(7851,7932)] rfl
            have b62 := rule0 tp lim (bit 8 8 4) a158 b44 b61 a157 [(0,1843)] rfl
            have b63 := rule0 tp lim (bit 8 7 5) a152 b35 b32 b61 [(18,276)] rfl
            have b64 := rule0 tp lim (bit 8 8 5) a159 b47 b63 b62 [(6022,8451)] rfl
            have b65 := rule0 tp lim (bit 8 7 6) a153 b59 b58 b63 [(4032,5007)] rfl
            empty_box (rule0 tp lim (bit 8 8 6) a160 a117 b65 b64 [] rfl))
          (fun b67 =>
            have b68 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b40 b67 [(7350,7425)] rfl
            have b69 := rule0 tp lim (swap3 (bit 8 8 3)) b5 b31 b67 b46 [(7350,7425)] rfl
            empty_box (rule0 tp lim (bit 8 8 2) b69 a113 b68 a155 [] rfl)))
  have box2 : (((2650:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((2730:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(7270,7350),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(7270,7350),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(7270,7350),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(7270,7350),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(7270,7350),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(7270,7350),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(7270,7350),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(7270,7350)] rfl
    have b9 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(7270,10000)] rfl
    have b10 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 8 7 3) a150 s9 b4 b1 [(0,0),(2650,2730),(10000,10000)] rfl
    have b12 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b13 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(7270,10000)] rfl
    have b14 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(7270,7350)] rfl
    have b15 := rule0 tp lim (bit 7 5 5) a97 b8 s6 s5 [(7993,8074)] rfl
    have b16 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(7270,7350),(10000,10000)] rfl
    have b17 := rule0 tp lim (bit 8 6 4) a144 s7 b6 b4 [(0,0),(2650,2730),(10000,10000)] rfl
    have b18 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b19 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b20 := rule0 tp lim (bit 6 6 5) a68 s1 b8 s8 [(2650,2730)] rfl
    have b21 := rule0 tp lim (bit 7 4 6) a94 b13 a91 s6 [(0,0),(7270,8074),(10000,10000)] rfl
    have b22 := rule0 tp lim (bit 7 7 4) a107 b14 s7 s9 [(7993,8074)] rfl
    have b23 := rule0 tp lim (bit 8 5 5) a138 b15 b10 b6 [(7795,7882)] rfl
    have b24 := rule0 tp lim (swap2 (bit 8 5 5)) b10 b15 a138 a137 [(0,0)] rfl
    have b25 := rule0 tp lim (swap3 (bit 8 5 5)) b6 b15 a132 a138 [(0,0)] rfl
    have b26 := rule0 tp lim (bit 4 6 6) a18 a3 b18 b12 [(0,0),(7270,10000)] rfl
    have b27 := rule0 tp lim (bit 6 5 6) a65 s2 b13 b8 [(2650,2730)] rfl
    have b28 := rule0 tp lim (bit 6 8 4) a79 b19 b14 b9 [(2650,2730)] rfl
    have b29 := rule0 tp lim (swap3 (bit 6 8 4)) b9 a47 b14 a79 [(0,0)] rfl
    have b30 := rule0 tp lim (bit 7 6 5) a102 b20 b15 s7 [(1180,1305)] rfl
    have b31 := rule0 tp lim (bit 8 7 4) a151 b22 b17 b11 [(2335,2582),(5065,5232),(7795,7882)] rfl
    have b32 := rule0 tp lim (swap3 (bit 8 7 4)) b11 b22 a144 a151 [(0,0),(2650,2730)] rfl
    have b33 := rule0 tp lim (bit 5 6 6) a40 b26 s2 s1 [(0,0),(7270,8074),(10000,10000)] rfl
    have b34 := rule0 tp lim (bit 7 5 6) a98 b27 b21 b15 [(1180,1305)] rfl
    have b35 := rule0 tp lim (swap2 (bit 7 5 6)) b21 a65 a98 b15 [(0,0)] rfl
    have b36 := rule0 tp lim (bit 8 6 5) a145 b30 b23 b17 [(1761,1893)] rfl
    have b37 := rule0 tp lim (swap3 (bit 8 6 5)) b17 a102 b23 a145 [(0,0)] rfl
    have b38 := rule0 tp lim (bit 6 6 6) a69 b33 b27 b20 [(1810,2050),(2335,2774),(4540,4700)] rfl
    have b39 := rule0 tp lim (bit 7 7 5) a108 s4 b30 b22 [(621,827)] rfl
    have b40 := rule0 tp lim (swap3 (bit 8 8 4)) a157 a115 b31 a158 [(0,7665)] rfl
    have b41 := rule0 tp lim (bit 6 8 5) a80 a48 s4 b28 [(4540,7350)] rfl
    have b42 := rule0 tp lim (bit 6 7 6) a74 a43 b38 s4 [(2570,8190)] rfl
    have b43 := rule0 tp lim (swap2 (bit 6 8 6)) b42 a49 a81 b41 [(2570,5460)] rfl
    have b44 := rule0 tp lim (bit 9 5 4) a184 b25 b5 b2 [(0,0),(2650,2730),(10000,10000)] rfl
    have b45 := rule0 tp lim (bit 7 8 3) a114 b29 s9 b3 [(0,0),(2650,2730),(10000,10000)] rfl
    have b46 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b6 b37 [(0,0),(10000,10000)] rfl
    have b47 := rule0 tp lim (bit 9 4 5) a178 b24 b7 b5 [(0,0),(2650,2730),(10000,10000)] rfl
    have b48 := rule0 tp lim (bit 8 4 6) a133 b35 b16 b10 [(0,0),(2650,2730),(10000,10000)] rfl
    have b49 := rule0 tp lim (bit 9 5 5) a185 b23 b47 b44 [(2388,2635),(5118,5285),(7848,7935)] rfl
    have b50 := rule0 tp lim (bit 7 8 4) a115 b28 b22 b45 [(1180,1305)] rfl
    have b51 := rule0 tp lim (bit 8 5 6) a139 b34 b48 b23 [(1761,1893)] rfl
    have b52 := rule0 tp lim (swap3 (bit 9 6 5)) a192 b36 b49 a193 [(0,7146)] rfl
    have b53 := rule0 tp lim (bit 7 8 5) a116 b41 b39 b50 [(5861,6996)] rfl
    divide3 b38
      (fun b54 =>
        have b55 := rule1 tp lim (bit 6 6 6) b33 b54 b27 b20 [(10000,10000)] rfl
        have b56 := rule1 tp lim (bit 6 7 6) a43 b43 b54 s4 [(9120,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b56 a22 b55 s3 [] rfl))
      (fun b58 =>
        have b59 := rule1 tp lim (bit 6 6 6) b33 b58 b27 b20 [(7270,8074)] rfl
        have b60 := rule1 tp lim (bit 6 7 6) a43 b43 b58 s4 [(6468,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b60 a22 b59 s3 [] rfl))
      (fun b62 =>
        have b63 := rule0 tp lim (bit 7 6 6) a103 b62 b34 b30 [(6106,6437)] rfl
        have b64 := rule0 tp lim (bit 8 6 6) a146 b63 b51 b36 [(4456,4860)] rfl
        have b65 := rule0 tp lim (bit 7 7 6) a109 b43 b63 b39 [(1245,2592)] rfl
        divide b32
          (fun b66 =>
            have b67 := rule0 tp lim (bit 8 7 4) a151 b22 b37 b66 [(7795,7882)] rfl
            have b68 := rule0 tp lim (bit 8 8 4) a158 b50 b67 a157 [(0,1893)] rfl
            have b69 := rule0 tp lim (bit 8 7 5) a152 b39 b36 b67 [(0,280)] rfl
            have b70 := rule0 tp lim (bit 8 8 5) a159 b53 b69 b68 [(5917,8447)] rfl
            have b71 := rule0 tp lim (bit 8 7 6) a153 b65 b64 b69 [(4152,5215)] rfl
            empty_box (rule0 tp lim (bit 8 8 6) a160 a117 b71 b70 [] rfl))
          (fun b73 =>
            have b74 := rule0 tp lim (swap2 (bit 8 7 3)) b46 s9 b73 a149 [(0,0)] rfl
            have b75 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b46 b73 [(7270,7350)] rfl
            have b76 := rule0 tp lim (bit 9 6 3) a191 b74 b2 b0 [(0,0),(2650,2730),(10000,10000)] rfl
            have b77 := rule1 tp lim (bit 8 7 2) a106 b75 a142 a148 [(10000,10000)] rfl
            have b78 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b77 a149 a148 [(0,0)] rfl
            have b79 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b77 a142 a149 [(0,0)] rfl
            have b80 := rule0 tp lim (bit 9 6 2) a190 b78 a182 a189 [(0,0),(10000,10000)] rfl
            have b81 := rule0 tp lim (bit 9 7 1) a197 b79 a189 a196 [(0,0),(10000,10000)] rfl
            have b82 := rule0 tp lim (bit 9 7 2) a198 b75 b80 b81 [(7993,8074)] rfl
            have b83 := rule0 tp lim (bit 9 7 3) a199 b73 b76 b82 [(1180,1305)] rfl
            have b84 := rule0 tp lim (swap2 (bit 9 7 3)) b76 a150 a199 b82 [(0,0)] rfl
            have b85 := rule0 tp lim (bit 9 6 4) b52 b37 b44 b84 [(0,0)] rfl
            have b86 := rule0 tp lim (bit 9 8 2) a206 a156 b82 a205 [(0,2007)] rfl
            have b87 := rule0 tp lim (bit 9 8 3) a207 b40 b83 b86 [(4595,8820)] rfl
            have b88 := rule0 tp lim (bit 9 7 4) a200 a151 b85 b83 [(5965,8820)] rfl
            empty_box (rule0 tp lim (bit 9 8 4) a208 a158 b88 b87 [] rfl)))
  have box3 : (((2730:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((2820:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 9 8 0) a204 a154 a196 a203 [(0,0),(7180,7270),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 9 7 1) a197 a148 a189 a196 [(0,0),(7180,7270),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(7180,7270),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(7180,7270),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(7180,7270),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(7180,7270),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(7180,7270),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(7180,7270),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(7180,7270),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(7180,7270),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(7180,7270)] rfl
    have b12 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(7180,10000)] rfl
    have b13 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b14 := rule0 tp lim (bit 8 7 3) a150 s9 b7 b4 [(0,0),(2730,2820),(10000,10000)] rfl
    have b15 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b16 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(7180,10000)] rfl
    have b17 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(7180,7270)] rfl
    have b18 := rule0 tp lim (bit 7 5 5) a97 b11 s6 s5 [(7949,8040)] rfl
    have b19 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(7180,7270),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 8 6 4) a144 s7 b9 b7 [(0,0),(2730,2820),(10000,10000)] rfl
    have b21 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b22 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b23 := rule0 tp lim (bit 6 6 5) a68 s1 b11 s8 [(2730,2820)] rfl
    have b24 := rule0 tp lim (bit 7 4 6) a94 b16 a91 s6 [(0,0),(7180,8040),(10000,10000)] rfl
    have b25 := rule0 tp lim (bit 7 7 4) a107 b17 s7 s9 [(7949,8040)] rfl
    have b26 := rule0 tp lim (bit 8 5 5) a138 b18 b13 b9 [(7732,7830)] rfl
    have b27 := rule0 tp lim (swap2 (bit 8 5 5)) b13 b18 a138 a137 [(0,0)] rfl
    have b28 := rule0 tp lim (swap3 (bit 8 5 5)) b9 b18 a132 a138 [(0,0)] rfl
    have b29 := rule0 tp lim (bit 4 6 6) a18 a3 b21 b15 [(0,0),(7180,10000)] rfl
    have b30 := rule0 tp lim (bit 6 5 6) a65 s2 b16 b11 [(2730,2820)] rfl
    have b31 := rule0 tp lim (bit 6 8 4) a79 b22 b17 b12 [(2730,2820)] rfl
    have b32 := rule0 tp lim (swap3 (bit 6 8 4)) b12 a47 b17 a79 [(0,0)] rfl
    have b33 := rule0 tp lim (bit 7 6 5) a102 b23 b18 s7 [(1164,1306)] rfl
    have b34 := rule0 tp lim (swap3 (bit 8 7 4)) b14 b25 a144 a151 [(0,0),(2730,2820)] rfl
    have b35 := rule0 tp lim (bit 5 6 6) a40 b29 s2 s1 [(0,0),(7180,8040),(10000,10000)] rfl
    have b36 := rule0 tp lim (bit 7 5 6) a98 b30 b24 b18 [(1164,1306)] rfl
    have b37 := rule0 tp lim (swap2 (bit 7 5 6)) b24 a65 a98 b18 [(0,0)] rfl
    have b38 := rule0 tp lim (swap3 (bit 7 8 4)) a114 b31 b25 a115 [(0,1306)] rfl
    have b39 := rule0 tp lim (bit 8 6 5) a145 b33 b26 b20 [(1801,1951)] rfl
    have b40 := rule0 tp lim (swap3 (bit 8 6 5)) b20 a102 b26 a145 [(0,0)] rfl
    have b41 := rule0 tp lim (bit 6 6 6) a69 b35 b30 b23 [(1540,1810),(2092,2580),(4360,4540)] rfl
    have b42 := rule0 tp lim (bit 7 7 5) a108 s4 b33 b25 [(654,887)] rfl
    have b43 := rule0 tp lim (bit 6 8 5) a80 a48 s4 b31 [(4360,7270)] rfl
    have b44 := rule0 tp lim (bit 6 7 6) a74 a43 b41 s4 [(2640,8460)] rfl
    have b45 := rule0 tp lim (swap2 (bit 6 8 6)) b44 a49 a81 b43 [(2640,5640)] rfl
    have b46 := rule0 tp lim (bit 9 5 4) a184 b28 b8 b5 [(0,0),(2730,2820),(10000,10000)] rfl
    have b47 := rule0 tp lim (bit 7 8 3) b38 b32 s9 b6 [(0,0)] rfl
    have b48 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b9 b40 [(0,0),(10000,10000)] rfl
    have b49 := rule0 tp lim (bit 9 4 5) a178 b27 b10 b8 [(0,0),(2730,2820),(10000,10000)] rfl
    have b50 := rule0 tp lim (bit 8 4 6) a133 b37 b19 b13 [(0,0),(2730,2820),(10000,10000)] rfl
    have b51 := rule0 tp lim (bit 9 5 5) a185 b26 b49 b46 [(2151,2430),(4971,5160),(7791,7890)] rfl
    have b52 := rule0 tp lim (bit 7 8 4) a115 b31 b25 b47 [(1164,1306)] rfl
    have b53 := rule0 tp lim (bit 8 5 6) a139 b36 b50 b26 [(1801,1951)] rfl
    have b54 := rule0 tp lim (bit 7 8 5) a116 b43 b42 b52 [(5756,6992)] rfl
    divide3 b41
      (fun b55 =>
        have b56 := rule1 tp lim (bit 6 6 6) b35 b55 b30 b23 [(10000,10000)] rfl
        have b57 := rule1 tp lim (bit 6 7 6) a43 b45 b55 s4 [(9042,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b57 a22 b56 s3 [] rfl))
      (fun b59 =>
        have b60 := rule1 tp lim (bit 6 6 6) b35 b59 b30 b23 [(7180,8040)] rfl
        have b61 := rule1 tp lim (bit 6 7 6) a43 b45 b59 s4 [(6312,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b61 a22 b60 s3 [] rfl))
      (fun b63 =>
        have b64 := rule0 tp lim (bit 7 6 6) a103 b63 b36 b33 [(6107,6482)] rfl
        have b65 := rule0 tp lim (bit 8 6 6) a146 b64 b53 b39 [(4270,4731)] rfl
        have b66 := rule0 tp lim (bit 7 7 6) a109 b45 b64 b42 [(1040,2519)] rfl
        divide b34
          (fun b67 =>
            have b68 := rule0 tp lim (bit 8 7 4) a151 b25 b40 b67 [(7732,7830)] rfl
            have b69 := rule0 tp lim (bit 8 8 4) a158 b52 b68 a157 [(0,1951)] rfl
            have b70 := rule0 tp lim (bit 8 7 5) a152 b42 b39 b68 [(0,289)] rfl
            have b71 := rule0 tp lim (bit 8 8 5) a159 b54 b70 b69 [(5788,8429)] rfl
            have b72 := rule0 tp lim (bit 8 7 6) a153 b66 b65 b70 [(4269,5447)] rfl
            empty_box (rule0 tp lim (bit 8 8 6) a160 a117 b72 b71 [] rfl))
          (fun b74 =>
            have b75 := rule0 tp lim (swap2 (bit 8 7 3)) b48 s9 b74 a149 [(0,0)] rfl
            have b76 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b48 b74 [(7180,7270)] rfl
            have b77 := rule0 tp lim (bit 8 7 4) a151 b25 b40 b74 [(4912,5100)] rfl
            have b78 := rule0 tp lim (bit 9 6 3) a191 b75 b5 b3 [(0,0),(2730,2820),(10000,10000)] rfl
            have b79 := rule1 tp lim (bit 8 7 2) a106 b76 a142 a148 [(10000,10000)] rfl
            have b80 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b79 a149 a148 [(0,0)] rfl
            have b81 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b79 a142 a149 [(0,0)] rfl
            have b82 := rule0 tp lim (bit 8 8 2) a156 a113 b76 a155 [(0,2820)] rfl
            have b83 := rule0 tp lim (swap3 (bit 8 8 2)) b2 a113 b76 a156 [(0,0)] rfl
            have b84 := rule0 tp lim (bit 8 8 3) a157 b47 b74 b82 [(4360,7270)] rfl
            have b85 := rule0 tp lim (bit 8 8 4) a158 b52 b77 b84 [(0,411)] rfl
            have b86 := rule0 tp lim (bit 8 7 5) a152 b42 b39 b77 [(2698,3109)] rfl
            have b87 := rule0 tp lim (bit 9 6 2) a190 b80 a182 a189 [(0,0),(10000,10000)] rfl
            have b88 := rule0 tp lim (bit 9 7 1) a197 b81 a189 a196 [(0,0),(10000,10000)] rfl
            have b89 := rule0 tp lim (bit 9 7 2) a198 b76 b87 b88 [(7949,8040)] rfl
            have b90 := rule0 tp lim (bit 9 8 1) a205 b83 b1 b0 [(0,0),(2730,2820),(10000,10000)] rfl
            have b91 := rule0 tp lim (bit 9 7 3) a199 b74 b78 b89 [(1164,1306)] rfl
            have b92 := rule0 tp lim (swap2 (bit 9 7 3)) b78 a150 a199 b89 [(0,0)] rfl
            have b93 := rule0 tp lim (bit 9 6 4) a192 b40 b46 b92 [(0,0),(7180,7270),(10000,10000)] rfl
            have b94 := rule0 tp lim (bit 9 6 5) a193 b39 b51 b93 [(0,1718),(4289,4538),(7019,7358)] rfl
            have b95 := rule0 tp lim (bit 9 8 2) a206 b82 b89 b90 [(1164,2051)] rfl
            have b96 := rule0 tp lim (bit 9 8 3) a207 b84 b91 b95 [(4592,6482)] rfl
            have b97 := rule0 tp lim (bit 9 7 4) a200 b77 b93 b91 [(0,316),(7255,7496)] rfl
            have b98 := rule0 tp lim (bit 9 8 4) a208 b85 b97 b96 [(3086,5408)] rfl
            have b99 := rule0 tp lim (swap2 (bit 9 8 4)) b97 a158 a208 b96 [(0,316)] rfl
            have b100 := rule0 tp lim (bit 9 7 5) a201 b86 b94 b99 [(1449,2245),(4269,4975),(7089,9264)] rfl
            have b101 := rule0 tp lim (swap2 (bit 9 8 5)) b100 a159 a209 b98 [(1449,2245),(4269,4975)] rfl
            have b102 := rule0 tp lim (swap2 (bit 9 7 4)) b93 a151 b99 b91 [(7180,7270)] rfl
            have b103 := rule0 tp lim (swap2 (bit 9 7 5)) b94 a152 b101 b99 [(4289,4538),(7019,7358)] rfl
            empty_box (rule0 tp lim (bit 9 6 5) b103 a145 a185 b102 [] rfl)))
  have box4 : (((2820:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((2930:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 9 8 0) a204 a154 a196 a203 [(0,0),(7070,7180),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 9 7 1) a197 a148 a189 a196 [(0,0),(7070,7180),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(7070,7180),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(7070,7180),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(7070,7180),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(7070,7180),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(7070,7180),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(7070,7180),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(7070,7180),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(7070,7180),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(7070,7180)] rfl
    have b12 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(7070,10000)] rfl
    have b13 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b14 := rule0 tp lim (bit 8 7 3) a150 s9 b7 b4 [(0,0),(2820,2930),(10000,10000)] rfl
    have b15 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b16 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(7070,10000)] rfl
    have b17 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(7070,7180)] rfl
    have b18 := rule0 tp lim (bit 7 5 5) a97 b11 s6 s5 [(7896,8007)] rfl
    have b19 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(7070,7180),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 8 6 4) a144 s7 b9 b7 [(0,0),(2820,2930),(10000,10000)] rfl
    have b21 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b22 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b23 := rule0 tp lim (bit 6 6 5) a68 s1 b11 s8 [(2820,2930)] rfl
    have b24 := rule0 tp lim (bit 7 4 6) a94 b16 a91 s6 [(0,0),(7070,8007),(10000,10000)] rfl
    have b25 := rule0 tp lim (bit 7 7 4) a107 b17 s7 s9 [(7896,8007)] rfl
    have b26 := rule0 tp lim (bit 8 5 5) a138 b18 b13 b9 [(7653,7774)] rfl
    have b27 := rule0 tp lim (swap2 (bit 8 5 5)) b13 b18 a138 a137 [(0,0)] rfl
    have b28 := rule0 tp lim (swap3 (bit 8 5 5)) b9 b18 a132 a138 [(0,0)] rfl
    have b29 := rule0 tp lim (bit 4 6 6) a18 a3 b21 b15 [(0,0),(7070,10000)] rfl
    have b30 := rule1 tp lim (bit 5 7 5) a21 s3 s1 s0 [(0,0)] rfl
    have b31 := rule0 tp lim (bit 6 5 6) a65 s2 b16 b11 [(2820,2930)] rfl
    have b32 := rule0 tp lim (bit 6 8 4) a79 b22 b17 b12 [(2820,2930)] rfl
    have b33 := rule0 tp lim (swap3 (bit 6 8 4)) b12 a47 b17 a79 [(0,0)] rfl
    have b34 := rule0 tp lim (bit 7 6 5) a102 b23 b18 s7 [(1134,1309)] rfl
    have b35 := rule0 tp lim (swap3 (bit 8 7 4)) b14 b25 a144 a151 [(0,0),(2820,2930)] rfl
    have b36 := rule0 tp lim (bit 5 6 6) a40 b29 s2 s1 [(0,0),(7070,8007),(10000,10000)] rfl
    have b37 := rule0 tp lim (bit 7 5 6) a98 b31 b24 b18 [(1134,1309)] rfl
    have b38 := rule0 tp lim (swap2 (bit 7 5 6)) b24 a65 a98 b18 [(0,0)] rfl
    have b39 := rule0 tp lim (swap3 (bit 7 8 4)) a114 b32 b25 a115 [(0,1309)] rfl
    have b40 := rule0 tp lim (bit 8 6 5) a145 b34 b26 b20 [(1842,2028)] rfl
    have b41 := rule0 tp lim (swap3 (bit 8 6 5)) b20 a102 b26 a145 [(0,0)] rfl
    have b42 := rule0 tp lim (bit 6 6 6) a69 b36 b31 b23 [(1210,1540),(1793,2367),(4140,4360)] rfl
    have b43 := rule0 tp lim (bit 7 7 5) a108 s4 b34 b25 [(684,970)] rfl
    have b44 := rule0 tp lim (bit 6 8 5) a80 a48 s4 b32 [(4140,7180)] rfl
    have b45 := rule0 tp lim (bit 8 7 5) a152 b43 b40 a151 [(0,7966)] rfl
    have b46 := rule0 tp lim (bit 6 7 6) a74 a43 b42 s4 [(2710,8790)] rfl
    have b47 := rule0 tp lim (swap2 (bit 6 8 6)) b46 a49 a81 b44 [(2710,5860)] rfl
    have b48 := rule0 tp lim (bit 9 5 4) a184 b28 b8 b5 [(0,0),(2820,2930),(10000,10000)] rfl
    have b49 := rule0 tp lim (bit 7 8 3) b39 b33 s9 b6 [(0,0)] rfl
    have b50 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b9 b41 [(0,0),(10000,10000)] rfl
    have b51 := rule0 tp lim (bit 9 4 5) a178 b27 b10 b8 [(0,0),(2820,2930),(10000,10000)] rfl
    have b52 := rule0 tp lim (bit 8 4 6) a133 b38 b19 b13 [(0,0),(2820,2930),(10000,10000)] rfl
    have b53 := rule0 tp lim (bit 9 5 5) a185 b26 b51 b48 [(1862,2202),(4792,5022),(7722,7842)] rfl
    have b54 := rule0 tp lim (bit 7 8 4) a115 b32 b25 b49 [(1134,1309)] rfl
    have b55 := rule0 tp lim (bit 8 5 6) a139 b37 b52 b26 [(1842,2028)] rfl
    have b56 := rule0 tp lim (bit 7 8 5) a116 b44 b43 b54 [(5617,7015)] rfl
    divide3 b42
      (fun b57 =>
        have b58 := rule1 tp lim (bit 6 6 6) b36 b57 b31 b23 [(10000,10000)] rfl
        have b59 := rule1 tp lim (bit 6 7 6) a43 b47 b57 s4 [(8873,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b59 a22 b58 s3 [] rfl))
      (fun b61 =>
        have b62 := rule1 tp lim (bit 6 6 6) b36 b61 b31 b23 [(7070,8007)] rfl
        have b63 := rule1 tp lim (bit 6 7 6) a43 b47 b61 s4 [(6051,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b63 a22 b62 s3 [] rfl))
      (fun b65 =>
        have b66 := rule1 tp lim (bit 6 6 6) b36 b65 b31 b23 [(0,0)] rfl
        have b67 := rule0 tp lim (bit 7 6 6) a103 b65 b37 b34 [(6104,6565)] rfl
        have b68 := rule1 tp lim (bit 5 6 6) a18 b66 s2 s1 [(0,0)] rfl
        have b69 := rule0 tp lim (bit 8 6 6) a146 b67 b55 b40 [(4020,4595)] rfl
        have b70 := rule0 tp lim (bit 7 7 6) a109 b47 b67 b43 [(748,2448)] rfl
        have b71 := rule0 tp lim (bit 4 7 6) a22 a5 b68 b30 [(0,0),(7070,10000)] rfl
        have b72 := rule0 tp lim (bit 5 7 6) a43 b71 b66 s3 [(0,0),(7070,8007),(10000,10000)] rfl
        divide b35
          (fun b73 =>
            have b74 := rule0 tp lim (bit 8 7 4) a151 b25 b41 b73 [(7653,7774)] rfl
            have b75 := rule0 tp lim (bit 8 8 4) a158 b54 b74 a157 [(0,2028)] rfl
            have b76 := rule0 tp lim (bit 8 7 5) a152 b43 b40 b74 [(0,313)] rfl
            have b77 := rule0 tp lim (bit 8 8 5) a159 b56 b76 b75 [(5603,8417)] rfl
            have b78 := rule0 tp lim (bit 8 7 6) a153 b70 b69 b76 [(4374,5770)] rfl
            have b79 := rule0 tp lim (swap2 (bit 8 8 6)) b78 a117 a160 b77 [(4374,4397)] rfl
            have b80 := rule0 tp lim (swap3 (bit 8 8 6)) b77 a117 b78 a160 [(5603,5626)] rfl
            have b81 := rule1 tp lim (bit 8 7 6) b70 b79 b69 b76 [(2372,2448)] rfl
            have b82 := rule1 tp lim (bit 8 8 5) b56 b80 b76 b75 [(6938,7015)] rfl
            have b83 := rule1 tp lim (bit 7 7 6) b46 b81 b67 b43 [(2710,2979)] rfl
            have b84 := rule1 tp lim (bit 7 8 6) a81 a117 b81 b82 [(0,2447)] rfl
            have b85 := rule1 tp lim (bit 7 8 5) b44 b82 b43 b54 [(4140,4412)] rfl
            have b86 := rule1 tp lim (bit 6 7 6) b72 b83 b65 s4 [(10000,10000)] rfl
            have b87 := rule0 tp lim (bit 5 8 6) a49 a26 b86 a48 [(0,0)] rfl
            empty_box (rule0 tp lim (bit 6 8 6) b84 b87 b83 b85 [] rfl))
          (fun b89 =>
            have b90 := rule0 tp lim (swap2 (bit 8 7 3)) b50 s9 b89 a149 [(0,0)] rfl
            have b91 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b50 b89 [(7070,7180)] rfl
            have b92 := rule0 tp lim (bit 8 7 4) a151 b25 b41 b89 [(4723,4954)] rfl
            have b93 := rule0 tp lim (bit 9 6 3) a191 b90 b5 b3 [(0,0),(2820,2930),(10000,10000)] rfl
            have b94 := rule1 tp lim (bit 8 7 2) a106 b91 a142 a148 [(10000,10000)] rfl
            have b95 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b94 a149 a148 [(0,0)] rfl
            have b96 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b94 a142 a149 [(0,0)] rfl
            have b97 := rule0 tp lim (bit 8 8 2) a156 a113 b91 a155 [(0,2930)] rfl
            have b98 := rule0 tp lim (swap3 (bit 8 8 2)) b2 a113 b91 a156 [(0,0)] rfl
            have b99 := rule0 tp lim (bit 8 8 3) a157 b49 b89 b97 [(4140,7180)] rfl
            have b100 := rule0 tp lim (bit 8 8 4) a158 b54 b92 b99 [(0,818)] rfl
            have b101 := rule0 tp lim (bit 8 7 5) a152 b43 b40 b92 [(2733,3243)] rfl
            have b102 := rule0 tp lim (bit 9 6 2) a190 b95 a182 a189 [(0,0),(10000,10000)] rfl
            have b103 := rule0 tp lim (bit 9 7 1) a197 b96 a189 a196 [(0,0),(10000,10000)] rfl
            have b104 := rule0 tp lim (bit 9 7 2) a198 b91 b102 b103 [(7896,8007)] rfl
            have b105 := rule0 tp lim (bit 9 8 1) a205 b98 b1 b0 [(0,0),(2820,2930),(10000,10000)] rfl
            have b106 := rule0 tp lim (bit 9 7 3) a199 b89 b93 b104 [(1134,1309)] rfl
            have b107 := rule0 tp lim (swap2 (bit 9 7 3)) b93 a150 a199 b104 [(0,0)] rfl
            have b108 := rule0 tp lim (bit 9 6 4) a192 b41 b48 b107 [(0,0),(7070,7180),(10000,10000)] rfl
            have b109 := rule0 tp lim (bit 9 8 2) a206 b97 b104 b105 [(1134,2104)] rfl
            have b110 := rule0 tp lim (bit 8 8 5) a159 b56 b101 b100 [(3883,5684)] rfl
            have b111 := rule0 tp lim (bit 9 8 3) a207 b99 b106 b109 [(4483,6565)] rfl
            have b112 := rule0 tp lim (swap2 (bit 9 8 4)) a200 a158 a208 b111 [(0,5517)] rfl
            have b113 := rule0 tp lim (bit 9 7 4) b112 b92 b108 b106 [(59,465)] rfl
            have b114 := rule0 tp lim (swap2 (bit 9 7 4)) b108 a151 b112 b106 [(7070,7180)] rfl
            have b115 := rule0 tp lim (bit 9 6 5) a193 b40 b53 b114 [(23,549)] rfl
            have b116 := rule0 tp lim (bit 9 8 4) a208 b100 b113 b111 [(2730,5458)] rfl
            have b117 := rule0 tp lim (swap2 (bit 9 8 5)) a201 b110 a209 b116 [(0,6175)] rfl
            empty_box (rule0 tp lim (bit 9 7 5) b117 b45 b115 b113 [] rfl)))
  have box5 : (((2930:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((3050:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 9 8 0) a204 a154 a196 a203 [(0,0),(6950,7070),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 9 7 1) a197 a148 a189 a196 [(0,0),(6950,7070),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(6950,7070),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(6950,7070),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(6950,7070),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(6950,7070),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(6950,7070),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(6950,7070),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(6950,7070),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(6950,7070),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(6950,7070)] rfl
    have b12 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(6950,10000)] rfl
    have b13 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b14 := rule0 tp lim (bit 8 7 3) a150 s9 b7 b4 [(0,0),(2930,3050),(10000,10000)] rfl
    have b15 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b16 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(6950,10000)] rfl
    have b17 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(6950,7070)] rfl
    have b18 := rule0 tp lim (bit 7 5 5) a97 b11 s6 s5 [(7843,7964)] rfl
    have b19 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(6950,7070),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 8 6 4) a144 s7 b9 b7 [(0,0),(2930,3050),(10000,10000)] rfl
    have b21 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b22 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b23 := rule0 tp lim (bit 6 6 5) a68 s1 b11 s8 [(2930,3050)] rfl
    have b24 := rule0 tp lim (bit 7 4 6) a94 b16 a91 s6 [(0,0),(6950,7964),(10000,10000)] rfl
    have b25 := rule0 tp lim (bit 7 7 4) a107 b17 s7 s9 [(7843,7964)] rfl
    have b26 := rule0 tp lim (bit 8 5 5) a138 b18 b13 b9 [(7570,7703)] rfl
    have b27 := rule0 tp lim (swap2 (bit 8 5 5)) b13 b18 a138 a137 [(0,0)] rfl
    have b28 := rule0 tp lim (swap3 (bit 8 5 5)) b9 b18 a132 a138 [(0,0)] rfl
    have b29 := rule0 tp lim (bit 4 6 6) a18 a3 b21 b15 [(0,0),(6950,10000)] rfl
    have b30 := rule0 tp lim (bit 6 5 6) a65 s2 b16 b11 [(2930,3050)] rfl
    have b31 := rule0 tp lim (bit 6 8 4) a79 b22 b17 b12 [(2930,3050)] rfl
    have b32 := rule0 tp lim (swap3 (bit 6 8 4)) b12 a47 b17 a79 [(0,0)] rfl
    have b33 := rule0 tp lim (bit 7 6 5) a102 b23 b18 s7 [(1105,1299)] rfl
    have b34 := rule0 tp lim (swap3 (bit 8 7 4)) b14 b25 a144 a151 [(0,0),(2930,3050)] rfl
    have b35 := rule0 tp lim (bit 5 6 6) a40 b29 s2 s1 [(0,0),(6950,7964),(10000,10000)] rfl
    have b36 := rule0 tp lim (bit 7 5 6) a98 b30 b24 b18 [(1105,1299)] rfl
    have b37 := rule0 tp lim (swap2 (bit 7 5 6)) b24 a65 a98 b18 [(0,0)] rfl
    have b38 := rule0 tp lim (swap3 (bit 7 8 4)) a114 b31 b25 a115 [(0,1299)] rfl
    have b39 := rule0 tp lim (bit 8 6 5) a145 b33 b26 b20 [(1900,2107)] rfl
    have b40 := rule0 tp lim (swap3 (bit 8 6 5)) b20 a102 b26 a145 [(0,0)] rfl
    have b41 := rule0 tp lim (bit 6 6 6) a69 b35 b30 b23 [(850,1210),(1470,2104),(3900,4140)] rfl
    have b42 := rule0 tp lim (bit 7 7 5) a108 s4 b33 b25 [(737,1052)] rfl
    have b43 := rule0 tp lim (bit 6 8 5) a80 a48 s4 b31 [(3900,7070)] rfl
    have b44 := rule0 tp lim (bit 6 7 6) a74 a43 b41 s4 [(2810,9150)] rfl
    have b45 := rule0 tp lim (swap2 (bit 6 8 6)) b44 a49 a81 b43 [(2810,6100)] rfl
    have b46 := rule0 tp lim (bit 9 5 4) a184 b28 b8 b5 [(0,0),(2930,3050),(10000,10000)] rfl
    have b47 := rule0 tp lim (bit 7 8 3) b38 b32 s9 b6 [(0,0)] rfl
    have b48 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b9 b40 [(0,0),(10000,10000)] rfl
    have b49 := rule0 tp lim (bit 9 4 5) a178 b27 b10 b8 [(0,0),(2930,3050),(10000,10000)] rfl
    have b50 := rule0 tp lim (bit 8 4 6) a133 b37 b19 b13 [(0,0),(2930,3050),(10000,10000)] rfl
    have b51 := rule0 tp lim (bit 8 7 4) a151 b25 b40 b14 [(4520,4773),(7570,7703)] rfl
    have b52 := rule0 tp lim (bit 9 5 5) a185 b26 b49 b46 [(1550,1922),(4600,4852),(7650,7782)] rfl
    have b53 := rule0 tp lim (bit 7 8 4) a115 b31 b25 b47 [(1105,1299)] rfl
    have b54 := rule0 tp lim (bit 8 5 6) a139 b36 b50 b26 [(1900,2107)] rfl
    have b55 := rule0 tp lim (bit 8 7 5) a152 b42 b39 b51 [(0,315),(2799,3365)] rfl
    have b56 := rule0 tp lim (bit 7 8 5) a116 b43 b42 b53 [(5492,7016)] rfl
    divide3 b41
      (fun b57 =>
        have b58 := rule1 tp lim (bit 6 6 6) b35 b57 b30 b23 [(10000,10000)] rfl
        have b59 := rule1 tp lim (bit 6 7 6) a43 b45 b57 s4 [(8819,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b59 a22 b58 s3 [] rfl))
      (fun b61 =>
        have b62 := rule1 tp lim (bit 6 6 6) b35 b61 b30 b23 [(6950,7964)] rfl
        have b63 := rule1 tp lim (bit 6 7 6) a43 b45 b61 s4 [(5888,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b63 a22 b62 s3 [] rfl))
      (fun b65 =>
        have b66 := rule0 tp lim (bit 7 6 6) a103 b65 b36 b33 [(6139,6648)] rfl
        have b67 := rule0 tp lim (bit 8 6 6) a146 b66 b54 b39 [(3758,4402)] rfl
        have b68 := rule0 tp lim (bit 7 7 6) a109 b45 b66 b42 [(439,2301)] rfl
        divide b34
          (fun b69 =>
            have b70 := rule0 tp lim (bit 8 7 4) a151 b25 b40 b69 [(7570,7703)] rfl
            have b71 := rule0 tp lim (bit 8 8 4) a158 b53 b70 a157 [(0,2107)] rfl
            have b72 := rule0 tp lim (bit 8 7 5) a152 b42 b39 b70 [(0,315)] rfl
            have b73 := rule0 tp lim (bit 8 8 5) a159 b56 b72 b71 [(5438,8391)] rfl
            have b74 := rule0 tp lim (bit 8 7 6) a153 b68 b67 b72 [(4581,6114)] rfl
            empty_box (rule0 tp lim (bit 8 8 6) a160 a117 b74 b73 [] rfl))
          (fun b76 =>
            have b77 := rule0 tp lim (swap2 (bit 8 7 3)) b48 s9 b76 a149 [(0,0)] rfl
            have b78 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b48 b76 [(6950,7070)] rfl
            have b79 := rule0 tp lim (bit 8 7 4) a151 b25 b40 b76 [(4520,4773)] rfl
            have b80 := rule0 tp lim (bit 9 6 3) a191 b77 b5 b3 [(0,0),(2930,3050),(10000,10000)] rfl
            have b81 := rule1 tp lim (bit 8 7 2) a106 b78 a142 a148 [(10000,10000)] rfl
            have b82 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b81 a149 a148 [(0,0)] rfl
            have b83 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b81 a142 a149 [(0,0)] rfl
            have b84 := rule0 tp lim (bit 8 8 2) a156 a113 b78 a155 [(0,3050)] rfl
            have b85 := rule0 tp lim (swap3 (bit 8 8 2)) b2 a113 b78 a156 [(0,0)] rfl
            have b86 := rule0 tp lim (bit 8 8 3) a157 b47 b76 b84 [(3900,7070)] rfl
            have b87 := rule0 tp lim (bit 8 8 4) a158 b53 b79 b86 [(0,1257)] rfl
            have b88 := rule0 tp lim (bit 8 7 5) a152 b42 b39 b79 [(2799,3365)] rfl
            have b89 := rule0 tp lim (bit 9 6 2) a190 b82 a182 a189 [(0,0),(10000,10000)] rfl
            have b90 := rule0 tp lim (bit 9 7 1) a197 b83 a189 a196 [(0,0),(10000,10000)] rfl
            have b91 := rule0 tp lim (bit 9 7 2) a198 b78 b89 b90 [(7843,7964)] rfl
            have b92 := rule0 tp lim (bit 9 8 1) a205 b85 b1 b0 [(0,0),(2930,3050),(10000,10000)] rfl
            have b93 := rule0 tp lim (bit 9 7 3) a199 b76 b80 b91 [(1105,1299)] rfl
            have b94 := rule0 tp lim (swap2 (bit 9 7 3)) b80 a150 a199 b91 [(0,0)] rfl
            have b95 := rule0 tp lim (bit 9 6 4) a192 b40 b46 b94 [(0,0),(6950,7070),(10000,10000)] rfl
            have b96 := rule0 tp lim (bit 9 8 2) a206 b84 b91 b92 [(1105,2157)] rfl
            have b97 := rule0 tp lim (bit 8 8 5) a159 b56 b88 b87 [(3238,5592)] rfl
            have b98 := rule0 tp lim (bit 9 8 3) a207 b86 b93 b96 [(4387,6648)] rfl
            have b99 := rule0 tp lim (swap2 (bit 9 8 4)) a200 a158 a208 b98 [(0,5613)] rfl
            have b100 := rule0 tp lim (bit 9 7 4) b99 b79 b95 b93 [(175,621)] rfl
            have b101 := rule0 tp lim (swap2 (bit 9 7 4)) b95 a151 b99 b93 [(6950,7070)] rfl
            have b102 := rule0 tp lim (bit 9 6 5) a193 b39 b52 b101 [(365,944)] rfl
            have b103 := rule0 tp lim (bit 9 8 4) a208 b87 b100 b98 [(2347,5438)] rfl
            have b104 := rule0 tp lim (swap2 (bit 9 8 5)) a201 b97 a209 b103 [(0,6705)] rfl
            empty_box (rule0 tp lim (bit 9 7 5) b104 b55 b102 b100 [] rfl)))
  have box6 : (((3050:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((3200:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 10 7 0) a238 a196 a231 a237 [(0,0),(6800,6950),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 10 6 1) a232 a189 a225 a231 [(0,0),(6800,6950),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 10 5 2) a226 a182 a220 a225 [(0,0),(6800,6950),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(6800,6950),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 10 4 3) a221 a176 a216 a220 [(0,0),(6800,6950),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(6800,6950),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(6800,6950),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 10 6 2) a233 b3 b2 b1 [(0,3200),(6800,7926),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(6800,6950),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(6800,6950),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(6800,6950),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b12 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(6800,6950),(10000,10000)] rfl
    have b13 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(6800,6950)] rfl
    have b14 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(6800,10000)] rfl
    have b15 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b16 := rule0 tp lim (bit 8 7 3) a150 s9 b9 b5 [(0,0),(3050,3200),(10000,10000)] rfl
    have b17 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b18 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(6800,10000)] rfl
    have b19 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(6800,6950)] rfl
    have b20 := rule0 tp lim (bit 7 5 5) a97 b13 s6 s5 [(7776,7926)] rfl
    have b21 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(6800,6950),(10000,10000)] rfl
    have b22 := rule0 tp lim (bit 8 6 4) a144 s7 b11 b9 [(0,0),(3050,3200),(10000,10000)] rfl
    have b23 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b24 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b25 := rule0 tp lim (bit 6 6 5) a68 s1 b13 s8 [(3050,3200)] rfl
    have b26 := rule0 tp lim (bit 7 4 6) a94 b18 a91 s6 [(0,0),(6800,7926),(10000,10000)] rfl
    have b27 := rule0 tp lim (bit 7 7 4) a107 b19 s7 s9 [(7776,7926)] rfl
    have b28 := rule0 tp lim (bit 8 5 5) a138 b20 b15 b11 [(7463,7629)] rfl
    have b29 := rule0 tp lim (swap2 (bit 8 5 5)) b15 b20 a138 a137 [(0,0)] rfl
    have b30 := rule0 tp lim (swap3 (bit 8 5 5)) b11 b20 a132 a138 [(0,0)] rfl
    have b31 := rule0 tp lim (bit 4 6 6) a18 a3 b23 b17 [(0,0),(6800,10000)] rfl
    have b32 := rule0 tp lim (bit 6 5 6) a65 s2 b18 b13 [(3050,3200)] rfl
    have b33 := rule0 tp lim (bit 6 8 4) a79 b24 b19 b14 [(3050,3200)] rfl
    have b34 := rule0 tp lim (swap3 (bit 6 8 4)) b14 a47 b19 a79 [(0,0)] rfl
    have b35 := rule0 tp lim (bit 7 6 5) a102 b25 b20 s7 [(1050,1294)] rfl
    have b36 := rule0 tp lim (swap3 (bit 8 7 4)) b16 b27 a144 a151 [(0,0),(3050,3200)] rfl
    have b37 := rule0 tp lim (bit 5 6 6) a40 b31 s2 s1 [(0,0),(6800,7926),(10000,10000)] rfl
    have b38 := rule0 tp lim (bit 7 5 6) a98 b32 b26 b20 [(1050,1294)] rfl
    have b39 := rule0 tp lim (swap2 (bit 7 5 6)) b26 a65 a98 b20 [(0,0)] rfl
    have b40 := rule0 tp lim (swap3 (bit 7 8 4)) a114 b33 b27 a115 [(0,1294)] rfl
    have b41 := rule0 tp lim (bit 8 6 5) a145 b35 b28 b22 [(1956,2217)] rfl
    have b42 := rule0 tp lim (swap3 (bit 8 6 5)) b22 a102 b28 a145 [(0,0)] rfl
    have b43 := rule0 tp lim (bit 6 6 6) a69 b37 b32 b25 [(400,850),(1063,1826),(3600,3900)] rfl
    have b44 := rule0 tp lim (bit 7 7 5) a108 s4 b35 b27 [(780,1174)] rfl
    have b45 := rule0 tp lim (bit 6 8 5) a80 a48 s4 b33 [(3600,6950)] rfl
    have b46 := rule0 tp lim (bit 7 6 6) a103 b43 b38 b35 [(6164,6802),(6827,7778)] rfl
    have b47 := rule0 tp lim (bit 6 7 6) a74 a43 b43 s4 [(2900,9600)] rfl
    have b48 := rule0 tp lim (bit 7 7 6) a109 b47 b46 b44 [(0,2172)] rfl
    have b49 := rule0 tp lim (swap2 (bit 6 8 6)) b47 a49 a81 b45 [(2900,6400)] rfl
    have b50 := rule0 tp lim (bit 9 5 4) a184 b30 b10 b6 [(0,0),(3050,3200),(10000,10000)] rfl
    have b51 := rule0 tp lim (bit 7 8 3) b40 b34 s9 b8 [(0,0)] rfl
    have b52 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b11 b42 [(0,0),(10000,10000)] rfl
    have b53 := rule0 tp lim (bit 9 4 5) a178 b29 b12 b10 [(0,0),(3050,3200),(10000,10000)] rfl
    have b54 := rule0 tp lim (bit 8 4 6) a133 b39 b21 b15 [(0,0),(3050,3200),(10000,10000)] rfl
    have b55 := rule0 tp lim (bit 8 7 4) a151 b27 b42 b16 [(4263,4579),(7463,7629)] rfl
    have b56 := rule0 tp lim (bit 9 5 5) a185 b28 b53 b50 [(1158,1624),(4358,4674),(7558,7724)] rfl
    have b57 := rule0 tp lim (bit 7 8 4) a115 b33 b27 b51 [(1050,1294)] rfl
    have b58 := rule0 tp lim (bit 8 5 6) a139 b38 b54 b28 [(1956,2217)] rfl
    have b59 := rule0 tp lim (swap3 (bit 8 8 4)) a157 b57 b55 a158 [(0,5417)] rfl
    have b60 := rule0 tp lim (bit 8 7 5) a152 b44 b41 b55 [(0,344),(2828,3544)] rfl
    have b61 := rule0 tp lim (bit 7 8 5) a116 b45 b44 b57 [(5308,7072)] rfl
    divide3 b43
      (fun b62 =>
        have b63 := rule1 tp lim (bit 6 6 6) b37 b62 b32 b25 [(10000,10000)] rfl
        have b64 := rule1 tp lim (bit 6 7 6) a43 b49 b62 s4 [(8593,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b64 a22 b63 s3 [] rfl))
      (fun b66 =>
        have b67 := rule1 tp lim (bit 6 6 6) b37 b66 b32 b25 [(6800,7926)] rfl
        have b68 := rule1 tp lim (bit 6 7 6) a43 b49 b66 s4 [(5543,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b68 a22 b67 s3 [] rfl))
      (fun b70 =>
        have b71 := rule0 tp lim (bit 7 6 6) a103 b70 b38 b35 [(6164,6802)] rfl
        have b72 := rule0 tp lim (bit 8 6 6) a146 b71 b58 b41 [(3389,4208)] rfl
        divide b36
          (fun b73 =>
            have b74 := rule0 tp lim (bit 8 7 4) a151 b27 b42 b73 [(7463,7629)] rfl
            have b75 := rule0 tp lim (bit 8 8 4) a158 b57 b74 a157 [(0,2217)] rfl
            have b76 := rule0 tp lim (bit 8 7 5) a152 b44 b41 b74 [(0,344)] rfl
            have b77 := rule0 tp lim (bit 8 8 5) a159 b61 b76 b75 [(5175,8382)] rfl
            have b78 := rule0 tp lim (bit 8 7 6) a153 b48 b72 b76 [(4752,6611)] rfl
            have b79 := rule1 tp lim (bit 8 8 6) a117 a160 b78 b77 [(0,240)] rfl
            have b80 := rule0 tp lim (swap2 (bit 8 8 6)) b78 a117 a160 b77 [(4752,4825)] rfl
            have b81 := rule1 tp lim (bit 8 7 6) b48 b80 b72 b76 [(1946,2172)] rfl
            have b82 := rule1 tp lim (bit 7 8 6) a81 b79 b48 b61 [(1612,10000)] rfl
            have b83 := rule1 tp lim (bit 7 7 6) a74 b81 b71 b44 [(0,3640)] rfl
            have b84 := rule0 tp lim (swap3 (bit 6 8 6)) b45 a49 b47 b82 [(3600,5488)] rfl
            have b85 := rule1 tp lim (bit 6 7 6) a43 b83 b70 s4 [(7687,10000)] rfl
            have b86 := rule0 tp lim (swap3 (bit 5 8 6)) a48 a26 b85 a49 [(0,2313)] rfl
            empty_box (rule0 tp lim (bit 6 8 5) b84 b86 s4 b33 [] rfl))
          (fun b88 =>
            have b89 := rule0 tp lim (swap2 (bit 8 7 3)) b52 s9 b88 a149 [(0,0)] rfl
            have b90 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b52 b88 [(6800,6950)] rfl
            have b91 := rule0 tp lim (swap3 (bit 8 8 3)) a156 b51 b88 b59 [(1383,6950)] rfl
            have b92 := rule0 tp lim (bit 8 7 4) a151 b27 b42 b88 [(4263,4579)] rfl
            have b93 := rule0 tp lim (bit 9 6 3) a191 b89 b6 b3 [(0,0),(3050,3200),(10000,10000)] rfl
            have b94 := rule1 tp lim (bit 8 7 2) a106 b90 a142 a148 [(10000,10000)] rfl
            have b95 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b94 a149 a148 [(0,0)] rfl
            have b96 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b94 a142 a149 [(0,0)] rfl
            have b97 := rule0 tp lim (swap2 (bit 9 7 2)) b3 b90 a198 a197 [(0,0),(6800,6950)] rfl
            have b98 := rule0 tp lim (bit 8 8 3) a157 a114 b88 b91 [(0,5567)] rfl
            have b99 := rule0 tp lim (bit 9 6 2) b97 b95 a182 a189 [(0,0)] rfl
            have b100 := rule0 tp lim (bit 9 7 1) a197 b96 a189 a196 [(0,0),(10000,10000)] rfl
            have b101 := rule0 tp lim (bit 9 7 2) a198 b90 b99 b100 [(7776,7926)] rfl
            have b102 := rule0 tp lim (bit 10 6 2) a233 b99 b2 b1 [(0,0),(3050,3200),(10000,10000)] rfl
            have b103 := rule0 tp lim (bit 10 7 1) a239 b100 b1 b0 [(0,3200),(6800,6950),(10000,10000)] rfl
            have b104 := rule0 tp lim (bit 9 7 3) a199 b88 b93 b101 [(1050,1294)] rfl
            have b105 := rule0 tp lim (swap2 (bit 9 7 3)) b93 a150 a199 b101 [(0,0)] rfl
            have b106 := rule0 tp lim (bit 9 6 4) a192 b42 b50 b105 [(0,0),(6800,6950),(10000,10000)] rfl
            have b107 := rule0 tp lim (bit 10 7 2) a240 b101 b102 b103 [(513,829),(1063,7629)] rfl
            have b108 := rule0 tp lim (bit 9 8 2) a206 b91 b101 a205 [(0,1803)] rfl
            have b109 := rule0 tp lim (swap2 (bit 9 6 3)) a183 b89 b105 b99 [(0,0),(10000,10000)] rfl
            have b110 := rule0 tp lim (bit 9 8 3) a207 b98 b104 b108 [(5121,8950)] rfl
            have b111 := rule0 tp lim (swap2 (bit 9 8 4)) a200 a158 a208 b110 [(0,4879)] rfl
            have b112 := rule0 tp lim (bit 9 7 4) b111 b92 b106 b104 [(290,850)] rfl
            have b113 := rule0 tp lim (swap2 (bit 9 7 4)) b106 a151 b111 b104 [(6800,6950)] rfl
            have b114 := rule0 tp lim (bit 9 6 5) a193 b41 b56 b113 [(716,1446)] rfl
            have b115 := rule0 tp lim (swap2 (bit 9 6 5)) b56 a145 a193 b113 [(1158,1624)] rfl
            have b116 := rule0 tp lim (swap2 (bit 9 6 4)) a184 b42 b113 b105 [(3050,3200)] rfl
            have b117 := rule0 tp lim (swap2 (bit 9 5 4)) a177 b30 b116 b109 [(6800,6950)] rfl
            have b118 := rule0 tp lim (swap3 (bit 9 5 4)) b109 a137 b117 a184 [(0,0)] rfl
            have b119 := rule0 tp lim (bit 9 7 5) a201 b60 b114 b112 [(6569,8994)] rfl
            have b120 := rule0 tp lim (swap2 (bit 9 5 5)) b53 a138 b115 b50 [(3050,3200)] rfl
            have b121 := rule0 tp lim (bit 10 5 3) a227 b118 b4 b2 [(0,0),(3050,3200),(10000,10000)] rfl
            have b122 := rule1 tp lim (bit 9 4 4) a131 b117 a171 a176 [(10000,10000)] rfl
            have b123 := rule0 tp lim (swap2 (bit 9 4 4)) a171 b122 a177 a176 [(0,0)] rfl
            have b124 := rule0 tp lim (swap3 (bit 9 4 4)) a176 b122 a171 a177 [(0,0)] rfl
            have b125 := rule0 tp lim (bit 10 3 4) a217 b123 a213 a216 [(0,0),(10000,10000)] rfl
            have b126 := rule0 tp lim (bit 10 4 3) a221 b124 a216 a220 [(0,0),(10000,10000)] rfl
            have b127 := rule0 tp lim (bit 10 4 4) a222 b117 b125 b126 [(7776,7926)] rfl
            have b128 := rule0 tp lim (bit 10 4 5) a223 b120 a218 b127 [(0,1294)] rfl
            have b129 := rule0 tp lim (bit 10 5 4) a228 b116 b127 b121 [(1050,1294)] rfl
            have b130 := rule0 tp lim (swap3 (bit 10 5 4)) b121 a184 b127 a228 [(0,0)] rfl
            have b131 := rule0 tp lim (bit 10 5 5) a229 b115 b128 b129 [(6892,8597)] rfl
            have b132 := rule0 tp lim (swap3 (bit 10 6 5)) a235 b114 b131 a236 [(0,2890)] rfl
            have b133 := rule0 tp lim (swap3 (bit 10 6 4)) a234 b113 b129 b132 [(3592,6876)] rfl
            have b134 := rule0 tp lim (bit 10 6 3) b133 b105 b130 b7 [(6800,6876)] rfl
            have b135 := rule0 tp lim (bit 10 7 3) a241 b104 b134 b107 [(0,1817),(1880,2367)] rfl
            have b136 := rule0 tp lim (bit 10 6 4) a235 b113 b129 b134 [(0,76)] rfl
            have b137 := rule0 tp lim (bit 10 7 4) a242 b112 b136 b135 [(7285,9912)] rfl
            have b138 := rule0 tp lim (bit 10 6 5) a236 b114 b131 b136 [(864,2890)] rfl
            empty_box (rule0 tp lim (bit 10 7 5) a243 b119 b138 b137 [] rfl)))
  have box7 : (((3200:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((3400:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(6600,6800),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(6600,6800),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(6600,6800),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 10 3 4) a217 a171 a213 a216 [(0,0),(6600,6800),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(6600,6800),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(6600,6800),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(6600,6800),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 10 2 5) a214 a167 a211 a213 [(0,0),(6600,6800),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(6600,6800),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(6600,6800)] rfl
    have b11 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(6600,10000)] rfl
    have b12 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b13 := rule0 tp lim (bit 8 7 3) a150 s9 b5 b1 [(0,0),(3200,3400),(10000,10000)] rfl
    have b14 := rule0 tp lim (bit 9 2 6) a168 a124 a164 a167 [(0,0),(6600,6800),(10000,10000)] rfl
    have b15 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b16 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(6600,10000)] rfl
    have b17 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(6600,6800)] rfl
    have b18 := rule0 tp lim (bit 7 5 5) a97 b10 s6 s5 [(7688,7888)] rfl
    have b19 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(6600,6800),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 8 6 4) a144 s7 b8 b5 [(0,0),(3200,3400),(10000,10000)] rfl
    have b21 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b22 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b23 := rule0 tp lim (bit 6 6 5) a68 s1 b10 s8 [(3200,3400)] rfl
    have b24 := rule0 tp lim (bit 7 4 6) a94 b16 a91 s6 [(0,0),(6600,7888),(10000,10000)] rfl
    have b25 := rule0 tp lim (bit 7 7 4) a107 b17 s7 s9 [(7688,7888)] rfl
    have b26 := rule0 tp lim (bit 8 5 5) a138 b18 b12 b8 [(7318,7540)] rfl
    have b27 := rule0 tp lim (swap2 (bit 8 5 5)) b12 b18 a138 a137 [(0,0)] rfl
    have b28 := rule0 tp lim (swap3 (bit 8 5 5)) b8 b18 a132 a138 [(0,0)] rfl
    have b29 := rule0 tp lim (bit 4 6 6) a18 a3 b21 b15 [(0,0),(6600,10000)] rfl
    have b30 := rule0 tp lim (bit 6 5 6) a65 s2 b16 b10 [(3200,3400)] rfl
    have b31 := rule0 tp lim (bit 6 8 4) a79 b22 b17 b11 [(3200,3400)] rfl
    have b32 := rule0 tp lim (swap3 (bit 6 8 4)) b11 a47 b17 a79 [(0,0)] rfl
    have b33 := rule0 tp lim (bit 7 6 5) a102 b23 b18 s7 [(956,1288)] rfl
    have b34 := rule0 tp lim (swap3 (bit 8 7 4)) b13 b25 a144 a151 [(0,0),(3200,3400)] rfl
    have b35 := rule0 tp lim (bit 5 6 6) a40 b29 s2 s1 [(0,0),(6600,7888),(10000,10000)] rfl
    have b36 := rule0 tp lim (bit 7 5 6) a98 b30 b24 b18 [(956,1288)] rfl
    have b37 := rule0 tp lim (swap2 (bit 7 5 6)) b24 a65 a98 b18 [(0,0)] rfl
    have b38 := rule0 tp lim (bit 8 6 5) a145 b33 b26 b20 [(2022,2377)] rfl
    have b39 := rule0 tp lim (swap3 (bit 8 6 5)) b20 a102 b26 a145 [(0,0)] rfl
    have b40 := rule0 tp lim (bit 5 8 5) a48 a25 s3 b22 [(0,0),(6600,10000)] rfl
    have b41 := rule0 tp lim (bit 6 6 6) a69 b35 b30 b23 [(0,400),(518,1488),(3200,3600)] rfl
    have b42 := rule0 tp lim (bit 7 7 5) a108 s4 b33 b25 [(824,1356)] rfl
    have b43 := rule0 tp lim (swap2 (bit 8 5 6)) a133 b36 a139 b26 [(0,2377)] rfl
    have b44 := rule0 tp lim (bit 6 8 5) a80 b40 s4 b31 [(3200,4688),(6600,6800)] rfl
    have b45 := rule0 tp lim (bit 7 6 6) a103 b41 b36 b33 [(6200,8088)] rfl
    have b46 := rule0 tp lim (swap2 (bit 6 8 6)) a74 a49 a81 b44 [(0,6800)] rfl
    have b47 := rule0 tp lim (bit 9 5 4) a184 b28 b6 b2 [(0,0),(3200,3400),(10000,10000)] rfl
    have b48 := rule0 tp lim (bit 7 8 3) a114 b32 s9 b4 [(0,0),(3200,3400),(10000,10000)] rfl
    have b49 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b8 b39 [(0,0),(10000,10000)] rfl
    have b50 := rule0 tp lim (bit 9 4 5) a178 b27 b9 b6 [(0,0),(3200,3400),(10000,10000)] rfl
    have b51 := rule0 tp lim (bit 8 4 6) b43 b37 b19 b12 [(0,0)] rfl
    have b52 := rule0 tp lim (swap2 (bit 8 4 6)) a128 b37 b51 b12 [(0,0),(10000,10000)] rfl
    have b53 := rule0 tp lim (bit 8 7 4) a151 b25 b39 b13 [(3918,4340),(7318,7540)] rfl
    have b54 := rule0 tp lim (bit 9 5 5) a185 b26 b50 b47 [(636,1259),(4036,4459),(7436,7659)] rfl
    have b55 := rule0 tp lim (bit 7 8 4) a115 b31 b25 b48 [(956,1288)] rfl
    have b56 := rule0 tp lim (bit 8 5 6) a139 b36 b51 b26 [(2022,2377)] rfl
    have b57 := rule0 tp lim (bit 8 7 5) a152 b42 b38 b53 [(0,397),(2821,3797)] rfl
    have b58 := rule0 tp lim (bit 7 8 5) a116 b44 b42 b55 [(5044,7196)] rfl
    have b59 := rule0 tp lim (bit 8 6 6) a146 b45 b56 b38 [(2496,3972)] rfl
    divide3 b41
      (fun b60 =>
        have b61 := rule0 tp lim (bit 7 6 6) a103 b60 b36 b33 [(7288,8088)] rfl
        have b62 := rule0 tp lim (bit 8 6 6) a146 b61 b56 b38 [(2496,3624)] rfl
        have b63 := rule0 tp lim (bit 7 7 6) a109 a74 b61 b42 [(0,1888)] rfl
        have b64 := rule0 tp lim (bit 8 7 6) a153 b63 b62 b57 [(1937,4683),(5337,7504)] rfl
        divide b34
          (fun b65 =>
            have b66 := rule0 tp lim (bit 8 7 4) a151 b25 b39 b65 [(7318,7540)] rfl
            have b67 := rule0 tp lim (bit 8 8 4) a158 b55 b66 a157 [(0,2377)] rfl
            have b68 := rule0 tp lim (bit 8 7 5) a152 b42 b38 b66 [(0,397)] rfl
            have b69 := rule0 tp lim (bit 8 8 5) a159 b58 b68 b67 [(4779,8386)] rfl
            have b70 := rule0 tp lim (bit 8 7 6) a153 b63 b62 b68 [(5337,7504)] rfl
            empty_box (rule0 tp lim (bit 8 8 6) a160 a117 b70 b69 [] rfl))
          (fun b72 =>
            have b73 := rule0 tp lim (swap2 (bit 8 7 3)) b49 s9 b72 a149 [(0,0)] rfl
            have b74 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b49 b72 [(6600,6800)] rfl
            have b75 := rule0 tp lim (bit 8 7 4) a151 b25 b39 b72 [(3918,4340)] rfl
            have b76 := rule0 tp lim (bit 9 6 3) a191 b73 b2 b0 [(0,0),(3200,3400),(10000,10000)] rfl
            have b77 := rule1 tp lim (bit 8 7 2) a106 b74 a142 a148 [(10000,10000)] rfl
            have b78 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b77 a149 a148 [(0,0)] rfl
            have b79 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b77 a142 a149 [(0,0)] rfl
            have b80 := rule0 tp lim (bit 8 7 5) a152 b42 b38 b75 [(2821,3797)] rfl
            have b81 := rule0 tp lim (bit 9 6 2) a190 b78 a182 a189 [(0,0),(10000,10000)] rfl
            have b82 := rule0 tp lim (bit 9 7 1) a197 b79 a189 a196 [(0,0),(10000,10000)] rfl
            have b83 := rule0 tp lim (bit 9 7 2) a198 b74 b81 b82 [(7688,7888)] rfl
            have b84 := rule0 tp lim (bit 9 7 3) a199 b72 b76 b83 [(956,1288)] rfl
            have b85 := rule0 tp lim (swap2 (bit 9 7 3)) b76 a150 a199 b83 [(0,0)] rfl
            have b86 := rule0 tp lim (bit 9 6 4) a192 b39 b47 b85 [(0,0),(6600,6800),(10000,10000)] rfl
            have b87 := rule0 tp lim (bit 9 8 2) a206 a156 b83 a205 [(0,2312)] rfl
            have b88 := rule0 tp lim (bit 9 7 4) a200 b75 b86 b84 [(436,1191),(7236,7791)] rfl
            have b89 := rule0 tp lim (swap2 (bit 9 6 3)) a183 b73 b85 b81 [(0,0),(10000,10000)] rfl
            have b90 := rule0 tp lim (bit 9 8 3) a207 a157 b84 b87 [(3000,9044)] rfl
            have b91 := rule0 tp lim (swap2 (bit 9 8 4)) b88 a158 a208 b90 [(436,1191)] rfl
            have b92 := rule0 tp lim (swap2 (bit 9 7 4)) b86 a151 b91 b84 [(6600,6800)] rfl
            have b93 := rule0 tp lim (swap2 (bit 9 6 4)) a184 b39 b92 b85 [(3200,3400)] rfl
            have b94 := rule0 tp lim (bit 9 6 5) a193 b38 b54 b92 [(1132,2117)] rfl
            have b95 := rule0 tp lim (swap2 (bit 9 6 5)) b54 a145 a193 b92 [(636,1259)] rfl
            have b96 := rule0 tp lim (swap2 (bit 9 5 4)) a177 b28 b93 b89 [(6600,6800)] rfl
            have b97 := rule0 tp lim (swap2 (bit 9 5 5)) b50 a138 b95 b47 [(3200,3400)] rfl
            have b98 := rule0 tp lim (bit 9 7 5) a201 b80 b94 b91 [(5401,7530)] rfl
            have b99 := rule1 tp lim (bit 9 4 4) a131 b96 a171 a176 [(10000,10000)] rfl
            have b100 := rule0 tp lim (swap2 (bit 9 4 4)) a171 b99 a177 a176 [(0,0)] rfl
            have b101 := rule0 tp lim (swap3 (bit 9 4 4)) a176 b99 a171 a177 [(0,0)] rfl
            have b102 := rule0 tp lim (swap2 (bit 9 4 5)) b9 a132 a178 b96 [(0,0)] rfl
            have b103 := rule0 tp lim (swap2 (bit 9 7 6)) a194 b64 a202 b98 [(0,3980)] rfl
            have b104 := rule0 tp lim (swap2 (bit 9 6 6)) a186 b62 b103 b94 [(2670,8070)] rfl
            have b105 := rule0 tp lim (bit 10 3 4) a217 b100 a213 a216 [(0,0),(10000,10000)] rfl
            have b106 := rule0 tp lim (bit 10 4 3) a221 b101 a216 a220 [(0,0),(10000,10000)] rfl
            have b107 := rule0 tp lim (bit 10 4 4) a222 b96 b105 b106 [(7688,7888)] rfl
            have b108 := rule0 tp lim (bit 10 3 5) a218 b102 b7 b3 [(0,0),(3200,3400),(10000,10000)] rfl
            have b109 := rule0 tp lim (bit 10 5 4) a228 b93 b107 a227 [(0,1288)] rfl
            have b110 := rule0 tp lim (bit 10 4 5) a223 b97 b108 b107 [(956,1288)] rfl
            have b111 := rule0 tp lim (swap2 (bit 10 4 5)) b108 a178 a223 b107 [(0,0)] rfl
            have b112 := rule0 tp lim (swap2 (bit 9 5 6)) a179 b56 b104 b54 [(0,6047)] rfl
            have b113 := rule0 tp lim (swap2 (bit 10 3 5)) a214 b102 b111 b105 [(0,0),(10000,10000)] rfl
            have b114 := rule0 tp lim (bit 10 5 5) a229 b95 b110 b109 [(6995,8841)] rfl
            have b115 := rule0 tp lim (swap2 (bit 9 4 6)) a173 b51 b112 b97 [(553,6800)] rfl
            have b116 := rule0 tp lim (swap2 (bit 10 5 6)) a224 b104 a230 b114 [(0,2151)] rfl
            have b117 := rule0 tp lim (swap2 (bit 10 4 6)) a219 b112 b116 b110 [(4505,9044)] rfl
            have b118 := rule0 tp lim (swap2 (bit 10 3 6)) a215 a173 b117 a218 [(0,5495)] rfl
            divide b52
              (fun b119 =>
                have b120 := rule0 tp lim (swap2 (bit 9 3 6)) a168 b119 b115 b102 [(3200,9447)] rfl
                have b121 := rule1 tp lim (bit 9 2 6) a124 b120 a164 a167 [(10000,10000)] rfl
                have b122 := rule0 tp lim (swap2 (bit 9 2 6)) a164 b121 a168 a167 [(0,0)] rfl
                have b123 := rule0 tp lim (swap2 (bit 10 2 6)) a212 b120 b118 b113 [(1293,8976)] rfl
                empty_box (rule0 tp lim (bit 10 1 6) b123 b122 a210 a211 [] rfl))
              (fun b125 =>
                have b126 := rule0 tp lim (bit 9 3 6) b115 b125 b14 b9 [(6600,6800)] rfl
                have b127 := rule0 tp lim (bit 9 4 6) a179 a133 b126 b97 [(0,200)] rfl
                have b128 := rule0 tp lim (bit 10 3 6) a219 b126 a215 a218 [(0,7888)] rfl
                have b129 := rule0 tp lim (bit 10 4 6) a224 b127 b128 b110 [(756,9044)] rfl
                have b130 := rule0 tp lim (bit 9 5 6) b104 b56 b127 b95 [(7732,8070)] rfl
                empty_box (rule0 tp lim (bit 10 5 6) a230 b130 b129 b114 [] rfl))))
      (fun b134 =>
        have b135 := rule1 tp lim (bit 6 6 6) b35 b134 b30 b23 [(6600,7888)] rfl
        have b136 := rule1 tp lim (bit 6 7 6) a43 b46 b134 s4 [(5035,10000)] rfl
        empty_box (rule0 tp lim (bit 5 7 6) b136 a22 b135 s3 [] rfl))
      (fun b138 =>
        have b139 := rule1 tp lim (bit 6 6 6) b35 b138 b30 b23 [(0,0)] rfl
        have b140 := rule0 tp lim (bit 7 6 6) a103 b138 b36 b33 [(6200,7064)] rfl
        have b141 := rule0 tp lim (bit 6 7 6) a74 a43 b138 s4 [(3000,6800)] rfl
        have b142 := rule0 tp lim (bit 8 6 6) a146 b140 b56 b38 [(2844,3972)] rfl
        have b143 := rule0 tp lim (bit 7 7 6) a109 b141 b45 b42 [(0,2016)] rfl
        have b144 := rule0 tp lim (bit 5 7 6) a43 a22 b139 s3 [(0,0),(6600,10000)] rfl
        have b145 := rule0 tp lim (bit 8 7 6) a153 b143 b142 b57 [(1545,4335),(4945,7156)] rfl
        divide b34
          (fun b146 =>
            have b147 := rule0 tp lim (bit 8 7 4) a151 b25 b39 b146 [(7318,7540)] rfl
            have b148 := rule0 tp lim (bit 8 8 4) a158 b55 b147 a157 [(0,2377)] rfl
            have b149 := rule0 tp lim (bit 8 7 5) a152 b42 b38 b147 [(0,397)] rfl
            have b150 := rule0 tp lim (bit 8 8 5) a159 b58 b149 b148 [(4779,8386)] rfl
            have b151 := rule0 tp lim (bit 8 7 6) a153 b143 b142 b149 [(4945,7156)] rfl
            have b152 := rule0 tp lim (swap2 (bit 8 8 6)) b151 a117 a160 b150 [(4945,5221)] rfl
            have b153 := rule0 tp lim (swap3 (bit 8 8 6)) b150 a117 b151 a160 [(4779,5055)] rfl
            have b154 := rule1 tp lim (bit 8 7 6) b143 b152 b59 b57 [(1205,2016)] rfl
            have b155 := rule1 tp lim (bit 8 8 5) b58 b153 b149 b148 [(6385,7196)] rfl
            have b156 := rule1 tp lim (bit 7 7 6) a74 b154 b45 b42 [(0,5535)] rfl
            have b157 := rule1 tp lim (bit 7 8 5) b44 b155 b42 b55 [(3200,4688)] rfl
            have b158 := rule1 tp lim (bit 6 7 6) b144 b156 b138 s4 [(6600,10000)] rfl
            have b159 := rule1 tp lim (bit 6 8 5) b40 b157 s4 b31 [(6600,10000)] rfl
            empty_box (rule0 tp lim (bit 5 8 6) a49 a26 b158 b159 [] rfl))
          (fun b161 =>
            have b162 := rule0 tp lim (swap2 (bit 8 7 3)) b49 s9 b161 a149 [(0,0)] rfl
            have b163 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b49 b161 [(6600,6800)] rfl
            have b164 := rule0 tp lim (bit 8 7 4) a151 b25 b39 b161 [(3918,4340)] rfl
            have b165 := rule0 tp lim (bit 9 6 3) a191 b162 b2 b0 [(0,0),(3200,3400),(10000,10000)] rfl
            have b166 := rule1 tp lim (bit 8 7 2) a106 b163 a142 a148 [(10000,10000)] rfl
            have b167 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b166 a149 a148 [(0,0)] rfl
            have b168 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b166 a142 a149 [(0,0)] rfl
            have b169 := rule0 tp lim (bit 8 7 5) a152 b42 b38 b164 [(2821,3797)] rfl
            have b170 := rule0 tp lim (bit 9 6 2) a190 b167 a182 a189 [(0,0),(10000,10000)] rfl
            have b171 := rule0 tp lim (bit 9 7 1) a197 b168 a189 a196 [(0,0),(10000,10000)] rfl
            have b172 := rule0 tp lim (bit 9 7 2) a198 b163 b170 b171 [(7688,7888)] rfl
            have b173 := rule0 tp lim (bit 9 7 3) a199 b161 b165 b172 [(956,1288)] rfl
            have b174 := rule0 tp lim (swap2 (bit 9 7 3)) b165 a150 a199 b172 [(0,0)] rfl
            have b175 := rule0 tp lim (bit 9 6 4) a192 b39 b47 b174 [(0,0),(6600,6800),(10000,10000)] rfl
            have b176 := rule0 tp lim (bit 9 8 2) a206 a156 b172 a205 [(0,2312)] rfl
            have b177 := rule0 tp lim (bit 9 7 4) a200 b164 b175 b173 [(436,1191),(7236,7791)] rfl
            have b178 := rule0 tp lim (swap2 (bit 9 6 3)) a183 b162 b174 b170 [(0,0),(10000,10000)] rfl
            have b179 := rule0 tp lim (bit 9 8 3) a207 a157 b173 b176 [(3000,9044)] rfl
            have b180 := rule0 tp lim (swap2 (bit 9 8 4)) b177 a158 a208 b179 [(436,1191)] rfl
            have b181 := rule0 tp lim (swap2 (bit 9 7 4)) b175 a151 b180 b173 [(6600,6800)] rfl
            have b182 := rule0 tp lim (swap2 (bit 9 6 4)) a184 b39 b181 b174 [(3200,3400)] rfl
            have b183 := rule0 tp lim (bit 9 6 5) a193 b38 b54 b181 [(1132,2117)] rfl
            have b184 := rule0 tp lim (swap2 (bit 9 6 5)) b54 a145 a193 b181 [(636,1259)] rfl
            have b185 := rule0 tp lim (swap2 (bit 9 5 4)) a177 b28 b182 b178 [(6600,6800)] rfl
            have b186 := rule0 tp lim (swap2 (bit 9 5 5)) b50 a138 b184 b47 [(3200,3400)] rfl
            have b187 := rule0 tp lim (bit 9 7 5) a201 b169 b183 b180 [(5401,7530)] rfl
            have b188 := rule1 tp lim (bit 9 4 4) a131 b185 a171 a176 [(10000,10000)] rfl
            have b189 := rule0 tp lim (swap2 (bit 9 4 4)) a171 b188 a177 a176 [(0,0)] rfl
            have b190 := rule0 tp lim (swap3 (bit 9 4 4)) a176 b188 a171 a177 [(0,0)] rfl
            have b191 := rule0 tp lim (swap2 (bit 9 4 5)) b9 a132 a178 b185 [(0,0)] rfl
            have b192 := rule0 tp lim (swap2 (bit 9 7 6)) a194 b145 a202 b187 [(0,4105)] rfl
            have b193 := rule0 tp lim (swap2 (bit 9 6 6)) a186 b142 b192 b183 [(2427,7958)] rfl
            have b194 := rule0 tp lim (bit 10 3 4) a217 b189 a213 a216 [(0,0),(10000,10000)] rfl
            have b195 := rule0 tp lim (bit 10 4 3) a221 b190 a216 a220 [(0,0),(10000,10000)] rfl
            have b196 := rule0 tp lim (bit 10 4 4) a222 b185 b194 b195 [(7688,7888)] rfl
            have b197 := rule0 tp lim (bit 10 3 5) a218 b191 b7 b3 [(0,0),(3200,3400),(10000,10000)] rfl
            have b198 := rule0 tp lim (bit 10 5 4) a228 b182 b196 a227 [(0,1288)] rfl
            have b199 := rule0 tp lim (bit 10 4 5) a223 b186 b197 b196 [(956,1288)] rfl
            have b200 := rule0 tp lim (swap2 (bit 10 4 5)) b197 a178 a223 b196 [(0,0)] rfl
            have b201 := rule0 tp lim (swap2 (bit 9 5 6)) a179 b56 b193 b54 [(0,6290)] rfl
            have b202 := rule0 tp lim (swap2 (bit 10 3 5)) a214 b191 b200 b194 [(0,0),(10000,10000)] rfl
            have b203 := rule0 tp lim (bit 10 5 5) a229 b184 b199 b198 [(6995,8841)] rfl
            have b204 := rule0 tp lim (swap2 (bit 9 4 6)) a173 b51 b201 b186 [(310,6800)] rfl
            have b205 := rule0 tp lim (swap2 (bit 10 5 6)) a224 b193 a230 b203 [(0,2229)] rfl
            have b206 := rule0 tp lim (swap2 (bit 10 4 6)) a219 b201 b205 b199 [(4344,9044)] rfl
            have b207 := rule0 tp lim (swap2 (bit 10 3 6)) a215 a173 b206 a218 [(0,5656)] rfl
            divide b52
              (fun b208 =>
                have b209 := rule0 tp lim (swap2 (bit 9 3 6)) a168 b208 b204 b191 [(3200,9690)] rfl
                have b210 := rule1 tp lim (bit 9 2 6) a124 b209 a164 a167 [(10000,10000)] rfl
                have b211 := rule0 tp lim (swap2 (bit 9 2 6)) a164 b210 a168 a167 [(0,0)] rfl
                have b212 := rule0 tp lim (swap2 (bit 10 2 6)) a212 b209 b207 b202 [(1049,8976)] rfl
                empty_box (rule0 tp lim (bit 10 1 6) b212 b211 a210 a211 [] rfl))
              (fun b214 =>
                have b215 := rule0 tp lim (bit 9 3 6) b204 b214 b14 b9 [(6600,6800)] rfl
                have b216 := rule0 tp lim (bit 9 4 6) a179 a133 b215 b186 [(0,200)] rfl
                have b217 := rule0 tp lim (bit 10 3 6) a219 b215 a215 a218 [(0,7888)] rfl
                have b218 := rule0 tp lim (bit 10 4 6) a224 b216 b217 b199 [(756,9044)] rfl
                have b219 := rule0 tp lim (bit 9 5 6) b193 b56 b216 b184 [(7732,7958)] rfl
                empty_box (rule0 tp lim (bit 10 5 6) a230 b219 b218 b203 [] rfl))))
  have box8 : (((3400:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((3650:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(6350,6600),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(6350,6600),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(6350,6600),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(6350,6600),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 10 3 4) a217 a171 a213 a216 [(0,0),(6350,6600),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 4 2 7) a9 a0 a7 a8 [(0,0),(6350,10000)] rfl
    have b6 := rule0 tp lim (bit 7 8 2) a113 a77 a106 a112 [(0,0),(6350,6600),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(6350,6600),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(6350,6600),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 10 2 5) a214 a167 a211 a213 [(0,0),(6350,6600),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 5 2 7) a29 b5 a27 a28 [(0,0),(6350,7841),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b12 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(6350,6600),(10000,10000)] rfl
    have b13 := rule0 tp lim (bit 6 2 7) a54 b10 a52 a53 [(0,0),(6350,7841),(10000,10000)] rfl
    have b14 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(6350,6600)] rfl
    have b15 := rule0 tp lim (bit 6 8 3) a78 a46 a72 a77 [(0,0),(6350,10000)] rfl
    have b16 := rule0 tp lim (bit 7 0 8) a85 a51 a83 a84 [(0,0),(6350,10000)] rfl
    have b17 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b18 := rule0 tp lim (bit 8 7 3) a150 s9 b7 b2 [(0,0),(3400,3650),(10000,10000)] rfl
    have b19 := rule0 tp lim (bit 9 2 6) a168 a124 a164 a167 [(0,0),(6350,6600),(10000,10000)] rfl
    have b20 := rule1 tp lim (bit 5 6 5) a17 s1 unit0 a39 [(0,0)] rfl
    have b21 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(6350,10000)] rfl
    have b22 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(6350,6600)] rfl
    have b23 := rule0 tp lim (bit 7 2 7) a89 b13 a86 a88 [(0,0),(6350,7841),(10000,10000)] rfl
    have b24 := rule0 tp lim (bit 7 5 5) a97 b14 s6 s5 [(7591,7841)] rfl
    have b25 := rule0 tp lim (bit 8 0 8) a121 b16 a119 a120 [(0,0),(6350,7841),(10000,10000)] rfl
    have b26 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(6350,6600),(10000,10000)] rfl
    have b27 := rule0 tp lim (bit 8 6 4) a144 s7 b11 b7 [(0,0),(3400,3650),(10000,10000)] rfl
    have b28 := rule0 tp lim (bit 9 1 7) a165 a122 a162 a164 [(0,0),(6350,6600),(10000,10000)] rfl
    have b29 := rule1 tp lim (bit 5 5 6) a15 s2 a34 unit0 [(0,0)] rfl
    have b30 := rule0 tp lim (swap2 (bit 5 5 6)) a34 a15 s2 unit0 [(0,0)] rfl
    have b31 := rule0 tp lim (bit 5 8 4) a47 a24 s0 a46 [(0,0)] rfl
    have b32 := rule1 tp lim (bit 5 8 4) a24 a47 s0 a46 [(0,0)] rfl
    have b33 := rule0 tp lim (bit 6 6 5) a68 s1 b14 s8 [(3400,3650)] rfl
    have b34 := rule0 tp lim (bit 7 4 6) a94 b21 a91 s6 [(0,0),(6350,7841),(10000,10000)] rfl
    have b35 := rule0 tp lim (bit 7 7 4) a107 b22 s7 s9 [(7591,7841)] rfl
    have b36 := rule0 tp lim (bit 8 2 7) a125 b23 a122 a124 [(0,0),(6350,7841),(10000,10000)] rfl
    have b37 := rule0 tp lim (bit 8 5 5) a138 b24 b17 b11 [(7138,7420)] rfl
    have b38 := rule0 tp lim (swap2 (bit 8 5 5)) b17 b24 a138 a137 [(0,0)] rfl
    have b39 := rule0 tp lim (swap3 (bit 8 5 5)) b11 b24 a132 a138 [(0,0)] rfl
    have b40 := rule0 tp lim (bit 9 3 6) a173 b26 b19 b12 [(0,3650),(6350,7841),(10000,10000)] rfl
    have b41 := rule0 tp lim (bit 4 6 6) a18 a3 b29 b20 [(0,0),(6350,10000)] rfl
    have b42 := rule1 tp lim (bit 5 7 5) a21 s3 s1 s0 [(0,0)] rfl
    have b43 := rule0 tp lim (bit 6 5 6) a65 s2 b21 b14 [(3400,3650)] rfl
    have b44 := rule0 tp lim (swap2 (bit 6 5 6)) b21 s2 a65 b14 [(0,0)] rfl
    have b45 := rule0 tp lim (bit 6 8 4) a79 b31 b22 b15 [(3400,3650)] rfl
    have b46 := rule0 tp lim (swap3 (bit 6 8 4)) b15 a47 b22 a79 [(0,0)] rfl
    have b47 := rule0 tp lim (bit 7 3 7) a92 a57 b23 a91 [(0,3650),(6350,10000)] rfl
    have b48 := rule0 tp lim (bit 7 6 5) a102 b33 b24 s7 [(826,1253)] rfl
    have b49 := rule0 tp lim (swap3 (bit 8 7 4)) b18 b35 a144 a151 [(0,0),(3400,3650)] rfl
    have b50 := rule0 tp lim (bit 4 8 5) a25 a6 b42 b32 [(0,0),(6350,10000)] rfl
    have b51 := rule0 tp lim (bit 5 6 6) a40 b41 s2 s1 [(0,0),(6350,7841),(10000,10000)] rfl
    have b52 := rule0 tp lim (bit 7 5 6) a98 b43 b34 b24 [(826,1253)] rfl
    have b53 := rule0 tp lim (swap2 (bit 7 5 6)) b34 a65 a98 b24 [(0,0)] rfl
    have b54 := rule0 tp lim (bit 8 6 5) a145 b48 b37 b27 [(2122,2582)] rfl
    have b55 := rule0 tp lim (swap3 (bit 8 6 5)) b27 a102 b37 a145 [(0,0)] rfl
    have b56 := rule0 tp lim (bit 5 8 5) a48 b50 s3 b31 [(0,0),(6350,7841),(10000,10000)] rfl
    have b57 := rule0 tp lim (bit 6 6 6) a69 b51 b43 b33 [(0,1041),(2700,3200)] rfl
    have b58 := rule0 tp lim (bit 7 7 5) a108 s4 b48 b35 [(906,1583)] rfl
    have b59 := rule0 tp lim (swap2 (bit 8 5 6)) a133 b52 a139 b37 [(0,2582)] rfl
    have b60 := rule0 tp lim (bit 6 5 7) a66 a37 a61 b43 [(0,6600)] rfl
    have b61 := rule0 tp lim (swap2 (bit 6 5 7)) a61 a37 a66 b43 [(0,6600)] rfl
    have b62 := rule0 tp lim (bit 6 8 5) a80 b56 s4 b45 [(2700,3200),(3488,4441),(6350,6600)] rfl
    have b63 := rule0 tp lim (bit 7 6 6) a103 b57 b52 b48 [(6326,8348)] rfl
    have b64 := rule0 tp lim (swap2 (bit 6 8 6)) a74 a49 a81 b62 [(0,7300)] rfl
    have b65 := rule0 tp lim (swap2 (bit 7 6 7)) a99 a70 a104 b63 [(0,3674)] rfl
    have b66 := rule1 tp lim (bit 5 4 6) a12 b30 a30 a33 [(0,0)] rfl
    have b67 := rule0 tp lim (bit 9 5 4) a184 b39 b8 b3 [(0,0),(3400,3650),(10000,10000)] rfl
    have b68 := rule0 tp lim (bit 7 8 3) a114 b46 s9 b6 [(0,0),(3400,3650),(10000,10000)] rfl
    have b69 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b11 b55 [(0,0),(10000,10000)] rfl
    have b70 := rule0 tp lim (bit 9 4 5) a178 b38 b12 b8 [(0,0),(3400,3650),(10000,10000)] rfl
    have b71 := rule0 tp lim (bit 8 4 6) b59 b53 b26 b17 [(0,0)] rfl
    have b72 := rule0 tp lim (swap2 (bit 8 4 6)) a128 b53 b71 b17 [(0,0),(10000,10000)] rfl
    have b73 := rule0 tp lim (bit 9 5 5) a185 b37 b70 b67 [(0,774),(3641,4174),(7291,7574)] rfl
    have b74 := rule0 tp lim (bit 7 8 4) a115 b45 b35 b68 [(826,1253)] rfl
    have b75 := rule0 tp lim (bit 8 5 6) a139 b52 b71 b37 [(2122,2582)] rfl
    have b76 := rule0 tp lim (bit 7 4 7) a95 b61 b47 b34 [(0,3650),(3941,10000)] rfl
    have b77 := rule0 tp lim (swap2 (bit 7 5 7)) b76 b60 b65 b52 [(2664,3650),(3941,9174)] rfl
    have b78 := rule0 tp lim (bit 7 8 5) a116 b62 b58 b74 [(4755,7350)] rfl
    have b79 := rule0 tp lim (bit 8 6 6) a146 b63 b75 b54 [(1788,3606)] rfl
    have b80 := rule0 tp lim (swap2 (bit 8 5 7)) a134 a99 a140 b75 [(0,7878)] rfl
    divide b57
      (fun b81 =>
        have b82 := rule1 tp lim (bit 6 6 6) b51 b81 b43 b33 [(6350,7841)] rfl
        have b83 := rule1 tp lim (bit 6 7 6) a43 b64 b81 s4 [(0,0),(4545,10000)] rfl
        have b84 := rule1 tp lim (bit 5 6 6) a18 b82 s2 s1 [(5915,10000)] rfl
        have b85 := rule1 tp lim (bit 5 7 6) a22 b83 b82 s3 [(5915,10000)] rfl
        empty_box (rule0 tp lim (bit 4 7 6) b85 a5 b84 a21 [] rfl))
      (fun b87 =>
        have b88 := rule1 tp lim (bit 6 6 6) b51 b87 b43 b33 [(0,0)] rfl
        have b89 := rule0 tp lim (bit 7 6 6) a103 b87 b52 b48 [(6326,7430)] rfl
        have b90 := rule0 tp lim (bit 6 7 6) a74 a43 b87 s4 [(3150,7300)] rfl
        have b91 := rule1 tp lim (bit 5 6 6) a18 b88 s2 s1 [(0,0)] rfl
        have b92 := rule0 tp lim (bit 8 6 6) a146 b89 b75 b54 [(2124,3606)] rfl
        have b93 := rule0 tp lim (bit 7 7 6) a109 b90 b63 b58 [(0,1697)] rfl
        have b94 := rule0 tp lim (bit 4 7 6) a22 a5 b91 b42 [(0,0),(6350,10000)] rfl
        have b95 := rule0 tp lim (bit 5 7 6) a43 b94 b88 s3 [(0,0),(6350,7841),(10000,10000)] rfl
        have b96 := rule0 tp lim (bit 6 7 6) a74 b95 b87 s4 [(3150,3900),(3938,5141),(6800,7300)] rfl
        divide b49
          (fun b97 =>
            have b98 := rule0 tp lim (bit 8 7 4) a151 b35 b55 b97 [(7138,7420)] rfl
            have b99 := rule0 tp lim (bit 8 8 4) a158 b74 b98 a157 [(0,2582)] rfl
            have b100 := rule0 tp lim (bit 8 7 5) a152 b58 b54 b98 [(0,432)] rfl
            have b101 := rule0 tp lim (bit 8 8 5) a159 b78 b100 b99 [(4303,8384)] rfl
            have b102 := rule0 tp lim (bit 8 7 6) a153 b93 b92 b100 [(5342,7876)] rfl
            have b103 := rule0 tp lim (swap2 (bit 8 8 6)) b102 a117 a160 b101 [(5342,5697)] rfl
            have b104 := rule0 tp lim (swap3 (bit 8 8 6)) b101 a117 b102 a160 [(4303,4658)] rfl
            have b105 := rule1 tp lim (bit 8 7 6) b93 b103 b79 b100 [(726,1697)] rfl
            have b106 := rule1 tp lim (bit 8 8 5) b78 b104 b100 b99 [(6378,7350)] rfl
            have b107 := rule1 tp lim (bit 7 7 6) b96 b105 b63 b58 [(3150,3900),(3938,5141)] rfl
            have b108 := rule1 tp lim (bit 7 8 5) b62 b106 b58 b74 [(2700,3200),(3488,4441)] rfl
            have b109 := rule1 tp lim (bit 6 7 6) b95 b107 b87 s4 [(6350,7841),(10000,10000)] rfl
            have b110 := rule1 tp lim (bit 6 8 5) b56 b108 s4 b45 [(6350,7841),(10000,10000)] rfl
            empty_box (rule0 tp lim (bit 5 8 6) a49 a26 b109 b110 [] rfl))
          (fun b112 =>
            have b113 := rule0 tp lim (swap2 (bit 8 7 3)) b69 s9 b112 a149 [(0,0)] rfl
            have b114 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b69 b112 [(6350,6600)] rfl
            have b115 := rule0 tp lim (bit 9 6 3) a191 b113 b3 b1 [(0,0),(3400,3650),(10000,10000)] rfl
            have b116 := rule1 tp lim (bit 8 7 2) a106 b114 a142 a148 [(10000,10000)] rfl
            have b117 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b116 a149 a148 [(0,0)] rfl
            have b118 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b116 a142 a149 [(0,0)] rfl
            have b119 := rule0 tp lim (bit 7 8 2) a113 a77 b116 a112 [(0,0)] rfl
            have b120 := rule0 tp lim (bit 9 6 2) a190 b117 a182 a189 [(0,0),(10000,10000)] rfl
            have b121 := rule0 tp lim (bit 9 7 1) a197 b118 a189 a196 [(0,0),(10000,10000)] rfl
            have b122 := rule0 tp lim (bit 9 7 2) a198 b114 b120 b121 [(7591,7841)] rfl
            have b123 := rule0 tp lim (bit 8 8 2) a156 b119 b114 b0 [(3400,3650)] rfl
            have b124 := rule0 tp lim (bit 9 7 3) a199 b112 b115 b122 [(826,1253)] rfl
            have b125 := rule0 tp lim (swap2 (bit 9 7 3)) b115 a150 a199 b122 [(0,0)] rfl
            have b126 := rule0 tp lim (bit 9 6 4) a192 b55 b67 b125 [(0,0),(6350,6600),(10000,10000)] rfl
            have b127 := rule0 tp lim (bit 9 6 5) a193 b54 b73 b126 [(1483,2929),(4883,5638),(8283,9279)] rfl
            have b128 := rule0 tp lim (bit 9 8 2) a206 b123 b122 a205 [(0,1253)] rfl
            have b129 := rule0 tp lim (bit 8 8 3) a157 b68 b112 b123 [(1367,2044),(2700,3200)] rfl
            have b130 := rule0 tp lim (bit 9 8 3) a207 b129 b124 b128 [(6326,8710)] rfl
            have b131 := rule0 tp lim (swap2 (bit 9 8 4)) a200 a158 a208 b130 [(0,3674)] rfl
            have b132 := rule0 tp lim (swap2 (bit 9 7 4)) b126 a151 b131 b124 [(6350,6600)] rfl
            have b133 := rule0 tp lim (swap2 (bit 9 6 3)) a183 b113 b125 b120 [(0,0),(10000,10000)] rfl
            have b134 := rule0 tp lim (swap2 (bit 9 6 4)) a184 b55 b132 b125 [(3400,3650)] rfl
            have b135 := rule0 tp lim (bit 9 6 5) a193 b54 b73 b132 [(1683,2929)] rfl
            have b136 := rule0 tp lim (swap2 (bit 9 6 5)) b73 b54 a193 b132 [(0,774)] rfl
            have b137 := rule0 tp lim (swap2 (bit 9 6 6)) a186 b92 a194 b127 [(0,7795)] rfl
            have b138 := rule0 tp lim (swap2 (bit 9 5 4)) a177 b39 b134 b133 [(6350,6600)] rfl
            have b139 := rule0 tp lim (swap2 (bit 9 5 5)) b70 a138 b136 b134 [(3400,3650)] rfl
            have b140 := rule0 tp lim (swap2 (bit 9 5 6)) a179 b75 b137 b136 [(488,9279)] rfl
            have b141 := rule1 tp lim (bit 9 4 4) a131 b138 a171 a176 [(10000,10000)] rfl
            have b142 := rule0 tp lim (swap2 (bit 9 4 4)) a171 b141 a177 a176 [(0,0)] rfl
            have b143 := rule0 tp lim (swap3 (bit 9 4 4)) a176 b141 a171 a177 [(0,0)] rfl
            have b144 := rule0 tp lim (swap2 (bit 9 4 5)) b12 a132 a178 b138 [(0,0)] rfl
            have b145 := rule0 tp lim (bit 9 4 6) b140 b71 b40 b139 [(2700,6600)] rfl
            have b146 := rule0 tp lim (swap2 (bit 9 4 6)) b40 a133 b140 b139 [(0,3650)] rfl
            have b147 := rule0 tp lim (bit 9 5 6) a186 b75 b145 b136 [(1683,6579)] rfl
            have b148 := rule0 tp lim (bit 10 3 4) a217 b142 a213 a216 [(0,0),(10000,10000)] rfl
            have b149 := rule0 tp lim (bit 10 4 3) a221 b143 a216 a220 [(0,0),(10000,10000)] rfl
            have b150 := rule0 tp lim (bit 10 4 4) a222 b138 b148 b149 [(7591,7841)] rfl
            have b151 := rule0 tp lim (bit 10 3 5) a218 b144 b9 b4 [(0,0),(3400,3650),(10000,10000)] rfl
            have b152 := rule0 tp lim (bit 10 5 4) a228 b134 b150 a227 [(0,1253)] rfl
            have b153 := rule0 tp lim (bit 10 4 5) a223 b139 b151 b150 [(826,1253)] rfl
            have b154 := rule0 tp lim (swap2 (bit 10 4 5)) b151 a178 a223 b150 [(0,0)] rfl
            have b155 := rule0 tp lim (swap2 (bit 10 3 5)) a214 b144 b154 b148 [(0,0),(10000,10000)] rfl
            have b156 := rule0 tp lim (bit 10 5 5) a229 b136 b153 b152 [(7211,9174)] rfl
            have b157 := rule0 tp lim (swap2 (bit 10 5 6)) a224 b147 a230 b156 [(0,2217)] rfl
            have b158 := rule0 tp lim (swap2 (bit 10 4 6)) a219 b145 b157 b153 [(4121,8256)] rfl
            have b159 := rule0 tp lim (swap2 (bit 10 3 6)) a215 b146 b158 b154 [(411,5879)] rfl
            have b160 := rule0 tp lim (swap2 (bit 10 2 6)) a212 a168 b159 b155 [(471,9589)] rfl
            have b161 := rule1 tp lim (bit 10 1 6) a164 b160 a210 a211 [(10000,10000)] rfl
            have b162 := rule0 tp lim (bit 9 2 6) a168 a124 b161 a167 [(0,0)] rfl
            have b163 := rule0 tp lim (bit 9 1 7) a165 a122 a162 b161 [(0,0)] rfl
            have b164 := rule0 tp lim (bit 9 3 6) b146 a128 b162 b144 [(0,0)] rfl
            have b165 := rule0 tp lim (bit 9 4 6) a179 b71 b164 b139 [(6350,6600)] rfl
            have b166 := rule0 tp lim (bit 9 5 6) a186 b75 b165 b73 [(1683,2929)] rfl
            have b167 := rule0 tp lim (bit 9 6 6) a194 b92 b166 b135 [(2825,5912)] rfl
            divide b77
              (fun b168 =>
                have b169 := rule0 tp lim (swap2 (bit 7 4 7)) b47 b61 b168 b53 [(6350,7336)] rfl
                have b170 := rule0 tp lim (swap2 (bit 8 4 7)) a129 b168 b80 b71 [(789,9095)] rfl
                have b171 := rule0 tp lim (swap2 (bit 7 3 7)) b23 a57 b169 a91 [(0,0)] rfl
                have b172 := rule0 tp lim (bit 8 3 7) b170 b169 b36 b26 [(789,1491),(7322,7841)] rfl
                have b173 := rule0 tp lim (swap2 (bit 8 3 7)) b36 b169 b170 a128 [(0,0),(6350,7052)] rfl
                have b174 := rule0 tp lim (bit 8 4 7) b80 b168 b172 b71 [(826,1773),(7176,7878)] rfl
                have b175 := rule0 tp lim (swap2 (bit 9 4 7)) a174 b174 a180 b165 [(0,3370)] rfl
                have b176 := rule0 tp lim (swap2 (bit 9 3 7)) a169 b172 b175 b164 [(3768,9732)] rfl
                have b177 := rule0 tp lim (bit 8 2 7) b173 b171 a122 a124 [(0,0)] rfl
                empty_box (rule0 tp lim (bit 9 2 7) b176 b177 b28 b19 [] rfl))
              (fun b179 =>
                have b180 := rule0 tp lim (swap2 (bit 7 4 7)) b47 a61 b179 a94 [(0,3650)] rfl
                have b181 := rule0 tp lim (swap2 (bit 8 4 7)) a129 b179 a134 a133 [(0,8661)] rfl
                have b182 := rule0 tp lim (swap2 (bit 7 4 8)) a93 a62 a96 b179 [(0,6059)] rfl
                have b183 := rule0 tp lim (bit 8 3 7) b181 b180 b36 b72 [(0,0),(826,3650)] rfl
                divide b183
                  (fun b184 =>
                    have b185 := rule1 tp lim (bit 8 3 7) b180 b184 b36 b26 [(0,0)] rfl
                    have b186 := rule0 tp lim (swap2 (bit 8 3 7)) a125 b185 b184 b72 [(0,0),(10000,10000)] rfl
                    have b187 := rule1 tp lim (bit 7 4 7) b61 b179 b185 b34 [(2263,6600)] rfl
                    have b188 := rule1 tp lim (bit 8 2 7) a89 b186 a122 a124 [(0,0)] rfl
                    have b189 := rule1 tp lim (bit 7 3 7) a57 b180 b188 a91 [(0,0)] rfl
                    have b190 := rule0 tp lim (bit 6 4 7) b187 a35 b189 b44 [(6350,6600)] rfl
                    have b191 := rule0 tp lim (bit 7 4 7) a95 b190 b185 b53 [(7591,7841)] rfl
                    have b192 := rule0 tp lim (bit 6 5 7) a66 a37 b190 b43 [(0,250)] rfl
                    have b193 := rule0 tp lim (bit 8 4 7) a134 b191 b184 b71 [(7138,7420)] rfl
                    have b194 := rule0 tp lim (bit 8 5 7) a140 a99 b193 b75 [(0,740)] rfl
                    have b195 := rule0 tp lim (bit 7 5 7) a99 b192 b191 b52 [(814,1583)] rfl
                    have b196 := rule0 tp lim (bit 9 4 7) a180 b193 a174 b165 [(0,1224)] rfl
                    have b197 := rule0 tp lim (bit 9 5 7) a187 b194 b196 b166 [(5576,8317)] rfl
                    have b198 := rule1 tp lim (bit 9 6 7) a147 a195 b197 b167 [(0,4703)] rfl
                    have b199 := rule0 tp lim (bit 8 5 7) a140 b195 b193 b75 [(0,464)] rfl
                    have b200 := rule1 tp lim (bit 8 6 7) a104 b198 b199 b92 [(3361,10000)] rfl
                    empty_box (rule0 tp lim (bit 7 6 7) b200 a70 b195 b89 [] rfl))
                  (fun b202 =>
                    have b203 := rule0 tp lim (swap2 (bit 8 3 7)) b36 a92 b202 b72 [(6350,7841)] rfl
                    have b204 := rule1 tp lim (bit 8 2 7) b23 b203 a122 a124 [(6350,7841),(10000,10000)] rfl
                    have b205 := rule0 tp lim (bit 9 2 7) a169 b203 b163 b162 [(7138,7841)] rfl
                    have b206 := rule0 tp lim (bit 9 2 8) a170 a126 a166 b205 [(0,2862)] rfl
                    divide b204
                      (fun b207 =>
                        have b208 := rule1 tp lim (bit 7 2 7) b13 b207 a86 a88 [(6350,7841),(10000,10000)] rfl
                        have b209 := rule0 tp lim (bit 8 2 7) a125 b207 a122 a124 [(7138,7841)] rfl
                        have b210 := rule0 tp lim (bit 7 2 7) a89 b208 a86 a88 [(6350,6600),(7138,7841)] rfl
                        have b211 := rule0 tp lim (bit 6 3 7) a57 a31 b208 a56 [(0,3650)] rfl
                        have b212 := rule0 tp lim (bit 9 2 7) a169 b209 b163 b162 [(7138,7574)] rfl
                        have b213 := rule0 tp lim (bit 8 2 8) a126 a90 a123 b209 [(0,2862)] rfl
                        have b214 := rule0 tp lim (bit 7 3 7) a92 b211 b207 a91 [(826,3650)] rfl
                        have b215 := rule0 tp lim (bit 8 3 7) a129 b214 b209 b72 [(826,2582)] rfl
                        have b216 := rule0 tp lim (bit 8 4 7) a134 b179 b215 b71 [(4069,7835)] rfl
                        have b217 := rule0 tp lim (bit 8 3 8) a130 b182 b213 b215 [(2344,9174)] rfl
                        have b218 := rule0 tp lim (bit 9 3 7) a174 b215 b212 b164 [(1483,2582)] rfl
                        have b219 := rule0 tp lim (bit 9 4 7) a180 b216 b218 b165 [(0,784)] rfl
                        have b220 := rule0 tp lim (bit 9 3 8) a175 b217 b206 b218 [(1207,7721)] rfl
                        have b221 := rule0 tp lim (bit 8 4 8) a135 a96 b217 b216 [(0,3587)] rfl
                        have b222 := rule0 tp lim (bit 9 4 8) a181 b221 b220 b219 [(185,8793)] rfl
                        divide b210
                          (fun b223 =>
                            have b224 := rule1 tp lim (bit 7 2 7) b13 b223 a86 a88 [(10000,10000)] rfl
                            have b225 := rule0 tp lim (bit 8 2 7) a125 b223 a122 a124 [(7591,7841)] rfl
                            have b226 := rule0 tp lim (bit 7 3 7) a92 b211 b223 a91 [(2067,3650)] rfl
                            have b227 := rule0 tp lim (bit 6 3 7) a57 a31 b224 a56 [(0,0)] rfl
                            have b228 := rule0 tp lim (bit 9 2 7) a169 b225 b163 b162 [(7138,7420)] rfl
                            have b229 := rule0 tp lim (bit 8 3 7) a129 b226 b225 b72 [(826,1707)] rfl
                            have b230 := rule0 tp lim (bit 7 3 7) a92 b227 b223 a91 [(3400,3650)] rfl
                            have b231 := rule0 tp lim (bit 7 4 7) a95 b61 b230 b53 [(3941,6600)] rfl
                            have b232 := rule0 tp lim (bit 9 3 7) a174 b229 b228 b164 [(1956,2582)] rfl
                            have b233 := rule0 tp lim (bit 8 4 7) a134 b231 b229 b71 [(5884,7835)] rfl
                            empty_box (rule0 tp lim (bit 9 4 7) a180 b233 b232 b165 [] rfl))
                          (fun b235 =>
                            have b236 := rule1 tp lim (bit 7 2 7) b13 b235 a86 a88 [(6350,7841)] rfl
                            have b237 := rule1 tp lim (bit 6 2 7) b10 b236 a52 a53 [(6350,7841),(10000,10000)] rfl
                            have b238 := rule0 tp lim (bit 6 2 7) a54 b237 a52 a53 [(6350,6600),(7138,7841)] rfl
                            have b239 := rule0 tp lim (bit 5 3 7) a31 a11 b237 a30 [(0,3650)] rfl
                            have b240 := rule0 tp lim (bit 6 3 7) a57 b239 b236 a56 [(826,3650)] rfl
                            have b241 := rule0 tp lim (bit 7 3 7) a92 b240 b235 a91 [(826,2582)] rfl
                            have b242 := rule0 tp lim (bit 7 4 7) a95 b61 b241 b53 [(5009,9174)] rfl
                            have b243 := rule0 tp lim (swap2 (bit 7 4 8)) a93 a62 a96 b242 [(0,4991)] rfl
                            divide b238
                              (fun b244 =>
                                have b245 := rule1 tp lim (bit 6 2 7) b10 b244 a52 a53 [(10000,10000)] rfl
                                have b246 := rule0 tp lim (bit 7 2 7) a89 b244 a86 a88 [(7591,7841)] rfl
                                have b247 := rule0 tp lim (bit 5 3 7) a31 a11 b245 a30 [(0,0)] rfl
                                have b248 := rule0 tp lim (bit 7 2 8) a90 a55 a87 b246 [(0,2409)] rfl
                                have b249 := rule0 tp lim (bit 6 3 7) a57 b247 b244 a56 [(3400,3650)] rfl
                                have b250 := rule0 tp lim (bit 6 3 8) a58 a32 a55 b249 [(0,6600)] rfl
                                have b251 := rule0 tp lim (bit 7 3 7) a92 b249 b246 a91 [(826,1253)] rfl
                                have b252 := rule0 tp lim (bit 7 4 7) b242 b61 b251 b34 [(6338,9174)] rfl
                                have b253 := rule0 tp lim (bit 7 3 8) b243 b250 b248 b251 [(3929,4991)] rfl
                                empty_box (rule0 tp lim (bit 7 4 8) a96 a62 b253 b252 [] rfl))
                              (fun b255 =>
                                have b256 := rule1 tp lim (bit 6 2 7) b10 b255 a52 a53 [(6350,7841)] rfl
                                have b257 := rule0 tp lim (bit 7 2 7) a89 b255 a86 a88 [(7138,7574)] rfl
                                have b258 := rule0 tp lim (bit 6 3 7) a57 b239 b255 a56 [(826,2862)] rfl
                                have b259 := rule1 tp lim (bit 5 2 7) b5 b256 a27 a28 [(6350,10000)] rfl
                                have b260 := rule0 tp lim (bit 8 2 7) a125 b257 a122 a124 [(7235,7574)] rfl
                                have b261 := rule0 tp lim (bit 7 3 7) a92 b258 b257 a91 [(1381,2582)] rfl
                                have b262 := rule0 tp lim (bit 6 4 7) b61 a35 b258 b44 [(3488,6600)] rfl
                                have b263 := rule0 tp lim (bit 4 3 7) a11 a1 b259 a10 [(0,3650)] rfl
                                have b264 := rule0 tp lim (bit 9 2 7) a169 b260 b163 b162 [(7235,7541)] rfl
                                have b265 := rule0 tp lim (bit 8 3 7) a129 b261 b260 b72 [(1483,2296)] rfl
                                have b266 := rule0 tp lim (bit 8 2 8) a126 a90 a123 b260 [(0,2765)] rfl
                                have b267 := rule0 tp lim (bit 7 4 7) a95 b262 b261 b53 [(5009,7434)] rfl
                                have b268 := rule0 tp lim (swap2 (bit 6 4 8)) a58 a36 a62 b262 [(0,6512)] rfl
                                have b269 := rule0 tp lim (bit 5 3 7) a31 b263 b256 a30 [(826,3650)] rfl
                                have b270 := rule0 tp lim (bit 9 3 7) a174 b265 b264 b164 [(1620,2261)] rfl
                                have b271 := rule0 tp lim (bit 8 4 7) a134 b267 b265 b71 [(4990,6814)] rfl
                                have b272 := rule0 tp lim (bit 8 3 8) a130 b243 b266 b265 [(3117,8517)] rfl
                                have b273 := rule0 tp lim (swap2 (bit 7 3 8)) a90 b268 b243 b261 [(50,8619)] rfl
                                have b274 := rule0 tp lim (bit 6 3 7) a57 b269 b255 a56 [(826,2582)] rfl
                                have b275 := rule0 tp lim (bit 5 4 7) a35 a13 b269 b30 [(2700,9174)] rfl
                                have b276 := rule1 tp lim (bit 9 4 7) b271 a180 b270 b165 [(4990,5971)] rfl
                                have b277 := rule0 tp lim (swap2 (bit 8 4 8)) b272 a96 a135 b271 [(3117,5010)] rfl
                                have b278 := rule0 tp lim (swap2 (bit 8 3 8)) b266 b243 b277 b265 [(872,2765)] rfl
                                have b279 := rule0 tp lim (swap2 (bit 8 2 8)) a123 b273 b278 b260 [(0,1876)] rfl
                                have b280 := rule0 tp lim (swap2 (bit 7 2 8)) a87 a55 b273 b257 [(0,2812)] rfl
                                have b281 := rule0 tp lim (bit 7 3 7) a92 b274 b257 a91 [(1483,2582)] rfl
                                have b282 := rule0 tp lim (bit 6 4 7) b61 b275 b274 b44 [(4069,6600)] rfl
                                have b283 := rule0 tp lim (swap2 (bit 8 1 8)) b25 b280 b279 a122 [(0,0),(7097,7841),(10000,10000)] rfl
                                have b284 := rule0 tp lim (bit 9 0 8) a163 b283 a161 a162 [(0,0),(6350,7588),(10000,10000)] rfl
                                have b285 := rule0 tp lim (bit 8 3 7) a129 b281 b260 b72 [(1483,2261)] rfl
                                have b286 := rule0 tp lim (bit 7 4 7) a95 b282 b281 b53 [(5009,7134)] rfl
                                have b287 := rule0 tp lim (bit 6 5 7) a66 a37 b282 b43 [(0,2531)] rfl
                                have b288 := rule0 tp lim (swap2 (bit 6 4 8)) a58 a36 a62 b282 [(0,5931)] rfl
                                have b289 := rule0 tp lim (bit 9 3 7) a174 b285 b264 b164 [(1633,2261)] rfl
                                have b290 := rule0 tp lim (bit 8 4 7) b276 b286 b285 b71 [(5135,5971)] rfl
                                have b291 := rule0 tp lim (bit 7 5 7) b65 b287 b286 b52 [(689,3674)] rfl
                                have b292 := rule0 tp lim (swap2 (bit 7 3 8)) a90 b288 b243 b281 [(262,8517)] rfl
                                have b293 := rule0 tp lim (bit 8 5 7) a140 b291 b290 b75 [(105,2509)] rfl
                                have b294 := rule0 tp lim (bit 8 2 8) b278 b292 a123 b260 [(872,2676)] rfl
                                have b295 := rule0 tp lim (bit 8 4 8) a135 a96 b272 b290 [(0,1748)] rfl
                                have b296 := rule0 tp lim (swap2 (bit 8 4 8)) b272 a96 a135 b290 [(3117,4865)] rfl
                                have b297 := rule0 tp lim (bit 8 5 8) a141 a100 b295 b293 [(2093,9895)] rfl
                                have b298 := rule0 tp lim (bit 9 4 7) a180 b290 b289 b165 [(0,272)] rfl
                                have b299 := rule0 tp lim (bit 7 5 8) a100 a67 a96 b291 [(0,9311)] rfl
                                have b300 := rule0 tp lim (swap2 (bit 7 2 8)) a87 a55 b292 b257 [(0,2600)] rfl
                                have b301 := rule0 tp lim (bit 9 5 7) a187 b293 b298 b166 [(5883,8282)] rfl
                                have b302 := rule0 tp lim (swap2 (bit 9 5 8)) b222 b297 a188 b301 [(185,3406)] rfl
                                have b303 := rule0 tp lim (bit 8 3 8) b296 b243 b294 b285 [(3241,4865)] rfl
                                have b304 := rule0 tp lim (swap2 (bit 8 3 8)) b294 b243 b296 b285 [(1052,2676)] rfl
                                have b305 := rule0 tp lim (bit 8 1 8) b279 b300 b25 a122 [(0,0),(1210,1876)] rfl
                                have b306 := rule0 tp lim (bit 8 4 8) a135 a96 b303 b290 [(0,1624)] rfl
                                have b307 := rule0 tp lim (bit 8 5 8) a141 b299 b306 b293 [(2468,9895)] rfl
                                have b308 := rule0 tp lim (swap2 (bit 9 4 8)) a175 b306 b302 b298 [(5729,9815)] rfl
                                have b309 := rule0 tp lim (swap2 (bit 9 5 8)) b222 b307 a188 b301 [(185,3278)] rfl
                                have b310 := rule0 tp lim (swap2 (bit 8 2 8)) b305 b292 b304 b260 [(0,0),(1210,1624)] rfl
                                have b311 := rule0 tp lim (swap2 (bit 8 1 8)) b25 b300 b310 a122 [(0,0),(7427,7841),(10000,10000)] rfl
                                have b312 := rule0 tp lim (swap2 (bit 9 3 8)) a170 b303 b308 b289 [(0,1537)] rfl
                                have b313 := rule0 tp lim (bit 9 0 8) a163 b311 a161 a162 [(0,0),(6350,7475),(10000,10000)] rfl
                                have b314 := rule0 tp lim (bit 9 1 8) a166 b310 b313 b163 [(0,0),(1932,3650),(9407,10000)] rfl
                                have b315 := rule0 tp lim (swap2 (bit 9 4 8)) a175 b306 b309 b298 [(5857,9815)] rfl
                                have b316 := rule0 tp lim (swap2 (bit 9 3 8)) a170 b272 b315 b270 [(0,1464)] rfl
                                have b317 := rule1 tp lim (bit 9 2 8) b304 b316 b314 b264 [(1052,2450)] rfl
                                have b318 := rule0 tp lim (swap2 (bit 9 2 8)) b314 b317 b312 b264 [(1932,2408)] rfl
                                have b319 := rule1 tp lim (bit 9 1 8) b310 b318 b284 b163 [(1210,1624)] rfl
                                have b320 := rule0 tp lim (bit 8 2 8) b304 b292 b319 b260 [(1052,1466)] rfl
                                have b321 := rule0 tp lim (bit 8 3 8) b296 b243 b320 b285 [(4451,4865)] rfl
                                have b322 := rule1 tp lim (bit 8 3 8) b243 b296 b320 b285 [(3857,4991)] rfl
                                have b323 := rule0 tp lim (bit 9 3 8) a175 b321 b316 b289 [(4499,6854)] rfl
                                have b324 := rule0 tp lim (bit 8 4 8) a135 a96 b321 b290 [(0,414)] rfl
                                have b325 := rule0 tp lim (swap3 (bit 7 4 8)) b286 a62 b322 a96 [(5009,6143)] rfl
                                have b326 := rule0 tp lim (bit 8 4 7) b276 b325 b285 b71 [(5496,5971)] rfl
                                have b327 := rule0 tp lim (bit 9 4 8) b309 b324 b323 b298 [(2722,3278)] rfl
                                have b328 := rule1 tp lim (bit 9 5 8) b307 a188 b327 b301 [(2468,4103)] rfl
                                have b329 := rule0 tp lim (bit 8 4 8) a135 a96 b321 b326 [(0,53)] rfl
                                have b330 := rule0 tp lim (swap3 (bit 8 5 8)) b293 b299 b329 b328 [(2445,2509)] rfl
                                empty_box (rule0 tp lim (bit 8 5 7) b330 a99 b326 b75 [] rfl))))
                      (fun b334 =>
                        have b335 := rule1 tp lim (bit 7 2 7) a54 b334 a86 a88 [(0,0)] rfl
                        have b336 := rule0 tp lim (bit 7 3 7) a92 a57 b334 a91 [(0,0)] rfl
                        have b337 := rule1 tp lim (bit 7 3 7) a57 a92 b334 a91 [(0,0)] rfl
                        have b338 := rule0 tp lim (bit 7 2 8) a90 a55 a87 b334 [(0,0)] rfl
                        have b339 := rule1 tp lim (bit 6 2 7) a29 b335 a52 a53 [(0,0)] rfl
                        have b340 := rule1 tp lim (bit 6 3 7) a31 b337 b335 a56 [(0,0)] rfl
                        have b341 := rule1 tp lim (bit 7 4 7) b61 b179 b336 b34 [(2263,6600)] rfl
                        have b342 := rule0 tp lim (bit 7 3 8) b182 a58 b338 b336 [(0,0)] rfl
                        have b343 := rule1 tp lim (bit 7 3 8) a58 b182 b338 b336 [(0,0)] rfl
                        have b344 := rule0 tp lim (bit 6 4 7) b341 a35 b337 b44 [(6350,6600)] rfl
                        have b345 := rule1 tp lim (bit 6 4 7) a35 b341 b337 b44 [(9315,10000)] rfl
                        have b346 := rule1 tp lim (bit 5 3 7) a11 b340 b339 a30 [(0,0)] rfl
                        have b347 := rule0 tp lim (bit 7 4 7) a95 b344 b336 b53 [(7591,7841)] rfl
                        have b348 := rule0 tp lim (bit 6 5 7) a66 a37 b344 b43 [(0,250)] rfl
                        have b349 := rule1 tp lim (bit 5 5 7) a16 a37 b345 s2 [(0,2015)] rfl
                        have b350 := rule0 tp lim (bit 5 4 8) a36 a14 a32 b345 [(0,685)] rfl
                        have b351 := rule0 tp lim (bit 4 4 7) a13 a2 b346 b66 [(0,0),(6350,10000)] rfl
                        have b352 := rule0 tp lim (bit 5 4 7) b345 b351 b340 b30 [(10000,10000)] rfl
                        have b353 := rule0 tp lim (bit 7 5 7) a99 b348 b347 b52 [(814,1583)] rfl
                        have b354 := rule0 tp lim (bit 6 6 7) a70 a41 b348 b87 [(2900,7300)] rfl
                        have b355 := rule0 tp lim (bit 6 4 8) a62 b350 b343 b344 [(3149,3650)] rfl
                        have b356 := rule0 tp lim (bit 5 5 7) a37 a16 b352 s2 [(0,0)] rfl
                        have b357 := rule0 tp lim (bit 4 6 7) a19 a4 b349 b91 [(0,0),(4335,10000)] rfl
                        have b358 := rule0 tp lim (bit 5 4 8) a36 a14 a32 b352 [(0,0)] rfl
                        have b359 := rule0 tp lim (bit 7 6 7) a104 b354 b353 b89 [(0,1874)] rfl
                        have b360 := rule0 tp lim (bit 6 7 7) a75 a44 b354 b96 [(0,3950)] rfl
                        have b361 := rule0 tp lim (bit 6 5 8) a67 a38 b355 b348 [(2450,6851)] rfl
                        have b362 := rule0 tp lim (bit 7 4 8) a96 b355 b342 b347 [(826,1339)] rfl
                        have b363 := rule0 tp lim (bit 5 6 7) a41 b357 b356 b88 [(0,0),(6350,8527),(10000,10000)] rfl
                        have b364 := rule0 tp lim (bit 6 4 8) a62 b358 b343 b344 [(3400,3650)] rfl
                        have b365 := rule0 tp lim (bit 7 5 8) a100 b361 b362 b353 [(4577,7527)] rfl
                        have b366 := rule0 tp lim (bit 7 4 8) a96 b364 b342 b347 [(826,1253)] rfl
                        divide3 b56
                          (fun b367 =>
                            have b368 := rule0 tp lim (bit 6 8 5) a80 b367 s4 b45 [(6350,6600)] rfl
                            have b369 := rule0 tp lim (bit 7 8 5) a116 b368 b58 b74 [(4755,6109)] rfl
                            have b370 := rule0 tp lim (bit 6 8 6) a81 a49 b96 b368 [(0,500)] rfl
                            have b371 := rule0 tp lim (swap2 (bit 6 8 6)) b96 a49 a81 b368 [(3150,3650)] rfl
                            have b372 := rule0 tp lim (bit 7 8 6) a117 b370 b93 b369 [(2011,5245)] rfl
                            have b373 := rule1 tp lim (bit 6 7 6) b95 b371 b87 s4 [(10000,10000)] rfl
                            have b374 := rule0 tp lim (bit 5 8 6) a49 a26 b373 a48 [(0,0)] rfl
                            have b375 := rule0 tp lim (swap2 (bit 5 7 7)) a41 a23 a44 b373 [(0,0)] rfl
                            have b376 := rule0 tp lim (bit 6 6 7) a70 b375 b348 b87 [(6550,7300)] rfl
                            have b377 := rule0 tp lim (bit 6 7 7) a75 a44 b376 b96 [(0,300)] rfl
                            have b378 := rule0 tp lim (swap3 (bit 6 7 7)) b96 a44 b376 a75 [(3150,3450)] rfl
                            have b379 := rule0 tp lim (bit 7 6 7) a104 b376 b353 b89 [(0,633)] rfl
                            have b380 := rule0 tp lim (swap3 (bit 7 6 7)) b89 b376 b353 a104 [(6326,6959)] rfl
                            have b381 := rule0 tp lim (bit 6 6 8) a71 a42 b361 b376 [(0,1000)] rfl
                            have b382 := rule0 tp lim (bit 7 7 6) a109 b378 b380 b58 [(198,1697)] rfl
                            have b383 := rule0 tp lim (bit 7 7 7) a110 b377 b379 b382 [(7560,9802)] rfl
                            have b384 := rule0 tp lim (bit 7 6 8) a105 b381 b365 b379 [(1475,5423)] rfl
                            have b385 := rule0 tp lim (bit 6 7 8) a76 a45 b381 b377 [(0,0),(5050,10000)] rfl
                            have b386 := rule1 tp lim (bit 7 8 7) a82 a118 b383 b372 [(0,1262)] rfl
                            have b387 := rule1 tp lim (bit 7 7 8) b385 a111 b384 b383 [(0,0)] rfl
                            have b388 := rule0 tp lim (swap3 (bit 6 7 8)) b360 a45 b381 b387 [(0,0)] rfl
                            have b389 := rule0 tp lim (swap3 (bit 6 8 7)) b370 a50 b360 b386 [(0,0)] rfl
                            have b390 := rule0 tp lim (bit 7 7 7) a110 b388 b379 b382 [(7670,9802)] rfl
                            have b391 := rule0 tp lim (swap2 (bit 6 8 6)) b378 b374 b389 b368 [(3400,3450)] rfl
                            have b392 := rule0 tp lim (swap3 (bit 6 8 6)) a80 b374 b391 b389 [(6550,6600)] rfl
                            have b393 := rule0 tp lim (swap3 (bit 7 8 7)) b372 a82 b390 a118 [(2011,2330)] rfl
                            have b394 := rule0 tp lim (bit 7 7 6) b382 b391 b89 b58 [(198,1612)] rfl
                            have b395 := rule0 tp lim (bit 7 8 5) a116 b392 b58 b74 [(4755,6041)] rfl
                            empty_box (rule0 tp lim (bit 7 8 6) b393 b389 b394 b395 [] rfl))
                          (fun b397 =>
                            have b398 := rule0 tp lim (bit 6 8 5) a80 b397 s4 b45 [(3488,4441)] rfl
                            have b399 := rule0 tp lim (swap2 (bit 5 8 6)) b95 a26 a49 b397 [(0,0)] rfl
                            have b400 := rule0 tp lim (swap2 (bit 6 8 6)) b96 a49 a81 b398 [(3150,3900),(3938,5141)] rfl
                            empty_box (rule0 tp lim (bit 6 7 6) b400 b399 b87 s4 [] rfl))
                          (fun b402 =>
                            have b403 := rule0 tp lim (bit 6 8 5) a80 b402 s4 b45 [(2700,3200)] rfl
                            have b404 := rule0 tp lim (swap2 (bit 5 8 6)) a43 a26 a49 b402 [(0,0)] rfl
                            have b405 := rule0 tp lim (bit 7 8 5) a116 b403 b58 b74 [(5996,7350)] rfl
                            have b406 := rule0 tp lim (bit 6 7 6) a74 b404 b87 s4 [(6800,7300)] rfl
                            have b407 := rule0 tp lim (bit 6 8 6) a81 a49 b406 b62 [(0,500)] rfl
                            have b408 := rule0 tp lim (bit 7 7 6) a109 b406 b89 b58 [(0,456)] rfl
                            have b409 := rule0 tp lim (swap2 (bit 7 7 6)) b89 b406 a109 b58 [(6326,6782)] rfl
                            have b410 := rule0 tp lim (bit 6 7 7) a75 a44 b354 b406 [(0,300)] rfl
                            have b411 := rule0 tp lim (swap2 (bit 6 7 7)) b354 a44 a75 b406 [(2900,3200)] rfl
                            have b412 := rule1 tp lim (bit 6 6 7) b363 b411 b348 b87 [(10000,10000)] rfl
                            have b413 := rule0 tp lim (bit 7 8 6) a117 b407 b408 b405 [(2011,4004)] rfl
                            have b414 := rule0 tp lim (swap2 (bit 7 8 7)) a110 a82 a118 b413 [(0,7989)] rfl
                            have b415 := rule0 tp lim (bit 7 6 7) a104 b411 b353 b409 [(467,1874)] rfl
                            have b416 := rule0 tp lim (bit 5 6 8) a42 a20 a38 b412 [(0,0)] rfl
                            have b417 := rule0 tp lim (swap2 (bit 5 6 8)) a38 a20 a42 b412 [(0,0)] rfl
                            have b418 := rule0 tp lim (swap3 (bit 7 7 7)) b408 b410 b415 b414 [(27,456)] rfl
                            have b419 := rule0 tp lim (bit 6 5 8) a67 b417 b364 b348 [(6100,6600)] rfl
                            have b420 := rule0 tp lim (bit 7 7 7) b414 b410 b359 b418 [(7560,7989)] rfl
                            have b421 := rule0 tp lim (bit 7 5 8) a100 b419 b366 b353 [(4755,6286)] rfl
                            have b422 := rule0 tp lim (bit 6 6 8) a71 b416 b419 b411 [(200,1000)] rfl
                            have b423 := rule0 tp lim (bit 6 7 8) a76 a45 b422 b410 [(5050,9800)] rfl
                            have b424 := rule0 tp lim (swap2 (bit 7 7 8)) a105 b423 a111 b420 [(0,723)] rfl
                            empty_box (rule0 tp lim (bit 7 6 8) b424 b422 b421 b359 [] rfl)))))))
  have box9 : (((3650:ℕ):ℝ) ≤ 10000*t ∧ 10000*t ≤ ((3750:ℕ):ℝ)) → False := fun lim =>
    have b0 := rule0 tp lim (bit 10 7 0) a238 a196 a231 a237 [(0,0),(6250,6350),(10000,10000)] rfl
    have b1 := rule0 tp lim (bit 10 6 1) a232 a189 a225 a231 [(0,0),(6250,6350),(10000,10000)] rfl
    have b2 := rule0 tp lim (bit 10 5 2) a226 a182 a220 a225 [(0,0),(6250,6350),(10000,10000)] rfl
    have b3 := rule0 tp lim (bit 8 8 1) a155 a112 a148 a154 [(0,0),(6250,6350),(10000,10000)] rfl
    have b4 := rule0 tp lim (bit 9 6 2) a190 a142 a182 a189 [(0,0),(6250,6350),(10000,10000)] rfl
    have b5 := rule0 tp lim (bit 10 4 3) a221 a176 a216 a220 [(0,0),(6250,6350),(10000,10000)] rfl
    have b6 := rule0 tp lim (bit 8 7 2) a149 a106 a142 a148 [(0,0),(6250,6350),(10000,10000)] rfl
    have b7 := rule0 tp lim (bit 9 5 3) a183 a136 a176 a182 [(0,0),(6250,6350),(10000,10000)] rfl
    have b8 := rule0 tp lim (bit 8 6 3) a143 a101 a136 a142 [(0,0),(6250,6350),(10000,10000)] rfl
    have b9 := rule0 tp lim (bit 9 4 4) a177 a131 a171 a176 [(0,0),(6250,6350),(10000,10000)] rfl
    have b10 := rule0 tp lim (bit 8 5 4) a137 s5 a131 a136 [(0,0),(10000,10000)] rfl
    have b11 := rule0 tp lim (bit 9 3 5) a172 a127 a167 a171 [(0,0),(6250,6350),(10000,10000)] rfl
    have b12 := rule0 tp lim (bit 6 5 5) a64 unit0 a59 a63 [(6250,6350)] rfl
    have b13 := rule0 tp lim (bit 8 4 5) a132 s6 a127 a131 [(0,0),(10000,10000)] rfl
    have b14 := rule0 tp lim (bit 8 7 3) a150 s9 b8 b6 [(0,0),(3650,3750),(10000,10000)] rfl
    have b15 := rule0 tp lim (bit 6 4 6) a60 a34 a56 a59 [(0,0),(6250,10000)] rfl
    have b16 := rule0 tp lim (bit 6 7 4) a73 s0 s8 a72 [(6250,6350)] rfl
    have b17 := rule0 tp lim (bit 7 5 5) a97 b12 s6 s5 [(7618,7719)] rfl
    have b18 := rule0 tp lim (bit 8 3 6) a128 a91 a124 a127 [(0,0),(6250,6350),(10000,10000)] rfl
    have b19 := rule0 tp lim (bit 8 6 4) a144 s7 b10 b8 [(0,0),(3650,3750),(10000,10000)] rfl
    have b20 := rule0 tp lim (bit 6 6 5) a68 s1 b12 s8 [(3650,3750)] rfl
    have b21 := rule0 tp lim (bit 7 4 6) a94 b15 a91 s6 [(0,0),(6250,7719),(10000,10000)] rfl
    have b22 := rule0 tp lim (bit 7 7 4) a107 b16 s7 s9 [(7618,7719)] rfl
    have b23 := rule0 tp lim (bit 8 5 5) a138 b17 b13 b10 [(7105,7220)] rfl
    have b24 := rule0 tp lim (swap2 (bit 8 5 5)) b13 b17 a138 a137 [(0,0)] rfl
    have b25 := rule0 tp lim (swap3 (bit 8 5 5)) b10 b17 a132 a138 [(0,0)] rfl
    have b26 := rule0 tp lim (bit 6 5 6) a65 s2 b15 b12 [(3650,3750)] rfl
    have b27 := rule0 tp lim (bit 7 6 5) a102 b20 b17 s7 [(874,1050)] rfl
    have b28 := rule0 tp lim (bit 8 7 4) a151 b22 b19 b14 [(3355,3570),(7105,7220)] rfl
    have b29 := rule0 tp lim (swap3 (bit 8 7 4)) b14 b22 a144 a151 [(0,0),(3650,3750)] rfl
    have b30 := rule0 tp lim (bit 5 6 6) a40 a18 s2 s1 [(0,0),(6250,10000)] rfl
    have b31 := rule0 tp lim (bit 7 5 6) a98 b26 b21 b17 [(874,1050)] rfl
    have b32 := rule0 tp lim (swap2 (bit 7 5 6)) b21 a65 a98 b17 [(0,0)] rfl
    have b33 := rule0 tp lim (bit 8 6 5) a145 b27 b23 b19 [(2386,2576)] rfl
    have b34 := rule0 tp lim (swap3 (bit 8 6 5)) b19 a102 b23 a145 [(0,0)] rfl
    have b35 := rule0 tp lim (bit 6 6 6) a69 b30 b26 b20 [(0,419),(2500,2700)] rfl
    have b36 := rule0 tp lim (bit 7 7 5) a108 s4 b27 b22 [(1231,1508)] rfl
    have b37 := rule0 tp lim (bit 7 6 6) a103 b35 b31 b27 [(6887,7340),(7742,8252)] rfl
    have b38 := rule1 tp lim (bit 7 7 6) a74 a109 b37 b36 [(0,5157)] rfl
    have b39 := rule0 tp lim (bit 9 5 4) a184 b25 b9 b7 [(0,0),(3650,3750),(10000,10000)] rfl
    have b40 := rule0 tp lim (swap3 (bit 8 6 4)) a143 s7 b10 b34 [(0,0),(10000,10000)] rfl
    have b41 := rule0 tp lim (bit 9 4 5) a178 b24 b11 b9 [(0,0),(3650,3750),(10000,10000)] rfl
    have b42 := rule0 tp lim (bit 8 4 6) a133 b32 b18 b13 [(0,0),(3650,3750),(10000,10000)] rfl
    have b43 := rule0 tp lim (bit 9 5 5) a185 b23 b41 b39 [(0,107),(3542,3757),(7292,7407)] rfl
    have b44 := rule0 tp lim (bit 7 8 4) a115 a79 b22 a114 [(0,2382)] rfl
    have b45 := rule0 tp lim (bit 8 5 6) a139 b31 b42 b23 [(2386,2576)] rfl
    have b46 := rule1 tp lim (bit 6 7 6) a43 b38 b35 s4 [(0,0),(5714,10000)] rfl
    have b47 := rule0 tp lim (swap2 (bit 6 7 6)) b35 a43 b38 s4 [(0,0),(2500,2700)] rfl
    have b56 := rule0 tp lim (bit 7 7 6) a109 a74 b37 b36 [(0,1882)] rfl
    have b57 := rule0 tp lim (bit 7 8 5) a116 a80 b36 b44 [(2360,8769)] rfl
    divide b47
      (fun b48 =>
        have b49 := rule1 tp lim (bit 6 6 6) a40 b48 b26 b20 [(6666,7398)] rfl
        have b50 := rule1 tp lim (bit 5 6 6) a18 b49 s2 s1 [(6938,9135)] rfl
        have b51 := rule1 tp lim (bit 5 7 6) a22 b46 b49 s3 [(6938,9135)] rfl
        empty_box (rule0 tp lim (bit 4 7 6) b51 a5 b50 a21 [] rfl))
      (fun b53 =>
        have b54 := rule0 tp lim (bit 7 6 6) a103 b53 b31 b27 [(6887,7340)] rfl
        have b55 := rule0 tp lim (bit 8 6 6) a146 b54 b45 b33 [(2095,2715)] rfl
        divide b29
          (fun b58 =>
            have b59 := rule0 tp lim (bit 8 7 4) b28 a107 b34 b58 [(7105,7220)] rfl
            have b60 := rule0 tp lim (bit 8 8 4) a158 a115 b59 a157 [(0,2895)] rfl
            have b61 := rule0 tp lim (bit 8 7 5) a152 b36 b33 b59 [(0,60)] rfl
            have b62 := rule0 tp lim (bit 8 8 5) a159 b57 b61 b60 [(3756,9139)] rfl
            have b63 := rule0 tp lim (bit 8 7 6) a153 b56 b55 b61 [(6519,7905)] rfl
            empty_box (rule0 tp lim (bit 8 8 6) a160 a117 b63 b62 [] rfl))
          (fun b65 =>
            have b66 := rule0 tp lim (swap2 (bit 8 7 3)) b40 s9 b65 a149 [(0,0)] rfl
            have b67 := rule0 tp lim (swap3 (bit 8 7 3)) a149 s9 b40 b65 [(6250,6350)] rfl
            have b68 := rule0 tp lim (bit 8 7 4) a151 b22 b19 b65 [(3355,3570)] rfl
            have b69 := rule0 tp lim (bit 9 6 3) a191 b66 b7 b4 [(0,0),(3650,3750),(10000,10000)] rfl
            have b70 := rule1 tp lim (bit 8 7 2) a106 b67 a142 a148 [(10000,10000)] rfl
            have b71 := rule0 tp lim (swap2 (bit 8 7 2)) a142 b70 a149 a148 [(0,0)] rfl
            have b72 := rule0 tp lim (swap3 (bit 8 7 2)) a148 b70 a142 a149 [(0,0)] rfl
            have b73 := rule0 tp lim (swap2 (bit 9 7 2)) b4 b67 a198 a197 [(0,0),(6250,6350)] rfl
            have b74 := rule0 tp lim (swap3 (bit 9 7 2)) a197 b67 a190 a198 [(0,7719)] rfl
            have b75 := rule0 tp lim (bit 9 6 4) a192 b34 b39 b69 [(0,2700),(6250,6350),(10000,10000)] rfl
            have b76 := rule0 tp lim (bit 8 7 5) a152 b36 b33 b68 [(3288,3810)] rfl
            have b77 := rule0 tp lim (bit 7 8 2) a113 a77 b70 a112 [(0,0)] rfl
            have b78 := rule0 tp lim (bit 9 6 2) b73 b71 a182 a189 [(0,0)] rfl
            have b79 := rule0 tp lim (bit 9 7 1) b74 b72 a189 a196 [(0,0)] rfl
            have b80 := rule0 tp lim (bit 9 7 2) a198 b67 b78 b79 [(7618,7719)] rfl
            have b81 := rule0 tp lim (bit 10 6 2) a233 b78 b2 b1 [(0,0),(3650,3750),(10000,10000)] rfl
            have b82 := rule0 tp lim (bit 10 7 1) a239 b79 b1 b0 [(0,0),(3650,3750),(10000,10000)] rfl
            have b83 := rule0 tp lim (bit 8 8 2) a156 b77 b67 b3 [(3650,3750)] rfl
            have b84 := rule0 tp lim (bit 9 7 3) a199 b65 b69 b80 [(874,1050)] rfl
            have b85 := rule0 tp lim (swap2 (bit 9 7 3)) b69 a150 a199 b80 [(0,0)] rfl
            have b86 := rule0 tp lim (bit 9 7 4) a200 b68 b75 b84 [(1261,1652),(4911,7902)] rfl
            have b87 := rule0 tp lim (bit 9 6 4) a192 b34 b39 b85 [(0,0),(6250,6350),(10000,10000)] rfl
            have b88 := rule0 tp lim (bit 10 7 2) a240 b80 b81 b82 [(3355,3570),(7105,7220)] rfl
            have b89 := rule0 tp lim (bit 9 8 2) a206 b83 b80 a205 [(0,1050)] rfl
            have b90 := rule0 tp lim (bit 8 8 3) a157 a114 b65 b83 [(0,2700)] rfl
            have b91 := rule0 tp lim (swap2 (bit 9 6 3)) a183 b66 b85 b78 [(0,0),(10000,10000)] rfl
            have b92 := rule0 tp lim (bit 9 8 3) a207 b90 b84 b89 [(6887,9126)] rfl
            have b93 := rule0 tp lim (bit 9 7 4) a200 b68 b87 b84 [(1261,1652),(7611,7902)] rfl
            have b94 := rule0 tp lim (swap2 (bit 9 8 4)) b86 a158 a208 b92 [(1261,1652)] rfl
            have b95 := rule0 tp lim (swap2 (bit 9 7 4)) b75 a151 b94 b84 [(6250,6350)] rfl
            have b96 := rule0 tp lim (bit 9 6 5) a193 b33 b43 b95 [(2577,2880)] rfl
            have b97 := rule0 tp lim (swap2 (bit 9 6 5)) b43 b33 a193 b95 [(0,107)] rfl
            have b98 := rule0 tp lim (swap2 (bit 9 6 4)) a184 b34 b95 b85 [(3650,3750)] rfl
            have b99 := rule0 tp lim (bit 9 7 5) a201 b76 b96 b93 [(4039,4962)] rfl
            have b100 := rule0 tp lim (swap3 (bit 10 7 5)) a242 b99 a236 a243 [(0,8526)] rfl
            have b101 := rule0 tp lim (swap2 (bit 9 5 4)) a177 b25 b98 b91 [(6250,6350)] rfl
            have b102 := rule0 tp lim (swap3 (bit 9 5 4)) b91 a137 b101 a184 [(0,0)] rfl
            have b103 := rule0 tp lim (bit 10 5 3) a227 b102 b5 b2 [(0,0),(3650,3750),(10000,10000)] rfl
            have b104 := rule0 tp lim (bit 10 6 3) a234 b85 b103 b81 [(0,2700),(6250,6350),(10000,10000)] rfl
            have b105 := rule1 tp lim (bit 9 4 4) a131 b101 a171 a176 [(10000,10000)] rfl
            have b106 := rule0 tp lim (swap2 (bit 9 4 4)) a171 b105 a177 a176 [(0,0)] rfl
            have b107 := rule0 tp lim (swap3 (bit 9 4 4)) a176 b105 a171 a177 [(0,0)] rfl
            have b108 := rule0 tp lim (bit 10 3 4) a217 b106 a213 a216 [(0,0),(10000,10000)] rfl
            have b109 := rule0 tp lim (bit 10 4 3) a221 b107 a216 a220 [(0,0),(10000,10000)] rfl
            have b110 := rule0 tp lim (bit 10 4 4) a222 b101 b108 b109 [(7618,7719)] rfl
            have b111 := rule0 tp lim (bit 10 5 4) a228 b98 b110 b103 [(874,1050)] rfl
            have b112 := rule0 tp lim (swap3 (bit 10 5 4)) b103 a184 b110 a228 [(0,0)] rfl
            have b113 := rule0 tp lim (bit 10 6 4) a235 b95 b111 b104 [(218,595),(3868,6845)] rfl
            have b114 := rule0 tp lim (bit 10 4 5) a223 a178 a218 b110 [(0,2382)] rfl
            have b115 := rule0 tp lim (bit 10 6 3) a234 b85 b112 b81 [(0,0),(6250,6350),(10000,10000)] rfl
            have b116 := rule0 tp lim (bit 10 5 5) a229 b97 b114 b111 [(6527,9126)] rfl
            have b117 := rule0 tp lim (swap3 (bit 10 6 5)) b113 a193 b116 a236 [(218,595)] rfl
            have b118 := rule0 tp lim (bit 10 7 3) a241 b84 b115 b88 [(0,76),(2386,2576),(6036,6326)] rfl
            have b119 := rule0 tp lim (swap3 (bit 10 6 4)) b115 a192 b111 b117 [(6250,6350)] rfl
            have b120 := rule0 tp lim (swap3 (bit 10 7 4)) b118 b94 b117 b100 [(2386,2576),(6036,6326)] rfl
            empty_box (rule0 tp lim (bit 10 7 3) b120 a199 b119 b88 [] rfl)))
  by
    rcases le_or_gt (10000*t) 2575 with u0|u0
    · apply box0
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [low,u0]
    rcases le_or_gt (10000*t) 2650 with u1|u1
    · apply box1
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u0,u1]
    rcases le_or_gt (10000*t) 2730 with u2|u2
    · apply box2
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u1,u2]
    rcases le_or_gt (10000*t) 2820 with u3|u3
    · apply box3
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u2,u3]
    rcases le_or_gt (10000*t) 2930 with u4|u4
    · apply box4
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u3,u4]
    rcases le_or_gt (10000*t) 3050 with u5|u5
    · apply box5
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u4,u5]
    rcases le_or_gt (10000*t) 3200 with u6|u6
    · apply box6
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u5,u6]
    rcases le_or_gt (10000*t) 3400 with u7|u7
    · apply box7
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u6,u7]
    rcases le_or_gt (10000*t) 3650 with u8|u8
    · apply box8
      norm_num only [Nat.cast_ofNat]
      constructor <;> linarith only [u7,u8]
    apply box9
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [u8,high]

end DigitBoxes

namespace DigitBoxes



theorem impossible {b c : ℤ → ℝ} {p m d : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
    (hs : p+d-m < m)
    (low : 1 ≤ 4*t) (high : 8*t ≤ 3) : False := by
  apply DigitBoxes.lift h hs
  exact certificates h.2.2.2.1 low high

theorem rigidity {b c : ℤ → ℝ} {p m d L : ℤ} {t : ℝ}
    (h : 0 < p ∧ p < m ∧ m < d ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-p)+b (n-m)+b (n-d)))
    (endval : b L=1) (supp : ∀ i > L, b i=0) : d=2*m := by
  refine le_antisymm (ThreeMarks.span h) (not_lt.mp ?_)
  intro bad
  obtain ⟨low,lt,_⟩ := FarTerm.reflected h endval supp bad
  exact impossible h lt low (ThreeMarks.upper h)

end DigitBoxes

/- Application to the four-term polynomial in either orientation. -/
namespace ThreeMarks
open Polynomial Finset

private theorem integral {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (binary : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) (n : ℕ) : IsIntegral ℤ (P.coeff n) := by
  have liftsZ : P * Q ∈ lifts (algebraMap ℤ ℝ) := by
    refine (lifts_iff_coeff_lifts _).mpr fun i => ?_
    rcases binary i with e|e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
  obtain ⟨R,hR⟩ := (mem_lifts _).mp liftsZ
  have rm : R.Monic :=
    (FaithfulSMul.algebraMap_injective ℤ ℝ).monic_map_iff.mpr (by rw [hR];exact hp.mul hq)
  apply Polynomial.isIntegral_coeff_of_dvd _ _ rm hp _ n
  rw [hR]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1018-L1034 (via LTS Wiki)
private theorem irr_of_integral {t : ℝ} (pos : 0 < t) (small : t < 1)
    (integ : IsIntegral ℤ t) : Irrational t := by
  rintro ⟨q,hq⟩
  let emb : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have z : IsIntegral ℤ (emb q) := by
    change IsIntegral ℤ (q:ℝ)
    rwa [hq]
  have iq := (isIntegral_algHom_iff emb (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp z
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  change (i:ℚ) = q at hi
  have e : (i:ℝ) = t := by rw [← hq, ← hi];simp
  rw [← e] at pos small
  have x : 0 < i := by exact_mod_cast pos
  have y : i < 1 := by exact_mod_cast small
  omega

private theorem at_gap {m g p : ℕ} (pp : 0 < p) (pm : p < m) (t : ℝ) :
    (1+C t*X^p+X^m+X^(m+g)).coeff p = t := by
  simp [coeff_X_pow,coeff_one,pp.ne',pm.ne,show p ≠ m+g by omega]

private theorem equation (Q : ℝ[X]) (m g p : ℕ) (t : ℝ) (n : ℤ)
    (binary : ∀ k, ((1+C t*X^p+X^m+X^(m+g))*Q).coeff k = 0 ∨
      ((1+C t*X^p+X^m+X^(m+g))*Q).coeff k = 1) :
    let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff i.toNat
    let z := b n+t*b (n-p)+b (n-m)+b (n-((m:ℤ)+g))
    z = 0 ∨ z = 1 := by
  let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff i.toNat
  change b n+t*b (n-p)+b (n-m)+b (n-((m:ℤ)+g)) = 0 ∨
    b n+t*b (n-p)+b (n-m)+b (n-((m:ℤ)+g)) = 1
  by_cases neg : n < 0
  · left
    have z (i : ℤ) (hi : i < 0) : b i = 0 := if_pos hi
    rw [z n neg,z (n-p) (by omega),z (n-m) (by omega),z (n-((m:ℤ)+g)) (by omega)]
    ring
  have formula (i : ℕ) : (X^i*Q).coeff n.toNat = b (n-(i:ℤ)) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | congr 1;omega
  have z : Q.coeff n.toNat = b n := (if_neg neg).symm
  have e := binary n.toNat
  simp only [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,formula,z,Nat.cast_add] at e
  exact e

theorem left_gap {m g p : ℕ} (pp : 0 < p) (pm : p < m) (gp : 0 < g)
    {t : ℝ} (lo : 0 < t) (hi : t < 1) (P Q : ℝ[X])
    (shape : P = 1+C t*X^p+X^m+X^(m+g))
    (hp : P.Monic) (hq : Q.Monic) (init : Q.coeff 0 = 1)
    (nn : ∀ n, 0 ≤ Q.coeff n)
    (binary : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1) :
    m=g := by
  subst P
  have z := integral hp hq binary p
  rw [at_gap pp (by omega)] at z
  have strict : 2*t ≠ 1 := by
    intro h
    apply (irr_of_integral lo hi z).ne_rat (1/2)
    push_cast
    linarith
  have strict' : 3*t ≠ 1 := by
    intro h
    apply (irr_of_integral lo hi z).ne_rat (1/3)
    push_cast
    linarith
  let b : ℤ → ℝ := fun n => if n < 0 then 0 else Q.coeff n.toNat
  have nonneg : ∀ n, 0 ≤ b n := by
    intro n;unfold b;split
    · exact le_rfl
    · exact nn _
  have neg : ∀ n, n < 0 → b n = 0 := fun n i => if_pos i
  have start : b 0 = 1 := by simp [b,init]
  let c := fun n => b n+t*b (n-p)+b (n-m)+b (n-((m:ℤ)+g))
  have h : 0 < (p:ℤ) ∧ (p:ℤ) < (m:ℤ) ∧ (m:ℤ) < ((m:ℤ)+g) ∧ 0 < t ∧ t < 1 ∧
      (2*t ≠ 1) ∧ (3*t ≠ 1) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i < 0, b i = 0) ∧ b 0=1 ∧
      (∀ n, c n=0 ∨ c n=1) ∧
      (∀ n, c n=b n+t*b (n-(p:ℤ))+b (n-(m:ℤ))+b (n-((m:ℤ)+g))) :=
    ⟨by omega,by omega,by omega,lo,hi,strict,strict',nonneg,neg,start,
      fun n => equation Q m g p t n binary,fun _ => rfl⟩
  have endval : b Q.natDegree=1 := by
    simpa only [b,Int.natCast_nonneg,not_false_eq_true,not_lt_of_ge,if_false,Int.toNat_natCast]
      using (show Q.coeff Q.natDegree=1 from hq.leadingCoeff)
  have supp (i : ℤ) (u : (Q.natDegree:ℤ) < i) : b i=0 := by
    unfold b
    rw [if_neg (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have equal := DigitBoxes.rigidity h endval supp
  omega

theorem reversed {m g p : ℕ} (gp : 0 < g) (pd : p < m+g) (t : ℝ)
    (P : ℝ[X]) (shape : P = 1+C t*X^p+X^m+X^(m+g)) :
    P.reverse=1+C t*X^(m+g-p)+X^g+X^(g+m) := by
  have deg : P.natDegree=m+g := by
    rw [shape]
    refine (natDegree_add_eq_right_of_natDegree_lt ?_).trans (natDegree_X_pow _)
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (by rw [natDegree_X_pow];omega))
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by rw [natDegree_one];omega) ?_)
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simpa only [natDegree_X_pow] using pd)
  unfold Polynomial.reverse
  rw [deg,shape,reflect_add,reflect_add,reflect_add,reflect_one,reflect_C_mul_X_pow,
    reflect_monomial,reflect_monomial,revAt_le pd.le,revAt_le (by omega : m ≤ m+g),
    revAt_le (le_refl _),Nat.add_sub_cancel_left,Nat.sub_self,pow_zero,add_comm g m]
  ring

/-- With one interior fractional coefficient and three units, the ordinary
positions form a progression. A solution in either orientation gives a
solution with the exceptional term in the first gap. -/
theorem classified {m g p : ℕ} (mp : 0 < m) (gp : 0 < g) (pp : 0 < p)
    (pd : p < m+g) (ne : p ≠ m) {t : ℝ} (lo : 0 < t) (hi : t < 1)
    (P Q : ℝ[X]) (shape : P = 1+C t*X^p+X^m+X^(m+g))
    (hp : P.Monic) (hq : Q.Monic) (p0 : P.coeff 0 = 1) (init : Q.coeff 0 = 1)
    (nn : ∀ n, 0 ≤ Q.coeff n) (binary : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1) :
    m=g ∧ ∃ (A B : ℝ[X]) (q : ℕ), 0 < q ∧ q < m ∧ A.Monic ∧ B.Monic ∧ B.coeff 0=1 ∧
      (∀ n, 0 ≤ B.coeff n) ∧ (∀ n, (A*B).coeff n=0 ∨ (A*B).coeff n=1) ∧
      A=(∑ j ∈ range 3, X^(j*m))+C t*X^q := by
  have sum (k : ℕ) : (∑ j ∈ range 3, (X:ℝ[X])^(j*k))=1+X^k+X^(k+k) := by
    simp [sum_range_succ,two_mul]
  rcases lt_or_gt_of_ne ne with l|l
  · have e := left_gap pp l gp lo hi P Q shape hp hq init nn binary
    subst g
    exact ⟨rfl,P,Q,p,pp,l,hp,hq,init,nn,binary,by rw [shape,sum];ring⟩
  have ph : P.reverse.Monic := by
    show P.reverse.leadingCoeff=1
    rwa [reverse_leadingCoeff,trailingCoeff_eq_coeff_zero (by rw [p0];norm_num)]
  have qh : Q.reverse.Monic := by
    show Q.reverse.leadingCoeff=1
    rwa [reverse_leadingCoeff,trailingCoeff_eq_coeff_zero (by rw [init];norm_num)]
  have q0 : Q.reverse.coeff 0=1 := (coeff_zero_reverse Q).trans hq.leadingCoeff
  have n (i : ℕ) : 0 ≤ Q.reverse.coeff i := by rw [coeff_reverse];exact nn _
  have b (i : ℕ) : (P.reverse*Q.reverse).coeff i=0 ∨ (P.reverse*Q.reverse).coeff i=1 := by
    rw [← reverse_mul_of_domain,coeff_reverse];exact binary _
  have sh := reversed gp pd t P shape
  have e := left_gap (p:=m+g-p) (m:=g) (by omega) (by omega) mp lo hi P.reverse Q.reverse sh ph qh q0 n b
  subst g
  exact ⟨rfl,P.reverse,Q.reverse,m+m-p,by omega,by omega,ph,qh,q0,n,b,by rw [sh,sum];ring⟩

end ThreeMarks

/- Separate the contribution of the fractional sites and the unit sites. -/
namespace FractionMass
open Polynomial Finset

theorem term {P Q : ℝ[X]} (pn : ∀ n, 0 ≤ P.coeff n) (qn : ∀ n, 0 ≤ Q.coeff n)
    (i j : ℕ) : P.coeff i * Q.coeff j ≤ (P*Q).coeff (i+j) := by
  rw [coeff_mul]
  exact single_le_sum (f:=fun u : ℕ × ℕ => P.coeff u.1 * Q.coeff u.2)
    (fun _ _ => mul_nonneg (pn _) (qn _)) (show (i,j) ∈ antidiagonal (i+j) by simp)

theorem atMost {P Q : ℝ[X]} (p0 : P.coeff 0=1) (pn : ∀ n, 0 ≤ P.coeff n)
    (qn : ∀ n, 0 ≤ Q.coeff n) (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    (n : ℕ) : Q.coeff n ≤ 1 := by
  have v := term pn qn 0 n
  rw [p0,zero_add,one_mul] at v
  rcases digits n with e|e <;> linarith only [e,v]

theorem sum_at (P Q : ℝ[X]) (n : ℕ) :
    (P*Q).coeff n = ∑ i ∈ P.support, P.coeff i * (if i≤n then Q.coeff (n-i) else 0) := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [Finset.sum_mul,finsetSum_coeff,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

theorem estimate {P Q : ℝ[X]} {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j) (cap : ∀ j, Q.coeff j ≤ 1)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {m : ℕ} (lattice : ∀ i, P.coeff i=1 → (i : ZMod m)=0)
    {p j : ℕ} (pf : p ∈ F) (jg : j ∈ G) :
    1-(∑ i ∈ F, P.coeff i)+P.coeff p ≤
      P.coeff p*Q.coeff j + ∑ k ∈ G with ((k:ℕ):ZMod m)=(j:ZMod m)+p, Q.coeff k := by
  classical
  have ps := (mem_filter.mp (f ▸ pf : p ∈ P.support.filter (fun i => P.coeff i ≠ 1))).1
  have js := mem_filter.mp (g ▸ jg : j ∈ Q.support.filter (fun i => Q.coeff i ≠ 1))
  have pp := (pn p).lt_of_ne (Polynomial.mem_support_iff.mp ps).symm
  have jp := (qn j).lt_of_ne (Polynomial.mem_support_iff.mp js.1).symm
  let n := p+j
  let y := fun i => if i≤n then Q.coeff (n-i) else 0
  let v := fun i => P.coeff i*y i
  have nn (i : ℕ) : 0 ≤ v i := by
    apply mul_nonneg (pn i)
    unfold y
    split
    · exact qn _
    · exact le_rfl
  have atp : v p=P.coeff p*Q.coeff j := by simp [v,y,n]
  have total : ∑ i ∈ P.support, v i=1 := by
    have a := (mul_pos pp jp).trans_le (term pn qn p j)
    have b := (digits n).resolve_left a.ne'
    rw [sum_at] at b
    exact b
  let U := P.support.filter fun i => ¬ P.coeff i ≠ 1
  have part : (∑ i ∈ F, v i)+(∑ i ∈ U, v i)=1 := by
    rw [f]
    exact (sum_filter_add_sum_filter_not _ _ _).trans total
  have first : (∑ i ∈ F, v i) ≤ (∑ i ∈ F, P.coeff i)-P.coeff p+P.coeff p*Q.coeff j := by
    have t : (∑ i ∈ F.erase p, v i) ≤ ∑ i ∈ F.erase p, P.coeff i := by
      refine sum_le_sum (fun i _ => mul_le_of_le_one_right (pn i) ?_)
      unfold y
      split
      · exact cap _
      · norm_num
    rw [sum_erase_eq_sub pf,sum_erase_eq_sub pf,atp] at t
    linarith only [t]
  let T := U.filter fun i => v i ≠ 0
  have pos : ∀ i ∈ T, P.coeff i=1 ∧ i≤n ∧ (n-i ∈ G ∧ ((n-i:ℕ):ZMod m)=(j:ZMod m)+p) := by
    intro i hi
    obtain ⟨ui,ne⟩ := mem_filter.mp hi
    have eq := not_not.mp (mem_filter.mp ui).2
    have il : i≤n := by
      by_contra bad
      exact ne (by simp [v,y,bad])
    have vi : v i=Q.coeff (n-i) := by simp [v,y,il,eq]
    have sm := (single_le_sum (f:=v) (fun k _ => nn k)
      (show i ∈ P.support.erase p from mem_erase.mpr
        ⟨by intro e;subst i; exact (mem_filter.mp (f ▸ pf : p ∈ P.support.filter (fun k => P.coeff k ≠ 1))).2 eq,
          (mem_filter.mp ui).1⟩))
    rw [sum_erase_eq_sub ps,total,atp] at sm
    refine ⟨eq,il,?_,?_⟩
    · rw [g]
      refine mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr (by rwa [← vi]),?_⟩
      linarith only [vi,sm,mul_pos pp jp]
    · rw [Nat.cast_sub il,lattice i eq,sub_zero]
      simp only [n,Nat.cast_add,add_comm]
  have second : (∑ i ∈ U, v i) ≤
      ∑ k ∈ G with ((k:ℕ):ZMod m)=(j:ZMod m)+p, Q.coeff k := by
    have sub : T.image (fun i => n-i) ⊆ G.filter (fun k => ((k:ℕ):ZMod m)=(j:ZMod m)+p) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_filter.mpr (pos i hi).2.2
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f:=fun k => Q.coeff k) sub (fun k _ _ => qn k))
    rw [sum_image]
    · have ok : ∑ i ∈ U, v i=∑ i ∈ T, v i := by
        symm
        exact sum_subset (filter_subset _ _) (by
          intro i hi out
          by_contra ne
          exact out (mem_filter.mpr ⟨hi,ne⟩))
      rw [ok]
      refine sum_congr rfl (fun i hi => ?_)
      simp [v,y,(pos i hi).1,(pos i hi).2.1]
    · intro a ha b hb e
      have u := (pos a ha).2.1
      have w := (pos b hb).2.1
      dsimp at e
      omega
  linarith only [part,first,second]

end FractionMass

/- Passing to residue classes and summing an inequality over a permutation.
At equality a strict contraction on a finite set must vanish. -/
namespace FractionMass
open Finset

theorem uniform {m p : ℕ} {R : Finset (ZMod m)} {u : ZMod m → ℝ} {a C : ℝ}
    (ap : 0 < a) (al : a < 1) (perm : R.image (fun x : ZMod m => x+p)=R)
    (eq : ∀ x ∈ R, C = a*u x + u (x+p)) :
    ∀ x ∈ R, (1+a)*u x=C := by
  intro x hx
  let v := fun i => (1+a)*u i - C
  obtain ⟨y,hy,top⟩ := exists_max_image R (fun i => |v i|) ⟨x,hx⟩
  have hy' := hy
  rw [← perm] at hy'
  obtain ⟨z,hz,e⟩ := mem_image.mp hy'
  have step : v y = -a*v z := by
    rw [← e]
    unfold v
    linarith only [eq z hz,congrArg (a * ·) (eq z hz)]
  have zero : |v y| ≤ 0 := by
    have k := mul_le_mul_of_nonneg_left (top z hz) ap.le
    change a*|v z| ≤ a*|v y| at k
    have r : |v y| = a*|v z| := by rw [step,abs_mul,abs_neg,abs_of_pos ap]
    by_contra! lt
    linarith only [r,k,mul_lt_mul_of_pos_right al lt]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((top x hx).trans zero))

theorem rotate {m p : ℕ} {G : Finset ℕ} {q : ℕ → ℝ} {a C : ℝ}
    (cap : ∀ j ∈ G, q j < 1) (nn : ∀ i, 0 ≤ q i) (ap : 0 < a) (al : a < 1)
    (lo : a ≤ C) (step : ∀ j ∈ G, C ≤ a*q j +
      ∑ k ∈ G with ((k:ℕ):ZMod m)=(j:ZMod m)+p, q k) :
    let R := G.image (fun j : ℕ => (j:ZMod m))
    R.image (fun x : ZMod m => x+p) = R ∧
    (R.card:ℝ)*C ≤ (1+a)*∑ j ∈ G, q j ∧
    ((R.card:ℝ)*C = (1+a)*∑ j ∈ G, q j → ∀ j ∈ G, (1+a)*q j=C) := by
  let R := G.image (fun j : ℕ => (j:ZMod m))
  let u := fun x : ZMod m => ∑ k ∈ G with ((k:ℕ):ZMod m)=x, q k
  have le (j : ℕ) (hj : j ∈ G) : q j ≤ u j :=
    single_le_sum (f:=q) (fun _ _ => nn _) (mem_filter.mpr ⟨hj,rfl⟩)
  have im (j : ℕ) (hj : j ∈ G) : (j:ZMod m) ∈ R := mem_image_of_mem _ hj
  have sub : R.image (fun x : ZMod m => x+p) ⊆ R := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    by_contra out
    have z : u ((j:ZMod m)+p)=0 := by
      refine sum_eq_zero (fun k hk => ?_)
      obtain ⟨kg,e⟩ := mem_filter.mp hk
      exact False.elim (out (mem_image.mpr ⟨k,kg,e⟩))
    have s : C ≤ a*q j + u ((j:ZMod m)+p) := step j hj
    linarith only [s,lo,z,mul_lt_mul_of_pos_left (cap j hj) ap]
  have inj : Function.Injective (fun x : ZMod m => x+p) := fun _ _ e => add_right_cancel e
  have perm := eq_of_subset_of_card_le sub (card_image_of_injective R inj).ge
  have sm : ∑ x ∈ R, u x = ∑ j ∈ G, q j :=
    sum_fiberwise_of_maps_to (g:=fun j : ℕ => (j:ZMod m)) im q
  have rot : ∑ x ∈ R, u (x+p) = ∑ x ∈ R, u x :=
    (sum_image (f:=u) (g:=fun x : ZMod m => x+p) inj.injOn).symm.trans (by rw [perm])
  have bound (x : ZMod m) (hx : x ∈ R) : C ≤ a*u x+u (x+p) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact le_trans (step j hj) (add_le_add_left (mul_le_mul_of_nonneg_left (le j hj) ap.le) _)
  have s : (∑ x ∈ R, (a*u x+u (x+p)))=(1+a)*∑ j ∈ G, q j := by
    rw [sum_add_distrib,← mul_sum,rot,sm]
    ring
  have f : (∑ _x ∈ R, C)=(R.card:ℝ)*C := by rw [sum_const,nsmul_eq_mul]
  refine ⟨perm,f.ge.trans ((sum_le_sum bound).trans s.le),?_⟩
  intro eq j hj
  have same := (sum_eq_sum_iff_of_le (f:=fun _ => C) bound).mp (f.trans (eq.trans s.symm))
  have e := same j (im j hj)
  have w : C ≤ a*q j+u ((j:ZMod m)+p) := step j hj
  have eq' : q j=u j := le_antisymm (le j hj) (le_of_mul_le_mul_left (by linarith only [e,w]) ap)
  rw [eq']
  exact uniform ap al perm same _ (im j hj)

end FractionMass

/- The first nonintegral coefficients occur at the same site and add to one. -/
namespace FractionMass
open Polynomial Finset

theorem first {P Q : ℝ[X]} {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1) (pn : ∀ i, 0 ≤ P.coeff i)
    (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1) (ne : F.Nonempty) :
    ∃ k ∈ F, k ∈ G ∧ P.coeff k+Q.coeff k=1 ∧ ∀ i ∈ F, k ≤ i := by
  have fg : (F ∪ G).Nonempty := ne.mono subset_union_left
  let k := (F ∪ G).min' fg
  have hk : k ∈ F ∪ G := min'_mem _ _
  have low (i : ℕ) (hi : i ∈ F ∪ G) : k ≤ i := min'_le _ _ hi
  have site : (P.coeff k ≠ 0 ∧ P.coeff k ≠ 1) ∨ (Q.coeff k ≠ 0 ∧ Q.coeff k ≠ 1) := by
    simpa only [f,g,mem_union,mem_filter,Polynomial.mem_support_iff] using hk
  have kp : k≠0 := by
    intro e
    simp [e,p0,q0] at site
  let v := fun s : ℕ × ℕ => P.coeff s.1 * Q.coeff s.2
  have nn (s : ℕ × ℕ) : 0 ≤ v s := mul_nonneg (pn _) (qn _)
  have endpt : ∃ t ∈ ({(k,0),(0,k)} : Finset (ℕ × ℕ)), 0 < v t := by
    rcases site with a|a
    · exact ⟨(k,0),by simp,by simpa [v,q0] using (pn k).lt_of_ne a.1.symm⟩
    · exact ⟨(0,k),by simp,by simpa [v,p0] using (qn k).lt_of_ne a.1.symm⟩
  obtain ⟨t,ht,pt⟩ := endpt
  have sub : ({(k,0),(0,k)} : Finset (ℕ × ℕ)) ⊆ antidiagonal k := by
    simp [insert_subset_iff]
  have y : ∑ s ∈ antidiagonal k, v s=1 := by
    have z := digits k
    rw [coeff_mul] at z
    exact z.resolve_left (pt.trans_le (single_le_sum (f:=v) (fun s _ => nn s) (sub ht))).ne'
  have ends : ∑ s ∈ ({(k,0),(0,k)} : Finset (ℕ × ℕ)), v s=1 := by
    refine Eq.trans (sum_subset sub ?_) y
    rintro ⟨i,j⟩ ij out
    rw [HasAntidiagonal.mem_antidiagonal] at ij
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at out
    dsimp at ij
    by_contra nv
    have pi : P.coeff i ≠ 0 := fun e => nv (by simp [v,e])
    have qj : Q.coeff j ≠ 0 := fun e => nv (by simp [v,e])
    have pu : P.coeff i=1 := by
      by_contra n
      have l := low i (mem_union_left _ (by rw [f];exact mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr pi,n⟩))
      omega
    have qu : Q.coeff j=1 := by
      by_contra n
      have l := low j (mem_union_right _ (by rw [g];exact mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr qj,n⟩))
      omega
    have w : (i,j) ∈ (antidiagonal k : Finset (ℕ × ℕ)).erase t := by
      refine mem_erase.mpr ⟨?_,HasAntidiagonal.mem_antidiagonal.mpr ij⟩
      intro e
      rw [← e] at ht
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at ht
      exact out ht
    have b := single_le_sum (f:=v) (fun s _ => nn s) w
    rw [sum_erase_eq_sub (sub ht),y,show v (i,j)=1 by simp [v,pu,qu]] at b
    linarith only [pt,b]
  have sum : P.coeff k+Q.coeff k=1 := by simpa [v,p0,q0,kp] using ends
  refine ⟨k,?_,?_,sum,fun i hi => low i (mem_union_left _ hi)⟩
  · rw [f,mem_filter,Polynomial.mem_support_iff]
    rcases site with a|a
    · exact a
    · constructor <;> intro e
      · exact a.2 (by linarith only [sum,e])
      · exact a.1 (by linarith only [sum,e])
  · rw [g,mem_filter,Polynomial.mem_support_iff]
    rcases site with a|a
    · constructor <;> intro e
      · exact a.2 (by linarith only [sum,e])
      · exact a.1 (by linarith only [sum,e])
    · exact a

end FractionMass

namespace FractionMass
open Polynomial Finset

theorem lastOffset {P Q : ℝ[X]} {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (hp : P.Monic) (hq : Q.Monic)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1) (ne : F.Nonempty) :
    ∃ k ∈ F, ∃ j ∈ G, P.coeff k+Q.coeff j=1 ∧ (∀ i ∈ F, i ≤ k) ∧
      (∀ i ∈ G, i ≤ j) ∧ P.natDegree+j=Q.natDegree+k := by
  let U := P.reverse.support.filter fun i => P.reverse.coeff i ≠ 1
  let V := Q.reverse.support.filter fun i => Q.reverse.coeff i ≠ 1
  have u (i : ℕ) : i ∈ U ↔ revAt P.natDegree i ∈ F := by
    simp only [U,f,mem_filter,Polynomial.mem_support_iff,coeff_reverse]
  have v (i : ℕ) : i ∈ V ↔ revAt Q.natDegree i ∈ G := by
    simp only [V,g,mem_filter,Polynomial.mem_support_iff,coeff_reverse]
  have mem (i : ℕ) (hi : i ∈ F) : revAt P.natDegree i ∈ U := by
    rwa [u,revAt_invol]
  have p0 : P.reverse.coeff 0=1 := (coeff_zero_reverse P).trans hp.leadingCoeff
  have q0 : Q.reverse.coeff 0=1 := (coeff_zero_reverse Q).trans hq.leadingCoeff
  have a (i : ℕ) : 0 ≤ P.reverse.coeff i := by rw [coeff_reverse];exact pn _
  have b (i : ℕ) : 0 ≤ Q.reverse.coeff i := by rw [coeff_reverse];exact qn _
  have d (i : ℕ) : (P.reverse*Q.reverse).coeff i=0 ∨ (P.reverse*Q.reverse).coeff i=1 := by
    rw [← reverse_mul_of_domain,coeff_reverse];exact digits _
  obtain ⟨z,hz⟩ := ne
  obtain ⟨i,hi,wi,total,minimal⟩ := first (F:=U) (G:=V) rfl rfl p0 q0 a b d ⟨_,mem z hz⟩
  rw [coeff_reverse,coeff_reverse] at total
  have swap : ∀ n, (Q.reverse*P.reverse).coeff n=0 ∨ (Q.reverse*P.reverse).coeff n=1 := by
    rwa [mul_comm]
  obtain ⟨j,hj,jm,_,minimal'⟩ := first (F:=V) (G:=U) rfl rfl q0 p0 b a swap ⟨_,wi⟩
  have e : j=i := le_antisymm (minimal' i wi) (minimal j jm)
  subst j
  have hd : i ≤ P.natDegree :=
    (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp (mem_filter.mp hi).1)).trans
      P.reverse_natDegree_le
  have he : i ≤ Q.natDegree :=
    (le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp (mem_filter.mp wi).1)).trans
      Q.reverse_natDegree_le
  refine ⟨_,(u i).mp hi,_,(v i).mp wi,total,?_,?_,?_⟩
  · intro k hk
    have sm := minimal _ (mem k hk)
    rw [f] at hk
    have h : k ≤ P.natDegree :=
      le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp (mem_filter.mp hk).1)
    rw [revAt_le h] at sm
    rw [revAt_le hd]
    omega
  · intro k hk
    have vk : revAt Q.natDegree k ∈ V := by rwa [v,revAt_invol]
    have sm := minimal' _ vk
    rw [g] at hk
    have h : k ≤ Q.natDegree :=
      le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp (mem_filter.mp hk).1)
    rw [revAt_le h] at sm
    rw [revAt_le he]
    omega
  · rw [revAt_le hd,revAt_le he]
    omega

end FractionMass

namespace FractionMass
open Polynomial Finset

theorem restrictions {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1) (pn : ∀ i, 0 ≤ P.coeff i)
    (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (ne : F.Nonempty) (small : (∑ i ∈ F, P.coeff i) ≤ 1)
    (m : ℕ) (lattice : ∀ i, P.coeff i=1 → (i : ZMod m)=0) :
    let R := G.image (fun j : ℕ => (j:ZMod m))
    (0:ZMod m) ∈ R ∧ ∀ p ∈ F, (p:ZMod m) ∈ R ∧
      R.image (fun x : ZMod m => x+p) = R ∧
      (R.card:ℝ)*(1-(∑ i ∈ F, P.coeff i)+P.coeff p) <
        (1+P.coeff p)*∑ j ∈ G, Q.coeff j := by
  let R := G.image (fun j : ℕ => (j:ZMod m))
  let s := ∑ i ∈ F, P.coeff i
  have cap := atMost p0 pn qn digits
  have rev : ∀ n, (Q*P).coeff n=0 ∨ (Q*P).coeff n=1 := by rwa [mul_comm]
  have pf (i : ℕ) (hi : i ∈ F) : 0 < P.coeff i ∧ P.coeff i < 1 := by
    rw [f,mem_filter,Polynomial.mem_support_iff] at hi
    exact ⟨(pn i).lt_of_ne hi.1.symm,(atMost q0 qn pn rev i).lt_of_ne hi.2⟩
  have qg (i : ℕ) (hi : i ∈ G) : Q.coeff i < 1 := by
    rw [g,mem_filter] at hi
    exact (cap i).lt_of_ne hi.2
  have bounds (p : ℕ) (h : p ∈ F) :=
    rotate (m:=m) (p:=p) (C:=1-s+P.coeff p) qg qn (pf p h).1 (pf p h).2
      (by unfold s;linarith only [small])
      (fun j hj => estimate f g pn qn cap digits lattice h hj)
  obtain ⟨k,hk,kg,ek,low⟩ := first f g p0 q0 pn qn digits ne
  have zero : (0:ZMod m) ∈ R := by
    have x : (k:ZMod m) ∈ R := mem_image_of_mem _ kg
    have eq : R.image (fun y : ZMod m => y+k)=R := (bounds k hk).1
    rw [← eq] at x
    obtain ⟨y,hy,ey⟩ := mem_image.mp x
    have yz : y=0 := add_right_cancel (ey.trans (zero_add _).symm)
    rwa [← yz]
  refine ⟨zero,?_⟩
  intro p h
  obtain ⟨perm,le,eq⟩ := bounds p h
  have ep : R.image (fun x : ZMod m => x+p)=R := perm
  have rp : (p:ZMod m) ∈ R := by
    rw [← ep]
    exact mem_image.mpr ⟨0,zero,zero_add _⟩
  refine ⟨rp,perm,le.lt_of_ne ?_⟩
  intro same
  have ap := (pf p h).1
  have only (x : ℕ) (hx : x ∈ F) (y : ℕ) (hy : y ∈ G) (e : P.coeff x+Q.coeff y=1) :
      x=p := by
    by_contra diff
    have t := single_le_sum (f:=P.coeff) (fun i _ => pn i)
      (show x ∈ F.erase p from mem_erase.mpr ⟨diff,hx⟩)
    rw [sum_erase_eq_sub h] at t
    change P.coeff x ≤ s - P.coeff p at t
    linarith only [t,eq same y hy,e,congrArg (P.coeff p * ·) e,
      mul_lt_mul_of_pos_left (pf x hx).2 ap]
  obtain ⟨l,hl,j,hj,el,high,_⟩ := lastOffset f g hp hq pn qn digits ne
  have kp := only k hk k kg ek
  have lp := only l hl j hj el
  have sing : F={p} := by
    ext i
    rw [mem_singleton]
    exact ⟨fun hi => le_antisymm ((high i hi).trans_eq lp) (kp.symm.trans_le (low i hi)),
      fun e => by rwa [e]⟩
  have value : s=P.coeff p := by simp [s,sing]
  rw [kp] at ek kg
  linarith only [eq same p kg,ek,congrArg (P.coeff p * ·) ek,value,mul_pos ap ap]

end FractionMass

namespace FractionMass
open Polynomial Finset

theorem endpoints {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1) (pn : ∀ i, 0 ≤ P.coeff i)
    (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (ne : F.Nonempty) (small : (∑ i ∈ F, P.coeff i) ≤ 1)
    (ends : ∀ i, P.coeff i=1 → i=0 ∨ i=P.natDegree) :
    let R := G.image (fun j : ℕ => (j:ZMod P.natDegree))
    F.card+1 ≤ R.card ∧
    (R.card:ℝ) < ((F.card:ℝ)+1)*∑ j ∈ G, Q.coeff j ∧
    1 < ∑ j ∈ G, Q.coeff j := by
  let d := P.natDegree
  let R := G.image (fun j : ℕ => (j:ZMod d))
  have lattice : ∀ i, P.coeff i=1 → (i:ZMod d)=0 := by
    intro i h
    rcases ends i h with rfl|rfl
    · exact Nat.cast_zero
    · exact ZMod.natCast_self d
  obtain ⟨zero,pr⟩ := restrictions hp hq p0 q0 pn qn digits f g ne small d lattice
  obtain ⟨p,hp',top⟩ := exists_max_image F P.coeff ne
  have low (i : ℕ) (hi : i ∈ F) : i < d := by
    rw [f,mem_filter,Polynomial.mem_support_iff] at hi
    refine (le_natDegree_of_ne_zero hi.1).lt_of_ne ?_
    exact fun e => hi.2 (by rw [e]; exact hp.leadingCoeff)
  have bound (i : ℕ) (hi : i ∈ insert 0 F) : i < d := by
    rcases mem_insert.mp hi with rfl|h
    · exact lt_of_le_of_lt (Nat.zero_le p) (low p hp')
    · exact low i h
  have sub : (insert 0 F).image (fun i : ℕ => (i:ZMod d)) ⊆ R := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hi with rfl|h
    · simpa only [Nat.cast_zero] using zero
    · exact (pr i h).1
  have inj : Set.InjOn (fun i : ℕ => (i:ZMod d)) ↑(insert 0 F) := by
    intro i hi j hj e
    exact (ZMod.val_natCast_of_lt (bound i hi)).symm.trans
      ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt (bound j hj)))
  have card := card_le_card sub
  have out : 0 ∉ F := by simp [f,p0]
  rw [card_image_of_injOn inj,card_insert_of_notMem out] at card
  let s := ∑ i ∈ F, P.coeff i
  let a := P.coeff p
  let n : ℝ := F.card
  let T := ∑ j ∈ G, Q.coeff j
  have count : n+1 ≤ (R.card:ℝ) := by unfold n;exact_mod_cast card
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have an : 0 ≤ a := pn _
  have u : s ≤ n*a := by
    have le := sum_le_sum top
    rw [sum_const,nsmul_eq_mul] at le
    exact le
  have b : 1+a ≤ (1+n)*(1-s+a) := by
    have sl : 0 ≤ 1-s := sub_nonneg.mpr small
    linarith only [mul_nonneg nn sl,u]
  have w : (R.card:ℝ)*(1-s+a) < (1+a)*T := (pr p hp').2.2
  have np : 0 < n+1 := by linarith only [nn]
  have cc : 0 ≤ (R.card:ℝ) := Nat.cast_nonneg _
  have strict : (R.card:ℝ) < (n+1)*T := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+a by linarith only [an])
    linarith only [mul_le_mul_of_nonneg_left b cc,mul_lt_mul_of_pos_left w np]
  refine ⟨card,strict,?_⟩
  exact lt_of_mul_lt_mul_left (by rw [mul_one];exact count.trans_lt strict) np.le

end FractionMass

namespace FractionMass
open Polynomial Finset

theorem divides {P : ℝ[X]} {F : Finset ℕ} {m : ℕ} {R : Finset (ZMod m)}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (lattice : ∀ i, P.coeff i=1 → (i : ZMod m)=0)
    (perm : ∀ p ∈ F, R.image (fun x : ZMod m => x+p)=R) :
    m ∣ R.card * P.support.gcd id := by
  have all : m ∣ P.support.gcd (fun i => R.card*id i) := by
    apply Finset.dvd_gcd
    intro i hi
    rw [← ZMod.natCast_eq_zero_iff,id_eq,Nat.cast_mul]
    by_cases u : P.coeff i=1
    · rw [lattice i u,mul_zero]
    have k : i ∈ F := by rw [f];exact mem_filter.mpr ⟨hi,u⟩
    have inj : Function.Injective (fun x : ZMod m => x+i) := fun _ _ e => add_right_cancel e
    have s : ∑ x ∈ R, (x+i) = ∑ x ∈ R, x :=
      (sum_image (f:=fun x => x) (g:=fun x : ZMod m => x+i) inj.injOn).symm.trans
        (by rw [perm i k])
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at s
    exact add_left_cancel (s.trans (add_zero _).symm)
  rw [Finset.gcd_mul_left (f:=id) (a:=R.card) (s:=P.support)] at all
  simpa using all

theorem long {P Q : ℝ[X]} {G : Finset ℕ}
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (hp : P.Monic) (hq : Q.Monic)
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1) (pn : ∀ i, 0 ≤ P.coeff i)
    (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    (zero : (0:ZMod P.natDegree) ∈ G.image (fun j : ℕ => (j:ZMod P.natDegree))) :
    2*P.natDegree < Q.natDegree := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp zero
  rw [g,mem_filter,Polynomial.mem_support_iff] at hj
  have jl := (le_natDegree_of_ne_zero hj.1).lt_of_ne
    (fun e => hj.2 (by rw [e];exact hq.leadingCoeff))
  obtain ⟨k,e⟩ := (ZMod.natCast_eq_zero_iff j P.natDegree).mp eq
  have nj : j ≠ 0 := fun h => hj.2 (by rw [h];exact q0)
  have nd : j ≠ P.natDegree := by
    intro h
    let v := fun s : ℕ × ℕ => P.coeff s.1 * Q.coeff s.2
    have le := single_le_sum (f:=v) (fun _ _ => mul_nonneg (pn _) (qn _))
      (show (0,j) ∈ (antidiagonal j : Finset (ℕ × ℕ)).erase (j,0) by simp [nj,Ne.symm nj])
    have pd : P.coeff j=1 := by rw [h];exact hp.leadingCoeff
    have t : (∑ s ∈ antidiagonal j, v s) ≤ 1 := by
      rw [show (∑ s ∈ antidiagonal j, v s)=(P*Q).coeff j by rw [coeff_mul]]
      rcases digits j with z|z <;> norm_num [z]
    rw [sum_erase_eq_sub (by simp : (j,0) ∈ antidiagonal j),
      show v (j,0)=1 by simp [v,pd,q0],show v (0,j)=Q.coeff j by simp [v,p0]] at le
    linarith only [le,t,(qn j).lt_of_ne hj.1.symm]
  have kk : 2 ≤ k := by
    by_contra bad
    rcases (show k=0 ∨ k=1 by omega) with h|h <;> simp [h,nj,nd] at e
  apply lt_of_le_of_lt _ jl
  rw [e,mul_comm 2]
  exact Nat.mul_le_mul_left _ kk

end FractionMass

namespace FractionMass
open Finset Polynomial

theorem no_double {P Q : ℝ[X]} (pn : ∀ i, 0 ≤ P.coeff i)
    (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {i j u v : ℕ} (e : u+v=i+j) (ne : (i,j)≠(u,v))
    (pi : 0 < P.coeff i) (qj : 0 < Q.coeff j)
    (pu : P.coeff u=1) (qv : Q.coeff v=1) : False := by
  let w := fun s : ℕ × ℕ => P.coeff s.1 * Q.coeff s.2
  have h : (∑ s ∈ antidiagonal (i+j), w s) ≤ 1 := by
    rw [show (∑ s ∈ antidiagonal (i+j), w s)=(P*Q).coeff (i+j) by rw [coeff_mul]]
    rcases digits (i+j) with z|z <;> norm_num [z]
  have uv : (u,v) ∈ antidiagonal (i+j) := HasAntidiagonal.mem_antidiagonal.mpr e
  have bound := single_le_sum (f:=w) (fun _ _ => mul_nonneg (pn _) (qn _))
    (mem_erase.mpr ⟨ne,by simp⟩ : (i,j) ∈ (antidiagonal (i+j)).erase (u,v))
  rw [sum_erase_eq_sub uv,show w (u,v)=1 by simp [w,pu,qv]] at bound
  have pos : 0 < w (i,j) := mul_pos pi qj
  linarith only [pos,bound,h]

theorem rest {P Q : ℝ[X]} {G : Finset ℕ}
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (q0 : Q.coeff 0=1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {i j k : ℕ} (pi : 0 < P.coeff i) (jg : j ∈ G)
    (inside : ∀ u v : ℕ, u+v=i+j → P.coeff u≠0 → Q.coeff v≠0 →
      v≠j → v ∈ G ∧ v≠k) :
    1-P.coeff i*Q.coeff j ≤ ∑ v ∈ (G.erase j).erase k, Q.coeff v := by
  have js := (mem_filter.mp (g ▸ jg : j ∈ Q.support.filter (fun i => Q.coeff i ≠ 1))).1
  have jp := (qn j).lt_of_ne (Polynomial.mem_support_iff.mp js).symm
  let y := fun v => if v ≤ i+j then P.coeff (i+j-v) else 0
  let w := fun v => Q.coeff v*y v
  have atj : w j=P.coeff i*Q.coeff j := by simp [w,y,mul_comm]
  have total : ∑ v ∈ Q.support, w v=1 := by
    have e := (digits (i+j)).resolve_left ((mul_pos pi jp).trans_le (term pn qn i j)).ne'
    rw [mul_comm P Q,sum_at] at e
    exact e
  have sub : (G.erase j).erase k ⊆ Q.support.erase j := by
    intro v hv
    have h := mem_erase.mp (mem_erase.mp hv).2
    exact mem_erase.mpr ⟨h.1,(mem_filter.mp (g ▸ h.2 : v ∈ Q.support.filter (fun i => Q.coeff i ≠ 1))).1⟩
  have s : (∑ v ∈ (G.erase j).erase k, w v)=∑ v ∈ Q.support.erase j, w v := by
    refine sum_subset sub ?_
    intro v hv miss
    obtain ⟨vj,vs⟩ := mem_erase.mp hv
    by_contra nw
    have le : v ≤ i+j := by
      by_contra b
      exact nw (by simp [w,y,b])
    have pu : P.coeff (i+j-v)≠0 := fun e => nw (by simp [w,y,le,e])
    have h := inside _ v (Nat.sub_add_cancel le) pu (Polynomial.mem_support_iff.mp vs) vj
    exact miss (mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨vj,h.1⟩⟩)
  rw [sum_erase_eq_sub js,total,atj] at s
  rw [← s]
  have rev : ∀ n, (Q*P).coeff n=0 ∨ (Q*P).coeff n=1 := by rwa [mul_comm]
  refine sum_le_sum (fun v _ => mul_le_of_le_one_right (qn v) ?_)
  unfold y
  split
  · exact atMost q0 qn pn rev _
  · norm_num

end FractionMass

namespace FractionMass
open Finset Polynomial

theorem cross {P Q : ℝ[X]} {F G : Finset ℕ}
    (hp : P.Monic) (hq : Q.Monic)
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    {p q r : ℕ} (short : F={p,q}) (pg : p ∈ G) (rg : r ∈ G)
    (offset : P.natDegree+r=Q.natDegree+q) :
    let T := ∑ v ∈ (G.erase p).erase r, Q.coeff v
    1-P.coeff q*Q.coeff p ≤ T ∧ 1-P.coeff p*Q.coeff r ≤ T := by
  have pa (i : ℕ) (h : i ∈ F) : 0 < P.coeff i ∧ P.coeff i≠1 := by
    rw [f,mem_filter,Polynomial.mem_support_iff] at h
    exact ⟨(pn i).lt_of_ne h.1.symm,h.2⟩
  have qb (j : ℕ) (h : j ∈ G) : 0 < Q.coeff j ∧ Q.coeff j≠1 := by
    rw [g,mem_filter,Polynomial.mem_support_iff] at h
    exact ⟨(qn j).lt_of_ne h.1.symm,h.2⟩
  have pf : p ∈ F := by simp [short]
  have qf : q ∈ F := by simp [short]
  have pz : 0 < P.coeff 0 := by rw [p0];norm_num
  have qz : 0 < Q.coeff 0 := by rw [q0];norm_num
  have pd : P.coeff P.natDegree=1 := hp.leadingCoeff
  have qe : Q.coeff Q.natDegree=1 := hq.leadingCoeff
  have pp : 0 < P.coeff P.natDegree := by rw [pd];norm_num
  have ee : 0 < Q.coeff Q.natDegree := by rw [qe];norm_num
  have pq : q≠r := by
    intro e
    have d : P.natDegree≠0 := fun t => (pa q qf).2 (by
      have h := le_natDegree_of_ne_zero (pa q qf).1.ne'
      rw [show q=0 by omega,p0])
    exact no_double (i:=P.natDegree) (j:=0) (u:=0) (v:=Q.natDegree)
      pn qn digits (by omega) (by simp [d]) pp qz p0 qe
  have ff (u : ℕ) (hu : P.coeff u≠0) (ne : P.coeff u≠1) : u=p ∨ u=q := by
    have h : u ∈ F := by rwa [f,mem_filter,Polynomial.mem_support_iff,and_iff_right hu]
    simpa only [short,mem_insert,mem_singleton] using h
  have gg (v : ℕ) (hv : Q.coeff v≠0) (ne : Q.coeff v≠1) : v ∈ G := by
    rw [g,mem_filter,Polynomial.mem_support_iff]
    exact ⟨hv,ne⟩
  constructor
  · apply rest g q0 pn qn digits (pa q qf).1 pg
    intro u v e pu qv vp
    constructor
    · apply gg v qv
      intro uv
      have nu : P.coeff u≠1 := fun t =>
        no_double pn qn digits e (fun h => vp (congrArg Prod.snd h).symm)
          (pa q qf).1 (qb p pg).1 t uv
      have h := ff u pu nu
      have eq : v=q := by omega
      exact no_double (i:=q) (j:=0) (u:=0) (v:=v) pn qn digits (by omega)
        (fun t => (pa q qf).2 (by rw [show q=0 from congrArg Prod.fst t,p0]))
        (pa q qf).1 qz p0 uv
    · intro vr
      have nu : P.coeff u≠1 := fun t =>
        no_double (i:=P.natDegree) (j:=p) (u:=u) (v:=Q.natDegree) pn qn digits (by omega)
          (fun l => (qb p pg).2 (by rw [show p=Q.natDegree from congrArg Prod.snd l,qe]))
          pp (qb p pg).1 t qe
      have h := ff u pu nu
      omega
  · rw [erase_right_comm]
    apply rest g q0 pn qn digits (pa p pf).1 rg
    intro u v e pu qv vr
    constructor
    · apply gg v qv
      intro uv
      have nu : P.coeff u≠1 := fun t =>
        no_double pn qn digits e (fun h => vr (congrArg Prod.snd h).symm)
          (pa p pf).1 (qb r rg).1 t uv
      have h := ff u pu nu
      exact no_double (i:=p) (j:=Q.natDegree) (u:=P.natDegree) (v:=v) pn qn digits (by omega)
        (fun t => (pa p pf).2 (by rw [show p=P.natDegree from congrArg Prod.fst t,pd]))
        (pa p pf).1 ee pd uv
    · intro vp
      have nu : P.coeff u≠1 := fun t =>
        no_double (i:=0) (j:=r) (u:=u) (v:=0) pn qn digits (by omega)
          (fun l => (qb r rg).2 (by rw [show r=0 from congrArg Prod.snd l,q0]))
          pz (qb r rg).1 t q0
      have h := ff u pu nu
      omega

end FractionMass

namespace FractionMass
open Finset Polynomial

theorem arithmetic {a b t : ℝ} (ap : 0 < a) (al : a < 1) (bp : 0 < b) (bl : b < 1)
    (l : 1-b*(1-a) ≤ t-(1-a)-(1-b)) (r : 1-a*(1-b) ≤ t-(1-a)-(1-b)) :
    1 < t ∧ 11+((a+b)-1)^2 ≤ 4*((a+b)+t) := by
  have u := sub_pos.mpr al
  have v := sub_pos.mpr bl
  constructor
  · linarith only [l,v,mul_pos u v]
  rcases le_total a b with h|h
  · have w : 0 ≤ 2+a-b := by linarith only [ap,bl]
    linarith only [r,mul_nonneg (sub_nonneg.mpr h) w]
  · have w : 0 ≤ 2+b-a := by linarith only [bp,al]
    linarith only [l,mul_nonneg (sub_nonneg.mpr h) w]

/-- For at most two fractional entries there is no smallness hypothesis.
The first and last fractional entries of the cofactor are complementary to
the corresponding entries of the factor. After deleting those ends the
remaining sum is bounded from below in both directions. -/
theorem few {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (ne : F.Nonempty) (size : F.card ≤ 2) :
    let s := ∑ i ∈ F, P.coeff i
    let t := ∑ i ∈ G, Q.coeff i
    1 < t ∧ (F.card=2 → 11+(s-1)^2 ≤ 4*(s+t)) := by
  obtain ⟨p,pf,pg,pe,lo⟩ := first f g p0 q0 pn qn digits ne
  obtain ⟨q,qf,r,rg,qe,hi,high,off⟩ := lastOffset f g hp hq pn qn digits ne
  have rev : ∀ n, (Q*P).coeff n=0 ∨ (Q*P).coeff n=1 := by rwa [mul_comm]
  obtain ⟨k,kg,kf,_,low⟩ := first g f q0 p0 qn pn rev ⟨_,pg⟩
  have kp : k=p := le_antisymm (low p pg) (lo k kf)
  subst k
  have short : F={p,q} := by
    apply Subset.antisymm
    · intro u hu
      rw [mem_insert,mem_singleton]
      by_cases same : p=q
      · left
        exact le_antisymm ((hi u hu).trans_eq same.symm) (lo u hu)
      have h : {p,q} ⊆ F := by simp [insert_subset_iff,pf,qf]
      have eq := eq_of_subset_of_card_le h (by simpa [same] using size)
      rw [← eq] at hu
      exact mem_insert.mp hu |>.imp_right mem_singleton.mp
    · simp [insert_subset_iff,pf,qf]
  have ca (i : ℕ) (h : i ∈ F) : 0 < P.coeff i ∧ P.coeff i < 1 := by
    rw [f,mem_filter,Polynomial.mem_support_iff] at h
    exact ⟨(pn i).lt_of_ne h.1.symm,(atMost q0 qn pn rev i).lt_of_ne h.2⟩
  obtain ⟨ap,al⟩ := ca p pf
  obtain ⟨bp,bl⟩ := ca q qf
  obtain ⟨l,w⟩ := cross hp hq p0 q0 pn qn digits f g short pg rg off
  have rp : r≠p := by
    intro h
    have empty : (G.erase p).erase r=∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i m
      have h' := mem_erase.mp (mem_erase.mp m).2
      exact h'.1 (le_antisymm ((high i h'.2).trans_eq h) (low i h'.2))
    rw [empty,sum_empty] at l
    linarith only [l,pe,bl,mul_pos bp ap,congrArg (P.coeff q * ·) pe]
  have pval : Q.coeff p=1-P.coeff p := by linarith only [pe]
  have rval : Q.coeff r=1-P.coeff q := by linarith only [qe]
  rw [sum_erase_eq_sub (mem_erase.mpr ⟨rp,rg⟩),sum_erase_eq_sub pg,pval,rval] at l w
  have h := arithmetic ap al bp bl l w
  refine ⟨h.1,fun count => ?_⟩
  have diff : p≠q := by
    intro e
    simp [short,e] at count
  rw [short,sum_pair diff]
  exact h.2

end FractionMass

namespace FractionMass
open Finset Polynomial

theorem swap_right (a b : ℕ → ℝ) (F G S : Finset ℕ) :
    (∑ i ∈ F, ∑ j ∈ G, a i*b j*∑ u ∈ S, ∑ v ∈ G, if i+j=u+v then a u*b v else 0) =
    (∑ i ∈ F, ∑ j ∈ G, a i*b j*∑ u ∈ S, ∑ v ∈ G, if i+v=u+j then a u*b v else 0) := by
  simp only [mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun j _ => ?_))
  split <;> ring

theorem swap_left (a b : ℕ → ℝ) (F G T : Finset ℕ) :
    (∑ i ∈ F, ∑ j ∈ G, a i*b j*∑ u ∈ F, ∑ v ∈ T, if i+j=u+v then a u*b v else 0) =
    (∑ i ∈ F, ∑ j ∈ G, a i*b j*∑ u ∈ F, ∑ v ∈ T, if i+v=u+j then a u*b v else 0) := by
  simp only [mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun i _ => sum_congr rfl (fun v _ => ?_)))
  by_cases e : i+j=u+v
  · rw [if_pos e,if_pos e.symm];ring
  · rw [if_neg e,if_neg (Ne.symm e)];ring

theorem diagonal (P Q : ℝ[X]) (n : ℕ) :
    (∑ u ∈ P.support, ∑ v ∈ Q.support, if n=u+v then P.coeff u*Q.coeff v else 0)
       = (P*Q).coeff n := by
  rw [sum_at]
  refine sum_congr rfl (fun u _ => ?_)
  by_cases un : u ≤ n
  · have h (v : ℕ) : (n=u+v) ↔ (n-u=v) := by omega
    simp only [h,if_pos un]
    rw [sum_ite_eq]
    split
    · rfl
    · rename_i z
      rw [Polynomial.mem_support_iff,not_not] at z
      rw [z,mul_zero]
  rw [if_neg un,mul_zero]
  exact sum_eq_zero (fun v _ => if_neg (by omega))

end FractionMass

namespace FractionMass
open Polynomial Finset

theorem cover {S T F G : Finset ℕ} (f : F ⊆ S) (g : G ⊆ T)
    (w : ℕ → ℕ → ℝ)
    (zero : ∀ u ∈ S, u ∉ F → ∀ v ∈ T, v ∉ G → w u v=0) :
    (∑ u ∈ S, ∑ v ∈ G, w u v) + (∑ u ∈ F, ∑ v ∈ T, w u v) -
    (∑ u ∈ F, ∑ v ∈ G, w u v) = ∑ u ∈ S, ∑ v ∈ T, w u v := by
  have t : (∑ u ∈ F, ∑ v ∈ T, w u v)-(∑ u ∈ F, ∑ v ∈ G, w u v) =
      (∑ u ∈ S, ∑ v ∈ T, w u v)-(∑ u ∈ S, ∑ v ∈ G, w u v) := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_subset f
    intro u hu uf
    exact sub_eq_zero.mpr (sum_subset g (zero u hu uf)).symm
  linarith only [t]

theorem below {S G : Finset ℕ} {a b : ℕ → ℝ}
    (cap : ∀ i, a i ≤ 1) (nn : ∀ j, 0 ≤ b j)
    {i j : ℕ} (is : i ∈ S) (jg : j ∈ G) (al : a i < 1) (bp : 0 < b j) :
    (∑ u ∈ S, ∑ v ∈ G, if i+v=u+j then a u*b v else 0) < ∑ v ∈ G, b v := by
  rw [sum_comm]
  apply sum_lt_sum
  · intro v _
    by_cases p : ∃ u ∈ S, i+v=u+j
    · obtain ⟨k,hk,h⟩ := p
      rw [sum_eq_single_of_mem k hk (fun u _ ne => if_neg (by omega)),if_pos h]
      exact mul_le_of_le_one_left (nn _) (cap k)
    · rw [sum_eq_zero (fun u hu => if_neg (fun e => p ⟨u,hu,e⟩))]
      exact nn v
  · refine ⟨j,jg,?_⟩
    rw [sum_eq_single_of_mem i is (fun u _ ne => if_neg (by omega)),if_pos rfl]
    exact mul_lt_of_lt_one_left bp al

theorem disjoint_sides {P Q : ℝ[X]} {F G : Finset ℕ}
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (i j : ℕ) :
    (∀ u ∈ P.support, u ∉ F → ∀ v ∈ G, i+v≠u+j) ∨
    (∀ v ∈ Q.support, v ∉ G → ∀ u ∈ F, i+v≠u+j) := by
  by_contra! h
  obtain ⟨⟨u,hu,uf,k,kg,e⟩,v,hv,vg,l,lf,z⟩ := h
  rw [f] at uf lf
  rw [g] at vg kg
  have pu : P.coeff u=1 := by
    by_contra n
    exact uf (mem_filter.mpr ⟨hu,n⟩)
  have qv : Q.coeff v=1 := by
    by_contra n
    exact vg (mem_filter.mpr ⟨hv,n⟩)
  have lp := (pn l).lt_of_ne (Polynomial.mem_support_iff.mp (mem_filter.mp lf).1).symm
  have kp := (qn k).lt_of_ne (Polynomial.mem_support_iff.mp (mem_filter.mp kg).1).symm
  exact no_double pn qn digits (by omega : u+v=l+k)
    (fun t => (mem_filter.mp lf).2 (by rw [show l=u from congrArg Prod.fst t,pu])) lp kp pu qv

end FractionMass

namespace FractionMass
open Finset Polynomial

/-- If fractional coefficients occur then their sum exceeds one
in at least one factor. No condition on the positions of the units. -/
theorem energy {P Q : ℝ[X]} (p0 : P.coeff 0=1) (q0 : Q.coeff 0=1)
    (pn : ∀ i, 0 ≤ P.coeff i) (qn : ∀ j, 0 ≤ Q.coeff j)
    (digits : ∀ n, (P*Q).coeff n=0 ∨ (P*Q).coeff n=1)
    {F G : Finset ℕ}
    (f : F = P.support.filter (fun i => P.coeff i ≠ 1))
    (g : G = Q.support.filter (fun i => Q.coeff i ≠ 1))
    (ne : F.Nonempty) (small : (∑ i ∈ F, P.coeff i) ≤ 1) :
    1 < ∑ j ∈ G, Q.coeff j := by
  by_contra! tiny
  let S := P.support
  let T := Q.support
  let a := P.coeff
  let b := Q.coeff
  have fs : F ⊆ S := by rw [f];exact filter_subset _ _
  have gt : G ⊆ T := by rw [g];exact filter_subset _ _
  have rev : ∀ n, (Q*P).coeff n=0 ∨ (Q*P).coeff n=1 := by rwa [mul_comm]
  have ap (i : ℕ) (h : i ∈ F) : 0 < a i ∧ a i < 1 := by
    rw [f,mem_filter,Polynomial.mem_support_iff] at h
    exact ⟨(pn i).lt_of_ne h.1.symm,(atMost q0 qn pn rev i).lt_of_ne h.2⟩
  have bp (j : ℕ) (h : j ∈ G) : 0 < b j ∧ b j < 1 := by
    rw [g,mem_filter,Polynomial.mem_support_iff] at h
    exact ⟨(qn j).lt_of_ne h.1.symm,(atMost p0 pn qn digits j).lt_of_ne h.2⟩
  let C := fun (U V : Finset ℕ) (i j : ℕ) =>
    ∑ u ∈ U, ∑ v ∈ V, if i+j=u+v then a u*b v else 0
  let D := fun (U V : Finset ℕ) (i j : ℕ) =>
    ∑ u ∈ U, ∑ v ∈ V, if i+v=u+j then a u*b v else 0
  have row (i : ℕ) (hi : i ∈ F) (j : ℕ) (hj : j ∈ G) :
      C S G i j + C F T i j - C F G i j = 1 := by
    have pi := (ap i hi).1
    have qj := (bp j hj).1
    have block : ∀ u ∈ S, u ∉ F → ∀ v ∈ T, v ∉ G →
        (if i+j=u+v then a u*b v else 0)=0 := by
      intro u hu nf v hv ng
      refine if_neg ?_
      intro e
      have pu : P.coeff u=1 := by
        by_contra n
        apply nf
        rw [f]
        exact mem_filter.mpr ⟨hu,n⟩
      have qv : Q.coeff v=1 := by
        by_contra n
        apply ng
        rw [g]
        exact mem_filter.mpr ⟨hv,n⟩
      exact no_double pn qn digits e.symm
        (fun r => nf ((show i=u from congrArg Prod.fst r) ▸ hi)) pi qj pu qv
    exact (cover fs gt _ block).trans ((diagonal P Q _).trans ((digits _).resolve_left
      ((mul_pos pi qj).trans_le (term pn qn i j)).ne'))
  have diff (i : ℕ) (hi : i ∈ F) (j : ℕ) (hj : j ∈ G) :
      D S G i j + D F T i j - D F G i j < 1 := by
    rcases disjoint_sides pn qn digits f g i j with h|h
    · have eq : D F G i j = D S G i j := by
        exact sum_subset fs (fun u hu uf => sum_eq_zero (fun v hv => if_neg (h u hu uf v hv)))
      have w : D F T i j < ∑ u ∈ F, a u := by
        have l := below (atMost p0 pn qn digits) pn (gt hj) hi (bp j hj).2 (ap i hi).1
        unfold D
        rw [sum_comm]
        exact lt_of_eq_of_lt (sum_congr rfl (fun v _ => sum_congr rfl (fun u _ => by
          by_cases e : i+v=u+j
          · rw [if_pos e,if_pos (by omega)];exact mul_comm _ _
          · rw [if_neg e,if_neg (by omega)]))) l
      have t : (∑ u ∈ F, a u) ≤ 1 := small
      linarith only [eq,w,t]
    · have eq : D F G i j = D F T i j := by
        exact sum_congr rfl (fun u hu => sum_subset gt (fun v hv vg => if_neg (h v hv vg u hu)))
      have w : D S G i j < ∑ v ∈ G, b v :=
        below (atMost q0 qn pn rev) qn (fs hi) hj (ap i hi).2 (bp j hj).1
      have t : (∑ v ∈ G, b v) ≤ 1 := tiny
      linarith only [eq,w,t]
  obtain ⟨p,_,pg,_⟩ := first f g p0 q0 pn qn digits ne
  have lt : (∑ i ∈ F, ∑ j ∈ G, a i*b j*(D S G i j + D F T i j - D F G i j)) <
      ∑ i ∈ F, ∑ j ∈ G, a i*b j*(C S G i j + C F T i j - C F G i j) := by
    refine sum_lt_sum_of_nonempty ne (fun i hi =>
      sum_lt_sum_of_nonempty ⟨p,pg⟩ (fun j hj => ?_))
    rw [row i hi j hj]
    exact mul_lt_mul_of_pos_left (diff i hi j hj) (mul_pos (ap i hi).1 (bp j hj).1)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at lt
  unfold C D at lt
  rw [swap_right a b F G S,swap_left a b F G T,swap_right a b F G F] at lt
  exact lt_irrefl _ lt

end FractionMass

namespace FractionMass
open Polynomial Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L1018-L1034 (via LTS Wiki)
theorem above {P Q : ℝ[X]} (ip : ∀ i, IsIntegral ℤ (P.coeff i))
    (iq : ∀ j, IsIntegral ℤ (Q.coeff j)) (F G : Finset ℕ) :
    let s := ∑ i ∈ F, P.coeff i
    let t := ∑ j ∈ G, Q.coeff j
    11+(s-1)^2 ≤ 4*(s+t) → 11 < 4*(s+t) := by
  intro s t h
  by_contra! le
  have p : IsIntegral ℤ s := IsIntegral.sum _ (fun i _ => ip i)
  have q : IsIntegral ℤ t := IsIntegral.sum _ (fun j _ => iq j)
  let emb : ℚ →ₐ[ℤ] ℝ := IsScalarTower.toAlgHom ℤ ℚ ℝ
  have z : IsIntegral ℤ (emb (11/4)) := by
    change IsIntegral ℤ ((↑(11/4 : ℚ)) : ℝ)
    rw [show ((↑(11/4 : ℚ)) : ℝ)=s+t by push_cast;linarith only [h,le,sq_nonneg (s-1)]]
    exact p.add q
  have y := (isIntegral_algHom_iff emb (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp z
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp y
  change (i:ℚ)=11/4 at hi
  have l : (2:ℚ) < i := by rw [hi];norm_num
  have u : (i:ℚ) < 3 := by rw [hi];norm_num
  have lo : 2 < i := by exact_mod_cast l
  have up : i < 3 := by exact_mod_cast u
  omega

end FractionMass

namespace FractionMass
open Polynomial Finset

/-- Restrictions on nonnegative factors with binary product. -/
theorem mass {A B : ℝ[X]} (ha : A.Monic) (hb : B.Monic)
    (a0 : A.coeff 0=1) (b0 : B.coeff 0=1) (an : ∀ i, 0 ≤ A.coeff i)
    (bn : ∀ j, 0 ≤ B.coeff j)
    (digits : ∀ n, (A*B).coeff n=0 ∨ (A*B).coeff n=1) :
      (let F := A.support.filter (fun i => A.coeff i ≠ 1)
       let G := B.support.filter (fun i => B.coeff i ≠ 1)
       let s := ∑ i ∈ F, A.coeff i
       let t := ∑ j ∈ G, B.coeff j
       F.Nonempty →
       (F.card ≤ 2 → 1 < t ∧ (F.card=2 → 11+(s-1)^2 ≤ 4*(s+t) ∧ 11 < 4*(s+t))) ∧
       (s ≤ 1 → 1 < t ∧
       (∀ m : ℕ, (∀ i, A.coeff i=1 → (i:ZMod m)=0) →
        let R := G.image (fun j : ℕ => (j:ZMod m))
        (0:ZMod m) ∈ R ∧ m ∣ R.card * A.support.gcd id ∧
        ∀ p ∈ F, (p:ZMod m) ∈ R ∧ R.image (fun x : ZMod m => x+p)=R ∧
          (R.card:ℝ)*(1-s+A.coeff p) < (1+A.coeff p)*t) ∧
       ((∀ i, A.coeff i=1 → i=0 ∨ i=A.natDegree) →
        let R := G.image (fun j : ℕ => (j:ZMod A.natDegree))
        2*A.natDegree < B.natDegree ∧ F.card+1 ≤ R.card ∧
        (R.card:ℝ) < ((F.card:ℝ)+1)*t))) := by
  intro F G s t ne
  constructor
  · intro size
    have res := few ha hb a0 b0 an bn digits (F:=F) (G:=G) rfl rfl ne size
    refine ⟨res.1,fun two => ⟨res.2 two,?_⟩⟩
    exact above (P:=A) (Q:=B) (ProgressionUnits.coeff_integral ha hb digits)
      (ProgressionUnits.coeff_integral hb ha (by rwa [mul_comm])) F G (res.2 two)
  intro sm
  refine ⟨energy a0 b0 an bn digits (F:=F) (G:=G) rfl rfl ne sm,?_⟩
  have h := restrictions ha hb a0 b0 an bn digits (F:=F) (G:=G) rfl rfl ne sm
  constructor
  · intro m lattice R
    obtain ⟨zero,bound⟩ := h m lattice
    exact ⟨zero,divides (F:=F) (R:=R) rfl lattice (fun p hp => (bound p hp).2.1),bound⟩
  intro ends R
  have lattice : ∀ i, A.coeff i=1 → (i:ZMod A.natDegree)=0 := by
    intro i e
    rcases ends i e with rfl|rfl
    · exact Nat.cast_zero
    · exact ZMod.natCast_self _
  exact ⟨long (G:=G) rfl ha hb a0 b0 an bn digits (h _ lattice).1,
    by
      obtain ⟨card,bound,_⟩ := endpoints ha hb a0 b0 an bn digits (F:=F) (G:=G) rfl rfl ne sm ends
      exact ⟨card,bound⟩⟩

end FractionMass

private theorem at_gap {r m p : ℕ} (pos : 0 < p) (gap : p < m) (t : ℝ) :
    ((∑ j ∈ range r, (X:ℝ[X])^(j*m)) + C t*X^p).coeff p = t := by
  rw [coeff_add,finsetSum_coeff, sum_eq_zero]
  · simp
  intro j _
  have ne : j*m ≠ p := by
    rcases j with _|j
    · simp [pos.ne]
    · rw [Nat.succ_mul];omega
  simp [coeff_X_pow,ne.symm]

private theorem equation (Q : ℝ[X]) (r m p : ℕ) (t : ℝ) (n : ℤ)
    (binary : IsZeroOne (((∑ j ∈ range r, X^(j*m)) + C t * X^p) * Q)) :
    let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff i.toNat
    let z := (∑ j ∈ range r, b (n - (j:ℤ)*m)) + t * b (n-p)
    z = 0 ∨ z = 1 := by
  let b : ℤ → ℝ := fun i => if i < 0 then 0 else Q.coeff i.toNat
  change (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p) = 0 ∨
    (∑ j ∈ range r, b (n-(j:ℤ)*m)) + t*b (n-p) = 1
  by_cases neg : n < 0
  · left
    have z (i : ℕ) : b (n-(i:ℤ)) = 0 := if_pos (by omega)
    simp only [← Nat.cast_mul,z,sum_const_zero,mul_zero,add_zero]
  have formula (i : ℕ) : (X^i*Q).coeff n.toNat = b (n-(i:ℤ)) := by
    rw [coeff_X_pow_mul']
    unfold b
    split_ifs <;> first | rfl | omega | congr 1;omega
  have e := bit binary n.toNat
  rw [add_mul, Finset.sum_mul, mul_assoc, coeff_add, finsetSum_coeff,coeff_C_mul] at e
  simpa only [formula,Nat.cast_mul] using e

private theorem separate (h : H1) {P Q : ℝ[X]} (hp : P.Monic) (hq : Q.Monic)
    (init : Q.coeff 0 = 1) (nn : ∀ n, 0 ≤ Q.coeff n) (binary : IsZeroOne (P*Q))
    (r m p : ℕ) (hr : 3 ≤ r) (pp : 0 < p) (gap : p < m) (t : ℝ)
    (lo : 0 < t) (hi : t < 1) : P ≠ (∑ j ∈ range r, X^(j*m)) + C t * X^p := by
  intro shape
  subst P
  have z := integral hp hq binary p
  rw [at_gap pp gap] at z
  have irr := irr_of_integral lo hi z
  let b : ℤ → ℝ := fun n => if n < 0 then 0 else Q.coeff n.toNat
  let row : (ℤ → ℝ) → ℝ → ℤ → ℝ := fun f x n =>
    (∑ j ∈ range r, f (n - (j:ℤ)*m)) + x*f (n-p)
  have nonneg : ∀ n, 0 ≤ b n := by
    intro n;unfold b;split
    · exact le_rfl
    · exact nn _
  have neg : ∀ n, n < 0 → b n = 0 := fun n i => if_pos i
  have start : b 0 = 1 := by simp [b,init]
  have finite : ∃ M : ℤ, ∀ n, M < n → b n = 0 := by
    refine ⟨Q.natDegree, ?_⟩
    intro i hi'
    have h0 : ¬ i < 0 := by omega
    simp only [b,h0,if_false]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have bits : ∀ n, row b t n = 0 ∨ row b t n = 1 :=
    fun n => equation Q r m p t n binary
  have d :
      (∀ (f : ℤ → ℝ) (x : ℝ) (n : ℤ), row f x n =
        (∑ j ∈ range r, f (n - (j:ℤ)*m)) + x * f (n-p)) ∧
      2 ≤ r ∧ (0:ℤ) < p ∧ (p:ℤ) < m ∧ 0 < t ∧ t < 1 ∧ (∀ n, 0 ≤ b n) ∧
      (∀ n, n < 0 → b n = 0) ∧ b 0 = 1 ∧ (∀ n, row b t n = 0 ∨ row b t n = 1) :=
    ⟨fun _ _ _ => rfl,by omega,by omega,by omega,lo,hi,nonneg,neg,start,bits⟩
  have strict : (r:ℝ)*t < 1 := by
    refine (Spaced.bound d).lt_of_ne (fun e => ?_)
    apply irr.ne_rat (1/(r:ℚ))
    push_cast
    rw [eq_div_iff (by exact_mod_cast (by omega : r ≠ 0) : (r:ℝ) ≠ 0)]
    rwa [mul_comm]
  have high : ∀ T N : ℤ, t^2-T*t+N ≠ 0 := by
    intro T N quad
    exact Spaced.no_quad d (s:=(T:ℝ)-t) (T:=T) (N:=N) (by ring) (by linarith only [quad]) irr finite
  have frac (k j : ℕ) (hk : 0 < k) (e : k*p=j*m) : r ≤ j :=
    Spaced.fraction_large d k j hk (by exact_mod_cast e)
  have short : r ≤ 19 := by
    by_contra! big
    exact StripEstimate.no_long_strip d (by omega) z finite
  have four (three : r = 3) :
      ¬ (∀ j : ℕ, j ≤ 11 → b ((j:ℤ)*p-m)=0 ∧ b ((j:ℤ)*p-2*m)=0) ∧ 3*m ≤ 10*p := by
    subst r
    have res := ThreeUnits.first_gap d z (by simpa using strict) finite
    exact ⟨res.1, by exact_mod_cast res.2⟩
  have inv : IsIntegral ℤ t⁻¹ :=
    ProgressionUnits.reciprocal (m:=m) (r:=r) (p:=p) (by omega) (by omega)
      lo rfl hp hq init nn (bit binary)
  exact h r m p hr short pp gap (fun e => (four e).2) frac t lo strict z inv irr high b nonneg neg start finite
    (fun e => (four e).1) (Spaced.diag d) (Spaced.subdiag d) bits

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R2.H2 := by
  intro h1 h2 P Q hp hq p0 q0 pn qn ps qs binary
  refine h2 P Q hp hq p0 q0 pn qn ps qs ?_ binary
  intro A B order
  obtain ⟨ha,hb,a0,b0,an,bn,digits⟩ :
      A.Monic ∧ B.Monic ∧ A.coeff 0=1 ∧ B.coeff 0=1 ∧
      (∀ n, 0 ≤ A.coeff n) ∧ (∀ n, 0 ≤ B.coeff n) ∧ IsZeroOne (A*B) := by
    rcases order with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      exact ⟨hp,hq,p0,q0,pn,qn,binary⟩
    · rw [a,b]
      exact ⟨hq,hp,q0,p0,qn,pn,by rwa [mul_comm]⟩
  refine ⟨separate h1 ha hb b0 bn digits,
    fun _ _ p hr hm _ lo hi eq => DeepStrip.no_long_progression (p:=p) hr hm lo hi B
      hb.ne_zero bn (by rw [← eq];exact bit digits),
    ?_,
    fun _ _ hr hm _ ne nn eq => ProgressionUnits.unit_ideal hm hr eq ne nn ha hb b0 bn (bit digits),
    FractionMass.mass ha hb a0 b0 an bn (bit digits),
    fun _ _ f U hu σ _ pm pp pd _ x => WeightedDigits.all_embeddings ha a0 b0 an bn
      (bit digits) f U hu σ pm pp pd x⟩
  intro m g p mp gp pp pd ne t lo hi eq
  obtain ⟨_,F,G,q,qp,qm,hf,hg,g0,gn,prod,shape⟩ :=
    ThreeMarks.classified mp gp pp pd ne lo hi A B eq ha hb a0 b0 bn (bit digits)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Mathoverflow339137.mathoverflow_339137.R2.lean#L804-L808 (via LTS Wiki)
  have ok : IsZeroOne (F*G) := by
    intro value member
    obtain ⟨n,inSupport,rfl⟩ := Polynomial.mem_coeffs_iff.mp member
    exact Finset.mem_singleton.mpr ((prod n).resolve_left (mem_support_iff.mp inSupport))
  exact separate h1 hf hg g0 gn ok 3 m q (by decide) qp qm t lo hi shape

end OMA.R_Mathoverflow339137_mathoverflow_339137_R2_H2_R2
