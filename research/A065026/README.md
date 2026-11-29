# Barker’s conjectures for the greedy sum-or-product sequence A065026

Jonathan Ayres defined the sequence in 2001. Begin with 1 and then take the least positive integer that is neither a sum nor a product of a nonempty subset of earlier entries. Colin Barker proposed its recurrence and generating function in 2019. Bill McEachen tabulated its first 42 terms. The reviewed Lean statement by @cblly defines both operations on actual subsets. [OEIS A065026](https://oeis.org/A065026) · [McEachen’s table](https://oeis.org/A065026/b065026.txt).

## Results

* The proposed sequence satisfies every subset-sum condition of the original greedy rule. All smaller positive integers have witnesses, using arbitrary subset sums or products with at most three distinct entries. For the original sequence the remaining issue is whether a proposed next term can itself be a product of earlier terms.
* From index 17 onward, no proposed term is a product of two, three, four or five nonunit terms of the proposed sequence. This holds for all indices of the factors and allows repetition. Consequently the greedy rule with arbitrary subset sums and products of at most three, four or five earlier entries has exactly Barker’s recurrence and generating function, from the originally specified indices.
* For each integer d at least two, only finitely many proposed terms can be products of d nonunit terms, even with repetition. The conclusion holds uniformly over any bounded set of factor counts. In particular an infinite sequence of such product coincidences would require the numbers of nonunit factors to tend to infinity. The explicit bounds below quantify this growth.

The unrestricted OEIS conjecture remains open. The recurrence used to generate proposed terms is independent of the original greedy sequence throughout the argument.

## The missing subset sums

After the first sixteen terms let S be the prefix sum and let u,v be the two greatest missing sums below S/2. Initially S=15208, u=3752, v=1256. The complete set of missing sums in [0,S] is H together with its reflection S−H, with H initially equal to {8,50,134,452,536,1256,3752}. Put x=S−v and y=x+u. Adjoin x and y, replace (S,u,v) by (S+x+y,S−u,u), and add S−u to H.

For a new entry b the achievable sums are the old sums and their translates by b. Inside their overlap a hole requires two old lower holes to add up to the overlap width. The three largest scales are strictly separated. At the two insertions the widths are v and S−u respectively, and the bounds recorded in the invariant exclude either equality. Outside the overlap the old holes and their reflections give the asserted formula. The new lower hole S−u equals twice the preceding second member of a pair (initially 2·5728). Each of the seven initial holes also has a product witness of cardinality at most three. For instance 536=2·4·67. This proves every coverage claim used by the greedy rule.

Writing b(n) for the resulting strictly increasing sequence, each parity satisfies the cubic recurrence with characteristic polynomial p(T)=T³−2T²−4T+2. Interlacing the two parities gives b(n)=2b(n−2)+4b(n−4)−2b(n−6) for n>17. Multiplying the generating series by the displayed denominator in Barker’s formula leaves the claimed numerator, as a formal power series over the integers. An earlier PR by @kernl split the two formulas and was withdrawn before merge. [PR 40543](https://github.com/lefttosolve2/open-math-agents/pull/40543).

The one-file reduction in the parent commit proves both reviewed statements from the two remaining product exclusions. [Signed reduction](https://github.com/wtho704/open-math-agents/commit/fda52225f371c1dd65c34bf0e7761a63c17498b2).

## Excluding two and three factors everywhere

Classify each factor as one of the fifteen fixed entries b(2),…,b(16), or as b(17+2k) or b(18+2k). For each resulting product, find consecutive proposed terms at positions D+2Σk and D+1+2Σk that bound it strictly. Products of fixed entries below b(17) need only the trivial bound. In each coordinate a difference between the product and either endpoint satisfies the cubic recurrence. If f(0)>0, f(1)−f(0)>0 and f(2)−f(1)>0, the next cubic step preserves positivity and strict growth. Apply this argument successively in each coordinate. The finite comparison can therefore use the three functionals f(0), f(1)−f(0), f(2)−f(1) in each coordinate. All checks are exact integer computations inside the Lean kernel. Theorems no_two_or_three, greedy_three, predicted_recurrence and predicted_gf give the exclusion and its greedy consequences.

## Finiteness at each fixed factor count

The roots of p are L in (3,3.1), M in (−1.6,−1.5) and N in (0.4,0.45). Put D(T)=53932T²+57968T−35792, A=D(L)/47 and U(T)=T²−3T+1. For the two streams b(17+2k) and b(18+2k), division by Lᵏ gives limits A and A·U(L). The exact three-root formula follows by checking the first three values and the cubic recurrence. In the second stream the numerator at a root is 68036T²+73624T−43864, which equals D(T)U(T) modulo p.

Suppose there are arbitrarily large coincidences of fixed arity d. Along an ultrafilter extending the cofinite filter, each factor index is constant or goes to infinity in a fixed parity class. Write B for the product of the fixed factors, r for the number of growing factors, j for the number of growing factors in the second stream and e for the output parity. The output grows, so r≥1. After division by the respective powers of L, a ratio of integral powers of L has a finite positive limit. Its logarithm to base L is an integer because the embedded integers are closed. For some nonnegative m,n this gives

`B Aʳ U(L)ʲ Lᵐ = A U(L)ᵉ Lⁿ.`

If r≥2, cancel A and clear 47ʳ⁻¹. The resulting integer polynomial identity holds at L. The cubic is Eisenstein at 2 and monic, so it divides the polynomial over the integers. Reduce at T=−1 in the field of three elements. Both p(−1) and D(−1) vanish there, whereas U(−1), 47 and −1 are units. The two sides have different residues.

If r=1, at least one factor is fixed, hence B≥2. Transfer the identity after cancelling A to the real root N. Since U(N)<0 and N>0, the two parities must agree. Cancellation now gives B·Lᵐ=Lⁿ and B·Nᵐ=Nⁿ. The first equality forces n>m and the second is impossible because 0<N<1. These arguments prove fixed_arity_finite and bounded_arities_finite.

## An effective index bound

Suppose b(n) is a product of d nonunit proposed terms, d≥2. Repeated indices are permitted. Then

`n ≤ 18 + 2(48d + 32)130ᵈ ≤ 2^(9d + 7).`

The proof gives a finite search range for any fixed d. The constants are conservative. In addition, no product of four nonunit terms occurs anywhere in the proposed tail, from index 17 on. The sorted finite comparisons have the same exact positivity proof as the two- and three-factor comparisons. Whenever a single interval cannot enclose a whole pair of streams, each affected variable is split into its four initial values and its remaining tail. The theorem first_discrepancy also proves that if the original greedy sequence first leaves the prediction at n, the original term is strictly larger and the predicted term is a subset product of earlier entries.

Here is the effective argument. Put v(e,k)=b(17+2k+e), with e equal to 0 or 1, and write Aₑ(z) for its Binet coefficient at a root z. At z=L the coefficients are between 10000 and 50000. Each coefficient at M,N has absolute value at most 2000. It follows that 1≤v(e,k)/Lᵏ≤65536 and that its discrepancy from Aₑ(L) is at most 4000(2/3)ᵏ.

At an alleged coincidence combine the fixed factors into a positive integer B≤2^ℓ. Let r be the number of still-varying factors, with levels kᵢ, and let t be the output level. Set H=ℓ+32(d+1), m=max(Σkᵢ−t,0), n′=max(t−Σkᵢ,0). The normalized bounds imply m≤16 and n′≤ℓ+16r. Consider the integer polynomial

`Q(z)=47^(r+1) [B·∏ Aₑᵢ(z)·zᵐ − Aₒ(z)·zⁿ′].`

Each coefficient function is an explicit integer quadratic divided by 47, so the prefactor clears all denominators. If r≥2, or if r=1 and B≥2, the preceding algebraic argument gives Q(L)≠0. The resultant of p and Q is the nonzero integer Q(L)Q(M)Q(N). At each of M,N, direct coefficient estimates bound |Q| by 2^(5H).

If every kᵢ≥64H then t≥60H. After multiplication by 2^(30H), each normalized error is at most 65536. A telescoping product bound gives |Q(L)|·2^(30H)≤2^(6H). The resultant lower bound would therefore give 2^(30H)≤2^(16H), an impossibility. At least one remaining level is <64H. Absorb that factor into B. Its size is at most 2^(16+2kᵢ), so the next H is at most 130 times the previous one. Initially the fixed terms have indices below 17 and their product is at most 2^(16d). Absorbing at most d factors gives the displayed cutoff. The argument is formalized in BarkerNorm, BarkerMetric, BarkerProducts, BarkerShift, BarkerSeparation, BarkerDescent and BarkerEffective.

An independent enumeration selecting the actual greedy terms reached n=10000 and matched Barker’s recurrence at every index where it is asserted. The last integer has 2447 decimal digits. The file checkpoints.csv gives the bit length, number of missing subset sums, and SHA-256 of the ASCII decimal expansion at every thousandth term.

## What happens when products have at most d factors

The bound on the number of factors applies only to products. Subset sums always allow every earlier entry. Starting with 1 gives the following complete classification through d=5.

| Maximum number of factors | Sequence and least starting index of the displayed recurrence |
| --- | --- |
| 0 or 1 | The successive powers of two. The subset sums of the first k entries are exactly the integers from 0 through 2ᵏ−1. |
| 2 | The first ten entries agree with A065026. The next six entries are 536, 670, 1658, 2110, 5108 and 6448. Barker’s sixth-order recurrence holds for every n≥12. At n=11 its right side is 554 and the term is 536. |
| 3, 4 or 5 | All three rules produce the same sequence b. Barker’s recurrence holds for n≥18 and his generating function holds exactly. At index 17, b(17)=13952 while the recurrence would give 13148. The factors may occur at arbitrary indices and may repeat in the stronger exclusion theorem. The greedy definition itself uses distinct earlier entries. |

In the two-factor case, the first ten entries sum to 586, and the missing subset sums below the midpoint are 8, 50 and 134. These have the two-factor witnesses 2·4, 2·25 and 2·67. The reflected missing-sum argument therefore starts at 586−50=536, followed by 536+134=670. In the unrestricted sequence the three-factor product 2·4·67 covers 536. To exclude later two-factor coincidences universally, separate the fixed input indices 2 through 20 from the two parity streams beginning at 21 and 22. The kernel checks the strict interval enclosing each pair of streams by the cubic positivity argument.

The two-factor generating function is

```
x(1−x)(1+3x+5x²+10x³+15x⁴+14x⁵+25x⁶+10x⁷+8x⁸+18x⁹)
────────────────────────────────────────────────────────
                     1−2x²−4x⁴+2x⁶
```

Order six is minimal over the rationals even if a finite initial segment can be discarded, for the two-factor sequence and for the common sequence for caps three through five. A nonzero last coefficient propagates vanishing of any shift relation backwards. The proof checks a scaled inverse of the six-by-six Hankel matrix in each case. The initial discrepancies and the exact order are independent assertions.

## A necessary condition on factors of arbitrary products

Let L be the real root of T³−2T²−4T+2 between 3.08 and 3.09. To a positive integer v assign the multiplicative quantity w(v)=v/L^(3v₂(v)). For n≥2 the indices of b fall into three disjoint sets.

| Indices | Certified range |
| --- | --- |
| 4, 5, 6, 7, 8, 10, 11, 13, 14 and n≥18 congruent to 1 or 2 modulo 6 | w(b(n))>3/2. In the tail it lies below 9/4. |
| 12 and n≥18 divisible by 6 | 2/3<w(b(n))<3/4. |
| All remaining indices from 2 on | 0<w(b(n))<1/4. |

For n=18+r+6k, 0≤r<6, write b(n)=2^(k+hᵣ)uᵣ(k), where the six hᵣ are 3,3,3,4,4,5. The normalized integer streams satisfy u(k+3)=13u(k+2)+25u(k+1)−u(k). For r=0,1,2 the first three normalized entries are odd and the recurrence preserves oddness, giving the exact power of two. For the other classes the factorization gives the required lower bound on the valuation. On the real side, compare b(n+2t) with a constant times Lᵗ. Their difference still satisfies the cubic recurrence. Strict positivity of the initial value and of its first two consecutive differences certifies each bound for every t.

Every term from index 17 onward has weight below 9/4. Two factors from the first row already exceed that threshold, so a product of any number of first-row factors, at least two, never equals a tail term. If the target is in the first row, at least one factor must come from that row and at least one from outside it. More generally, suppose a product only uses the first two rows and has H factors from the first and M from the second, counted with multiplicity. Then H≤M+1. A target in the second row forces M≥H+1, and a target in the third forces M≥H+4. These constraints hold for arbitrary factor counts and repeated indices.

The theorem first_failure_obstruction applies the restrictions to Ayres’s reviewed, unrestricted definition. A first failure must be after index 1024, the greedy term must be larger than predicted, and the predicted term must equal the product of at least six distinct earlier nonunit terms. Their number d satisfies n≤2^(9d+7), and their indices obey the restrictions above. Index 4 is impossible since b(4)=9 and b(n) is 1 modulo 3 at even n and −1 at odd n for n≥5.

## Divisibility and the finite check of the original definition

For every odd q, each parity stream modulo q is periodic from the start of its tail with period at most q³ pair steps. The companion map has invertible determinant modulo q. Together with 2ʲ dividing every b(n) for n≥17+6j, this shows that every prescribed progression beginning in the tail contains an infinite chain with each term dividing all later terms in the chain. For any prescribed number d there is even a positive-density arithmetic progression of targets, with d specified distinct earlier terms all dividing every target. Thus the number of earlier divisors can be arbitrarily large. A divisor alone supplies no product equality.

For each original index from 17 through 1024, Lean checks that the product of all earlier proposed terms dividing b(n) is strictly smaller than b(n). Every possible representing subset product uses only those divisors. Induction from the separately verified initial terms proves equality with the actual unrestricted greedy sequence through 1024. The generator prefix_certificates.py supplies exact integer tables and bounds for the Lean kernel. The independent greedy software run through 10000 uses the original rule at every step.

## Reproduction

Run `python3 research/A065026/verify.py /path/to/formal-conjectures` in this branch with the project’s pinned Lean toolchain, Mathlib and reviewed module OMAStatements.S_oeis_a065026 installed. It checks the exact parent reduction, the research files and the named axiom audits. The finite comparisons use kernel reduction. The numerical script `python3 research/A065026/greedy.py 10000` uses arbitrary-precision integers, the exact missing-sum update and an exhaustive search over distinct divisors for each required subset product. It checks the published table and independently compares each newly selected term against the recurrence.
