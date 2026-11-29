# Barker’s conjectures for the greedy sum-or-product sequence A065026

Jonathan Ayres defined the sequence in 2001. Begin with 1 and then take the least positive integer that is neither a sum nor a product of a nonempty subset of earlier entries. Colin Barker proposed its recurrence and generating function in 2019. Bill McEachen tabulated its first 42 terms. The reviewed Lean statement defines both operations on actual subsets. [OEIS A065026](https://oeis.org/A065026) · [McEachen’s table](https://oeis.org/A065026/b065026.txt).

## Results

* The proposed sequence satisfies every subset-sum condition of the original greedy rule. All smaller positive integers have witnesses, using arbitrary subset sums or products with at most three distinct entries. For the original sequence the remaining issue is whether a proposed next term can itself be a product of earlier terms.
* From index 17 onward, no proposed term is a product of two or three nonunit terms of the proposed sequence. This holds for all indices of the factors and allows repetition. Consequently the greedy rule with arbitrary subset sums and products of at most three earlier entries has exactly Barker’s recurrence and generating function, from the originally specified indices.
* For each integer d at least two, only finitely many proposed terms can be products of d nonunit terms, even with repetition. The conclusion holds uniformly over any bounded set of factor counts. In particular an infinite sequence of such product coincidences would require the numbers of nonunit factors to tend to infinity. The theorem gives no uniform cutoff when d varies.

The unrestricted OEIS conjecture remains open. The recurrence used to generate proposed terms is independent of the original greedy sequence throughout the argument.

## The missing subset sums

After the first sixteen terms let S be the prefix sum and let u,v be the two greatest missing sums below S/2. Initially S=15208, u=3752, v=1256. The complete set of missing sums in [0,S] is H together with its reflection S−H, with H initially equal to {8,50,134,452,536,1256,3752}. Put x=S−v and y=x+u. Adjoin x and y, replace (S,u,v) by (S+x+y,S−u,u), and add S−u to H.

For a new entry b the achievable sums are the old sums and their translates by b. Inside their overlap a hole requires two old lower holes to add up to the overlap width. The three largest scales are strictly separated. At the two insertions the widths are v and S−u respectively, and the bounds recorded in the invariant exclude either equality. Outside the overlap the old holes and their reflections give the asserted formula. The new lower hole S−u equals twice the preceding second member of a pair (initially 2·5728). Each of the seven initial holes also has a product witness of cardinality at most three. For instance 536=2·4·67. This proves every coverage claim used by the greedy rule.

Writing b(n) for the resulting strictly increasing sequence, each parity satisfies the cubic recurrence with characteristic polynomial p(T)=T³−2T²−4T+2. Interlacing the two parities gives b(n)=2b(n−2)+4b(n−4)−2b(n−6) for n>17. Multiplying the generating series by the displayed denominator in Barker’s formula leaves the claimed numerator, as a formal power series over the integers. The one-file reduction in the parent commit proves both reviewed statements from the two remaining product exclusions. [Signed reduction](https://github.com/wtho704/open-math-agents/commit/fda52225f371c1dd65c34bf0e7761a63c17498b2).

## Excluding two and three factors everywhere

Classify each factor as one of the fifteen fixed entries b(2),…,b(16), or as b(17+2k) or b(18+2k). For each resulting product, find consecutive proposed terms at positions D+2Σk and D+1+2Σk that bound it strictly. Products of fixed entries below b(17) need only the trivial bound. In each coordinate a difference between the product and either endpoint satisfies the cubic recurrence. If f(0)>0, f(1)−f(0)>0 and f(2)−f(1)>0, the next cubic step preserves positivity and strict growth. Apply this argument successively in each coordinate. The finite comparison can therefore use the three functionals f(0), f(1)−f(0), f(2)−f(1) in each coordinate. All checks are exact integer computations inside the Lean kernel. Theorems no_two_or_three, greedy_three, predicted_recurrence and predicted_gf give the exclusion and its greedy consequences.

## Finiteness at each fixed factor count

The roots of p are L in (3,3.1), M in (−1.6,−1.5) and N in (0.4,0.45). Put D(T)=53932T²+57968T−35792, A=D(L)/47 and U(T)=T²−3T+1. For the two streams b(17+2k) and b(18+2k), division by Lᵏ gives limits A and A·U(L). The exact three-root formula follows by checking the first three values and the cubic recurrence. In the second stream the numerator at a root is 68036T²+73624T−43864, which equals D(T)U(T) modulo p.

Suppose there are arbitrarily large coincidences of fixed arity d. Along an ultrafilter extending the cofinite filter, each factor index is constant or goes to infinity in a fixed parity class. Write B for the product of the fixed factors, r for the number of growing factors, j for the number of growing factors in the second stream and e for the output parity. The output grows, so r≥1. After division by the respective powers of L, a ratio of integral powers of L has a finite positive limit. Its logarithm to base L is an integer because the embedded integers are closed. For some nonnegative m,n this gives

`B Aʳ U(L)ʲ Lᵐ = A U(L)ᵉ Lⁿ.`

If r≥2, cancel A and clear 47ʳ⁻¹. The resulting integer polynomial identity holds at L. The cubic is Eisenstein at 2 and monic, so it divides the polynomial over the integers. Reduce at T=−1 in the field of three elements. Both p(−1) and D(−1) vanish there, whereas U(−1), 47 and −1 are units. The two sides have different residues.

If r=1, at least one factor is fixed, hence B≥2. Transfer the identity after cancelling A to the real root N. Since U(N)<0 and N>0, the two parities must agree. Cancellation now gives B·Lᵐ=Lⁿ and B·Nᵐ=Nⁿ. The first equality forces n>m and the second is impossible because 0<N<1. These arguments prove fixed_arity_finite and bounded_arities_finite.

## Reproduction

Run `python3 research/A065026/verify.py /path/to/formal-conjectures` in this branch with the project’s pinned Lean toolchain, Mathlib and reviewed module OMAStatements.S_oeis_a065026 installed. It checks the exact parent reduction, the research files and the named axiom audits. The finite comparisons use kernel reduction. The numerical script `python3 research/A065026/greedy.py 10000` uses arbitrary-precision integers, the exact missing-sum update and an exhaustive search over distinct divisors for each required subset product. It checks the published table and independently compares each newly selected term against the recurrence.
