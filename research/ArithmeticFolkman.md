# Two-color arithmetic Folkman sets

Call a finite set Ramsey if every red-blue coloring contains three distinct equally spaced points of one color. Impose the additional condition that the set itself contains no four equally spaced points.

## The first interval and the smallest sets

The least positive interval length containing such a set is 19. Exactly two subsets of `[1,19]` work. One is

    1, 2, 3, 5, 6, 8, 9, 10, 15, 17, 18, 19.

The other is its reflection about 10. This is the parameter g(3;2) of Balogh, Liu and Sharifzadeh. They define g(k;r) and give a general upper bound in Appendix A. [Paper](https://arxiv.org/abs/1605.03172)

The minimum cardinality is nine. Every set of at most eight natural numbers admits a coloring avoiding monochromatic three-term progressions, at every spacing. The same eight-point coloring theorem holds over the real line. Among nine-point sets, exactly 24 ordered types are Ramsey up to translation and positive scaling, including for arbitrary real coordinates. Two of the 24 avoid four-term progressions. Their normalized point sets are

    0,  2,  4,  8,  9, 14, 16, 18, 28
    0, 10, 12, 14, 19, 20, 24, 26, 28.

The two are reflections about 14. In the natural numbers the translation and positive scale are integers. The least interval containing a nine-point example has length 29. In `[1,N]` the exact number of nine-point examples is `2mN − 28m(m+1)`, where `m = floor((N−1)/28)` for positive N. It is zero at N=0.

## Proof

At length 19, a bit represents membership in the set. A list of 91 pairs of three-progression-free palettes covers every four-progression-free mask except the two displayed by the classification. The coverage certificate asks whether a mask can simultaneously avoid four-term progressions, differ from the two exceptional masks, and escape every palette. A resolution refutation excludes that possibility. A separate recursive coloring test certifies both surviving masks.

For the unrestricted classification, order nine points and write their eight consecutive gaps. The 84 possible triples of indices each supply one homogeneous midpoint equation in the gaps. If a coloring has no monochromatic true equation, its two color classes give the required palettes. Hence each tested coloring forces a positive clause on the 84 possible equations.

There are 2,025 sets of equations with explicit integer linear certificates. For 1,957 of them a linear combination has nonnegative coefficients on the gaps and at least one positive coefficient. Such equations cannot simultaneously hold for positive gaps. For each of the other 68, eight linear combinations determine the entire gap vector as a positive multiple of a displayed primitive vector. A resolution proof shows that every assignment satisfying the coloring clauses contains the support of at least one of these certificates. Lean checks the resolution and the linear combinations separately. The search solvers have no role in the checking theorems.

Each equation and each linear certificate uses integer coefficients. Its proof over any linearly ordered, strictly ordered commutative ring gives the same classification over the integers, rationals and reals. The smallest gap of each primitive list is one, so the scale is the smallest gap of the set. Distinct primitive lists cannot describe the same ordered set at two positive scales.

A direct coloring check for each primitive shape proves the converse. If an eight-point set were Ramsey, adding a ninth point arbitrarily far to its right would also be Ramsey. In all 24 types the final gap is at most 28 times the first. This excludes the distant extension. For nine-point four-progression-free sets, the endpoints determine the translation and dilation, and the two orientations give distinct sets. At dilation d there are exactly `2(N−28d)` sets in the positive interval. Summing gives the formula above.

## Relation to Erdős 142

A four-progression-free set of 35 integers in `[1,76]` contains the first twelve-point example. It satisfies all the hypotheses of the reviewed first-length estimate at two colors, and forces its integer coefficient to be at least 8. ArithmeticFolkmanBudget proves the lower bound and reduces the matching upper bound to the finite estimate `r₄(76) ≤ 38`. The exact two-color integer coefficient is now independently verified as 8. The sharp rational value is 140/19 using the published value r₄(76) = 35. The auxiliary bound uniform in the number of colors was refuted by the sparse-set and padding proofs credited in the follow-up. [Finite certificate, sharp constants and uniform refutation](ArithmeticFolkman76/README.md)

Theorems `bad_two_iff` and `classify_nineteen` concern the first interval. Theorems `nine_classification`, `nine_four_free`, `eight_paintable` and `minimum_span` concern arbitrary natural-number coordinates. Theorems `examples_iff` and `example_count` connect the counting formula to the project’s progression-free predicates.
