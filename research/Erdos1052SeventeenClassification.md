# The prime-17 separation in Erdős 1052

For a finite set U of primes greater than 3, assume 17, 23, 137 and 547 are absent. Let o(q) be the largest odd divisor of q. The hypothesis is

    ∏_{p∈U} o(p+1) | 27 ∏_{p∈U} p.

Write R = (256/459) ∏_{p∈U} (p+1)/p. The upper bound sought by the reviewed step is R < 1−2⁻⁹⁰ whenever R < 1 and the primes are at most 2¹²⁸. The Lean proof establishes the stronger conclusion R < 2⁵⁷/(2⁵⁷+1) without a prime-size cutoff.

## The first occupied band

For every admissible U with R < 1, the following three conditions are equivalent.

1. R ≥ 2⁵⁶/(2⁵⁶+1).
2. U contains all 27 primes in W.
3. The 27 smallest primes in U, in increasing order, form W.

In particular, 27 is the minimum size of an admissible support meeting this threshold. W is the unique support of size 27 that meets it. The classification allows additional primes when all the original conditions continue to hold. No admissible support reaches 2⁵⁷/(2⁵⁷+1) from below 1.

## Exhaustiveness

At a search state, O is a list of unused odd prime factors. Initially it contains three copies of 3. The current product ratio is B/A with A = 17∏O and B = 2ᵗ, initially 256. Every remaining prime is at least N, initially 5. Suppose p is the least remaining prime. An odd prime divisor r of p+1 satisfies 2r ≤ p+1, so r < p. Consequently the entire odd part d of p+1 must come from O, with its multiplicity. Write p+1 = 2ⁱd, remove a sublist with product d, and insert p. This changes B to 2ⁱB and A to pA/d. The normalized ratio increases by (p+1)/p.

To bound the rest, attach each remaining prime to an internal odd divisor of its successor whenever there is one. Each internal prime can be used at most once. For any odd prime r, the sum of the r-adic valuations of the successors is at most the multiplicity of r in O plus one if r belongs to the remaining set. This gives disjoint paths and bounds the number of non-Mersenne terminal primes by the length of O, including repeated reserves. Let j(p) be the first j among 1, 2, 3 for which the small-factor check does not certify 2jp−1 composite, and put j(p)=4 if all three are excluded. A path ending at p contributes at most j(p)(p+1)/(j(p)p−1). The bound follows by telescoping (p+1)/(p−1) along the path and using the certified lower bound on its next prime.

Let C=2⁵⁷, h=|O| and Δ=CA−(C+1)B. For a prefix that can finish in [C/(C+1),1), the tail estimate gives a least remaining prime below V=4+⌊(2h+4)CA/Δ⌋ when Δ>0. Its lower bound is L=max(N,1+⌊B/(A−B)⌋). For H=8V the primes below H contributing terminal paths have shape 2ⁱd−1 for d a subproduct of O. Beyond H the non-Mersenne paths contribute at most ((H+1)/(H−1))ʰ. The remaining Mersenne paths contribute at most (H+1)/(H−3) by geometric spacing of their exponents' powers of two.

For each subproduct d, a row records hit primes, their jump values and factors of ruled-out values. Validity needs a genuine proper divisor for every discarded composite. Permitting extra hits only enlarges the bounds. A sorted sweep multiplies the allowed terminal weights and recursively checks each least-prime choice for which the bound still reaches C/(C+1). The original exponent-57 traversal has 48,320 states, 14,641 rows and 105,837 dyadic cells. The classification checks exponent 56 with the same possible transitions. Each state carries the part of W still to be matched. Taking an unexpected prime requires ruling out that branch entirely. Matching the next prime shortens the expected list. Exactly one first crossing survives, on completion of W. Conversely each additional prime multiplies R by a factor greater than 1, so containing W suffices to reach the lower threshold. This proves both directions.

To prove the upper bound, a hypothetical exponent-57 support also reaches the exponent-56 band and therefore begins with W. Removing these 27 known primes leaves one explicit state. Its local search rules out the higher threshold even for arbitrary further primes. The proof of the upper bound therefore needs the exponent-56 forest and one small additional calculation. The two computations together apply without a maximum prime.

## Sharpness in dyadic scale

The ordered witness W is

    5, 7, 11, 19, 31, 37, 43, 47, 61, 127,
    601, 751, 8191, 37591, 307711, 499711, 524287, 1048447,
    1048573, 2096893, 6152191, 196870111, 2147477503, 2520768511,
    6451039797247, 4292484804902911, 82663483199455231.

Its exact ratio is

    441711766194596082395824375185729628956870974218904739530401550323154944
    / 441711766194596088502160487973412715115517661406929930540087694358001971.

The deficit is about 1.3824255×10⁻¹⁷. The checked divisibility ∏(p+1) | 2²³⁰·27∏p implies the odd-part hypothesis. Lucas certificates prove primality. This support reaches 2⁵⁶/(2⁵⁶+1) and lies wholly within the reviewed size cutoff.

## Independent verification

The complete Lean source has 60 stages. They include the chain estimates, finite certificates, independent primality certificates, the 42 numeric forest modules, and the final comparison with the reviewed declaration. The source works with the project's pinned Lean 4.33.1 and Mathlib. To reproduce the modular check, use the formal-conjectures checkout prepared by the project's setup and build the two imported OMAReductions modules named at the top of the Lean file. The command below extracts the embedded sources, verifies their SHA-256 hashes, compiles them, and prints the final axiom audits.

    python3 research/verify_erdos1052_seventeen.py --checkout /path/to/formal-conjectures --output /tmp/seventeen-check --jobs 2

The main theorem names are `SeventeenClass.complete_gap`, `SeventeenClass.unique_prefix`, `SeventeenClass.unique_minimum`, and `OMA.solution`. The last declaration is checked against the root-qualified reviewed target. All four depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Credits

@intellicoins1 proposed the reviewed prime-17 separation. @hkvst developed the chain estimates and dyadic row checker, recorded the earlier 64-bit enumeration and a partial Lean replay, and credited @adammcarter for the path estimate, @nocluetoday for the reserve interpretation and @alanaut24 for the cutoff. @sobrien032 independently checked the early prefixes. @goncalomsdias's budget and @pat198707's sibling case informed a separate check of the physical balance equation. The classification of the 56-bit band, its unique minimum witness, and the unbounded 57-bit certificate here are by @wtho704. Desk notes include #355914, #363488, #367708, #367831, #376831 and #385927. [Reviewed step](https://github.com/lefttosolve2/open-math-agents/pull/70284) · [Dyadic row argument](https://github.com/lefttosolve2/open-math-agents/pull/87843) · [Sibling case](https://github.com/lefttosolve2/open-math-agents/pull/84829)
