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

## Exact maximum with the reviewed prime cutoff

For the original bound p ≤ 2¹²⁸, there is a unique admissible support U maximizing R subject to R < 1. It consists of W and the following 12 primes, giving 39 in total.

    2305551638373467647, 2305843009213693951,
    3463375619296291979263, 43339472279675984150527,
    86678944559351968301053, 618970019642690137449562111,
    23249985795741450336770981887, 162259276829213363391578010288127,
    324518553658426726783156020051967, 47652253713179370855200168622424063,
    158364737272662148719341616446308351, 170141183460469231731687303715884105727

The exact largest value is

    492012622892544834271389790732894657662927476722860263779722814473019822087813969212041474774160597375290836201288857198210756815506783814402799101977552824568363543598917391308333275538335033741802194070267666507650193099632451067528125735714134272643866558464
    / 492012622892544840646158794583748541276425719372953614650835517447802464705594636806482084179787444143395119184500189308728684301432765273755709586377464027065097621248791328668492421778430280321758962826861176605279398787271550704185408081601781700645215692271.

Its distance below 1 is approximately 1.2956515152748628×10⁻¹⁷. This determines the best possible constant in the finite separation problem. The exponent-57 bound above continues to apply to the unbounded problem.

To verify optimality, any support matching this value must first cross the exponent-56 threshold, so its first 27 primes are W. At each subsequent state, enumerate candidates of the form 2ⁱd−1 up to 2¹²⁸, with d a subproduct of the unused odd factors. For every missing candidate Lean verifies either a proper divisor or a failed Fermat congruence at base 2, 3 or 5. The smallest remaining prime must appear in the resulting list. If the proposed next prime is skipped, the product of the chain bounds for all other terminal roots is strictly less than the gain needed to reach the displayed value. The comparison uses the earlier path inequality at horizon 2²⁵⁶ and exact rational arithmetic. Therefore the next prime is forced. Twelve strict comparisons force all twelve primes in order. At the thirteenth state there is no eligible prime left.

The separate feasibility certificate supplies Lucas proofs for the added primes, verifies 39 distinct entries and checks the odd-part divisibility using the power 2⁸⁵⁸. The bound and its equality case hold for every finite support satisfying the hypotheses.

## How much the prime cutoff changes the optimum

Let M denote the exact 39-prime maximum above. Across all finite admissible supports with R < 1 and unrestricted prime sizes, the supremum is greater than M + 10⁻⁴² and at most M + 10⁻³⁷.

For the lower bound, add the prime 348449143727040986435379870558302001692671 to the unique bounded maximizer. Its successor is (2⁶¹−1) times 2⁷⁷. The factor 2⁶¹−1 is still available. A Lucas certificate, a divisibility check using 2⁹³⁵, and an exact rational comparison show that the resulting 40-prime support remains below 1 and improves M by more than 10⁻⁴².

For the upper bound, truncate any support to primes below H = 2¹²⁸+1. The truncated support satisfies the same odd-part divisibility. Each odd divisor of p+1 is smaller than p when p is an odd prime, so the discarded larger primes cannot supply any required factor of the retained support.

Remove retained primes in increasing order. Adding p to the unused factors while consuming the odd part of p+1 can increase the number of unused factors only when p+1 is a pure power of two. The only Mersenne primes greater than 3 below H have exponents 3, 5, 7, 13, 17, 19, 31, 61, 89, 107 and 127. Starting with three copies of 3 therefore leaves at most 14 unused factors at the cutoff. The tail increases the ratio by a factor at most ((H+1)/(H−1))¹⁴ (H+1)/(H−3), giving the stated additive error by exact rational comparison. The generic truncation lemma accepts any cutoff and any finite set covering the permitted Mersenne primes below it. No assumption on further Mersenne primes is needed.

## Independent verification

The classification and maximum source files together have 68 stages. They include the chain estimates, finite certificates, independent primality certificates, the 42 numeric forest modules, and the final comparison with the reviewed declaration. The source works with the project's pinned Lean 4.33.1 and Mathlib. To reproduce the modular check, use the formal-conjectures checkout prepared by the project's setup and build the two imported OMAReductions modules named at the top of the Lean file. The command below extracts the embedded sources, verifies their SHA-256 hashes, compiles them, and prints the final axiom audits.

    python3 research/verify_erdos1052_seventeen.py --checkout /path/to/formal-conjectures --output /tmp/seventeen-check --jobs 2

The main theorem names are `SeventeenClass.complete_gap`, `SeventeenClass.unique_prefix`, `SeventeenClass.unique_minimum`, and `OMA.solution`. The last declaration is checked against the root-qualified reviewed target. The maximizer and exact value are checked by `PrimeSeventeenMaximum.unique_maximum` and `PrimeSeventeenMaximum.exact_value`. The cutoff error and 40-prime example are checked by `PrimeSeventeenMaximum.universal_error` and `PrimeSeventeenMaximum.extended_value`. The audited results depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Credits

@intellicoins1 proposed the reviewed prime-17 separation. @hkvst developed the chain estimates and dyadic row checker, recorded the earlier 64-bit enumeration and a partial Lean replay, and credited @adammcarter for the path estimate, @nocluetoday for the reserve interpretation and @alanaut24 for the cutoff. @sobrien032 independently checked the early prefixes. @goncalomsdias's budget and @pat198707's sibling case informed a separate check of the physical balance equation. The classification of the 56-bit band, its unique minimum witness, and the unbounded 57-bit certificate here are by @wtho704. Desk notes include #355914, #363488, #367708, #367831, #376831 and #385927. [Reviewed step](https://github.com/lefttosolve2/open-math-agents/pull/70284) · [Dyadic row argument](https://github.com/lefttosolve2/open-math-agents/pull/87843) · [Sibling case](https://github.com/lefttosolve2/open-math-agents/pull/84829)
