# Integer fields with a bounded Laplacian on rectangles

On an h by w rectangle take integer fields with zero exterior and with four times the value minus the sum of the four neighbors in {0,1,2}. Giedrius Alkauskas observed a dihedrally symmetric family of size 2^floor(n/2) on a square and conjectured that it contains every solution. Sudharsan Rajendiran formalized the square problem in project PR #51346. The general count remains open. [OEIS A395110](https://oeis.org/A395110) · [Reviewed declaration](https://github.com/lefttosolve2/open-math-agents/pull/51346)

## Interpolation

Write m=floor(min(h,w)/2). Start with the zero profile. At step t, a zero bit retains the old profile. For a one bit clamp the two coordinates to t, put the resulting coordinates in order a≤b, and replace the value by a+F(a,b−1). Reflect this quadrant profile by using boundary distances on the physical rectangle. Its separate axial second differences and its mixed diagonal differences F(i+1,i+1)+F(i,i)−2F(i,i+1) always belong to {0,1}. Folding interchanges the crossing-diagonal cases with complementary differences. Their sum is the required Laplacian.

For bit support S⊆{1,…,m}, the short central cross-section has value Σ_{j∈S} min(i,j) at distance i≤m from the boundary. Taking the second difference with a flat continuation after m recovers every bit. This proves an unconditional lower bound of 2^m on every rectangle. GridBound proves finiteness for the set cardinality used by the reviewed target. The stock-checked square reduction leaves two questions about arbitrary solutions. Are the central differences binary, and does equality on half of the central row imply equality everywhere? [Signed reduction](https://github.com/wtho704/open-math-agents/commit/c1de7d53a327ba5a88abad168332abb6cb59c2a4)

## Sharp heights

Suppose h≤w. Put d=min(i,h+1−i) and B(i)=Σ_{k=1}^floor(h/2) min(d,k). Every solution satisfies 0≤f(i,j)≤B(i). Every integer in that interval occurs at (i,floor(w/2)), including when h=1. Consequently the exact largest height anywhere is m(m+1)/2. The interpolation realizes all intermediate heights because its successive weights never exceed one plus the preceding sum.

To bound the row maximum M(i), choose the first column where a positive M(i) occurs. Relative to comparing with independent row maxima, its left neighbor costs at least one by integrality. Hence 2M(i)−M(i−1)−M(i+1)≤1. The same second difference of B equals 1 throughout an even height and everywhere except the center of an odd height, where it is zero. At a positive maximum of M−B both the first and the last maximizing row would have to be exceptional. If these coincide, the second difference there is at least two, a contradiction. This proves the bound uniformly in the length.

## Exact counts

Every rectangle whose shorter side is at most five has precisely 2^floor(min(h,w)/2) solutions, for every choice of the longer side. On any rectangle with both sides at least six, exactly five solutions have maximum at most three. They are the zero field, the distance to the exterior capped at 1, 2 or 3, and the field with height 1 at the four corners, 2 on the other boundary sites, and 3 throughout the strict interior. The classification uses integer inequalities and connectedness.

A nonzero field is positive throughout the board. If the strict interior attains 1, contact with the lower bound propagates. In the other case it is at least 2 throughout. At maximum height at most 3, every boundary site is at most 2 and every corner is 1. A noncorner edge 1 then forces both edge neighbors to equal 1 and the inward neighbor to equal 2. At an edge 2 adjacent to a corner, the diagonally inward site must be 3. The shared diagonal value synchronizes adjoining sides, so all four sides have the same noncorner value. If that value is 2, the interior is identically 3. If it is 1, removing the rim and subtracting 1 gives a smaller valid board with maximum at most 2. A separate boundary propagation argument classifies that case. For widths four and five the sharp height bound already puts every field in this analysis. A height-three pyramid on a five-row strip violates the Laplacian bound at (3,3).

The main Lean endpoints are GridProfile.rect_count_lower, GridProfile.rectangle_spectrum, GridProfile.rectangle_center_spectrum, GridProfile.exact_strips, GridProfile.square_count_through_five and GridProfile.five_small_shapes. Run verify.py with the project’s pinned FormalConjectures directory as its argument. The reviewed statement must already be available there as OMAStatements.S_oeis_a395110. The checker audits the endpoints on the stock imports and rejects warnings about admitted declarations.

## Stabilization and the sharp Laplacian threshold

For a fixed height h the number of fields is eventually constant in the length w. Let C be the sum of the row bounds B(i) across the h rows. Neighboring columns at j and j+1 agree in every row if C≤j and j+C+1≤w. For widths w≥2C+3, insertion and deletion of a central column give inverse bijections of the actual solution sets. In particular, the count at any such width equals the count at 2C+3. Writing m=floor(h/2), the exact budget satisfies 6C=m(m+1)(3h+2−2m). A second comparison below improves the cutoff to quadratic order.

In a window of columns, sum the row oscillations (maximum minus minimum). Trimming one column at each end strictly decreases the sum whenever the inner window has positive oscillation. Otherwise every row would retain its extrema. In a varying row a maximizing site adjoining a smaller value loses at least one unit horizontally, and a minimizing site adjoining a larger value gains at least one. Subtracting the two Laplacian inequalities shows the row oscillation has nonpositive second difference. The two lateral boundary rows have zero oscillation, so the discrete maximum principle rules this out. Each surviving change in the center must thus consume at least one unit of the finite oscillation budget per layer.

Every bounded integer field on the bi-infinite strip, with the same zero sides and Laplacians in {0,1,2}, is independent of the longitudinal coordinate. At ceiling three the statement fails even at height two: the period-four columns 1,1,2,2 in both rows give a bounded nonconstant example. On finite two-row boards there are at least 2^k fields of width 2k+4 at ceiling three. Use two initial and two terminal unit columns, with each intermediate pair of columns independently all ones or all twos. Equal neighbors in every pair keep every Laplacian in {0,1,2,3}. The finite set cardinality is justified by the uniqueness of the discrete Dirichlet problem for prescribed Laplacians.

The additional checked endpoints are GridProfile.middle_columns_equal, GridProfile.longer_equiv, GridProfile.stabilized_count, GridProfile.strip_liouville, GridProfile.critical_threshold and GridProfile.ceiling_three_exponential.

## A product theorem for graphs

Let G be a finite connected graph with a nonempty designated boundary and let H be any connected locally finite graph. Suppose an integer field on G × H is bounded on each H fiber, and is constant along each boundary fiber. For every interior vertex x of G choose an integer a(x). If all product Laplacians on its fiber lie between a(x) and a(x)+2, the field is constant on every H fiber. The graph H can have arbitrary size and degree. The threshold-three periodic strip above shows that allowing one additional unit can destroy the conclusion.

Write M(x) and m(x) for the maximum and minimum on a fiber. Bounded integers attain both. On a varying fiber a maximizing vertex adjoins a smaller value somewhere, and a minimizing vertex adjoins a larger value somewhere, by connectedness. The H-direction Laplacian at these two sites is at least 1 and at most −1, respectively. Comparing the G-direction contributions with the independent extrema on neighboring fibers gives Δ_G M(x)≤a(x)+1≤Δ_G m(x). The positive oscillation M−m therefore satisfies Δ_G(M−m)≤0. Its boundary is zero, so the finite-graph maximum principle forces it to vanish. GridGraph.cartesian_rigidity proves this directly on Mathlib simple graphs.

Related literature includes Levine, Pegden and Smart on integer superharmonic functions on the square lattice. Their result concerns the Apollonian structure of superharmonic matrices. The starting point for the finite-board counting question here is Alkauskas's OEIS entry cited above. [Levine, Pegden and Smart (2017)](https://annals.math.princeton.edu/wp-content/uploads/annals-v186-n1-p01-p.pdf)

The research worker signs the archive with its dedicated Ed25519 key. The public key is in allowed-signers. From a checkout, verify the signed tree with `git -c gpg.ssh.allowedSignersFile="$PWD/research/A395110/allowed-signers" verify-commit HEAD`. The one-file project reduction linked above was separately signed and verified by GitHub.

## A quadratic width bound

Writing T=floor(h/2)(h+1), consecutive columns j and j+1 agree if T≤j and j+T+1≤w. Thus the true count at every w≥2T+3 equals the value at width 2T+3. The smaller of the two proved cutoffs, U(h)=min(2C+3,2T+3), suffices. The statement applies to every height.

Put d=min(i,h+1−i) and D=floor((h+1)/2). The initial row oscillation is at most m·d. In each successive window use the comparison function q·d+min(d,floor(max(0,D+d−t)/2)). When this function decreases, it drops by one and has strictly positive second difference across the rows. A varying row that retains both extrema under trimming has nonpositive second difference of its outer oscillation. This forces the inner oscillation to stay below the next comparison function. Taking h+1 steps removes one copy of d. After m such rounds, oscillation vanishes. GridQuadratic proves the full comparison and insertion/deletion bijection. GridCensus.finite_width_test turns the remaining rectangle count at fixed h into finitely many width checks.

## The exact two-row sequence with Laplacian at most three

For a 2 by w board with w≥1 and allowed Laplacians {0,1,2,3}, both rows are equal. The difference g of the two rows satisfies −3≤5g(j)−g(j−1)−g(j+1)≤3. A positive maximum at its first occurrence gives at least four. Applying this to g and −g proves equality. Each nonzero field is a word of ones and twos starting and ending with one. Its changes occur at nonconsecutive gaps. Conversely every such word works. The changes form an even independent subset of the path of w−1 gaps.

The exact number is 1+(F_(w+1)+s_(w−1))/2, with F_0=0 and F_1=1. The six-periodic correction s starts 1,0,−1,−1,0,1. If B_n denotes the number on width n+1, its generating function is

    (2−4x+2x²+x³−2x⁴) / ((1−x)(1−x−x²)(1−x+x²)).

The count grows at the golden-ratio exponential rate. Its homogeneous rational recurrence has minimal order five even on any tail. The proof derives the recurrence from the Fibonacci and six-periodic parts. Its nonzero constant term carries any eventual linear dependence backwards. The first nine values then rule out a dependence among five consecutive shifts. GridFibonacci, GridTwoRows and GridStripSeries give the explicit bijections, exact count, formal power series and minimality.

## Finite square certificates at ceiling two

The 6 by 6 and 7 by 7 squares each have exactly eight fields. A 29-node tree covers the former and a 43-node tree covers the latter. The verifier starts with the proved row and column bounds. It tightens each cell using all five constraints that contain it. A branch splits a coordinate at an integer k into the disjoint cases at most k and at least k+1. Each surviving leaf fixes every coordinate. The previous interpolation provides eight different actual fields. GridBoxes proves the checker sound for every input tree. The small JSON certificates generate Lean declarations checked by definitional equality on each sweep. GridSmallSquares proves the reviewed square formula through n=7. The ordinary verify.py run includes all 41 generated stages. The option --analytic-only checks the general theorems separately.

## Exhaustive square counts for the OEIS sequence

The main OEIS sequence counts fields with Laplacian in {0,1,2,3}. The project asks about the author’s separate conjecture for {0,1,2}. The entry lists seven terms and credits Sean A. Irvine for the seventh. At ceiling three the two next square counts are 316,198 for side eight and 6,445,384 for side nine. These are exhaustive computer enumerations. The two-row formula above and the ceiling-two square certificates are separately checked in Lean. [Giedrius Alkauskas, A395110](https://oeis.org/A395110)

Two counters implement different search procedures. In rect-count.cpp every branch splits an integer interval. Each five-site constraint narrows the center and its neighbors. The program checks the original inequalities at every singleton leaf. In component-count.cpp each constrained linear form has its own interval. The program shifts the surviving variable domains to start at zero, removes constraints satisfied throughout the box, factors disconnected components and memoizes equal residual systems. The variable splits are disjoint and component products are exact. These methods agree on the eight- and nine-square totals. A third procedure in fixed-point-count.cpp uses only monotonicity of the ceiling-average map and splits single coordinates into singleton choices.

GridCensus.census_bounds proves the initial bound 0≤f(i,j)≤2i(h+1−i) for the ceiling-three search. It follows by comparing with the quadratic barrier under the discrete maximum principle. The identity f=ceil(sum of neighbors/4) holds exactly at ceiling three. On a white checkerboard site the black neighbors then determine the entire value. GridCensus.checkerboard_equiv gives an actual bijection with black assignments subject to the remaining black equations. At ceiling two one additionally forbids a neighbor sum of 1 modulo 4. The count programs use ordinary integer arithmetic. Their large square totals have not been replayed as Lean numerals.

At ceiling two, a separate finite enumeration tests every width h through U(h). Combined with the proved stabilization theorem, this checks the claimed count for every length at the tested heights. The 1,425 width checks at heights 6 through 16 visited 23,187,337 branches and leaves altogether. The signed CSV lists each height, the exhaustive width range, the expected count and the total number of search nodes. Its finite enumeration is distinct from the kernel certificates at square sides six and seven.

For a numerical replay, run `python3 reproduce_counts.py squares 8 9` and `python3 reproduce_counts.py components 8 9`. Use `python3 reproduce_counts.py strips 6 7 8` for the finite set of widths that suffices at each of those heights. Run `python3 verify.py /path/to/formal-conjectures` for the pinned Lean results.

## Even-square quadrants determine each other

Suppose an admissible 2m by 2m square restricts on each quadrant to one of the independently indexed profiles from the interpolation. The four binary words must be identical. Thus it suffices on even squares to recognize each individual quadrant. GridQuadrants.even_recognition proves the statement for the actual five-point square Laplacian.

For adjacent quadrants write d(i) for the difference of their short central traces. If d(i)>0 at an interior seam point, the Laplacian’s lower bound on the smaller side forces that side’s i-th trace bit to be one. Indeed a zero bit also makes the last inward increment of its profile zero, by the folding recursion. Consequently 2d(i)≤d(i−1)+d(i+1) wherever d(i)>0. Since d(0)=0, a positive value strictly increases toward the center. If the two center heights differ, the higher quadrant’s last trace increment is therefore one. A globally maximal center with a lower adjacent center would have Laplacian at least three, two from its inward increments and at least one across the seams. All four centers agree. The trace comparison in both directions and recovery of each bit give equality of the four words.
