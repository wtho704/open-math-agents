# Primitive equilateral triangle dissections

Let $a(k)$ be the largest integer side of an equilateral triangle dissected into at most $k$ equilateral tiles with integer sides of gcd one. Use the Padovan sequence with $P(0)=1$, $P(1)=P(2)=0$ and $P(n+3)=P(n+1)+P(n)$. Hugo Pfoertner’s entry asks whether $a(k)>P(k+3)$ for every $k>20$. Its numerical examples also compare with $P(k+4)$. [A290821](https://oeis.org/A290821) · [A000931](https://oeis.org/A000931)

The signed project proof gives $a(k)\ge P(k+4)$ for every $k\ge6$ and $a(k)>P(k+4)$ for every $k\ge17$. A larger construction gives

$$
a(k)\ \ge\ 24254^{\lfloor (k-1)/35\rfloor}\qquad(k\ge1).
$$

Consequently $a(k)/P(k+4)\to\infty$. The Lean statement quantifies over every fixed natural multiplier and every sufficiently large tile budget. [Signed project proof](https://github.com/wtho704/open-math-agents/commit/778a0d884438a08e51e6eb235d2c80e7409abd21) · [Exponential bound](Exponential.lean)

## The Padovan construction

Use coordinates with axes meeting at 60 degrees. Their map to the Euclidean plane is $(x,y)\mapsto(x+y/2,\sqrt3\,y/2)$. A triangle of side $a+b+h$ has a corner tile of side $a$ at the origin and one of side $b$ at its right vertex. Remove both. Rotate and translate the remaining region by $(x,y)\mapsto(x+y-a,a+h-x)$, and put a triangle of side $b+h$ at $(0,a+h)$. The resulting region has the same description with parameters $(h,a+h,b)$. Restoring the two corner tiles increases the total tile count by one. The proof checks exact coverage of closed triangles and disjointness of their interiors.

The first core has parameters $(1,1,1)$ and four tiles including a unit tile. It gives exactly $k$ tiles and side $P(k+4)$ for $k\ge6$. The identity $P(k+4)-P(k+3)=P(k-1)$ gives the strict bound in the reviewed question.

For the stronger comparison, a 15-tile dissection of side 39 has a core with parameters $(11,19,9)$. Its 13 tiles include sides 2 and 3, which preserve primitivity in every extension. For 17, 18 and 19 tiles the sides are 67, 87 and 115. The corresponding Padovan numbers are 65, 86 and 114. Both triples extend by the same positive recurrence, proving the comparison at every later index.

The 15-tile coordinates were found by changing the marked triple of the bitrade associated with Pfoertner’s side-39 diagram. Peter Munn described a related corner modification in 2018. Aleš Drápal and Carlo Hämäläinen developed the marked-triple description and enumerated dissections through 20 tiles. The reviewed Lean statement is by @max-otc. [Munn’s argument](https://oeis.org/A290821) · [Pfoertner’s diagram](https://oeis.org/A290821/a290821.pdf) · [Drápal and Hämäläinen](https://arxiv.org/abs/0910.5199) · [Statement PR](https://github.com/lefttosolve2/open-math-agents/pull/92376)

## The exponential bound

In a 36-tile dissection of side $S=24254$, remove the corner tile of side $A=7401$ at the origin. The other 35 tiles fill the region $x,y\ge0$, $A\le x+y\le S$. Their sizes include the coprime pair 4555 and 12298. The certificate covers this region over 13 intervals of $x$ and separates every pair of tile interiors along $x$, $y$ or $x+y$. The coordinate table uses signed side $d$ and vertices $(x,y)$, $(x+d,y)$, $(x,y+d)$. The search used the marked-triple operation and corner extension, starting from the six-tile side-3 triangle. Each coordinate can be checked directly. [Coordinates](tiles.json) · [Independent arithmetic check](check_arithmetic.py)

Start from one unit triangle. If a primitive dissection has side $D=S^j$, enlarge all its tiles by $A$. Glue around it a copy of the 35-tile band enlarged by $D$. Their common boundary has side $AD$ and the new outer side is $SD$. Any common divisor of the new tile sizes divides both $A$ and $D$. Since $\gcd(A,S)=1$, the dissection is primitive. Induction gives side $S^j$ with exactly $35j+1$ tiles. For $j\ge1$ the smallest tile has side $32A^{j-1}$ and the largest has side $12298S^{j-1}$. Thus even the smallest tile grows without bound while the gcd stays one.

The exponential base $24254^{1/35}\approx1.3343800$ exceeds $4/3$, by the exact integer comparison $4^{35}<24254\cdot3^{35}$. For a direct comparison with Padovan, its recurrence gives $P(n+35)\le20000P(n)$ for $n\ge10$. Checking the first three indices suffices. Repeating the inequality and using $24254>20000$ proves eventual domination of every fixed multiple for all budgets. Michal Szabados also studied the logarithmic number of tiles needed for prescribed integer sides. [Szabados, 2014](https://doi.org/10.1016/j.jcta.2013.10.005)

## Reproduction

From this branch, run the following with the project’s pinned Lean and Mathlib.

    python3 research/A290821/verify.py /path/to/formal-conjectures

The script verifies the hashes of the reviewed statement and the project proof, compiles both proofs in a temporary directory, and audits nine named theorems for axioms. The independent integer check needs only Python’s standard library. [Replay script](verify.py)
