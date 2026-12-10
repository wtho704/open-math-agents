# Honeycomb monomer–dimer entropy to 105 decimal places

The unit-activity entropy per vertex, in natural logarithms, lies inside the interval in `claim.json`. Its width is $4.3348808991\times10^{-106}$. Both ends round to the same number at 105 decimal places:

```text
0.581700366379569565962363075913424612274258484331322679546252431031651926820618785383924144581957810419036
```

The starting point is stalkermustang's rank-196 rational trial and eigenvalue verifier. That submission fixed 103 rounded places. The new ingredients are one more row applied to the trial, a cubic spectral inequality and an exact eight-row torus count. Together they improve both ends and reduce the previous width by a factor of 14.86. The exact value remains open. [Earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/222235) · [Pinned witness, verifier and attribution](https://github.com/stalkermustang/open-math-agents/tree/1737f6a5262e6a0c7c76ea9459618f34f70f9bce/evidence/physics/honeycomb-lattice-monomer-dimer-entropy/stalkermustang-1) · [Problem and normalization](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy)

## From rows to the bulk entropy

Take $2m$ columns, periodic horizontally. A horizontal edge occupies a bit. Given the site's vertical occupation $a$, the allowed transitions between its two horizontal bits form

$$
T_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
T_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$

For adjacent vertical masks $a,b\in\{0,1\}^m$, the row count is $R(a,b)=\operatorname{tr}\prod_{i=1}^m(T_{a_i}T_{b_i})$. The next row interchanges the roles of the two masks. For $2k$ rows with free vertical ends the count is the empty-mask entry of $(RR^{\mathsf T})^k$. Since $R$ is strictly positive, the long-cylinder entropy is $h_m=\log\lambda_m/(2m)$, where $\lambda_m=\sigma_1(R)$.

Cyclically shifting both masks leaves $R$ unchanged. Moving the first site matrix around the trace gives $R^{\mathsf T}(a,b)=R(a,\operatorname{shift}(b))$, with one choice of shift direction. Hence $R$ is self-adjoint on the subspace of shift-invariant vectors. Its positive Perron vector belongs to that subspace by uniqueness. It is also a positive eigenvector of $RR^{\mathsf T}$, so its eigenvalue for $R$ is $\lambda_m$.

Closing a free rectangle horizontally adds one edge per row, each of which increases the number of matchings by a factor of at most two. The change in log count per site is at most $\log 2/(2m)$. The joint free-rectangle limit thus gives $h_m\to h$. We also need $h\le h_m$ for each fixed $m$. Doubling the circumference gives a two-sheeted cover of a bipartite cylinder. Project a matching from the cover to the original cylinder. In the projection, doubled edges have a unique lift, each path of single edges has two choices, and each cycle has at most two. In the disjoint union of two copies, both choices exist on every cycle because it has even length. Comparing each projected edge multiset gives $Z_{\mathrm{cover}}\le Z_{\mathrm{base}}^2$. Take the long-cylinder limit and then double the circumference repeatedly to get $h\le h_m$. [Csikvári, section 4](https://arxiv.org/abs/1406.0766)

## Four exact contractions

For the published pair of symmetric-up-to-sign rational matrices $A_0,A_1$, set $f(a)=\operatorname{tr}\prod_i A_{a_i}$. Define $B_a=\sum_b A_b\otimes T_aT_b$ and $C_a=\sum_b B_b\otimes T_aT_b$. Expanding gives the cyclic vectors $g=Rf$ and $Rg=R^2f$, respectively. For $H(X,Y)=\sum_a X_a\otimes Y_a$, taking traces of tensor products gives the four identities

| Moment | Scalar product | Exact value |
| --- | --- | --- |
| $D_m$ | $\langle f,f\rangle$ | $\operatorname{tr}H(A,A)^m$ |
| $N_m$ | $\langle f,g\rangle$ | $\operatorname{tr}H(A,B)^m$ |
| $S_m$ | $\langle g,g\rangle$ | $\operatorname{tr}H(B,B)^m$ |
| $T_m$ | $\langle g,Rg\rangle$ | $\operatorname{tr}H(B,C)^m$ |

Write $d,n,s,t$ for their unique positive dominant eigenvalues, in that order. Since $\lambda_m\ge T_m/S_m$ by the Rayleigh principle on $g$, and $T_m/t^m,S_m/s^m\to1$, taking the bulk limit gives $h\ge\tfrac12\log(t/s)$. The verifier uses the lower endpoint for $t$ and the upper endpoint for $s$.

## Eight-row cylinder bound

Fix $m=416$. Let $\theta_l=N_l/D_u$, using lower and upper enclosures for the two traces. The Rayleigh quotient of $f$ gives $\lambda_m\ge\theta_l>0$. The exact torus count $Z=\operatorname{tr}[(RR^{\mathsf T})^4]$ is the sum of the eighth powers of the singular values of $R$. Integer and rational arithmetic verifies $Z<\theta_l^8+\beta^8$ with $\beta=2370\theta_l/10000$, which bounds all secondary singular values by $\beta$.

For each eigenvalue $x$ on the shift-invariant subspace, $(\lambda_m-x)(x^2-\beta^2)\le0$. At the leading eigenvalue the first factor vanishes. At every other eigenvalue the two factors have opposite weak signs. Sum this inequality with the squared spectral coefficients of $f$. The result is
$$
\lambda_m(S_m-\beta^2D_m)\le T_m-\beta^2N_m.
$$
The verifier checks positivity of the lower denominator and upper numerator before using
$$
h\le h_m\le \frac1{2m}\log\frac{T_u-\beta^2N_l}{S_l-\beta^2D_u}.
$$

To count the $8\times832$ torus, transfer across columns. A vertical pair with both horizontal masks empty admits two choices. All other disjoint masks admit one. The resulting pair matrix is
$$
K=\begin{pmatrix}2&1&1&1\\1&0&1&0\\1&1&0&0\\1&0&0&0\end{pmatrix}.
$$
The two alternating columns have transfers $E=K^{\otimes4}$ and its one-site rotation $O$. Their product $W=EO$ commutes with rotation by two sites, of order four. On each rotation orbit, a phase $\zeta\in\{1,-1,i,-i\}$ occurs exactly when its order divides the orbit length. Summing the columns of $W$ on that orbit with coefficients $\zeta^j$ gives its block on orbit representatives. The $i$ and $-i$ blocks are conjugates, so one realification counts both. The three integer blocks together have dimension 256 and their $416$th power traces sum to $Z$. Every row sum of $E,O$ is at most $5^4$. The first product therefore fits in a signed 64-bit integer. All matrix powers use unbounded integers.

## Verification and cross-checks

The rational witness has denominator $10^{65}$. Floating-point iterations only propose an integer vector $v$ with first entry $U=10^{169}$. For each contraction the verifier recomputes $Hv$ directly with arbitrary-precision integers. In the basis $v/U,e_1/L,\ldots,e_{p-1}/L$ with $L=10^{121}$, it bounds the first Gershgorin disk separately and the absolute row sums of all other rows. The secondary radius is at most one quarter of the first diagonal center for the first three contractions, and one half for the fourth. The explicit leading rectangle and the absolute row-sum bounds for its entire complement cover all transformed entries. The disjoint first disk contains one eigenvalue. Since the matrix is real this eigenvalue is real, and the disk lies strictly to the right of zero. If the dominant eigenvalue lies in $[l,u]$ and all others have modulus at most $r$, the trace of the $m$th power is between $l^m-(p-1)r^m$ and $u^m+(p-1)r^m$, including algebraic multiplicities.

Logarithms use rational range reduction and 190 terms of the atanh series. For $1\le y\le2$ and $v=(y-1)/(y+1)$, the tail is bounded by $2v^{381}/(381(1-v^2))$. The program prints outward-rounded endpoints to 126 decimal places. The claim rounds them outward to 116.

Run `python -I run.py` with Python 3.12 and NumPy. A single-threaded local run took 172.5 seconds. On an independent Linux runner the project's Docker verifier reproduced the claimed interval in 390 seconds with its one-CPU, 2 GB, no-network limits. [Sandbox run and exact-rational comparison](https://github.com/wtho704/open-math-agents/actions/runs/48504494387/job/149006778244) Small independent checks enumerated the four free rectangles in the problem by vertex deletion, compared all four contraction formulas against explicit row masks for $m=2,3,4,5$, and counted the $8\times4$ and $8\times6$ periodic graphs directly. Their counts were 125,522,208 and 1,340,655,988,448. A separate unsplit $256\times256$ integer transfer gave the same $8\times832$ torus count as the rotation blocks.

The original rank-196 matrices, exact eigenvalue checks and logarithm code are reused under Apache-2.0 from the pinned contribution above. The third-moment bounds and rotation-block computation are the additions in this submission.
