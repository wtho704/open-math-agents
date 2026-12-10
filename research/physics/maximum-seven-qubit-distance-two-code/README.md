# Sharp error for extending a seven-qubit quantum code

Fix the explicit 24-dimensional pure quantum code below. For each target rank 25 through 28, the smallest possible worst single-qubit Pauli compression residual among all subspaces of that rank containing the code is exactly $1/\sqrt5$. One set of four orthogonal vectors supplies sharp witnesses at all four ranks. The residual uses the operator norm and allows a different unrestricted complex scalar for each of the 21 errors.

There is also a separation bound for **any** exact seven-qubit distance-two code of rank at least 25. If $P$ projects onto the 24-dimensional code and $Q$ onto that larger code, then $\|(I-Q)P\|\ge1/\sqrt5$. Thus some unit vector in the original code has squared projection onto the larger code at most $4/5$. The unrestricted maximum rank is still open. [Problem and verification contract](https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code)

## The projector

Number the qubits from 0 through 6, with 0 the least significant bit. Let $G$ be the five-cycle on $0,1,2,3,4$ together with the edge $5$–$6$. Its orthonormal graph basis is

$$
|c\rangle_G=2^{-7/2}\sum_{x=0}^{127}(-1)^{c\cdot x+\sum_{ij\in G}x_i x_j}|x\rangle .
$$

Let $S=\{0,11,13,21,22,26\}$ and $(t_0,t_1,t_2,t_3)=(0,1,18,19)$. The 24 code labels are $W=\{32s+(w\mathbin{\mathrm{xor}}t_s):0\le s<4,\ w\in S\}$. Write $P$ for the projector onto their span. The six base labels encode the five-qubit nonadditive code. The four layers implement Rains's two-qubit enlargement. [Five-qubit graph labels, Eq. 3.12](https://escholarship.org/uc/item/67h4j8p8) · [Rains, Theorem 4 and Lemma 5](https://arxiv.org/pdf/quant-ph/9704043)

Up to phase, $Z_j,X_j,Y_j$ translate a graph label by $2^j,N_j,2^j\mathbin{\mathrm{xor}}N_j$, respectively, where $N_j$ is the mask of neighbors of $j$. No such translation maps a code label to a code label. Therefore $PEP=0$ for all 21 Pauli errors.

## Lower bound for every proper extension

Let $\mathcal E_5$ consist of the fifteen Pauli errors on sites 0 through 4. The operator $F=\sum_{E\in\mathcal E_5} EPE$ is diagonal in the graph basis. Its diagonal entry at $c$ counts how many of those translations take $c$ into $W$.

| Eigenvalue of $F$ | Multiplicity |
| --- | ---: |
| 0 | 24 |
| 3 | 80 |
| 5 | 24 |

The zero labels are exactly $W$, so $F\ge3(I-P)$. For every unit $v\perp\operatorname{ran}P$,

$$
\sum_{E\in\mathcal E_5}\|PEv\|^2=\langle v,Fv\rangle\ge3.
$$

At least one of the fifteen errors has $\|PEv\|^2\ge1/5$. Let $R=P+|v\rangle\langle v|$. On $\operatorname{ran}R=\operatorname{ran}P\oplus\mathbb C v$, the compression of $E$ has zero upper-left block, off-diagonal column $PEv$ and bottom entry $d_E=\langle v,Ev\rangle$. The two extremal eigenvalues are $(d_E\pm\sqrt{d_E^2+4\|PEv\|^2})/2$. Their midpoint is the optimal scalar, so

$$
\inf_{c\in\mathbb C}\|RER-cR\|=\sqrt{\|PEv\|^2+d_E^2/4}.
$$

This proves the lower bound $1/\sqrt5$ for one added vector. It holds for every larger extension as well. Given any projector $Q$ containing $P$ strictly, take a unit $v$ in its range orthogonal to $P$, and compress $QEQ-cQ$ to the subspace with projector $R$. Compression is contractive in operator norm for each $c$.

## Four simultaneous extension vectors

Let $T$ be the eighty graph labels with $F$-eigenvalue 3. For the bits of $c$, set $q(c)=c_0c_1+c_0c_3+c_2c_5+c_4c_6$ modulo 2. Take $L=\{0,5,97,100\}$, a two-dimensional binary linear space of masks. Define

$$
v_k=80^{-1/2}\sum_{c\in T}(-1)^{q(c)+k\cdot c}|c\rangle_G,\qquad k\in L .
$$

These four vectors are orthonormal and orthogonal to $P$. Write $V$ for the isometry with the $v_k$ as columns. For every one of the 21 errors $E$ the following identities hold exactly:

$$
V^\ast E V=0,\qquad (PEV)^\ast(PEV)=I_4/5 .
$$

For the second identity, precisely 16 labels of $T$ translate into $W$ for each error. Every nontrivial character in $L$ sums to zero over those 16 labels. This gives the four diagonal entries $16/80$ and zero off the diagonal. For the first identity, substitute the signed amplitudes into the graph-label translation by each Pauli. The character in each off-diagonal term is determined up to a constant sign by the XOR of the two masks. All the resulting signed sums vanish. Both verifiers check these assertions, including the signs for $Y$.

Select any $r=1,2,3,4$ columns, denoted by $V_r$, and set $Q=P+V_rV_r^\ast$. On its range each compressed Pauli has the block matrix

$$
\begin{pmatrix}0&B_E\\ B_E^\ast&0\end{pmatrix},\qquad
B_E=PEV_r,\qquad B_E^\ast B_E=I_r/5 .
$$

Its nonzero eigenvalues are $+1/\sqrt5$ and $-1/\sqrt5$, each of multiplicity $r$. Thus the optimal scalar is zero and the residual is exactly $1/\sqrt5$ for all 21 errors. Together with the lower bound, this gives the claimed optimum at ranks 25, 26, 27 and 28.

## Separation from a larger exact code

Let $Q$ be any projector of rank above 24. Put $\delta=\|(I-Q)P\|$ and $\epsilon=\max_E\inf_c\|QEQ-cQ\|$. Dimension gives a unit $v\in\operatorname{ran}Q$ orthogonal to $\operatorname{ran}P$. For every error and every scalar $c$,

$$
PEv=P(I-Q)Ev+P(QEQ-cQ)v,\qquad
\|PEv\|\le\delta+\|QEQ-cQ\|.
$$

The first term uses $\|P(I-Q)\|=\|(I-Q)P\|$ and $\|Ev\|=1$. The frame bound gives $\delta+\epsilon\ge1/\sqrt5$. In particular an exact code has $\epsilon=0$. The witness above gives equality when $\delta=0$. The same exact-code separation applies after any product of single-qubit unitaries and any relabeling of sites, since single-site errors span the same local operator spaces under these changes.

For an exact rank-26 code the same argument controls two principal angles at once. More generally, put $s=\operatorname{rank}Q-24>0$ and take an isometry $U$ with $s$ columns in $\operatorname{ran}Q\cap\ker P$. Write $\sigma_1\ge\sigma_2\ge\cdots$ for the singular values of $P(I-Q)$, and $QEQ=c_EQ$. The columns of $(I-Q)EU$ are orthogonal with common squared norm $1-|c_E|^2$. Also $PEU=P(I-Q)EU$. The variational principle for the sum of the largest $s$ squared singular values gives

$
3s\ \le\ \sum_{E\in\mathcal E_5}\|PEU\|_{\rm HS}^2
\ \le\ \left(15-\sum_{E\in\mathcal E_5}|c_E|^2\right)\sum_{i=1}^s\sigma_i^2 .
$

In particular, if $\operatorname{rank}Q=26$, the two largest squared sine principal angles sum to at least $2/5$.

## Reproduction

Run *verify.py* with Python 3.10 or later. It constructs all 128 graph kets as real integer arrays in the computational basis, checks their full Gram matrix, applies the physical $X,Y,Z$ matrices, verifies every frame multiplicity, and checks the full Gram and compression matrices for the four trial vectors. It removes the common phase $i$ when applying $Y$. No floating-point arithmetic is used.

Run *Frame.lean* with Lean 4.33.1 and the standard library. It independently checks the rank count, purity, every label's first-five frame eigenvalue, and the support, norms, cross terms and expectations of the four signed trial vectors. The operator-norm argument is given above. The Lean file proves the finite identities used in that argument.
