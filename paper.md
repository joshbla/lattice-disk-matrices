# Rank Geometry of Lattice Disk Matrices

**Author:** Joshua Blake Smith, Independent Researcher, Utah, USA ([ORCID](https://orcid.org/0009-0002-2220-1287))
**Published:** 2026-12-22, version 1
**DOI:** [10.5281/zenodo.25515043](https://doi.org/10.5281/zenodo.25515043)
**License:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
**Formats:** [Web (HTML)](https://joshbla.github.io/lattice-disk-matrices/) | [Published PDF](https://joshbla.github.io/lattice-disk-matrices/paper.pdf) | [Markdown](https://joshbla.github.io/lattice-disk-matrices/paper.md) | [LaTeX source](https://joshbla.github.io/lattice-disk-matrices/paper.tex)
**Code and Lean 4 proofs:** [GitHub](https://github.com/joshbla/lattice-disk-matrices) | [Zenodo record](https://doi.org/10.5281/zenodo.25515043)

## In brief

Draw a disk on a square grid, write 1 at every grid point inside or on it and 0 everywhere else. This paper finds the rank of that matrix, and how the rank changes as the centre of the disk moves between grid points. The rank is also the smallest number of separable (rank-one) filters that add up to a disk-shaped blur kernel.

Radius 5 summary diagrams (the same disk of radius 5 with its centre in three places; a blue row differs from every row above it, a grey row repeats one of them, rows with no 1s do not count, and the rank is the number of blue rows):

- **On a grid point (Rank 4):** On a grid point: from top to bottom, the rows that contain 1s have 1, 7, 9, 9, 9, 11, 9, 9, 9, 7, 1 of them. Rows of equal length are identical, so 4 rows are different.
- **Quarter shift (Rank 6):** Quarter shift: from top to bottom, the rows that contain 1s have 3, 7, 8, 9, 10, 10, 10, 9, 8, 5 of them. Rows of equal length are identical, so 6 rows are different.
- **Edge midpoint (Rank 3):** Edge midpoint: from top to bottom, the rows that contain 1s have 5, 7, 9, 9, 9, 9, 9, 9, 7, 5 of them. Rows of equal length are identical, so 3 rows are different.

For a closed disk of integer radius $R \ge 1$, over every field:

| Centre of the disk | Rank | $R = 10$ | $R = 100$ |
| --- | --- | --- | --- |
| On a grid point, $(0, 0)$ | $2R + 1 - \lfloor \sqrt{2}\,R \rfloor$ | 7 | 60 |
| Quarter shift, $(1/4, 1/4)$: the largest possible | $4R - \lfloor \sqrt{8}\,R \rfloor$ | 12 | 118 |
| Edge midpoint, $(0, 1/2)$: the smallest possible | $2R - \operatorname{round}(\sqrt{2}\,R)$ | 6 | 59 |

So moving the centre by less than one grid step can roughly double the rank. The paper also covers disks of any real radius, rings and outlines, and matrices with other nonzero entries on the same disk. Its results are formally verified in Lean 4, apart from one remark about running time.

## Abstract

Given a closed Euclidean disk of radius $\rho \ge 0$ centred at $(a,b)\in {\mathbb{R}} ^2$, its *lattice disk indicator matrix* $D_\rho (a,b)$ is the $0/1$ matrix on ${\mathbb{Z}} ^2$ with entry $1$ when $(i-a)^2+(j-b)^2\le \rho ^2$. We study the rank geometry of $D_\rho (a,b)$ across translations and the support-driven rank invariants of nonzero fillings. Over every field, the rank of $D_\rho (a,b)$ equals the number of maximal points of the folded quarter disk. At every positive integer radius $R$, the quarter shift $(1/4,1/4)$ maximises the rank at $4R-\lfloor \sqrt {8}R\rfloor$ and $(0,1/2)$ minimises it at $2R-\operatorname{round} (\sqrt {2}R)$. For real $\rho \ge 1$, $\operatorname{rank} D_\rho (a,b)=c(a,b)\rho +O(\rho ^{2/3})$ uniformly on $\Omega =[0,1/2]^2$ with explicit concave slope $c(a,b)$, giving $\max /\min \to 2$ and the leading coefficient of the average rank over centres. At integer $R$, the maximising set has diameter $\Theta (R^{-1/2})$ and area $\asymp \sqrt {\theta _R/R}\min (R^{-1/2},1-\theta _R)$ with $\theta _R=\{\sqrt {8}R\}$, falling to $\Theta (R^{-3/2})$ along Pell-type radii. For arbitrary nonzero fillings, we determine the disk term rank at every centre (with an odd/even invertibility alternation on minimal boxes), the annulus term-rank profile on both sides of the exact drop threshold $r_E\approx (R-|b-a|)/\sqrt {2}$ on $\Omega$, and zero-fill $LU$ elimination. For radial polynomial fillings of degree $m\ge 1$ in characteristic $0$, a min-max theorem for Ferrers-truncated polynomial kernels and the Schoenberg–Whitney theorem give the generic rank; at integer radii it is the indicator rank plus $m$ plus an explicit geometric surplus, capped by the reduced dimensions. The surplus vanishes at every radius exactly at the nine centres $\{0,1/4,1/2\}^2$ and grows linearly with the radius elsewhere, so the generic slope is discontinuous across $\Omega$.

**Keywords:** lattice disk matrix, Ferrers matrix, chain graph, digital circle, term rank, lattice annulus, zero-fill elimination, radial polynomial filling, Schoenberg–Whitney theorem.

**MSC 2020:** 15A03, 15B34, 05B20, 11P21, 52C05, 41A15.

## 1 Introduction

Place a closed Euclidean disk of radius $\rho$ on the integer lattice ${\mathbb{Z}} ^2$, put $1$ at every lattice point inside or on its boundary, and put $0$ elsewhere. How does the matrix rank of the resulting binary array depend on the radius and on the sub-pixel position $(a,b)$ of the centre? And when the $1$s are replaced by arbitrary nonzero entries from a field ${\mathbb{F}}$, which algebraic properties are forced by the circular support alone?

The question originated in a numerical linear algebra course experiment by Smith [26], which tested direct linear solvers on randomly weighted $n\times n$ filled circular masks and one-pixel circular outlines drawn with a rasteriser. The experiment found that filled disks were almost always invertible while thin outlines were almost always singular, alongside small-size odd/even parity effects. The rank of a binary disk mask is also the minimum number of separable (rank-one) filters whose sum equals it as a blur kernel, which is the minimum number of stages in an exact multistage separable filter [29]; McGraw [19] computes such ranks numerically for sampled aperture kernels in bokeh rendering. Here we give a self-contained analysis of the rank geometry of the binary lattice disk across all translations and of the support-driven invariants that govern weighted disks and outlines.

### 1.1 Model, notation, and sampling convention

A *lattice disk matrix* has arbitrary nonzero entries from a field ${\mathbb{F}}$ at the lattice points of a closed Euclidean disk and zeros elsewhere; the binary specialisation with all nonzero entries equal to $1$ is a *lattice disk indicator matrix*.

**Definition 1.1 (Lattice disk indicator matrix).** For a real radius $\rho \ge 0$ and centre $(a,b)\in {\mathbb{R}} ^2$, let $D_\rho (a,b)$ denote the $0/1$ matrix indexed by $(i,j)\in {\mathbb{Z}} ^2$ with entries

$$
\bigl (D_\rho (a,b)\bigr )_{i,j} = {\mathbf{1}}\bigl \{(i-a)^2+(j-b)^2\le \rho ^2\bigr \}.
$$

In digital-geometry terms, the support of $D_\rho (a,b)$ is the set of grid points of the Gauss digitisation of the closed disk [15, §2.3.1].

**Default sampling convention.** Unless a theorem or proposition states otherwise, $D_R(a,b)$ denotes the *closed* Euclidean lattice disk indicator matrix of *positive integer* radius $R\ge 1$ on the full lattice ${\mathbb{Z}} ^2$, uncropped, with $0/1$ entries and matrix rank over an arbitrary field ${\mathbb{F}}$. Deviations—real radii $\rho \ge 0$, cropping to a finite box, general nonzero fillings, or outline and annulus supports—are stated explicitly where they occur.

Translating $(a,b)$ by an integer vector or reflecting either coordinate across ${\mathbb{Z}}$ or ${\mathbb{Z}} +\tfrac 12$ merely permutes the rows and columns of $D_\rho (a,b)$, preserving rank and term rank. Every centre therefore reduces to the fundamental square

$$
\Omega = \bigl [0,\tfrac 12\bigr ]^2,
$$

and matrix transposition swaps the coordinates: $D_\rho (a,b)^{\mathsf{T}} = D_\rho (b,a)$. For integer $R\ge 1$ and $(a,b)\in \Omega$, every occupied lattice point $(i,j)$ satisfies $|i-a|\le R$ and $|j-b|\le R$, hence $-R\le i,j\le R$ (since $R+1-a\ge R+\tfrac 12>R$ and $a-(-R-1)\ge R+1>R$). Thus the $(2R+1)\times (2R+1)$ submatrix indexed by $[-R,R]^2$ contains the entire uncropped disk.

### 1.2 Outline of the paper and relation to previous work

Section 2 establishes the corner-count lemma over every field (Lemma 2.1), derives closed-form ranks at special centres and real radii (Propositions 2.3, 2.5 and 2.7), proves that $(1/4,1/4)$ attains the exact maximum rank and $(0,1/2)$ the exact minimum rank over all translations at every integer radius (Theorems 2.9 and 2.10, linked by Remark 2.11), records arrangement-face properties (Proposition 2.12), and shows that the closure of every open $2$-cell of centres attaining the minimum meets the boundary of $\Omega$ (Theorem 2.13). Section 3 proves the uniform asymptotic slope theorem across $\Omega$ for arbitrary real radii $\rho \ge 1$ (Theorem 3.1), deduces its extremal geometry and the leading coefficient of the uniform-centre average rank (Theorem 3.2), and sharpens integer-radius maximiser localisation to the exact diameter $\Theta (R^{-1/2})$ and Diophantine area law (Theorems 3.5 and 3.6, Corollary 3.7). Section 4 turns to arbitrary nonzero fillings on circular and annular supports: we determine the disk term rank at every centre (Theorem 4.1), treat symmetric and positive semidefinite fillings (Proposition 4.2), and derive odd/even invertibility alternation (Proposition 4.3); we establish the outline bounds (Theorem 4.4) and the field independence of outline indicator ranks (Proposition 4.5), together with the exact annulus drop threshold $r_E$ and uniform $O(1)$ term-rank profile on both sides of $1/\sqrt {2}$, including the unit-width annulus at every centre (Theorems 4.6 and 4.8, Corollary 4.9); and we summarise Ferrers filling invariants (Proposition 4.10) and zero-fill $LU$ elimination with its $n^3/6+O(n^2)$ update count (Proposition 4.11). Section 5 studies radial polynomial fillings $\phi ((i-a)^2+(j-b)^2)$: a min-max theorem for Ferrers-truncated polynomial kernels and its generic-rank consequence via Schoenberg and Whitney (Theorem 5.1), the exact integer-radius reduction for lattice disks (Theorem 5.3), the nine centres where the geometric surplus vanishes at every radius and the discontinuous radial slope (Theorem 5.4), and nonvanishing polynomials that miss the generic rank alongside an exact linear theory (Theorem 5.5, Proposition 5.6). Section 6 lists seven remaining open problems. Spectral properties of $D_R(a,b)$ and higher-dimensional analogues (lattice ball tensors) are left to future work.

After sorting rows and columns by distance to the centre, the support of $D_\rho (a,b)$ is a Ferrers shape (its row–column bipartite graph is a chain graph), so its distinct nonempty rows are nested and the binary rank equals their number; these bipartite graphs are the Ferrers graphs studied by Corso and Nagel [3]. For the centred integer-radius disk, the rank formula $2R+1-\lfloor \sqrt {2}R\rfloor$ is equivalent to a known $4$-boundary pixel count noted by Bob de Boisvilliers on OEIS A001951 [21] (see Remark 2.4), and the quarter-shift and half-shift sequences match OEIS A195178 [23] and A195119 [22] without geometric commentary.

An exact precedent for the value at $(0,1/2)$ comes from a different digitisation. Kulpa [17, Eq. (23)] counted the diagonal steps of a Freeman circle with integer centre. One quarter of his count equals the rank at $(0,1/2)$ (Remark 2.6); we prove that this rank is minimal over all translations. The large-radius projections of Dorst and Smeulders [6, §7.3, Fig. 9] for two axis-aligned octants give the leading term $(2-\sqrt 2)R$ shared by the centred and minimum ranks. On the matrix side, Townsend [28] bounded the rank of a pixelated centred disk of radius $r$ by about $(2-\sqrt 2)r+1$, removing an inscribed square and folding by symmetry; the results here give the exact rank at every centre.

For a fixed radius, Pham [24, Prop. 4.5] partitions the square of centres into regions giving the same digital circle outline. Huxley and Žunić [13, 14] study how many distinct disk digitisations arise under translation. Mazo and Baudrier [18, Thm. 1] describe regions of translations on which the digitisation of a planar body is constant. We found no treatment of how the distinct-row count or matrix rank of the filled disk depends on sub-pixel centre offsets. Our contributions for general centres are the exact extrema over translations, the uniform slope $c(a,b)$ governed by the folded four-lattice gap pairing, and its extremal and average-case geometry.

Related work covers horizontal run lengths of integer-centre digital circles [2], the existence of a unique common best circle-outline approximation for half-integer circle data and its possible failure on finer rational grids [20], and contour length estimators built from counts of axial steps, diagonal steps and chain-code transitions [31, 6]. See Klette and Rosenfeld [15, Chs. 2 and 10] for digitisations of disks and a survey of these estimators.

On the support and filling side, equality of maximum filling rank and term rank over fields with $|{\mathbb{F}} |\ge 3$ is recorded by Deaett [5] (and Fang et al. [7] over ${\mathbb{R}}$). Golumbic and Goss [9, Thms. 1, 2 and 4] established greedy perfect elimination for chain graphs and, more generally, chordal bipartite graphs. Over a finite field ${\mathbb{F}} _q$, Haglund [11, Thm. 1] counts the matrices of each rank whose support is contained in a Ferrers board (zeros allowed inside the board) by $q$-rook polynomials; Cotardo, Gruica and Ravagnani [4, Cor. 22 and Thms. 36, 38 and 41] show that these counts depend only on the anti-diagonal sizes of the board and extend them to symmetric and alternating matrices on symmetric Ferrers boards. The nowhere-zero fillings studied here behave differently: the sorted supports of $D_2(0,0)$ and $D_2(1/4,1/4)$ have the same anti-diagonal sizes $(1,2,3,4,3)$, yet over ${\mathrm{GF}} (3)$ they have $4096$ and $5248$ nowhere-zero fillings of rank $4$, respectively, out of $2^{13}$ each.

## 2 Rank Extremes Over Translations

### 2.1 The corner-count lemma and folded maximal points

For any centre $(a,b)\in {\mathbb{R}} ^2$ and real radius $\rho \ge 0$, define the folded distance sets

$$
X_a = \{|i-a| : i\in {\mathbb{Z}} \}\subset [0,\infty ), \qquad Y_b = \{|j-b| : j\in {\mathbb{Z}} \}\subset [0,\infty ),
$$

and the folded quarter disk

$$
P_{a,b}(\rho ) = \{(x,y)\in X_a\times Y_b : x^2+y^2\le \rho ^2\}.
$$

Let $\max P_{a,b}(\rho )$ denote the set of maximal elements of $P_{a,b}(\rho )$ under the componentwise partial order $(x,y)\le (x',y')\iff x\le x'\text { and }y\le y'$.

**Lemma 2.1 (Triangular minor and corner count).** For every real $\rho \ge 0$, every $(a,b)\in {\mathbb{R}} ^2$, and every field ${\mathbb{F}}$,

$$
\operatorname{rank} _{\mathbb{F}} D_\rho (a,b) = \#\{\text {distinct nonempty rows of }D_\rho (a,b)\} = |\max P_{a,b}(\rho )|.
$$

Moreover, if $r=\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)>0$, then $D_\rho (a,b)$ contains an $r\times r$ submatrix that, after permuting its rows and columns, is lower triangular with all diagonal entries equal to $1$.

**Proof.** Sort the rows of $D_\rho (a,b)$ by increasing distance $|i-a|$ and the columns by increasing distance $|j-b|$. In each row $i$ with $|i-a|\le \rho$, the occupied columns are those with $|j-b|\le \sqrt {\rho ^2-(i-a)^2}$, which form an initial block (prefix) of the sorted columns. Two nonempty rows are therefore identical if and only if they have the same positive block length. Let $r$ be the number of distinct positive block lengths $1\le \ell _1<\ell _2<\dots <\ell _r$. Clearly $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)\le r$.

Selecting one row of each length $\ell _1,\dots ,\ell _r$ in increasing order and selecting columns $\ell _1,\dots ,\ell _r$ produces an $r\times r$ submatrix $T$ whose $(p,q)$ entry is $1$ for $q\le p$ (in particular $T_{pp}=1$) and $0$ for $q>p$ (since $\ell _q>\ell _p$). Thus $T$ is lower triangular with unit diagonal, so $\det T=1\ne 0$ in ${\mathbb{F}}$ and $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)=r$.

To match $r$ with $|\max P_{a,b}(\rho )|$, define

$$
Y(x)=\max \{y\in Y_b : (x,y)\in P_{a,b}(\rho )\}, \qquad X(y)=\max \{x\in X_a : (x,y)\in P_{a,b}(\rho )\}
$$

for each $x\in X_a$ and $y\in Y_b$ that occur as coordinates of points of $P_{a,b}(\rho )$. The support of row $i$ is $\{j : |j-b|\le Y(|i-a|)\}$, so distinct nonempty rows correspond bijectively to distinct values in the image of $Y(\cdot )$. If $y^*=Y(x)$, then $(X(y^*),y^*)\in P_{a,b}(\rho )$ is maximal: any $(x',y')\in P_{a,b}(\rho )$ with $x'\ge X(y^*)\ge x$ and $y'\ge y^*$ satisfies $y'\le Y(x')\le Y(x)=y^*$, hence $y'=y^*$ and consequently $x'\le X(y^*)$, so $(x',y')=(X(y^*),y^*)$. Conversely, every $(x^*,y^*)\in \max P_{a,b}(\rho )$ satisfies $y^*=Y(x^*)$ and $x^*=X(y^*)$. Thus $y^*\mapsto (X(y^*),y^*)$ bijects the image of $Y(\cdot )$ onto $\max P_{a,b}(\rho )$. □

Figure 1 illustrates the folded quarter disk $P_{a,b}(5)$ and its maximal points at the centred and quarter-shifted placements.

![Folded quarter disk of radius 5 centred at a lattice point, with 4 corners on its staircase boundary](main0x-ebc08682.svg)

![Folded quarter disk of radius 5 at the quarter shift, with 6 corners on its staircase boundary](main1x-13da5246.svg)

**Figure 1:** The folded quarter disk at radius $R=5$. Each lattice point $(i,j)$ of the closed disk $(i-a)^2+(j-b)^2\le R^2$ is plotted at its distances $(|i-a|,|j-b|)$ from the centre; the arc is the circle of radius $R$. Large dots mark the componentwise maximal points (corners of the staircase), and their number equals the rank of $D_R(a,b)$ over every field. Left: the centred disk, with $2R+1-\lfloor \sqrt 2R\rfloor =4$ corners. Right: the quarter shift, whose folded distances form a lattice of spacing $\tfrac 12$ and which has $4R-\lfloor \sqrt 8R\rfloor =6$ corners.

**Example 2.2.** For the centred disk $D_5(0,0)$, the nonnegative row distances $i=0,1,2,3,4,5$ have column intervals $|j|\le \lfloor \sqrt {25-i^2}\rfloor$, giving positive row lengths $11,9,9,9,7,1$. There are four distinct lengths ($1,7,9,11$), so $\operatorname{rank} _{\mathbb{F}} D_5(0,0)=4$ over every field ${\mathbb{F}}$.

### 2.2 Exact ranks at special centres

Write $m = \lfloor \sqrt {8}R\rfloor$ throughout this section, so $\lfloor \sqrt {2}R\rfloor = \lfloor m/2\rfloor$ and $\operatorname{round} (\sqrt {2}R) = \lceil m/2\rceil$ (because $\sqrt {2}R$ is irrational: writing $\sqrt {2}R=k+\theta$ with $k\in {\mathbb{Z}}$ and $\theta \in (0,1)$ gives $m=2k$ when $\theta <1/2$ and $m=2k+1$ when $\theta >1/2$).

**Proposition 2.3 (Uniform-spacing placements).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$,

$$
\begin{align*}
\operatorname{rank} _{\mathbb{F}} D_R(0,0) &= 2R+1-\lfloor \sqrt {2}R\rfloor , \\ \operatorname{rank} _{\mathbb{F}} D_R(1/4,1/4) &= 4R-\lfloor \sqrt {8}R\rfloor , \\ \operatorname{rank} _{\mathbb{F}} D_R(1/2,1/2) &= 2R-\lfloor \sqrt {2}R\rfloor .
\end{align*}
$$

**Proof.** At $(0,0)$, deleting duplicate rows and columns at equal distance leaves distances $0,1,\dots ,R$. At $(1/4,1/4)$, discarding the empty outer index $-R$ (at distance $R+\tfrac 14$) leaves the $2R$ distinct distances $\tfrac 14,\tfrac 34,\dots ,R-\tfrac 14$; doubling all distances and the radius gives $\tfrac 12,\tfrac 32,\dots ,2R-\tfrac 12$ inside radius $2R$. At $(1/2,1/2)$, deduplicating leaves distances $\tfrac 12,\tfrac 32,\dots ,R-\tfrac 12$, since $(R-\tfrac 12)^2+\tfrac 14\le R^2<(R+\tfrac 12)^2+\tfrac 14$.

In all three cases the deduplicated array has indices $0,1,\dots ,L$ and membership test

$$
(i+\gamma )^2+(j+\gamma )^2\le \tilde R^2, \qquad (L,\gamma ,\tilde R)\in \bigl \{(R,0,R),\ (2R-1,\tfrac 12,2R),\ (R-1,\tfrac 12,R)\bigr \}.
$$

The last occupied column in row $i$ is $h_i=\lfloor f(i)\rfloor$, where $f(x)=\sqrt {\tilde R^2-(x+\gamma )^2}-\gamma$. One checks directly that $\gamma ^2+(L+\gamma )^2\le \tilde R^2<\gamma ^2+(L+1+\gamma )^2$ in all three cases (for $\gamma =\tfrac 12$, $\tfrac 14+(\tilde R-\tfrac 12)^2=\tilde R^2-\tilde R+\tfrac 12\le \tilde R^2$ since $\tilde R\ge 1$), so $h_0=L$; by symmetry $(L,0)$ is occupied, so every row $0\le i\le L$ is nonempty ($h_i\ge 0$).

Because $-f'(t)=(t+\gamma )/\sqrt {\tilde R^2-(t+\gamma )^2}$ is strictly increasing on $[0,L)$, the real drops $f(i)-f(i+1)=\int _i^{i+1}(-f'(t))\,dt$ strictly increase with $i$. If $h_i-h_{i+1}\ge 2$, then $f(i)-f(i+1)>h_i-(h_{i+1}+1)\ge 1$, whence $f(k)-f(k+1)>1$ and therefore $h_k-h_{k+1}\ge 1$ for every $k>i$. Thus no repeat ($h_k=h_{k+1}$) can occur after any drop of size at least $2$.

Consider the sequence $i+h_i$ for $0\le i\le L$. It starts at $0+h_0=L$, increases by $1$ on each repeat, stays constant on drops of $1$, and decreases on drops of at least $2$. Since no repeat occurs after any decrease, its maximum $M=\max _{0\le i\le L}(i+h_i)$ equals $L$ plus the total number of repeats. By Lemma 2.1, the rank is the number of distinct values among $h_0\ge h_1\ge \dots \ge h_L\ge 0$, which is

$$
(L+1)-(\text {number of repeats}) = 2L+1-M.
$$

To compute $M=\max \{i+j : 0\le i,j\le L,\ (i+\gamma )^2+(j+\gamma )^2\le \tilde R^2\}$, put $s=i+j+2\gamma \in {\mathbb{Z}}$. The disk inequality becomes

$$
s^2+(i-j)^2 = 2\bigl ((i+\gamma )^2+(j+\gamma )^2\bigr )\le 2\tilde R^2,
$$

so $s\le s_0:=\lfloor \sqrt {2}\tilde R\rfloor$. Conversely, $0\le s_0-2\gamma \le 2L$ holds in all three cases: $s_0\ge 1\ge 2\gamma$ since $\tilde R\ge 1$, while $s_0\le 2R$ for $(R,0,R)$, $s_0-1\le 4R-3<4R-2$ for $(2R-1,\tfrac 12,2R)$, and $s_0-1\le 2R-2$ for $(R-1,\tfrac 12,R)$ (checking $R=1$ directly and using $\sqrt {2}R<2R-1$ for $R\ge 2$). Choosing $i=\lfloor (s_0-2\gamma )/2\rfloor$ and $j=\lceil (s_0-2\gamma )/2\rceil$ gives $0\le i\le j\le L$ with $i+j=s_0-2\gamma$ and $(i-j)^2\le 1$. Since $2\tilde R^2$ is not a perfect square, $2\tilde R^2-s_0^2\ge 1\ge (i-j)^2$, so $(i,j)$ is occupied. Hence $M=\lfloor \sqrt {2}\tilde R\rfloor -2\gamma$, and substituting $(L,\gamma ,\tilde R)$ into $2L+1-M$ yields all three formulas. □

**Remark 2.4 (Boundary-pixel equivalence and OEIS entries).** Let $B$ be the number of lattice points in $D_R(0,0)$ having at least one $4$-neighbour outside $D_R(0,0)$, and let $r=\operatorname{rank} _{\mathbb{F}} D_R(0,0)$. For every integer $R\ge 1$,

$$
B = 4(2R+1-r) = 4\lfloor \sqrt {2}R\rfloor .
$$

Indeed, in the closed first quadrant $[0,R]^2$, each of the $R+1$ rows has a unique east-exposed disk point, each of the $R+1$ columns has a unique north-exposed disk point, and their intersection consists precisely of the $r$ maximal points, so their union has size $2R+2-r$; reflecting across both axes counts the four axial tips $(\pm R,0),(0,\pm R)$ twice, giving $B=4(2R+2-r)-4=4(2R+1-r)$. Thus the centred rank formula is equivalent to Bob de Boisvilliers’s boundary-pixel count $4\lfloor \sqrt {2}R\rfloor$ on OEIS A001951 [21], and on $[-R,R]^2$ the centred matrix has nullity $\lfloor \sqrt {2}R\rfloor$ (so over ${\mathbb{R}}$ the fraction of its eigenvalues equal to zero tends to $1/\sqrt {2}$). In the OEIS, the sequences $4R-\lfloor \sqrt {8}R\rfloor$ and $2R-\lfloor \sqrt {2}R\rfloor$ match A195178 [23] and A195119 [22] without geometric comments. The new rank results below concern general sub-pixel centres and the extremes over translations.

**Table 1:** Rank of the centred and quarter-shifted lattice disk indicator matrices over any field ${\mathbb{F}}$.

| Radius $R$ | $\operatorname{rank} _{\mathbb{F}} D_R(0,0)$ | $\operatorname{rank} _{\mathbb{F}} D_R(1/4,1/4)$ | Ratio |
| --- | --- | --- | --- |
| $5$ | $4$ | $6$ | $1.500$ |
| $10$ | $7$ | $12$ | $1.714$ |
| $100$ | $60$ | $118$ | $1.967$ |
| $1{,}000$ | $587$ | $1{,}172$ | $1.997$ |

**Proposition 2.5 (Rank at $(0,1/2)$).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$, with $m=\lfloor \sqrt {8}R\rfloor$,

$$
\operatorname{rank} _{\mathbb{F}} D_R(0,1/2) = 2R-\lceil m/2\rceil = 2R-\operatorname{round} (\sqrt {2}R).
$$

**Proof.** At $(0,1/2)$, rows $i=\pm R$ are empty because $R^2+(1/2)^2>R^2$. Deduplicating leaves $R$ distinct row distances $x_i=i$ ($0\le i\le R-1$) and $R$ distinct column distances $y_j=j+\tfrac 12$ ($0\le j\le R-1$). The last occupied column in row $i$ is $h_i=\lfloor f(i)\rfloor$, where $f(x)=\sqrt {R^2-x^2}-\tfrac 12$. Here $h_0=R-1$ (as $(R-\tfrac 12)^2<R^2<(R+\tfrac 12)^2$) and $h_{R-1}\ge 0$ (as $(R-1)^2+\tfrac 14\le R^2$). By the same concavity argument as in Proposition 2.3, $M=\max _{0\le i\le R-1}(i+h_i)$ equals $(R-1)+(\text {number of repeats})$, so $\operatorname{rank} _{\mathbb{F}} D_R(0,1/2)=2R-1-M$.

Setting the odd integers $s=2i+2j+1$ and $d=2i-(2j+1)$, the disk inequality $(2i)^2+(2j+1)^2\le 4R^2$ becomes $s^2+d^2\le 8R^2$. Thus $s\le m$, and since $s$ is odd, $s\le s_{\max }:=2\lceil m/2\rceil -1\le m$. Conversely, $s_{\max }^2\equiv 1\pmod 8$ while $8R^2\equiv 0\pmod 8$, so $8R^2-s_{\max }^2\ge 7>1$. Choosing $d\in \{-1,1\}$ so that $s_{\max }+d\equiv 0\pmod 4$ and setting $i=(s_{\max }+d)/4$, $j=(s_{\max }-d-2)/4$ gives integers $i,j\ge 0$ (since $s_{\max }\ge 1$, with $d=-1$ when $s_{\max }=1$) satisfying $(2i)^2+(2j+1)^2=(s_{\max }^2+1)/2\le 4R^2$, hence $i,j\le R-1$. Therefore $M=(s_{\max }-1)/2=\lceil m/2\rceil -1$ and $\operatorname{rank} _{\mathbb{F}} D_R(0,1/2)=2R-\lceil m/2\rceil$. □

**Remark 2.6 (Kulpa’s diagonal steps).** For an integer radius $R\ge 1$ and integer centre, Kulpa’s Freeman circle rounds the first-octant intercept $\sqrt {R^2-j^2}$ to the nearest integer [17, Eq. (55)]. His number of diagonal steps around the full circle is $s=4(2R-\lfloor 2\alpha \rfloor )$, where $\alpha =(1+\sqrt {8R^2-1})/4$ [17, Eqs. (8), (23)]. Since $8R^2$ is a nonsquare integer, $\lfloor \sqrt {8R^2-1}\rfloor =m$. Thus $\lfloor 2\alpha \rfloor =\lfloor (1+m)/2\rfloor =\lceil m/2\rceil$, so Proposition 2.5 gives $s/4=\operatorname{rank} _{\mathbb{F}} D_R(0,1/2)$ over every field.

Notice that $\operatorname{rank} _{\mathbb{F}} D_R(0,1/2)=\operatorname{rank} _{\mathbb{F}} D_R(1/2,1/2)$ when $m$ is even, and $\operatorname{rank} _{\mathbb{F}} D_R(0,1/2)=\operatorname{rank} _{\mathbb{F}} D_R(1/2,1/2)-1$ when $m$ is odd.

**Proposition 2.7 (Real-radius closed forms at $(0,0)$ and $(1/4,1/4)$).** Let $\rho \ge 0$ be a real radius and ${\mathbb{F}}$ be any field.

- **(a)** Writing $n=\lfloor \rho ^2\rfloor$, we have $D_\rho (0,0)=D_{\sqrt {n}}(0,0)$ and

  $$
  \operatorname{rank} _{\mathbb{F}} D_\rho (0,0) = 2\lfloor \sqrt {n}\rfloor +1-\lfloor \sqrt {2n}\rfloor .
  $$
- **(b)** If $\rho <1/\sqrt {8}$, then $D_\rho (1/4,1/4)=0$. Otherwise, $\operatorname{rank} _{\mathbb{F}} D_\rho (1/4,1/4)=2L+2-s_{\max }$, where $L\ge 0$ is the largest integer with $(2L+1)^2+1\le 16\rho ^2$ and $s_{\max }\ge 1$ is the largest integer with $s^2+{\mathbf{1}}\{s\text { even}\}\le 8\rho ^2$.

**Proof.** (a) Since $i^2+j^2\in {\mathbb{Z}}$, $i^2+j^2\le \rho ^2\iff i^2+j^2\le n$. The concavity proof of Proposition 2.3 applies with $L=\lfloor \sqrt {n}\rfloor$, $\gamma =0$, and $\tilde R=\sqrt {n}$, yielding $\operatorname{rank} _{\mathbb{F}} D_{\sqrt {n}}(0,0)=2L+1-M$ with $M=\max \{i+j : i^2+j^2\le n\}$. Put $s=\lfloor \sqrt {2n}\rfloor$. If $s$ is even, $i=j=s/2$ gives $i^2+j^2=s^2/2\le n$; if $s$ is odd, then $s^2\equiv 1\pmod 2$ whereas $2n$ is even, so $s^2\le 2n-1$ and $i=(s-1)/2$, $j=(s+1)/2$ give $i^2+j^2=(s^2+1)/2\le n$. In both cases $i^2+j^2\le n$ implies $0\le i\le j\le L$, so $M=\lfloor \sqrt {2n}\rfloor$.

(b) For $\rho <1/\sqrt {8}$, the closest lattice point $(0,0)$ has squared distance $1/8>\rho ^2$. Otherwise, doubling distances gives $(i+\tfrac 12)^2+(j+\tfrac 12)^2\le 4\rho ^2$ on $0\le i,j\le L$ with $h_0=L$, so Proposition 2.3’s concavity step gives $\operatorname{rank} =2L+1-M=2L+2-s_{\max }$, where $s=i+j+1$ satisfies $s^2+(i-j)^2\le 8\rho ^2$. Since $i-j\equiv s-1\pmod 2$, the minimum of $(i-j)^2$ at fixed $s$ is ${\mathbf{1}}\{s\text { even}\}$; any balanced pair $(i,j)$ achieving $s^2+{\mathbf{1}}\{s\text { even}\}\le 8\rho ^2$ has $i\ge 0$ and $(j+\tfrac 12)^2\le 4\rho ^2-\tfrac 14$, hence $j\le L$ automatically. □

**Observation 2.8 (Non-integer radii).** Computational grid searches over $\rho \in \{1.0,1.1,\dots ,60.0\}$ on the centre grid $\{0,1/40,\dots ,1/2\}^2$ show that the quarter shift does *not* maximise rank at every non-integer radius (it is beaten at $114$ of $591$ radii tested, for instance at $\rho =2.2$ and $\rho =1.1$). Thus the exact maximality of $(1/4,1/4)$ in Theorem 2.9 genuinely uses the integrality of $R$.

### 2.3 Maximum rank over all translations

**Theorem 2.9 (Quarter-shift maximum).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$,

$$
\max _{(a,b)\in {\mathbb{R}} ^2}\operatorname{rank} _{\mathbb{F}} D_R(a,b) = \operatorname{rank} _{\mathbb{F}} D_R(1/4,1/4) = 4R-\lfloor \sqrt {8}R\rfloor .
$$

**Proof.** By symmetry, take $(a,b)\in \Omega =[0,1/2]^2$ and write $m=\lfloor \sqrt {8}R\rfloor$. For $R=1$ we have $m=2$ and $4R-m=2$; since $D_1(a,b)$ is supported in $[-1,1]^2$ and at $a=0$ rows $\pm 1$ are equal while for $a>0$ row $-1$ is empty, at most two distinct nonempty rows exist, so $\operatorname{rank} _{\mathbb{F}} D_1(a,b)\le 2$. Assume henceforth that $R\ge 2$.

Retain the $2R$ rows $i\in \{-R+1,\dots ,R\}$ and the $2R$ columns $j\in \{-R+1,\dots ,R\}$. Every omitted index is either empty (distance $>R$) or, when $a=0$ or $b=0$, duplicates index $+R$ (distance $R$), so this $2R\times 2R$ submatrix has the same rank as $D_R(a,b)$. Sorted by distance to $a$, the $2R$ row distances are $a,1-a,1+a,2-a,\dots ,R-a$, which with zero-based index $i\in \{0,\dots ,2R-1\}$ read

$$
x_i = \frac {i}{2}+\frac {1}{4}+(-1)^i u, \qquad y_j = \frac {j}{2}+\frac {1}{4}+(-1)^j v,
$$

where $u=a-\tfrac 14\in [-\tfrac 14,\tfrac 14]$ and $v=b-\tfrac 14\in [-\tfrac 14,\tfrac 14]$.

Since $R\ge 2$, we have $5\le m\le 4R-2$ (as $\sqrt {8}R<3R\le 4R-2$). We claim there exists a pair $(i,j)\in \{0,\dots ,2R-1\}^2$ with $i+j=m-1$ such that $x_i+y_j\le m/2$ and $|x_i-y_j|\le 1$:

- If $m=2k$ is even, then $3\le k\le 2R-1$, so $(k-1,k)$ and $(k,k-1)$ lie in $\{0,\dots ,2R-1\}^2$. Their values of $x_i+y_j$ are $m/2\pm (-1)^{k-1}(u-v)$, which average $m/2$, so at least one is $\le m/2$. Both satisfy $|x_i-y_j|\le \tfrac 12+|u|+|v|\le 1$.
- If $m=2k+1$ is odd, then $2\le k\le 2R-2$, so $(k,k)$, $(k-1,k+1)$, and $(k+1,k-1)$ all lie in $\{0,\dots ,2R-1\}^2$. At $(k,k)$, $x_k+y_k=m/2+(-1)^k(u+v)$ and $|x_k-y_k|=|u-v|\le \tfrac 12\le 1$; if $(-1)^k(u+v)\le 0$, take $(k,k)$. Otherwise $(-1)^{k+1}(u+v)<0$, so both $(k-1,k+1)$ and $(k+1,k-1)$ have $x_i+y_j<m/2$. Their differences are $-1+w$ and $1+w$ with $w=(-1)^{k+1}(u-v)$ satisfying $|w|\le \tfrac 12$; hence whichever sign opposes $w$ gives $|x_i-y_j|\le 1$.

Because squares modulo $8$ are $0,1,4$ and $8R^2-m^2>0$ by irrationality of $\sqrt {8}R$, we have $8R^2-m^2\ge 4$. Consequently, for the chosen pair $(i,j)$,

$$
2(x_i^2+y_j^2) = (x_i+y_j)^2+(x_i-y_j)^2 \le \frac {m^2}{4}+1 \le 2R^2,
$$

so $x_i^2+y_j^2\le R^2$. Because both axes are sorted by distance, every cell in the leading $(i+1)\times (j+1)$ block is occupied by $1$. This all-ones block has rank $1$. Adding back the remaining $2R-i-1$ rows and $2R-j-1$ columns raises the rank by at most $1$ each, yielding

$$
\operatorname{rank} _{\mathbb{F}} D_R(a,b) \le 1+(2R-i-1)+(2R-j-1) = 4R-(i+j+1) = 4R-m.
$$

Proposition 2.3 shows that $(1/4,1/4)$ attains $4R-m$. □

Because rank is a boundary quantity (Lemma 2.1), shifting the centre by a fixed distance $\delta$ nearly doubles the rank from $(0,0)$ to $(1/4,1/4)$ (Table 1) while altering only the $O_\delta (R)$ lattice points within $\delta$ of the circumference—a vanishing $O_\delta (1/R)$ fraction of the $(2R+1)^2$ box (at $R=1{,}000$, $1{,}429$ of $4{,}004{,}001$ entries).

### 2.4 Minimum rank over all translations

**Theorem 2.10 (Global minimum at $(0,1/2)$).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$,

$$
\min _{(a,b)\in {\mathbb{R}} ^2}\operatorname{rank} _{\mathbb{F}} D_R(a,b) = \operatorname{rank} _{\mathbb{F}} D_R(0,1/2) = 2R-\operatorname{round} (\sqrt {2}R) = 2R-\lceil m/2\rceil .
$$

*Proof sketch.* Reduce by symmetry and transposition to $0\le b\le a\le \tfrac 12$, and count maximal points of the folded quarter disk $P_{a,b}(R)$ via Lemma 2.1. Extract one unit-spaced sublattice $X_a^-=\{k+1-a:k\in {\mathbb{Z}} _{\ge 0}\}\subseteq X_a$ of row distances and one unit-spaced sublattice $Y_b^+=\{\ell +b:\ell \in {\mathbb{Z}} _{\ge 0}\}\subseteq Y_b$ of column distances, and split both at the $45^\circ$ diagonal $R/\sqrt {2}$. Beyond the diagonal the quarter-circle boundary $f(t)=\sqrt {R^2-t^2}$ has slope steeper than $-1$, so consecutive points of $X_a^-\cap (R/\sqrt {2},R-a]$ strictly drop the maximal column height and produce $N_x$ distinct maximal points below the diagonal; symmetrically, $Y_b^+\cap (R/\sqrt {2},R-1+b]$ produces $N_y$ distinct maximal points above the diagonal, disjoint from the first set. Whenever the two first-overshoot distances $\delta _x,\delta _y\in (0,1]$ past $R/\sqrt {2}$ satisfy $\delta _x+\delta _y\ge 1$, the pre-diagonal lattice point $(x_{-1},y_{-1})$ lies in $P_{a,b}(R)$ yet cannot be dominated by any point from either steep-region family, contributing one additional maximal point near the diagonal. Summing the counts forces $|\max P_{a,b}(R)|>2R-m/2-1$.

**Proof.** By translation, reflection, and transposition ($D_R(a,b)^{\mathsf{T}} =D_R(b,a)$), assume $0\le b\le a\le \tfrac 12$. For $R=1$, $m=2$ and $2R-\lceil m/2\rceil =1$; since $a^2+b^2\le \tfrac 12\le 1$, entry $(0,0)$ is $1$, so $\operatorname{rank} _{\mathbb{F}} D_1(a,b)\ge 1$. Assume $R\ge 2$.

Write $P=P_{a,b}(R)$ and use the maximal-point reformulation $\operatorname{rank} _{\mathbb{F}} D_R(a,b)=|\max P|$ of Lemma 2.1, together with $Y(x)$ and $X(y)$. Put $a'=1-a\in [\tfrac 12,1]$, and consider the unit-spaced subsets

$$
X_a^- = \{k+a' : k\in {\mathbb{Z}} _{\ge 0}\}\subseteq X_a, \quad Y_b^+ = \{\ell +b : \ell \in {\mathbb{Z}} _{\ge 0}\}\subseteq Y_b, \quad X_a^+ = \{k+a : k\in {\mathbb{Z}} _{\ge 0}\}\subseteq X_a
$$

(noting $k+a'=|(k+1)-a|\in X_a$, $\ell +b=|(-\ell )-b|\in Y_b$, and $k+a=|(-k)-a|\in X_a$). Set $x_{\mathrm {top}}=R-1+a'=R-a\in X_a^-$ and $y_{\mathrm {top}}=R-1+b\in Y_b^+$. Both lie in $P$ paired with the minimum opposite coordinate: since $0\le b\le a\le \tfrac 12$ and $R\ge 2$,

$$
\begin{align*}
x_{\mathrm {top}}^2+b^2 &= R^2-2Ra+a^2+b^2 \le R^2-4a+2a^2 = R^2-2a(2-a)\le R^2, \\ a^2+y_{\mathrm {top}}^2 &\le \tfrac 14+(R-\tfrac 12)^2 = R^2-R+\tfrac 12 < R^2.
\end{align*}
$$

Split $X_a^-$ and $Y_b^+$ at the $45^\circ$ diagonal $R/\sqrt {2}$ by defining

$$
\begin{align*}
x_0 &= \min \{x\in X_a^- : x>R/\sqrt {2}\}, & x_{-1} &= x_0-1, & \delta _x &= x_0-R/\sqrt {2}\in (0,1], \\ y_0 &= \min \{y\in Y_b^+ : y>R/\sqrt {2}\}, & y_{-1} &= y_0-1, & \delta _y &= y_0-R/\sqrt {2}\in (0,1].
\end{align*}
$$

Because $R\ge 2$, we have $R/\sqrt {2}\ge \sqrt {2}>1\ge a',b$, so $x_{-1}\in X_a^-$ and $y_{-1}\in Y_b^+$, with $x_{-1},y_{-1}\le R/\sqrt {2}$. Moreover $x_{-1}\le R/\sqrt {2}<R+a'=x_{\mathrm {top}}+1$ and $x_{\mathrm {top}}-x_{-1}\in {\mathbb{Z}}$, so $x_{-1}\le x_{\mathrm {top}}$, and identically $y_{-1}\le y_{\mathrm {top}}$. The steep-region subsets

$$
T_x = X_a^-\cap (R/\sqrt {2},\,x_{\mathrm {top}}], \qquad T_y = Y_b^+\cap (R/\sqrt {2},\,y_{\mathrm {top}}]
$$

therefore have exact cardinalities

$$
\begin{align*}
N_x &= |T_x| = x_{\mathrm {top}}-x_0+1 = R+(1-a)-\frac {R}{\sqrt {2}}-\delta _x \ge 0, \\ N_y &= |T_y| = y_{\mathrm {top}}-y_0+1 = R+b-\frac {R}{\sqrt {2}}-\delta _y \ge 0.
\end{align*}
$$

Let $f(t)=\sqrt {R^2-t^2}$ on $[0,R]$. For any consecutive pair $x,x+1\in T_x$, we have $f'(t)=-t/\sqrt {R^2-t^2}<-1$ on $(x,x+1)$ because $t>R/\sqrt {2}$, so the Mean Value Theorem gives $f(x)-f(x+1)>1$. Since $x+1\le x_{\mathrm {top}}$ and $(x_{\mathrm {top}},b)\in P$, we have $f(x+1)\ge b$. Hence $y=\max \{y'\in Y_b^+ : y'\le f(x)\}$ exists and satisfies $f(x+1)<f(x)-1<y\le f(x)$, forcing $Y(x)\ge y>f(x+1)\ge Y(x+1)$. Thus $Y(\cdot )$ is strictly decreasing on $T_x$, yielding a subset

$$
M_x = \bigl \{(X(Y(x)),Y(x)) : x\in T_x\bigr \} \subseteq \max P
$$

of size $N_x$. Every $(x^*,y^*)\in M_x$ satisfies $y^*\le f(x)<R/\sqrt {2}<x\le x^*$. Symmetrically, for any consecutive $y,y+1\in T_y$, $f(y)-f(y+1)>1$ and $f(y+1)\ge a$ (as $(a,y_{\mathrm {top}})\in P$), so $X_a^+$ contains a point in $(f(y+1),f(y)]$ and $X(\cdot )$ is strictly decreasing on $T_y$. This yields

$$
M_y = \bigl \{(X(y),Y(X(y))) : y\in T_y\bigr \} \subseteq \max P
$$

of size $N_y$, with $x^*<R/\sqrt {2}<y^*$ for every $(x^*,y^*)\in M_y$. In particular $M_x\cap M_y=\emptyset$.

Now suppose $\delta _x+\delta _y\ge 1$. Since $x_{-1},y_{-1}\le R/\sqrt {2}$, we have $(x_{-1},y_{-1})\in P$. Because $P$ is finite, there exists $(x^*,y^*)\in \max P$ dominating $(x_{-1},y_{-1})$, i.e. $x^*\ge x_{-1}$ and $y^*\ge y_{-1}$. Expanding gives

$$
x_0^2+y_{-1}^2 = \Bigl (\frac {R}{\sqrt {2}}+\delta _x\Bigr )^2+\Bigl (\frac {R}{\sqrt {2}}-(1-\delta _y)\Bigr )^2 = R^2+\sqrt {2}R(\delta _x+\delta _y-1)+\delta _x^2+(1-\delta _y)^2 > R^2,
$$

strictly because $\delta _x+\delta _y\ge 1$ and $\delta _x>0$. Hence $(x_0,y_{-1})\notin P$, so every $x\in T_x$ (having $x\ge x_0$) satisfies $Y(x)<y_{-1}\le y^*$, whence $(x^*,y^*)\notin M_x$. Symmetrically,

$$
x_{-1}^2+y_0^2 = R^2+\sqrt {2}R(\delta _x+\delta _y-1)+(1-\delta _x)^2+\delta _y^2 > R^2,
$$

so every $(x',y')\in M_y$ has $x'<x_{-1}\le x^*$, whence $(x^*,y^*)\notin M_y$. Thus $(x^*,y^*)\in \max P\setminus (M_x\cup M_y)$.

Put $\chi ={\mathbf{1}}\{\delta _x+\delta _y\ge 1\}$ and $\eta =(\delta _x+\delta _y)-\chi$. Since $\delta _x,\delta _y\in (0,1]$, we have $\eta \le 1$ in both cases ($\delta _x+\delta _y<1$ and $1\le \delta _x+\delta _y\le 2$). Also $1-a+b\ge \tfrac 12$, and $\sqrt {2}R<(m+1)/2$ strictly by irrationality of $\sqrt {8}R$. Therefore

$$
\begin{align*}
\operatorname{rank} _{\mathbb{F}} D_R(a,b) &= |\max P| \ge N_x+N_y+\chi = 2R-\sqrt {2}R+(1-a+b)-\eta \\ &\ge 2R-\sqrt {2}R-\tfrac 12 > 2R-\frac {m}{2}-1.
\end{align*}
$$

If $m=2k$ is even, $2R-\tfrac {m}{2}-1=(2R-\lceil m/2\rceil )-1$; if $m=2k-1$ is odd, $2R-\tfrac {m}{2}-1=(2R-\lceil m/2\rceil )-\tfrac 12$. Since $\operatorname{rank} _{\mathbb{F}} D_R(a,b)$ is an integer, $\operatorname{rank} _{\mathbb{F}} D_R(a,b)\ge 2R-\lceil m/2\rceil$ in both cases. Equality is attained at $(0,1/2)$ by Proposition 2.5. □

**Remark 2.11 (Additive identity linking maximum, minimum, and half-shift ranks).** Combining Propositions 2.3 and 2.5 with Theorems 2.9 and 2.10 yields an exact additive identity at every positive integer radius $R\ge 1$ and over every field ${\mathbb{F}}$:

$$
\operatorname{rank} _{\mathbb{F}} D_R(1/4,1/4) = \operatorname{rank} _{\mathbb{F}} D_R(0,1/2) + \operatorname{rank} _{\mathbb{F}} D_R(1/2,1/2),
$$

that is, the maximum rank equals the minimum rank plus the half-shift rank. Indeed, writing $m=\lfloor \sqrt {8}R\rfloor$, we have $\lfloor m/2\rfloor +\lceil m/2\rceil =m$ for every integer $m$, so $(2R-\lceil m/2\rceil )+(2R-\lfloor m/2\rfloor )=4R-m$.

### 2.5 Faces of the circle arrangement

For fixed integer $R\ge 1$, the circles $C_p=\{z\in {\mathbb{R}} ^2 : \|z-p\|_2=R\}$ ($p\in {\mathbb{Z}} ^2$) decompose $\Omega =[0,1/2]^2$ into a planar arrangement of vertices ($0$-faces), open circular arcs and boundary segments ($1$-faces), and open $2$-cells on each of which the lattice-point set $L(z)=\{p\in {\mathbb{Z}} ^2 : \|z-p\|_2\le R\}$ is constant.

**Proposition 2.12 (Arrangement faces and boundary non-maximality).** Let $R\ge 1$ be an integer.

- **(a)** The centres $(1/2,1/2)$, $(0,1/2)$, $(1/2,0)$, and $(1/4,1/4)$ lie on no circle $C_p$ ($p\in {\mathbb{Z}} ^2$), and therefore always lie in open $2$-cells of the circle arrangement in ${\mathbb{R}} ^2$.
- **(b)** Every open $1$-face of the arrangement in $\Omega$ (whether an open circular arc in $(0,1/2)^2$ or an open boundary segment of $\partial \Omega$) has the exact same lattice-point set, and hence the same matrix $D_R$ and rank, as an adjacent open $2$-cell.
- **(c)** For $R\ge 3$, no centre $(a,b)\in \partial \Omega$ attains the maximum rank $4R-m$. For $R\in \{1,2\}$, the unique point on $\partial \Omega$ attaining $4R-m$ is $(0,0)$.

**Proof.** (a) A point $(a,b)$ lies on $C_{(i,j)}$ iff $(i-a)^2+(j-b)^2=R^2$. Clearing denominators gives: at $(1/2,1/2)$, $(2i-1)^2+(2j-1)^2=4R^2$, impossible modulo $4$ ($1+1\equiv 2\not \equiv 0$); at $(0,1/2)$ (or $(1/2,0)$), $4i^2+(2j-1)^2=4R^2$, impossible modulo $4$ ($0+1\equiv 1\not \equiv 0$); at $(1/4,1/4)$, $(4i-1)^2+(4j-1)^2=16R^2$, impossible modulo $8$ ($1+1\equiv 2\not \equiv 0$).

(b) On an open circular arc $e\subset C_p\cap (0,1/2)^2$, every $z\in e$ satisfies $\|z-p\|_2=R$ and $\|z-q\|_2\ne R$ for all $q\ne p$. Moving into the adjacent $2$-cell $F_{\mathrm {in}}$ on the interior side of $C_p$ makes $\|z'-p\|_2<R$ while preserving the sign of $\|z'-q\|_2-R$ for all $q\ne p$. Because our disk is closed, $p$ belongs to both $L(e)$ and $L(F_{\mathrm {in}})$, so $L(e)=L(F_{\mathrm {in}})$. An open boundary segment $e\subset \partial \Omega$ contains no arrangement vertex, so it meets no circle $C_q$; hence $L(e)=L(F)$ for its unique adjacent $2$-cell $F$.

(c) At $(0,0)$, Propositions 2.3 and 2.5 give

$$
(4R-m)-\operatorname{rank} _{\mathbb{F}} D_R(0,0) = 2R-1-(m-\lfloor m/2\rfloor ) = 2R-1-\lceil m/2\rceil .
$$

This equals $0$ for $R=1,2$ ($m=2,5$), and for $R\ge 3$ satisfies $2R-1-\lceil m/2\rceil >(2-\sqrt {2})R-\tfrac 32>0$. For any other point $(a,b)\in \partial \Omega$, by symmetry either $a=\tfrac 12$ (at most $R$ distinct nonempty row distances $\tfrac 12,\dots ,R-\tfrac 12$) or $a=0$ and $b>0$ (rows $i=\pm R$ are empty since $R^2+b^2>R^2$, leaving at most $R$ distinct row distances $0,\dots ,R-1$). By Lemma 2.1, $\operatorname{rank} _{\mathbb{F}} D_R(a,b)\le R$, whereas $4R-m>(4-\sqrt {8})R>R$ for every $R\ge 1$. □

Boundary centres never attain the maximum once $R\ge 3$ (Proposition 2.12(c)). The minimum, in contrast, cannot be confined to the interior of $\Omega$.

**Theorem 2.13 (Minimising cells touch the boundary).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$, every open $2$-cell $F$ of the circle arrangement in $\Omega =[0,1/2]^2$ on which $\operatorname{rank} _{\mathbb{F}} D_R$ equals the global minimum $2R-\operatorname{round} (\sqrt {2}R)$ satisfies $\overline {F}\cap \partial \Omega \ne \emptyset$.

*Proof idea.* The full proof is in Appendix A. Folded distances to $b$ come in close pairs: $k-b$ and $k+b$ if $b$ is near $0$, and $n+b$ and $n+1-b$ if $b$ is near $\tfrac 12$. By symmetry, suppose that $b$ is at least as close to $\{0,\tfrac 12\}$ as $a$ is. At a centre of minimum rank, the maximal points of a single unit-spaced sublattice of $X_a\times Y_b$ already account for the whole rank, so no further maximal point can be accommodated. This forbids a maximal point at the lower height of a close pair, except possibly in the column $R-a$. Without the exception, the segment from $(a,b)$ to the nearer of the edges $b=0$ and $b=\tfrac 12$ crosses no circle $C_p$. With it, a curve running between the circles $C_{(R,k)}$ and $C_{(R,-k)}$ to their intersection on $b=0$ crosses none.

## 3 Asymptotic Rank at Every Centre

### 3.1 The uniform slope theorem

For $a\in (0,1/2)$, the folded distance set $X_a$ partitions into two unit-spaced residue classes:

$$
X_a^{(1)} = \{k+a : k\ge 0\}, \qquad X_a^{(2)} = \{k-a : k\ge 1\} = \bigl ((1-a)+{\mathbb{Z}} \bigr )\cap [0,\infty ).
$$

The successor in $X_a$ of any $x\in X_a^{(1)}$ lies at distance $1-2a$, and the successor of any $x\in X_a^{(2)}$ lies at distance $2a$. At the endpoints $a\in \{0,1/2\}$, the two classes coincide: we keep one nonempty unit-spaced class with gap $1$ and one empty class with gap $0$. We record the two gaps as a $2$-tuple (list with multiplicity)

$$
G_a = (2a,\ 1-2a), \qquad H_b = (2b,\ 1-2b).
$$

Multiplicity is essential: at $a=1/4$, $G_{1/4}=(1/2,1/2)$ has two equal entries, corresponding to two distinct residue classes of $X_{1/4}$.

**Theorem 3.1 (Uniform slope theorem).** There exists an absolute constant $C>0$ such that for every real radius $\rho \ge 1$, every $(a,b)\in \Omega =[0,1/2]^2$, and every field ${\mathbb{F}}$,

$$
\bigl |\operatorname{rank} _{\mathbb{F}} D_\rho (a,b) - c(a,b)\,\rho \bigr | \le C\rho ^{2/3},
$$

where the continuous slope function $c:\Omega \to {\mathbb{R}}$ is given by

$$
c(a,b) = 4 - \sum _{g\in G_a}\sum _{h\in H_b}\sqrt {g^2+h^2}.
$$

At the corners $a,b\in \{0,1/2\}$ we obtain $c(a,b)=4-(0+1+1+\sqrt {2})=2-\sqrt {2}$, while at $(1/4,1/4)$ we obtain $c(1/4,1/4)=4-4\sqrt {1/2}=4-\sqrt {8}$, matching Section 2. The $\rho ^{2/3}$ error exponent is the classical van der Corput second-derivative exponent (as in the Gauss circle problem); sharpening this exponent was not pursued.

**Proof.** By Lemma 2.1, $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)=|\max P_{a,b}(\rho )|$. Put $f(x)=\sqrt {\rho ^2-x^2}$ and $t(x)=-f'(x)=x/f(x)$ on $[0,\rho )$.

*Step 1: Exact count by class pairs.* Partition $P_{a,b}(\rho )$ across the four pairs of residue classes (one from $X_a$ with residue $u\in [0,1)$ and successor gap $g\in G_a$, one from $Y_b$ with residue $v\in [0,1)$ and successor gap $h\in H_b$). An empty class contributes $0$ maximal points and has $g=0$ or $h=0$, which also contributes $0$ to the main integral below (since $g+h-\sqrt {g^2+h^2}=0$ whenever $gh=0$). Fix a pair of nonempty classes, so $g,h\in (0,1]$.

A point $(x,y)$ in this class pair with $x\in [0,\rho ]$, $y\ge 0$ lies in $\max P_{a,b}(\rho )$ iff $y\le f(x)$, the next column excludes $x$ (i.e. $y+h>f(x)$), and the next row excludes $y$ (i.e. $x+g>\rho$ or $y>f(x+g)$).

- Rows with $\rho -g<x\le \rho$: since $g\le 1$ and the $x$-class is unit-spaced, at most one such $x$ exists; in that row, $y$ must still lie in $(f(x)-h,f(x)]$ of length $h\le 1$, which contains at most one element of $v+{\mathbb{Z}}$. Hence rows with $x>\rho -g$ contribute at most $1=O(1)$.
- Rows with $0\le x\le \rho -g$: here $A(x):=\max \{f(x+g),\,f(x)-h\}$ satisfies $0\le f(x+g)\le A(x)\le f(x)$, so any $y\in v+{\mathbb{Z}}$ with $A(x)<y\le f(x)$ automatically satisfies $y>0$ and lies in $Y_b$. The exact number of maximal points in row $x$ from this class pair is therefore

  $$
  \lfloor f(x)-v\rfloor - \lfloor A(x)-v\rfloor .
  $$

Summing over all four class pairs counts every point of $\max P_{a,b}(\rho )$ once, up to an $O(1)$ boundary error.

*Step 2: Main term and sawtooth split.* Write $\psi (z)=\{z\}-\tfrac 12$, so $\lfloor z\rfloor =z-\tfrac 12-\psi (z)$. Setting $\Delta (x)=f(x)-f(x+g)$ gives $f(x)-A(x)=\min \{\Delta (x),h\}$, so the contribution of the class pair over $x\in (u+{\mathbb{Z}} )\cap [0,\rho -g]$ is

$$
\sum _x \min \{\Delta (x),h\} - \sum _x \psi \bigl (f(x)-v\bigr ) + \sum _x \psi \bigl (A(x)-v\bigr ).
$$

*Step 3: Evaluation of the main term.* Because $f$ is concave on $[0,\rho ]$, $\Delta (x)=\int _x^{x+g}t(s)\,ds$ is nondecreasing, and hence $\varphi (x):=\min \{\Delta (x),h\}$ is nondecreasing with values in $[0,1]$. Let $x_1<\dots <x_N$ be the unit-spaced points of $(u+{\mathbb{Z}} )\cap [0,\rho -g]$. (If $N=0$, then $\rho -g<1$ and both the sum and the integral below are $O(1)$.) Extend $\varphi$ by its endpoint values to $[-1,\rho -g+1]$; monotonicity gives $\int _{x_n-1}^{x_n}\varphi \le \varphi (x_n)\le \int _{x_n}^{x_n+1}\varphi$, so

$$
\int _{x_1-1}^{x_N}\varphi \le \sum _{n=1}^N\varphi (x_n) \le \int _{x_1}^{x_N+1}\varphi .
$$

Since $0\le x_1<1$, $\rho -g-1<x_N\le \rho -g$, and $0\le \varphi \le 1$, both integrals differ from $\int _0^{\rho -g}\varphi$ by at most $1$. Moreover, because $t$ is increasing, $g\,t(x)\le \Delta (x)\le g\,t(x+g)$, so

$$
\int _0^{\rho -g}\min \{g\,t(x),h\}\,dx \le \int _0^{\rho -g}\varphi (x)\,dx \le \int _g^{\rho }\min \{g\,t(s),h\}\,ds.
$$

Each bound differs from $I(g,h):=\int _0^\rho \min \{g\,t(x),h\}\,dx$ by at most $gh\le 1$. Substituting $x=\rho \sin \theta$ and setting $\theta _0=\arctan (h/g)$ yields

$$
\begin{align*}
I(g,h) &= \rho \int _0^{\pi /2}\min \{g\sin \theta ,\,h\cos \theta \}\,d\theta \\ &= \rho \left (g(1-\cos \theta _0)+h(1-\sin \theta _0)\right ) = \rho \bigl (g+h-\sqrt {g^2+h^2}\bigr ).
\end{align*}
$$

Summing over all four pairs $(g,h)\in G_a\times H_b$ and using $\sum _{g\in G_a}g=\sum _{h\in H_b}h=1$ gives

$$
\sum _{g\in G_a}\sum _{h\in H_b}\bigl (g+h-\sqrt {g^2+h^2}\bigr ) = 2\sum _{g\in G_a}g + 2\sum _{h\in H_b}h - \sum _{g,h}\sqrt {g^2+h^2} = c(a,b),
$$

so the combined main term is $c(a,b)\rho +O(1)$ with an absolute implied constant.

*Step 4: Uniform* $O(\rho ^{2/3})$ *bound on the sawtooth sums.* Since $\Delta$ is nondecreasing, $A(x)$ equals $f(x+g)$ on an initial subinterval of $[0,\rho -g]$ and equals $f(x)-h$ on the complementary final subinterval. Splitting $\sum _x\psi (A(x)-v)$ at that switch point reduces all sawtooth terms to three sums (per class pair) of the form

$$
\Sigma = \sum _{x_n\in (u+{\mathbb{Z}} )\cap J}\psi \bigl (F(x_n)\bigr ), \qquad F(x)=\sqrt {\rho ^2-(x+s)^2}-w,
$$

where $J\subseteq [0,\rho -s]$ is an interval, $s\in [0,1]$, $u\in [0,1)$, and $w\in {\mathbb{R}}$. We bound $|\Sigma |=O(\rho ^{2/3})$ uniformly in $s,w,u,J$.

If $\rho <2$, then $J$ has length less than $2$ and contains at most $2$ points of $u+{\mathbb{Z}}$, so $|\Sigma |\le 1$. Assume $\rho \ge 2$. Write $t=\rho -(x+s)\in [0,\rho ]$. Points with $t<2$ occupy a subinterval of length at most $2$, so at most $2$ points of $(u+{\mathbb{Z}} )\cap J$ have $t<2$; removing them changes $\Sigma$ by at most $1$. Partition the remaining range $t\in [2,\rho ]$ into dyadic bands

$$
B_k = \bigl \{x : \rho -(x+s)\in (H_k/2,\,H_k]\bigr \}, \qquad H_k = 2^{-k}\rho ,
$$

for $0\le k\le K:=\lfloor \log _2(\rho /2)\rfloor$ (so $H_K\in [2,4)$ and $H_K/2\ge 1$; the leftover interval $t\in [0,H_K/2]\subset [0,2)$ is already excluded).

On $B_k$, setting $y=x+s=\rho -t$, we have $\rho ^2-y^2=t(2\rho -t)\in (\tfrac 12\rho H_k,\,2\rho H_k]$, so

$$
F''(x) = -\frac {\rho ^2}{(\rho ^2-y^2)^{3/2}}
$$

satisfies $\lambda _k\le |F''(x)|\le 8\lambda _k$, where $\lambda _k=2^{-3/2}\rho ^{1/2}H_k^{-3/2}$. Let $J'=J\cap \{x:t\ge 2\}$ and $J_k=J'\cap B_k$. Only the two end bands of $J'$ can have nonempty $J_k$ of length less than $1$; each such piece contributes at most one term.

We use van der Corput’s second-derivative test [10, Thm. 2.2]. If $|I|\ge 1$ and $g$ is real and twice continuously differentiable on the closure of the interval $I$, with $0<\lambda \le |g''|\le \alpha \lambda$, then $\bigl |\sum _{n\in I\cap {\mathbb{Z}} }e(g(n))\bigr |\ll \alpha |I|\lambda ^{1/2}+\lambda ^{-1/2}$, where $e(z)=e^{2\pi i z}$. Indeed, if $I$ contains two or more integers, apply the integer-endpoint version to $(\min (I\cap {\mathbb{Z}} ),\max (I\cap {\mathbb{Z}} )]$. In every case at most one term remains, absorbed since $1\le \max (\lambda ^{-1/2},|I|\lambda ^{1/2})$.

For $|J_k|\ge 1$ and integer $q\ge 1$ take $I=J_k-u$ and $g(x)=qF(x+u)$. Then $g$ is smooth on the closure of $I$, $q\lambda _k\le |g''|\le 8q\lambda _k$ and $|I|\le H_k/2$, giving

$$
\Bigl |\sum _{x_n\in J_k} e\bigl (qF(x_n)\bigr )\Bigr | \ll H_k(q\lambda _k)^{1/2} + (q\lambda _k)^{-1/2} \asymp q^{1/2}\rho ^{1/4}H_k^{1/4} + q^{-1/2}\rho ^{-1/4}H_k^{3/4}.
$$

Summing the geometric series over $0\le k\le K$ (dominated by $H_0=\rho$) and adding the $O(1)$ contribution from the at most two short endpoint bands gives, for the $N\le \rho +2$ retained points $x_1,\dots ,x_N\in (u+{\mathbb{Z}} )\cap J$ with $t\ge 2$,

$$
\Bigl |\sum _{n=1}^N e\bigl (qF(x_n)\bigr )\Bigr | \ll (q\rho )^{1/2} + (\rho /q)^{1/2} + 1.
$$

If $N=0$, $\Sigma =O(1)$. Otherwise, for any integer cutoff $Q\ge 1$, the Erdős–Turán inequality [16, Ch. 2, Thm. 2.5, p. 112] bounds the discrepancy $D_N$ of the sequence $(\{F(x_n)\})_{n=1}^N$ by

$$
\begin{align*}
N D_N &\ll \frac {N}{Q} + \sum _{q=1}^Q\frac {1}{q}\Bigl |\sum _{n=1}^N e\bigl (qF(x_n)\bigr )\Bigr | \\ &\ll \frac {\rho }{Q} + \sum _{q=1}^Q\left (\frac {\rho ^{1/2}}{q^{1/2}}+\frac {\rho ^{1/2}}{q^{3/2}}+\frac {1}{q}\right ) \ll \frac {\rho }{Q} + (Q\rho )^{1/2} + \rho ^{1/2} + \log Q + 1.
\end{align*}
$$

The function $\phi (z)=z-\tfrac 12$ on $[0,1]$ has total variation ${\mathrm{TV}} (\phi )=1$ and mean $0$, with $\phi (\{F(x_n)\})=\psi (F(x_n))$. By Koksma’s inequality [16, Ch. 2, Thm. 5.1, p. 143] together with $D_N^*\le D_N$ [16, Ch. 2, Thm. 1.3],

$$
\Bigl |\sum _{n=1}^N\psi \bigl (F(x_n)\bigr )\Bigr | \le {\mathrm{TV}} (\phi )\,N D_N^* \le N D_N.
$$

Choosing $Q=\lceil \rho ^{1/3}\rceil$ yields $|\Sigma |\ll \rho ^{2/3}$ uniformly in $s,w,u,J$. Combining Steps 1–4 over all four class pairs completes the proof. □

### 3.2 Extremal geometry, localisation, and average rank

Figure 2 displays the slope function $c(a,b)$ on $\Omega =[0,1/2]^2$: a concave dome peaking uniquely at $(1/4,1/4)$ and dropping linearly into each of the four corners. For comparison at a finite radius, Figure 3 plots the exact rank $\operatorname{rank} _{\mathbb{F}} D_{40}(a,b)$ across $\Omega$ and along the diagonal $a=b$ against the leading term $40\,c(a,a)$.

![Contour plot of the asymptotic rank slope c(a,b), highest at the quarter shift and lowest at the four corners](main2x-149fae21.svg)

**Figure 2:** The asymptotic slope $c(a,b)=4-\sum _{g\in G_a}\sum _{h\in H_b}\sqrt {g^2+h^2}$, with $G_a=(2a,1-2a)$ and $H_b=(2b,1-2b)$, over the reduced centres $[0,\tfrac 12]^2$. Contours are drawn at $0.7,0.8,\dots ,1.1$. The slope is concave, with unique maximum $4-\sqrt 8\approx 1.172$ at the quarter shift (round dot) and minimum $2-\sqrt 2\approx 0.586$ attained exactly at the four corners $\{0,\tfrac 12\}^2$ (squares), so the ratio of extremes is $2$.

![Grey-scale map of the exact rank divided by 40 at radius 40 as the centre varies, highest around the quarter shift](main3x-3562d54d.svg)

![Step plot of the exact rank at radius 40 for centres (a,a), rising to 47 near a = 1/4, against the smooth curve 40 c(a,a)](main4x-4233fc47.svg)

**Figure 3:** Exact rank against the centre at radius $R=40$ (closed disk on $\mathbb Z^2$, uncropped, $0/1$ entries; rank over any field, computed as the number of distinct nonempty rows). (a) $\operatorname {rank}D_{40}(a,b)/40$ at the centres of a $40\times 40$ grid of cells covering $[0,\tfrac 12]^2$, on the same grey scale as Figure 2; the raw rank extremes on this grid are $24$ and $47$ (normalised $0.600$ and $1.175$; the latter lies just above the grey-scale ceiling $4-\sqrt 8$ and is drawn at full intensity). (b) Along the diagonal $a=b$ (dashed in (a)), sampled at $400$ cell centres: the rank (solid) against $40\,c(a,a)$ (dashed). The quarter shift attains the maximum $4R-\lfloor \sqrt 8R\rfloor =47$; at this radius the rank differs from $c(a,b)R$ by less than $7$ at every centre of the grid in (a).

**Theorem 3.2 (Consequences of the uniform slope theorem).** Let $c$ be the slope function of Theorem 3.1 on $\Omega =[0,1/2]^2$, and let ${\mathbb{F}}$ be any field.

- **(a)** Unique maximiser and localisation. For all $(a,b)\in \Omega$, $c(a,b)\le 4-\sqrt {8}$ with equality if and only if $(a,b)=(1/4,1/4)$. Near $(1/4,1/4)$,

  $$
  c\bigl (\tfrac 14+u,\tfrac 14+v\bigr ) = 4-\sqrt {8}-4\sqrt {2}(u^2+v^2) + O(|u|^3+|v|^3),
  $$

  so the Hessian at $(1/4,1/4)$ is $-8\sqrt {2}\,I$. Consequently, every centre $(a,b)\in \Omega$ maximising $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)$ for real $\rho \ge 1$ lies within distance $O(\rho ^{-1/6})$ of $(1/4,1/4)$ (for integer radii, Subsection 3.3 sharpens this localisation radius to $O(R^{-1/2})$ and shows that the maximising set has diameter $\Theta (R^{-1/2})$).
- **(b)** Corner minimisers and near-minimiser localisation. The function $c$ is concave on $\Omega$, strictly concave on each edge of $\partial \Omega$, and satisfies $c(a,b)>2-\sqrt {2}$ for all $(a,b)\in \Omega \setminus \{0,1/2\}^2$, with linear growth away from each corner:

  $$
  c(a,b)-(2-\sqrt {2}) \ge \eta _2\operatorname{dist} \bigl ((a,b),\{0,1/2\}^2\bigr )
  $$

  for a constant $\eta _2>0$. Consequently, every centre $(a,b)\in \Omega$ with $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)\le \min _\Omega \operatorname{rank} _{\mathbb{F}} D_\rho + K\rho ^{2/3}$ lies within $O_K(\rho ^{-1/3})$ of $\{0,1/2\}^2$, and

  $$
  \lim _{\rho \to \infty }\frac {\max _{a,b}\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)}{\min _{a,b}\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)} = 2.
  $$
- **(c)** Average rank over uniform centres. For $(a,b)$ drawn uniformly from $\Omega =[0,1/2]^2$ (equivalently from $[0,1)^2$),

  $$
  {\mathbb{E}} _{(a,b)}\bigl [\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)\bigr ] = \Bigl (4-\frac {4}{3}\bigl (\sqrt {2}+\ln (1+\sqrt {2})\bigr )\Bigr )\rho + O(\rho ^{2/3}) \approx 0.9392171341\,\rho .
  $$

**Proof.** Observe first that $c(a,b)=c(\tfrac 12-a,b)=c(b,a)$ because $G_{1/2-a}$ is the same multiset as $G_a$.

(a) By the triangle (Minkowski) inequality in ${\mathbb{R}} ^2$,

$$
\sum _{g\in G_a}\sum _{h\in H_b}\|(g,h)\|_2 \ge \Bigl \|\sum _{g\in G_a}\sum _{h\in H_b}(g,h)\Bigr \|_2 = \|(2,2)\|_2 = \sqrt {8},
$$

with equality iff all four vectors $(g,h)$ are nonnegative scalar multiples of $(1,1)$, i.e. $g=h$ for every pair $(g,h)\in G_a\times H_b$. This forces $2a=1-2a=2b=1-2b$, hence $a=b=\tfrac 14$.

Write $a=\tfrac 14+u$, $b=\tfrac 14+v$, so $G_a=(\tfrac 12+2u,\tfrac 12-2u)$ and $H_b=(\tfrac 12+2v,\tfrac 12-2v)$. For small $\xi ,\zeta$,

$$
\begin{align*}
\sqrt {\bigl (\tfrac 12+\xi \bigr )^2+\bigl (\tfrac 12+\zeta \bigr )^2} &= \frac {1}{\sqrt {2}}\sqrt {1+2(\xi +\zeta )+2(\xi ^2+\zeta ^2)} \\ &= \frac {1}{\sqrt {2}}\Bigl (1+\xi +\zeta +\frac {(\xi -\zeta )^2}{2}\Bigr ) + O(|\xi |^3+|\zeta |^3).
\end{align*}
$$

Summing over the four sign choices $\xi =\pm 2u$, $\zeta =\pm 2v$ cancels all linear and $\xi \zeta$ cross terms and leaves $\sqrt {8}+\tfrac {1}{\sqrt {2}}\cdot 4\cdot \tfrac 12(4u^2+4v^2)+O(|u|^3+|v|^3)=\sqrt {8}+4\sqrt {2}(u^2+v^2)+O(|u|^3+|v|^3)$, giving the stated expansion and Hessian $-8\sqrt {2}\,I$.

Continuity of $c$, strict positivity of $c_{\max }-c$ away from $(1/4,1/4)$, the negative-definite Hessian at $(1/4,1/4)$, and compactness of $\Omega$ yield a constant $\eta _1>0$ such that $c_{\max }-c(a,b)\ge \eta _1\,d^2$ on $\Omega$, where $d=\|(a,b)-(1/4,1/4)\|_2$. If $(a,b)$ maximises $\operatorname{rank} _{\mathbb{F}} D_\rho$, then Theorem 3.1 gives

$$
c(a,b)\rho + C\rho ^{2/3} \ge \operatorname{rank} _{\mathbb{F}} D_\rho (a,b) \ge \operatorname{rank} _{\mathbb{F}} D_\rho (1/4,1/4) \ge c_{\max }\rho - C\rho ^{2/3},
$$

so $\eta _1 d^2\rho \le 2C\rho ^{2/3}$ and $d\le \sqrt {2C/\eta _1}\,\rho ^{-1/6}$.

(b) Each term $\sqrt {g^2+h^2}$ is the Euclidean norm of an affine function of $(a,b)$, hence convex; thus $c$ is concave on $\Omega$. Every point of $\Omega$ is a convex combination of the four corners $\{0,1/2\}^2$, where $c=2-\sqrt {2}=:c_{\min }$, so $c\ge c_{\min }$ everywhere. Any interior point $p\in (0,1/2)^2$ can be written as $p=(1-\lambda )(1/4,1/4)+\lambda q$ with $\lambda \in [0,1)$ and $q\in \partial \Omega$, whence $c(p)\ge (1-\lambda )c_{\max }+\lambda c_{\min }>c_{\min }$. On the edge $b=0$, $H_0=(0,1)$ gives

$$
c(a,0) = 3 - \sqrt {1+4a^2} - \sqrt {1+(1-2a)^2},
$$

whose second derivative $-4(1+4a^2)^{-3/2}-4(1+(1-2a)^2)^{-3/2}$ is strictly negative on $[0,1/2]$. Since $c(0,0)=c(1/2,0)=c_{\min }$, strict concavity forces $c(a,0)>c_{\min }$ for $0<a<1/2$. The remaining three edges follow by symmetry $c(a,b)=c(\tfrac 12-a,b)=c(b,a)$.

Near $(0,0)$, put $g=2a$, $h=2b\ge 0$. Expanding $\sqrt {g^2+(1-h)^2}=1-h+O(g^2+h^2)$, $\sqrt {(1-g)^2+h^2}=1-g+O(g^2+h^2)$, and $\sqrt {(1-g)^2+(1-h)^2}=\sqrt {2}-(g+h)/\sqrt {2}+O(g^2+h^2)$ yields

$$
\begin{align*}
c(a,b)-c_{\min } &= (g+h)\Bigl (1+\frac {1}{\sqrt {2}}\Bigr ) - \sqrt {g^2+h^2} + O(g^2+h^2) \\ &\ge \frac {g+h}{\sqrt {2}} + O(g^2+h^2) \ge \sqrt {2}\,\|(a,b)\|_2 + O(a^2+b^2).
\end{align*}
$$

By symmetry the same linear lower bound holds near all four corners. Combining these local bounds with continuity and strict positivity of $c-c_{\min }$ on the compact complement of small corner neighbourhoods gives $\eta _2>0$ with $c(a,b)-c_{\min }\ge \eta _2\operatorname{dist} ((a,b),\{0,1/2\}^2)$ on $\Omega$. If $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)\le \min _\Omega \operatorname{rank} _{\mathbb{F}} D_\rho +K\rho ^{2/3}$, Theorem 3.1 gives

$$
c(a,b)\rho - C\rho ^{2/3} \le \operatorname{rank} _{\mathbb{F}} D_\rho (a,b) \le \operatorname{rank} _{\mathbb{F}} D_\rho (0,0)+K\rho ^{2/3} \le c_{\min }\rho +(K+C)\rho ^{2/3},
$$

hence $\operatorname{dist} ((a,b),\{0,1/2\}^2)\le \frac {K+2C}{\eta _2}\rho ^{-1/3}$. Finally, $\max _\Omega \operatorname{rank} _{\mathbb{F}} D_\rho /\min _\Omega \operatorname{rank} _{\mathbb{F}} D_\rho =(c_{\max }\rho +O(\rho ^{2/3}))/(c_{\min }\rho +O(\rho ^{2/3}))\to (4-\sqrt {8})/(2-\sqrt {2})=2$.

(c) When $(a,b)$ is uniform on $[0,1/2]^2$, each of the four pairs $(g,h)\in G_a\times H_b$ is individually uniform on $[0,1]^2$. By symmetry about $x=y$ and polar coordinates,

$$
\int _0^1\int _0^1\sqrt {x^2+y^2}\,dx\,dy = 2\int _0^{\pi /4}\int _0^{\sec \theta } r^2\,dr\,d\theta = \frac {2}{3}\int _0^{\pi /4}\sec ^3\theta \,d\theta = \frac {1}{3}\bigl (\sqrt {2}+\ln (1+\sqrt {2})\bigr ).
$$

Hence ${\mathbb{E}} [c(a,b)]=4-\tfrac 43(\sqrt {2}+\ln (1+\sqrt {2}))$. For fixed $\rho$, the matrix $D_\rho (a,b)$ with $(a,b)\in [0,1]^2$ is determined by finitely many conditions $\|(a,b)-p\|_2\le \rho$, so its rank is a bounded Borel function of the centre; by the reflections and translations of Section 1, its averages over $[0,1/2]^2$ and $[0,1)^2$ agree. Integrating the uniform bound $|\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)-c(a,b)\rho |\le C\rho ^{2/3}$ over $[0,1/2]^2$ yields the claim. □

### 3.3 Exact geometry of the maximising set

Returning to the default convention of integer radii $R\ge 1$ on ${\mathbb{Z}} ^2$ and $(a,b)\in \Omega =[0,1/2]^2$, put $m=\lfloor \sqrt {8}R\rfloor$, $\theta _R=\sqrt {8}R-m\in (0,1)$, and define the field-independent *maximising set*

$$
\mathcal {M}_R = \bigl \{(a,b)\in \Omega : \operatorname{rank} _{\mathbb{F}} D_R(a,b) = 4R-m\bigr \}.
$$

Write $(a,b)=(\tfrac 14+u,\tfrac 14+v)$ with $(u,v)\in [-\tfrac 14,\tfrac 14]^2$, and define the parity-aligned diagonal coordinates $(w_+,w_-)=(u+v,u-v)$ if $m$ is even and $(u-v,u+v)$ if $m$ is odd, with $W_\pm =|w_\pm |$. Then $\max (W_+,W_-)=|u|+|v|$, $u^2+v^2=\tfrac 12(W_+^2+W_-^2)$, and the rectangle $W_+<A$, $W_-<B$ has area $2AB$ and Euclidean diameter $\sqrt {2(A^2+B^2)}$. Put

$$
\Delta _- = 8R^2-m^2 \in {\mathbb{Z}} _{\ge 4}, \qquad \Delta _+ = (m+1)^2-8R^2 \in {\mathbb{Z}} _{\ge 1}
$$

(when $m$ is odd, $\Delta _-\equiv 7\pmod 8$ gives $\Delta _-\ge 7$ and $\Delta _+\ge 4$). Factoring $\Delta _-=\theta _R(\sqrt {8}R+m)$ and $\Delta _+=(1-\theta _R)(m+1+\sqrt {8}R)$ yields

$$
\theta _R > \frac {1}{\sqrt {2}R}, \qquad 1-\theta _R > \frac {1}{4\sqrt {2}R+1}. \tag{1}
$$

As in Theorem 2.9, sorting rows and columns $\{-R+1,\dots ,R\}$ by distance gives a $2R\times 2R$ submatrix of equal rank with distances $x_i=\tfrac {i}{2}+\tfrac 14+(-1)^i u$ and $y_j=\tfrac {j}{2}+\tfrac 14+(-1)^j v$ ($0\le i,j\le 2R-1$). Let $c_i=\max \bigl (\{-1\}\cup \{j : x_i^2+y_j^2\le R^2\}\bigr )$ be the last occupied column index in sorted row $i$, and symmetrically let $r_j$ be the last occupied row index in sorted column $j$.

**Lemma 3.3 (Exact deficit identity and characterisation of $\mathcal {M}_R$).** For every integer $R\ge 1$, $(a,b)\in \Omega$, field ${\mathbb{F}}$, and $k\in \{0,\dots ,2R-1\}$ with $c_k\ge 0$,

$$
\begin{align*}
\operatorname{rank} _{\mathbb{F}} D_R(a,b) &= 4R-(k+c_k+1)-(2R-1-c_0)-{\mathbf{1}}_{c_{2R-1}=-1}\\ &\quad -\sum _{i=0}^{k-1}\max (c_i-c_{i+1}-1,0) -\sum _{i=k}^{2R-2}{\mathbf{1}}_{c_i=c_{i+1}}.
\end{align*}
$$

Consequently, for $R\ge 2$, $(a,b)\in \mathcal {M}_R$ iff there exists $k\in \{\lfloor m/2\rfloor -1,\lfloor m/2\rfloor ,\lfloor m/2\rfloor +1\}$ with $c_k\ge 0$ such that: (i) $c_0=2R-1$ and $c_{2R-1}\ge 0$; (ii) $i+c_i\le m-1$ for all $0\le i\le 2R-1$ (i.e. $x_i^2+y_j^2>R^2$ on $i+j=m$), with $k+c_k=m-1$; and (iii) $c_i-c_{i+1}\le 1$ for $0\le i\le k-1$ and $c_i-c_{i+1}\ge 1$ for $k\le i\le 2R-2$.

**Proof.** Put $i_{\max }=\max \{i\le 2R-1 : c_i\ge 0\}\ge k$. By Lemma 2.1, $\operatorname{rank} _{\mathbb{F}} D_R(a,b)=1+\sum _{i=0}^{i_{\max }-1}\min (c_i-c_{i+1},1)$. Substituting $\min (d,1)=d-\max (d-1,0)$ for $i<k$ and $\min (d,1)=1-{\mathbf{1}}_{d=0}$ for $k\le i<i_{\max }$ gives

$$
\operatorname{rank} _{\mathbb{F}} D_R(a,b) = 1+(c_0-c_k)+(i_{\max }-k)-\sum _{i=0}^{k-1}\max (c_i-c_{i+1}-1,0)-\sum _{i=k}^{i_{\max }-1}{\mathbf{1}}_{c_i=c_{i+1}}.
$$

If $i_{\max }<2R-1$, extending the final sum to $2R-2$ adds $2R-2-i_{\max }$ (since $c_{i_{\max }+1}=\dots =c_{2R-1}=-1$), replacing $i_{\max }-k$ by $(2R-1-k)-{\mathbf{1}}_{c_{2R-1}=-1}$; regrouping gives the identity. For $R\ge 2$, the proof of Theorem 2.9 supplies $k\in \{\lfloor m/2\rfloor -1,\lfloor m/2\rfloor ,\lfloor m/2\rfloor +1\}$ with $k+c_k\ge m-1$ (and $c_k\ge 1$). Any occupied $(i,j)$ on $i+j=m$ would give $\operatorname{rank} _{\mathbb{F}} D_R(a,b)\le 4R-(i+c_i+1)\le 4R-m-1$ via the identity at split index $i$; otherwise $k+c_k=m-1$ and the four nonnegative deficit terms vanish iff (i)–(iii) hold. □

On any diagonal $i+j=S$, expanding $2(x_i^2+y_j^2)=(x_i+y_j)^2+(x_i-y_j)^2$ gives

$$
2(x_i^2+y_j^2) = \Bigl (\frac {S+1}{2}+(-1)^i u+(-1)^j v\Bigr )^2 + \Bigl (\frac {i-j}{2}+(-1)^i u-(-1)^j v\Bigr )^2, \tag{2}
$$

where $(-1)^i u+(-1)^j v$ equals $(-1)^i w_+$ for $S\in \{m,m-2\}$ and $(-1)^i w_-$ for $S=m-1$, while $(-1)^i u-(-1)^j v$ takes the complementary coordinate.

**Lemma 3.4 (Unified diagonal double-drop bound).** Let $R\ge 12$, $(a,b)\in \mathcal {M}_R$, and $n\in \{m,m-1\}$. Put $D=8R^2-n^2$, with $W=W_-$ if $n=m$ and $W=W_+$ if $n=m-1$. Then $W<\max (65,\;8\sqrt {D}+17)/(4n)$.

**Proof.** Write $(w,\tilde w)=(w_-,w_+)$ for $n=m$ and $(w_+,w_-)$ for $n=m-1$, so $W=|w|$ and $|\tilde w|\le \tfrac 12$. Suppose $4nW\ge \max (65,8\sqrt {D}+17)$. For $d\equiv n\pmod 2$, set $i=(n-2-d)/2$ and $j=(n-2+d)/2$, so $(i,j+1)$ and $(i+1,j)$ lie on $S=n-1$ with $(-1)^i u+(-1)^{j+1}v=(-1)^i w$ and $(-1)^{i+1}u+(-1)^j v=-(-1)^i w$. Shifting $d$ by $2$ flips $(-1)^i$, so pick $d\equiv n\pmod 2$ with $(-1)^i w=-W$ in $(\sqrt {D}-2,\sqrt {D}+2]$ if $\sqrt {D}\ge 5$ and in $\{3,4,5,6\}$ if $\sqrt {D}<5$.

Then $3\le d\le \max (6,\sqrt {D}+2)$. For the split index $k\ge (m-3)/2$ of Lemma 3.3, $d\ge 3$ gives $i\le (m-5)/2\le k-1$. Moreover $4R-2-n<n-2$ ($R\ge 3$), and $\max (6,\sqrt {D}+2)<4R-2-n$ for $R\ge 12$, so $d\le 4R-2-n$, ensuring $0\le i<j<j+1\le 2R-1$. Indeed, put $x=\sqrt {R}$. For $n=m$, $D=\Delta _-<2\sqrt {8}R$ and $4R-2-m>(4-\sqrt {8})R-2>1.17R-2>6$, and $1.17x^2-32^{1/4}x-4>0$ for $x\ge \sqrt {12}$. For $n=m-1$, $m-1>\sqrt {8}R-2$ gives $D<4\sqrt {8}R$ and $4R-2-n>(4-\sqrt {8})R-1>1.17R-1>6$, and $1.17x^2-128^{1/4}x-3>0$ for $x\ge \sqrt {14}$; at $R=12,13$ directly, $D=128,127$ and $\sqrt {D}+2<13.4<14,15=4R-2-n$.

Evaluating (2) with $W^2\le \tfrac 14$, $|\tilde w|\le \tfrac 12$, $|x_i-y_{j+1}|\le \frac {d+2}{2}$, and $|x_{i+1}-y_j|\ge \frac {d-2}{2}>0$ gives

$$
2(x_i^2+y_{j+1}^2)-2R^2 \le \frac {(d+2)^2+1-D-4nW}{4}, \qquad 2(x_{i+1}^2+y_j^2)-2R^2 > \frac {(d-2)^2-D+4nW}{4}.
$$

Both numerators have the required signs: for $\sqrt {D}\ge 5$, $(d+2)^2+1-D\le 8\sqrt {D}+17\le 4nW$ and $D-(d-2)^2<8\sqrt {D}-16<4nW$; for $\sqrt {D}<5$, $d\le 6$ and $D\ge \Delta _-\ge 4$ give $(d+2)^2+1-D\le 61<65\le 4nW$ and $D-(d-2)^2<24<65\le 4nW$. Thus $x_i^2+y_{j+1}^2\le R^2<x_{i+1}^2+y_j^2$, forcing $c_i-c_{i+1}\ge 2$ at $i\le k-1$, contradicting Lemma 3.3(iii). □

**Theorem 3.5 (Outer box, diameter, and area upper bound for $\mathcal {M}_R$).** For every integer $R\ge 1$, every field ${\mathbb{F}}$, and every $(a,b)=(\tfrac 14+u,\tfrac 14+v)\in \mathcal {M}_R$:

- **(a)** $|u|+|v|<3/\sqrt {R}$, $\|(a,b)-(1/4,1/4)\|_2<3/\sqrt {R}$, and $\operatorname{diam} (\mathcal {M}_R)<6/\sqrt {R}$;
- **(b)** $W_+<3\min (R^{-1/2},1-\theta _R)$ (with $W_+<(\Delta _++5)/(4(m+1))$ for $R\ge 2$) and $W_-<8\sqrt {\theta _R/R}$ (with $W_-<9\sqrt {\Delta _-}/m$ for $R\ge 12$);
- **(c)** $\operatorname{area} (\mathcal {M}_R)\le 48\sqrt {\theta _R/R}\,\min (R^{-1/2},1-\theta _R)$.

**Proof.** (a) For $R\le 35$, $|u|+|v|\le \tfrac 12<3/\sqrt {35}$ and $\operatorname{diam} (\Omega )=1/\sqrt {2}<6/\sqrt {35}$. For $R\ge 36$ and $n\in \{m,m-1\}$, $D<4\sqrt {8}R$ and $n>0.98\sqrt {8}R$, so Lemma 3.4 gives $\max (W_+,W_-)<2.69/\sqrt {R}<3/\sqrt {R}$, whence $\|(u,v)\|_2\le |u|+|v|<2.69/\sqrt {R}<3/\sqrt {R}$ for every point of $\mathcal {M}_R$ and $\operatorname{diam} (\mathcal {M}_R)\le 5.38/\sqrt {R}<6/\sqrt {R}$.

(b) For $W_+$, $R=1$ is immediate ($\tfrac 12<3(3-\sqrt {8})$). For $R\ge 2$, Lemma 3.3(ii) and (2) require $\frac {\Delta _+}{4}+(m+1)(-1)^i w_++W_+^2+(\frac {i-j}{2}+(-1)^i w_-)^2>0$ on $i+j=m$. If $m=2\ell$ is even (so $R\ge 3$ and $4\le \ell \le 2R-2$), testing $(\ell ,\ell )$ (where $W_+^2+W_-^2\le \tfrac 14$) and whichever of $(\ell \pm 1,\ell \mp 1)$ gives $|x_i-y_j|=1-W_-\le 1$ yields $(m+1)W_+<\frac {\Delta _++5}{4}$; if $m=2\ell +1$ is odd ($2\le \ell \le 2R-2$), whichever of $(\ell ,\ell +1),(\ell +1,\ell )$ has $(-1)^i w_+=-W_+$ has $|x_i-y_j|\le 1$ and gives the same bound. Using $\Delta _+\ge 1$ and $\sqrt {8}R<m+1$ gives $W_+<\frac {3\Delta _+}{2(m+1)}<3(1-\theta _R)$, which with (a) proves the $W_+$ bound.

For $W_-$, $R\le 11$ follows from (1) ($8\sqrt {\theta _R/R}>0.61>\tfrac 12$). For $R\ge 12$, Lemma 3.4 at $n=m$ ($\sqrt {\Delta _-}\ge 2$) yields $W_-<\frac {65}{8}\frac {\sqrt {\Delta _-}}{m}<9\frac {\sqrt {\Delta _-}}{m}$; substituting $\Delta _-<2\sqrt {8}R\theta _R$ and $m>0.97\sqrt {8}R$ gives $W_-<8\sqrt {\theta _R/R}$.

(c) The rotated box of (b) has area

$$
2\cdot 3\min (R^{-1/2},1-\theta _R)\cdot 8\sqrt {\theta _R/R}=48\sqrt {\theta _R/R}\min (R^{-1/2},1-\theta _R).
$$

□

**Theorem 3.6 (Inner rectangle and matching lower bounds).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$, the rotated open rectangle

$$
\mathcal {R}_R = \left \{(\tfrac 14+u,\tfrac 14+v) : W_+ < \min \Bigl (\frac {1}{10\sqrt {R}},\;\frac {\Delta _+}{4(m+1)}\Bigr ),\quad W_- < \frac {\sqrt {\Delta _-}}{10m}\right \}
$$

is contained in $\mathcal {M}_R\cap (0,1/2)^2$. Consequently,

$$
\operatorname{area} (\mathcal {M}_R) \ge \operatorname{area} (\mathcal {R}_R) > 0.016\sqrt {\frac {\theta _R}{R}}\,\min \bigl (R^{-1/2},\,1-\theta _R\bigr ), \qquad \operatorname{diam} (\mathcal {M}_R) \ge \operatorname{diam} (\mathcal {R}_R) > \frac {0.08}{\sqrt {R}}.
$$

**Proof.** Put $\gamma =\tfrac {1}{10}$. For $R=1$ ($m=2$, $\Delta _-=4$, $\Delta _+=1$), every point of $\mathcal {R}_1=\{|u+v|<\tfrac {1}{12},\,|u-v|<\tfrac {1}{10}\}$ has support $\{(0,0),(1,0),(0,1)\}$ of rank $2=4R-m$, with $\operatorname{area} (\mathcal {R}_1)=\tfrac {1}{60}>0.016\sqrt {\theta _1}(1-\theta _1)$ and $\operatorname{diam} (\mathcal {R}_1)>0.18$.

Assume $R\ge 2$. Since $\sqrt {\Delta _-}/m<1/\sqrt {R}$ (direct at $R=2$; $\Delta _-<2\sqrt {8}R$ and $(\sqrt {8}R-1)^2>2\sqrt {8}R^2$ for $R\ge 3$), every point of $\mathcal {R}_R$ has $|u|+|v|=\max (W_+,W_-)<\gamma /\sqrt {R}<\tfrac {1}{14}$, so $a,b\in (\tfrac 16,\tfrac 13)$ and $c_0=2R-1$, $c_{2R-1}\ge 0$. We verify Lemma 3.3(ii)–(iii) at split index $k=\ell :=\lfloor m/2\rfloor$:

- *No point on* $i+j=m$ *and attainment at* $\ell$. By (2), $i+j=m$ gives $2(x_i^2+y_j^2)-2R^2\ge \frac {\Delta _+}{4}-(m+1)W_+>0$, so $i+c_i\le m-1$ everywhere. At $(\ell ,\ell -1)$ if $m=2\ell$ ($\Delta _-\ge 4$, $\sqrt {\Delta _-}\le \Delta _-/2$) and at $(\ell ,\ell )$ if $m=2\ell +1$ ($\Delta _-\ge 7$), (2) gives $2(x_\ell ^2+y_j^2)-2R^2\le -\frac {\Delta _-}{4}+mW_-+W_-^2+(\tfrac 12{\mathbf{1}}_{m\text { even}}+W_+)^2<-\frac {\Delta _-}{5}+\tfrac {1}{200}+(\tfrac 12+\tfrac {1}{10\sqrt {2}})^2{\mathbf{1}}_{m\text { even}}+\tfrac {1}{200}{\mathbf{1}}_{m\text { odd}}<0$. Hence $\ell +c_\ell =m-1$ with $c_\ell \in \{\ell -1,\ell \}$.
- *No drop* $\ge 2$ *before* $\ell$. Suppose $c_i-c_{i+1}\ge 2$ for some $0\le i\le \ell -1$, and put $j=c_{i+1}+1$. Then $x_i^2+y_{j+1}^2\le R^2<x_{i+1}^2+y_j^2$, $d:=j-i\ge c_\ell -\ell +2\ge 1$, and $S:=i+j+1\le m-1$. Subtracting the two disk inequalities via $x_{i+1}+x_i=i+1=(S+1-d)/2$ and $y_{j+1}+y_j=j+1=(S+1+d)/2$ yields

  $$
  d\bigl (\tfrac 12+(-1)^{i+1}u-(-1)^j v\bigr ) < (S+1)\bigl ((-1)^{i+1}u+(-1)^j v\bigr ).
  $$

  Since $|u|+|v|<\tfrac {1}{10}$, the left factor exceeds $\tfrac 25$, so $d<\tfrac 52(S+1)|(-1)^{i+1}u+(-1)^j v|$. If $S=m-1$, this factor is $W_-$, so $d<\tfrac 52 mW_-<\tfrac 14\sqrt {\Delta _-}$; (2) at $(i+1,j)$ then gives $2(x_{i+1}^2+y_j^2)-2R^2\le -\frac {\Delta _-}{4}+mW_-+W_-^2+(\frac {d-1}{2}+W_+)^2$, which is $<-\frac {\Delta _-}{5}+\frac {2\gamma ^2}{R}<0$ for $d=1$, and for $d\ge 2$ (where $\sqrt {\Delta _-}>8$, hence $W_+<\frac {\gamma }{8}\sqrt {\Delta _-}$ and $\frac {d-1}{2}+W_+<\frac {3\gamma }{2}\sqrt {\Delta _-}$) is $<(-\frac 14+\frac {\gamma }{2}+\frac {10\gamma ^2}{4})\Delta _-=-0.175\Delta _-<0$, contradiction. If $S\le m-2$, then $d<\tfrac 52 m\gamma /\sqrt {R}$, and $\frac {m^2}{4}-2R^2\le -1$ with $\sqrt {8}R-1<m<\sqrt {8}R$ gives

  $$
  2(x_{i+1}^2+y_j^2)-2R^2 \le \Bigl (\frac {m-1}{2}+\frac {\gamma }{\sqrt {R}}\Bigr )^2+\Bigl (\frac {d}{2}+\frac {\gamma }{\sqrt {R}}\Bigr )^2-2R^2 < -1.289R+0.283\sqrt {R}-0.16 < 0,
  $$

  contradiction.
- *No repeat from* $\ell$ *onward.* If $c_i=c_{i+1}=:j_0$ for some $\ell \le i\le 2R-2$, then $i\ge \ell +1$ (else $(\ell +1)+c_{\ell +1}=m$) and $j_0\le c_\ell -1\le \ell -1$, so $(i+1,j_0)$ inside and $(i,j_0+1)$ outside give $r_{j_0}-r_{j_0+1}\ge 2$ at $j_0\le \ell -1$, contradicting the previous bullet for the transposed centre $(1/4+v,1/4+u)\in \mathcal {R}_R$.

Thus $\mathcal {R}_R\subseteq \mathcal {M}_R$. For $R\ge 2$, $\Delta _->5.15R\theta _R$ gives $\sqrt {\Delta _-}/m>0.80\sqrt {\theta _R/R}$ and $\Delta _+>2\sqrt {8}R(1-\theta _R)$ with $m+1<3.33R$ gives $\Delta _+/(4(m+1))>0.42(1-\theta _R)$, yielding $\operatorname{area} (\mathcal {R}_R)=2AB>0.016\sqrt {\theta _R/R}\min (R^{-1/2},1-\theta _R)$ and $\operatorname{diam} (\mathcal {R}_R)\ge \sqrt {2}\max (A,B)>0.08/\sqrt {R}$ (using $B$ when $\theta _R\ge \tfrac 12$ and $A=\frac {1}{10\sqrt {R}}$ when $\theta _R<\tfrac 12$). □

**Corollary 3.7 (Exact scaling, Pell-type failure of $\Omega (1/R)$, and Cesàro mean).** For every integer $R\ge 1$ and every field ${\mathbb{F}}$, with $\theta _R=\{\sqrt {8}R\}$:

- **(a)** $0.08/\sqrt {R}<\operatorname{diam} (\mathcal {M}_R)<6/\sqrt {R}$, so $\operatorname{diam} (\mathcal {M}_R)=\Theta (R^{-1/2})$.
- **(b)** $0.016\,\sqrt {\theta _R/R}\,\min (R^{-1/2},1-\theta _R)<\operatorname{area} (\mathcal {M}_R)\le 48\,\sqrt {\theta _R/R}\,\min (R^{-1/2},1-\theta _R)$.
- **(c)** Universally, $0.00169\,R^{-3/2}<\operatorname{area} (\mathcal {M}_R)\le 48\,R^{-1}$. Along each of the four infinite Pell-type families $\Delta _+=1$ ($x^2-8R^2=1$), $\Delta _+=4$ ($y^2-2R^2=1$), $\Delta _-=4$ ($2R^2-y^2=1$), and $\Delta _-=7$ ($8R^2-x^2=7$, $R\ge 2$), $\operatorname{area} (\mathcal {M}_R)=\Theta (R^{-3/2})=o(1/R)$; hence $\liminf R\cdot \operatorname{area} (\mathcal {M}_R)=0$ and $0<\liminf R^{3/2}\operatorname{area} (\mathcal {M}_R)<\infty$.
- **(d)** For every fixed $\varepsilon \in (0,1/2)$, the radii with $\theta _R\in [\varepsilon ,1-\varepsilon ]$ have natural density $1-2\varepsilon$ and satisfy $\operatorname{area} (\mathcal {M}_R)=\Theta _\varepsilon (1/R)$ (no single constant $c>0$ gives $\operatorname{area} (\mathcal {M}_R)\ge c/R$ on a density-one set). Moreover,

  $$
  \frac {0.032}{3} \le \liminf _{N\to \infty }\frac {1}{N}\sum _{R=1}^N R\cdot \operatorname{area} (\mathcal {M}_R) \le \limsup _{N\to \infty }\frac {1}{N}\sum _{R=1}^N R\cdot \operatorname{area} (\mathcal {M}_R) \le 32.
  $$

**Proof.** Parts (a)–(b) combine Theorems 3.5 and 3.6. In (c), (1) bounds $\sqrt {\theta _R/R}\min (R^{-1/2},1-\theta _R)$ below by $2^{-5/4}R^{-3/2}$ for $\theta _R\le \tfrac 12$ and $((8+\sqrt {2})R^{3/2})^{-1}$ for $\theta _R>\tfrac 12$, giving $>0.00169\,R^{-3/2}$. On the four Pell families ($R=1,6,35,204,\dots$; $2,12,70,408,\dots$; $1,5,29,169,\dots$; and $2,4,11,23,64,\dots$, where $2\sqrt {8}R-1>7$ forces $x=m$; each family is infinite, since writing it as $x^2-8R^2\in \{1,4,-4,-7\}$ with $x=2y$ where appropriate, the map $(x,R)\mapsto (3x+8R,x+3R)$ preserves $x^2-8R^2$ and increases $R$, starting from $(3,1)$, $(6,2)$, $(2,1)$ and $(5,2)$), either $1-\theta _R$ or $\theta _R$ is $\Theta (1/R)$ while the other tends to $1$, so (b) gives $\operatorname{area} (\mathcal {M}_R)=\Theta (R^{-3/2})$.

In (d), Weyl equidistribution of $\theta _R=\{\sqrt {8}R\}$ gives density $1-2\varepsilon$ for $\theta _R\in [\varepsilon ,1-\varepsilon ]$ (where $\sqrt {\theta _R}\min (1,\sqrt {R}(1-\theta _R))\in [\sqrt {\varepsilon },1]$ for $R\ge \varepsilon ^{-2}$) and density $\eta$ for $\theta _R<\eta$ (where $R\cdot \operatorname{area} (\mathcal {M}_R)\le 48\sqrt {\eta }$). Finally, $\frac {1}{N}\sum _{R=1}^N\sqrt {\theta _R}\to \int _0^1\sqrt {t}\,dt=\tfrac 23$ yields the upper Cesàro bound $32$, and truncating to $\theta _R\le 1-\delta$ (for $R\ge \delta ^{-2}$) and letting $\delta \to 0^+$ yields $0.016\cdot \tfrac 23=0.032/3$. □

**Remark 3.8 (Asymmetry between $\theta _R\to 0^+$ and $\theta _R\to 1^-$).** The two diagonal widths reflect different obstructions: along $W_+$, the exclusion on $i+j=m$ shifts linearly against $\Delta _+\asymp R(1-\theta _R)$ until capped at $\Theta (R^{-1/2})$ by curvature on $i+j=m-2$; along $W_-$, a width exceeding a constant multiple of $\sqrt {\Delta _-}/m$ forces a double drop on $i+j=m-1$ at index difference $d\approx \sqrt {\Delta _-}$, giving width $\Theta (\sqrt {\Delta _-}/m)=\Theta (\sqrt {\theta _R/R})$.

## 4 Term Rank, Parity, Outlines, Annuli, and Elimination

We now allow arbitrary nonzero entries from a field ${\mathbb{F}}$ on the circular support (a *filling*) and crop $D_R(a,b)$ to its *minimal box*: the nonempty rows and nonempty columns. Recall that the *term rank* $\tau$ of a finite zero pattern is the maximum size of a matching (active entries in distinct rows and columns). Over any field with $|{\mathbb{F}} |\ge 3$, the maximum rank of a filling equals $\tau$ (Deaett [5]; Fang et al. [7] over ${\mathbb{R}}$; see Proposition 4.10), so a square $n\times n$ pattern admits an invertible filling (and is generically invertible over ${\mathbb{R}}$) if and only if $\tau =n$.

### 4.1 Term rank at every centre and parity alternation

Reducing $(a,b)$ to $\Omega =[0,1/2]^2$ and transposing if needed, we assume $0\le a\le b\le \tfrac 12$ (so $a=\operatorname{dist} (a,{\mathbb{Z}} )$ and $b=\operatorname{dist} (b,{\mathbb{Z}} )$).

**Theorem 4.1 (Term rank of the lattice disk).** Let $R\ge 1$ be an integer and $(a,b)\in \Omega$ with $0\le a\le b\le \tfrac 12$.

- **(a)** If $(a,b)\ne (0,0)$, then the minimal box of $D_R(a,b)$ has $2R$ columns and

  $$
  n_{\mathrm {row}} = \begin {cases} 2R & \text {if }b^2\le a(2R-a),\\ 2R-1 & \text {if }b^2> a(2R-a) \end {cases}
  $$

  rows, and its term rank is $\tau =n_{\mathrm {row}}$.
- **(b)** If $(a,b)=(0,0)$, then the minimal box is $(2R+1)\times (2R+1)$ and $\tau =2R$.

In particular, on its square minimal box at any symmetric centre $(a,a)\in {\mathbb{R}} ^2$, a lattice disk matrix admits an invertible filling over every field with $|{\mathbb{F}} |\ge 3$ (and is generically invertible over ${\mathbb{R}}$) if and only if $a\notin {\mathbb{Z}}$.

**Proof.** (b) For $(a,b)=(0,0)$, the minimal box is $[-R,R]^2$ of size $(2R+1)\times (2R+1)$. Rows $i=\pm R$ are supported solely in column $0$, so no matching can saturate both, giving $\tau \le 2R$. Conversely, matching row $i$ to column $R-i$ for $1\le i\le R$ and row $-i$ to column $i-R$ for $0\le i\le R-1$ selects $2R$ positions in distinct rows and distinct columns satisfying $|i|+|j|=R$, hence $i^2+j^2\le R^2$; thus $\tau =2R$.

(a) Assume $b>0$. Sort the row distances (with multiplicity) as $d_1(a)\le d_2(a)\le \dots$, where

$$
d_{2m+1}(a)=m+a, \qquad d_{2m+2}(a)=m+1-a \qquad (m\ge 0),
$$

which also lists $0,1,1,2,2,\dots$ when $a=0$. List column distances $d_\ell (b)$ identically. A row at distance $d$ is nonempty iff $d^2+b^2\le R^2$, and a column at distance $e$ is nonempty iff $a^2+e^2\le R^2$.

*Minimal box.* Both $d_{2R+1}(a)=R+a$ and $d_{2R+1}(b)=R+b$ are empty (since $b>0$, $(R+a)^2+b^2>R^2$ and $(R+b)^2>R^2$). Column $d_{2R}(b)=R-b$ is always nonempty because $a^2+(R-b)^2\le R^2\iff a^2+b^2\le 2Rb$, which holds since $a\le b\le \tfrac 12<R$ gives $a^2+b^2\le 2b^2\le b\le 2Rb$; hence there are always $2R$ nonempty columns. Row $d_{2R-1}(a)=R-1+a$ is always nonempty because $(R-1+a)^2+b^2\le R^2\iff b^2\le (1-a)(2R-1+a)$, which holds since $(1-a)(2R-1+a)\ge \tfrac 12\cdot 1>\tfrac 14\ge b^2$. Finally, row $d_{2R}(a)=R-a$ is nonempty iff $(R-a)^2+b^2\le R^2\iff b^2\le a(2R-a)$. Thus $n_{\mathrm {row}}\in \{2R-1,2R\}$ as stated.

*Matching criterion.* In a Ferrers board whose $n$ rows have decreasing lengths $\lambda _1\ge \lambda _2\ge \dots \ge \lambda _n$, a matching saturating all $n$ rows exists iff $\lambda _k\ge n+1-k$ for all $1\le k\le n$ (sufficiency: match row $k$ to column $n+1-k$; necessity: if $\lambda _k\le n-k$, then the $n-k+1$ rows $k,\dots ,n$ have all their neighbours inside the first $\lambda _k<n-k+1$ columns, violating Hall’s condition). Here this condition reads

$$
d_k(a)^2 + d_{n+1-k}(b)^2 \le R^2 \qquad (1\le k\le n).
$$

*Case* $n=2R-1$. For $k=2m+1$ ($0\le m\le R-1$), $n+1-k=2(R-1-m)+1$, so

$$
d_k(a)+d_{n+1-k}(b) = (m+a)+(R-1-m+b) = R-1+a+b \le R.
$$

For $k=2m+2$ ($0\le m\le R-2$), $n+1-k=2(R-2-m)+2$, so

$$
d_k(a)+d_{n+1-k}(b) = (m+1-a)+(R-1-m-b) = R-a-b \le R.
$$

Since nonnegative numbers summing to at most $R$ have squares summing to at most $R^2$, the matching criterion holds and $\tau =2R-1$.

*Case* $n=2R$ *(under* $b^2\le a(2R-a)$). For $k=2m+1$ ($0\le m\le R-1$), $n+1-k=2(R-1-m)+2$, so $d_k(a)+d_{n+1-k}(b)=(m+a)+(R-m-b)=R+a-b\le R$, giving $d_k^2+d_{n+1-k}^2\le R^2$. For $k=2m+2$ ($0\le m\le R-1$), $n+1-k=2(R-1-m)+1$, so

$$
q(m) := d_{2m+2}(a)^2 + d_{2(R-1-m)+1}(b)^2 = (m+1-a)^2 + (R-1-m+b)^2.
$$

As $q$ is convex in $m$, its maximum on $[0,R-1]$ occurs at $m=R-1$ or $m=0$. At $m=R-1$, $q(R-1)=(R-a)^2+b^2\le R^2$ by hypothesis. For $R=1$, $m=0$ coincides with $m=R-1$. For $R\ge 2$, at $m=0$ we need $(1-a)^2+(R-1+b)^2\le R^2$, equivalently $(1-a)^2+(1-b)^2\le 2R(1-b)$; since $1-a\le 1$ and $1-b\ge \tfrac 12$, we have $(1-a)^2+(1-b)^2\le 1+(1-b)\le 3(1-b)<4(1-b)\le 2R(1-b)$. Thus $\tau =2R$.

At $(a,a)$ with $a\in [0,1/2]$, the condition $a^2\le a(2R-a)$ holds whenever $a>0$ (as $2a^2\le 2Ra$), giving a $2R\times 2R$ minimal box with $\tau =2R$; for $a=0$ the box is $(2R+1)\times (2R+1)$ with $\tau =2R<2R+1$. The generic-invertibility equivalence follows from Proposition 4.10(b). □

**Proposition 4.2 (Symmetric and positive semidefinite fillings).** Consider symmetric centres $(a,a)$ with $a\in [0,1/2]$ and integer radius $R\ge 1$.

- **(a)** Generic real symmetric fillings of $D_R(a,a)$ attain the term rank $\tau =2R$.
- **(b)** If $R\ge 2$, or if $R=1$ and $a<1-1/\sqrt {2}$, then no real symmetric filling of $D_R(a,a)$ is positive semidefinite.

**Proof.** (a) List the row and column distances in the common order $d_1(a)\le d_2(a)\le \dots$ of Theorem 4.1, and take the principal submatrix on the first $2R$ indices: the whole minimal box if $a>0$, and the box without one tip row and the corresponding tip column if $a=0$. The proof of Theorem 4.1 shows that $d_k(a)^2+d_{2R+1-k}(a)^2\le R^2$ for $1\le k\le 2R$ (at $a=0$ the two distances sum to $R$), so all positions $(k,2R+1-k)$ are active. These positions are symmetric under transposition, and the matrix with $1$ there and $0$ elsewhere is a symmetric permutation matrix, of determinant $\pm 1$. Hence the determinant of this submatrix is not identically zero on the real symmetric matrices supported on the disk, so generic symmetric fillings have rank at least $2R$, and no filling has rank above $\tau =2R$.

(b) In a real symmetric positive semidefinite matrix, a zero diagonal entry forces its entire row to vanish (via $a_{ii}a_{jj}-a_{ij}^2\ge 0$). By Theorem 4.1, the row at distance $R-a$ is nonempty, yet its diagonal entry lies at distance $\sqrt {2}(R-a)$ from $(a,a)$. Under either hypothesis ($R\ge 2$, since $R-\tfrac 12>R/\sqrt {2}$, or $R=1$ with $a<1-1/\sqrt {2}$), we have $2(R-a)^2>R^2$, so that diagonal entry is $0$ and no positive semidefinite filling exists. □

Theorem 4.1 also explains how parity of the dimension $n$ governs invertibility in lattice analogues of the motivating $n\times n$ experiment [26].

**Proposition 4.3 (Odd and even sizes in the lattice model).** Let ${\mathbb{F}}$ be any field.

- **(a)** Canvas-inscribed Euclidean disk (uncropped). On the $n\times n$ canvas $\{0,\dots ,n-1\}^2$ with centre $((n-1)/2,(n-1)/2)$ and closed Euclidean radius $(n-1)/2$, every filling is singular for all $n\ge 3$: the exact term rank is $\tau =n-1$ for odd $n\ge 3$ and $\tau =n-2$ for even $n\ge 2$.
- **(b)** Default integer-radius model (minimal box). Under integer radius $R\ge 1$ cropped to the minimal box, centring on the canvas yields odd sizes $n=2R+1$ at $(0,0)$ with $\tau =2R=n-1$ (every filling singular) and even sizes $n=2R$ at $(1/2,1/2)$ with $\tau =2R=n$ (invertible fillings exist whenever $|{\mathbb{F}} |\ge 3$, and generic fillings over ${\mathbb{R}}$ are invertible)—a strict odd/even invertibility alternation.

**Proof.** (a) For odd $n=2R+1\ge 3$, translating coordinates by $-R$ produces $D_R(0,0)$ on $[-R,R]^2$, which has $\tau =2R=n-1$ by Theorem 4.1(b). For even $n=2R\ge 2$, introduce the doubled odd coordinates $u=2i-(n-1)$ and $v=2j-(n-1)$ in $\{\pm 1,\pm 3,\dots ,\pm (n-1)\}$, so the disk condition reads $u^2+v^2\le (n-1)^2$. Since $v$ is odd, $(n-1)^2+v^2\ge (n-1)^2+1>(n-1)^2$, so the outer rows $i\in \{0,n-1\}$ and outer columns $j\in \{0,n-1\}$ are identically zero; hence $\tau \le n-2$ (with equality $\tau =0$ at $n=2$). For even $n=2R\ge 4$, the remaining $n-2=2(R-1)$ indices have sorted odd distances $d_{2m+1}=d_{2m+2}=2m+1$ ($0\le m\le R-2$). For every $1\le k\le n-2$, writing $k\in \{2m+1,2m+2\}$ gives $(n-2)+1-k\in \{2(R-2-m)+1,2(R-2-m)+2\}$, so

$$
d_k + d_{n-1-k} = (2m+1) + \bigl (2(R-2-m)+1\bigr ) = 2R-2 = n-2 < n-1.
$$

Hence $d_k^2+d_{n-1-k}^2<(d_k+d_{n-1-k})^2<(n-1)^2$, and the Ferrers matching criterion in the proof of Theorem 4.1 gives $\tau =n-2$.

(b) Immediate from Theorem 4.1 and Proposition 4.10(b) applied at $(0,0)$ and $(1/2,1/2)$. □

In the rasterised masks of [26], drawn with the midpoint circle algorithm of the Python imaging library Pillow, the rasteriser widens the tips of filled disks relative to the exact Euclidean inequality, so that in masks regenerated with the same rasteriser for $n=3,\dots ,23$ the parity defect of Proposition 4.3 is absent for filled masks at $n\ge 4$, while small-size parity effects remain in the thin outline masks.

### 4.2 Outlines and annuli

As a lattice analogue of the near-universal singularity of the rasterised circular outlines in [26], we study the term rank $\tau$ (equivalently, maximum filling rank over $|{\mathbb{F}} |\ge 3$ and generic rank over infinite ${\mathbb{F}}$, by the argument of Proposition 4.10(b), which applies to every finite zero pattern [5, 7]) of boundary and annular supports, cropped to their minimal boxes. For centre $(a,b)\in {\mathbb{R}} ^2$, we consider the $4$*-boundary* (`inner4`) and $8$*-boundary* (`inner8`) of $D_R(a,b)$ (points of $D_R(a,b)$ with a $4$- or $8$-neighbour outside it, integer $R\ge 1$), the *unit-width closed annulus* $(R-\tfrac 12)^2\le (i-a)^2+(j-b)^2\le (R+\tfrac 12)^2$ (integer $R\ge 1$), and the *lattice annulus* (open inner boundary, closed outer boundary)

$$
A_{R,r}(a,b) = \bigl \{(i,j)\in {\mathbb{Z}} ^2 : r^2 < (i-a)^2+(j-b)^2 \le R^2\bigr \}
$$

for real $r\in [0,R)$ (with $r=\mu R$ giving the $\mu$-annulus). Write $\tau _{\mathrm {disk}}=\tau (D_R(a,b))$.

**Theorem 4.4 (Structural deficiency of digital outlines).** Let $R\ge 1$ be an integer and put $s=\lfloor R/\sqrt {2}\rfloor$.

- **(a)** For both the centred $4$-boundary and centred $8$-boundary on $[-R,R]^2$, $4(R-s)-2\le \tau \le 4(R-s)+2$. Hence $\tau =(4-2\sqrt {2})R+O(1)$ with structural deficiency $(2R+1)-\tau \ge 4s-2R-1>(2\sqrt {2}-2)R-5$, and every filling over any field is singular for every $R\ge 1$.
- **(b)** At every centre $(a,b)\in {\mathbb{R}} ^2$, `inner4`, `inner8`, and the unit-width closed annulus all satisfy $\tau \le (4-2\sqrt {2})R+O(1)$ (matching Corollary 4.9(b) for the unit-width annulus).

**Proof.** (a) For $s<i\le R-1$, $h_i=\lfloor \sqrt {R^2-i^2}\rfloor$ strictly decreases in $[1,s]$ (as $\tfrac {d}{dt}\sqrt {R^2-t^2}<-1$ for $t>R/\sqrt {2}$) with $(i,h_i)\in \texttt {inner4}\subseteq \texttt {inner8}$. Matching $(\pm i,\pm h_i)$ and $(\pm h_i,\pm i)$ for $s<i\le R-1$ together with $(R,0),(0,R)$ gives $\tau \ge 4(R-s)-2$. For the upper bound ($R\ge 2$; $R=1$ is trivial), every $(i,j)\in \texttt {inner8}$ has $\sqrt {i^2+j^2}>R-\sqrt {2}$, forcing $\max (|i|,|j|)\ge s$; covering by rows $s\le |i|\le R-1$, columns $s\le |j|\le R-1$, row $0$, and column $0$ yields $\tau \le 4(R-s)+2$ by Kőnig’s theorem. Singularity for every $R\ge 1$ (including $R\in \{1,2,4\}$, where $4s-2R-1\le 0$) follows from $\texttt {inner4}\subseteq \texttt {inner8}\subseteq D_R(0,0)$ and $\tau (D_R(0,0))=2R$ (Theorem 4.1).

(b) Every point in any of the three supports satisfies $R-\delta _1\le \sqrt {(i-a)^2+(j-b)^2}\le R+\delta _2$ with $(\delta _1,\delta _2)\in \{(\sqrt {2},0),(\tfrac 12,\tfrac 12)\}$, hence $(R-\delta _1)/\sqrt {2}\le \max (|i-a|,|j-b|)\le R+\delta _2$; covering by all lines in this range gives $\tau \le (4-2\sqrt {2})R+O(1)$. □

Outline supports are not nested, so Lemma 2.1 does not give the ranks of their $0/1$ indicator matrices. Two facts about those ranks are nevertheless exact.

**Proposition 4.5 (Indicator ranks of outlines).**

- **(a)** For every centre $(a,b)\in {\mathbb{R}} ^2$ and every real $\rho \ge 0$, the indicator matrices of the $4$-boundary and of the $8$-boundary of $D_\rho (a,b)$, and of the closed annulus $(\rho -\tfrac 12)^2\le (i-a)^2+(j-b)^2\le (\rho +\tfrac 12)^2$, each have the same rank over every field.
- **(b)** Let $R\ge 1$ be an integer. Over every field ${\mathbb{F}}$, the indicator matrix of the centred $4$-boundary has rank $\operatorname{rank} _{\mathbb{F}} D_R(0,0)+1$ if $R^2=2s^2+1$ for some integer $s\ge 1$ (that is, $R=3,17,99,\dots$), and rank $\operatorname{rank} _{\mathbb{F}} D_R(0,0)=2R+1-\lfloor \sqrt {2}R\rfloor$ otherwise.

**Proof.** (a) Put $x=|i-a|$ and $y=|j-b|$. One of $i\pm 1$ lies at distance $x+1$ from $a$ and neither lies farther, and likewise for $j$. So a point of the disk lies in the $4$-boundary iff $(x+1)^2+y^2>\rho ^2$ or $x^2+(y+1)^2>\rho ^2$, and in the $8$-boundary iff $(x+1)^2+(y+1)^2>\rho ^2$. Fix a column $j$. The condition $x^2+y^2\le \rho ^2$ persists when $x$ decreases, and the boundary conditions persist when $x$ increases; the two inequalities defining the annulus behave in the same way. Hence, with the rows sorted by $|i-a|$, the $1$s of every column are consecutive. A $0/1$ matrix with this property is totally unimodular [8, §8, p. 853]: each of its minors, computed over ${\mathbb{Z}}$, is $0$ or $\pm 1$. A minor therefore vanishes over one field iff it vanishes over all, and the rank is the same over every field.

(b) Column $j$ of $D_R(0,0)$ depends only on $|j|$. For $j\ge 0$ let $w_j=\lfloor \sqrt {R^2-j^2}\rfloor$ if $j\le R$ and $w_j=-1$ if $j>R$, so that column $j$ is the vector $d_j={\mathbf{1}}\{|i|\le w_j\}$. Let $o_j$ be column $j$ of the $4$-boundary, let $e_s={\mathbf{1}}\{|i|=s\}$, and let $U$ and $W$ be the spans of the $d_j$ and of the $o_j$. For $0\le j\le R$, a point $(i,j)$ with $|i|\le w_j$ is in the $4$-boundary iff $|i|=w_j$ or $|i|>w_{j+1}$. Hence

$$
o_j = d_j-d_{j+1}\quad \text {if } w_{j+1}<w_j, \qquad o_j = e_{w_j},\ d_j=d_{j+1}\quad \text {if } w_{j+1}=w_j.
$$

Since $d_{R+1}=0$, descending induction on $j$ gives $d_j\in W$ for all $j$, so $U\subseteq W$, and $W$ is spanned by $U$ together with the vectors $e_s$ for which $s=w_j=w_{j+1}$ for some $j\ge 0$ with $j+1\le R$.

Consider such $s$ and $j$. Then $s\ge 1$, since $w_j=0$ only for $j=R$. Let $j'=w_s$, the largest column index with $w_{j'}\ge s$. Then $j'\ge j+1$, and $w_{j'}=s$ because $w$ is nonincreasing. If $w_{j'+1}=s-1$, then $e_s=d_{j'}-d_{j'+1}\in U$. Otherwise $(s-1)^2+(j'+1)^2>R^2\ge s^2+j'^2$, which gives $s\le j'$; and $w_j=s$ with $j\le j'-1$ gives $(s+1)^2+(j'-1)^2>R^2\ge s^2+j'^2$, which gives $j'\le s$. So $j'=s$ and $2s^2\le R^2<2s^2+2$, and $R^2\ne 2s^2$ leaves $R^2=2s^2+1$. Therefore $W=U$ unless $R^2=2s^2+1$ for some $s\ge 1$.

Suppose $R^2=2s^2+1$ with $s\ge 1$. Then $w_{s-1}=w_s=s$, because $(s+1)^2+(s-1)^2=2s^2+2>R^2$, so $e_s=o_{s-1}\in W$ and $W=U+\langle e_s\rangle$. A vector $d_j$ takes different values in rows $s-1$ and $s$ only if $(s-1)^2+j^2\le R^2<s^2+j^2$, that is, $s^2+1<j^2\le s^2+2s$, which no integer $j$ satisfies. Every vector of $U$ thus agrees in rows $s-1$ and $s$, while $e_s$ does not, so $e_s\notin U$ and $\dim W=\dim U+1$. The value of $\dim U=\operatorname{rank} _{\mathbb{F}} D_R(0,0)$ is Proposition 2.3. □

The exceptional radii are those at which the closed disk has a right-angled corner $(s-1,s),(s,s),(s,s-1)$ on the diagonal. Kulpa [17, pp. 351–352] found the analogous “spikes” on his rounded digital circles, at the different radii with $R^2=2i^2-i+1$, and noted that there are infinitely many; Hoarau and Monteil [12] relate recurring diagonal spikes of integer circles, in a further digitisation, to Pell–Fermat equations.

We now locate the exact threshold at which $\tau (A_{R,r}(a,b))$ first drops below $\tau _{\mathrm {disk}}$, bound $\tau (A_{R,r}(a,b))$ within an additive constant for integer $R\ge 6$ and $0\le r\le R-1$, and treat the closed unit-width annulus separately, at every centre.

**Theorem 4.6 (Exact term-rank threshold for lattice annuli).** Let $R\ge 1$ be an integer, $r\in [0,R)$ be real, and $(a,b)\in \Omega$ with $0\le a\le b\le \tfrac 12$ (after symmetry and transposition). Set $n=\tau _{\mathrm {disk}}$ and, with $d_{2m+1}(t)=m+t$, $d_{2m+2}(t)=m+1-t$ ($m\ge 0$) from Theorem 4.1, define

$$
r_E^2 = \min _{1\le k\le n}\bigl (d_k(a)^2 + d_{2R+1-k}(b)^2\bigr ).
$$

Then $\tau (A_{R,r}(a,b))=\tau _{\mathrm {disk}}$ if $r<r_E$, and $\tau (A_{R,r}(a,b))\le \tau _{\mathrm {disk}}-1$ if $r\ge r_E$. Writing $s=R-(b-a)$, we have $s^2/2\le r_E^2\le (s^2+1)/2$, so $r_E=(R-(b-a))/\sqrt {2}+O(1/R)$ (in particular, $r<(R-\tfrac 12)/\sqrt {2}$ always suffices). Moreover, $A_{R,r}(a,b)$ has the same minimal box as $D_R(a,b)$ whenever $r<r_E$ and $R\ge 4$, or $r<(R-1)/\sqrt {2}$ and $R\ge 2$.

**Proof.** Sort rows by $d_1(a)\le d_2(a)\le \dots$ and columns by $d_1(b)\le d_2(b)\le \dots$. Form the matching $M_E$ pairing row $k$ with column $2R+1-k$ for $1\le k\le n$ (at $(0,0)$, omitting one tip row and one tip column). Every cell $(u,v)=(d_k(a),d_{2R+1-k}(b))$ of $M_E$ lies in $D_R(a,b)$: at $(0,0)$, $u+v=R$; off lattice points ($b>0$), odd $k=2m+1$ gives $u+v=s\le R$, while even $k=2m+2$ gives the convex quadratic $q(m)=(m+1-a)^2+(R-1-m+b)^2$, already shown $\le R^2$ on $[0,R-1]$ in Theorem 4.1 when $n=2R$ (and when $n=2R-1\ge 3$, its endpoint $m=0$ is the same check and $q(R-2)\le R^2\iff (1+b)^2\le (1+a)(2R-1-a)$, which holds since $\tfrac 94<3\le 2R-1$).

For $r<r_E$, every cell of $M_E$ has squared distance $\ge r_E^2>r^2$, so $M_E\subseteq A_{R,r}(a,b)\subseteq D_R(a,b)$ gives $\tau =\tau _{\mathrm {disk}}$. For $r\ge r_E$, pick $1\le k\le n$ with $d_k(a)^2+d_\ell (b)^2\le r^2$ ($\ell =2R+1-k$). Off lattice points, rows $1,\dots ,k$ have all entries in columns $1,\dots ,\ell$ deleted, so they meet only the $2R-\ell =k-1$ columns $\ell +1,\dots ,2R$, forcing $\tau \le n-1$; at $(0,0)$, every matching of size $2R$ omits at least one tip row and one tip column (as tips meet only line $0$), reducing to the same $2R\times 2R$ Hall obstruction.

For the bounds on $r_E^2$, every cell of $M_E$ has $u+v\ge s$, giving $r_E^2\ge s^2/2$; conversely, among odd $k=2m+1\le 2R-1\le n$, choosing $m=\lceil (R-1-a-b)/2\rceil \in \{0,\dots ,R-1\}$ gives $u+v=s$ and $|u-v|\le 1$, so $u^2+v^2\le (s^2+1)/2$. For the minimal box when $r<r_E$, every matched line is nonempty; the only unmatched lines are the omitted tips at $(0,0)$ (distance $R>r$) and, when $b>0$ and $n=2R-1$, column $1$, which contains row $2R-1$’s cell at squared distance $\ge (R-1)^2$ (exceeding $(R^2+1)/2\ge r_E^2$ for $R\ge 4$ and $(R-1)^2/2$ for $R\ge 2$). □

**Lemma 4.7 (Monotone interval Hall criterion).** Let $G$ be a bipartite graph with rows $1,\dots ,n$ and linearly ordered columns such that each row $k$ is adjacent to a nonempty column interval $[l_k,h_k]$ with $l_k,h_k$ nonincreasing in $k$. If every contiguous row block $B=\{k_1,\dots ,k_2\}$ satisfies $|[l_{k_2},h_{k_1}]|\ge |B|$, then $G$ has a matching saturating all $n$ rows.

**Proof.** If $S\subseteq \{1,\dots ,n\}$ violates Hall’s condition ($|N(S)|<|S|$), partitioning $S$ by the maximal contiguous column runs of $N(S)$ yields a violating subset whose neighbourhood is a single contiguous run. With $k_1=\min S$ and $k_2=\max S$, monotonicity forces $N(S)=[l_{k_2},h_{k_1}]$, so $B=\{k_1,\dots ,k_2\}$ satisfies $|[l_{k_2},h_{k_1}]|=|N(S)|<|S|\le |B|$, contradiction. □

**Theorem 4.8 (Annulus term rank above the threshold).** Let $(a,b)\in {\mathbb{R}} ^2$ and let $R,r\in {\mathbb{R}}$ satisfy $R\ge 3$, $r\ge 2\sqrt {2}$ (so $c:=r/\sqrt {2}\ge 2$), $\sqrt {2}\,r\ge R+1$ (so $2c\ge R+1$), and $r\le R-1$. Let $N$ be the number of nonempty rows of $A_{R,r}(a,b)$ with $|i-a|>c$ plus nonempty columns with $|j-b|>c$. Then

$$
N-8 \le \tau \bigl (A_{R,r}(a,b)\bigr ) \le N, \qquad N = 4R-2\sqrt {2}\,r+\theta \quad (-8\le \theta \le 4).
$$

Moreover, if $(a,b)\in {\mathbb{Z}} ^2$ and $R\in {\mathbb{Z}}$, then $\tau (A_{R,r}(a,b))\le N-2$.

(Integrality of $R$ is necessary for $\tau \le N-2$: at $(0,0)$, $R=8.5$, $r=7.5$, the pairs $(6,5),(7,3),(8,1)$, their negatives, and their transposes match all $N=12$ lines.)

**Proof.** *Upper bound.* Cells with $|i-a|,|j-b|\le c$ have squared distance $\le 2c^2=r^2$ and lie outside $A_{R,r}(a,b)$, so the $N$ lines at offset $>c$ form a vertex cover, giving $\tau \le N$. When $(a,b)\in {\mathbb{Z}} ^2$ and $R\in {\mathbb{Z}}$, replacing the two tip rows $a\pm R$ by column $b$ and the two tip columns $b\pm R$ by row $a$ gives a cover of size $N-2$.

*Lower bound.* Partition into four vertex-disjoint subproblems: rows $i-a>c$ vs. columns $0\le j-b\le c$; rows $i-a<-c$ vs. columns $-c\le j-b<0$; and the two transposes. In subproblem (1) (others identical up to reflection, as $L(u_2)\ge 0$ makes $v=0$ unnecessary), a row at offset $u\in (c,R]$ meets column offsets $v\in (L(u),U(u)]$ (plus $v=0$ if $u>r$), where $L(u)=\sqrt {\max (0,r^2-u^2)}$ and $U(u)=\min (c,\sqrt {R^2-u^2})$ are nonincreasing. Drop the (at most one) row in $(c,c+1)$ and, if empty in (1), the (at most one) tip row in $(R-1,R]$.

For any contiguous block of kept rows with endpoints $u_1\le u_2$ ($u_2-u_1\in {\mathbb{Z}}$), $(L(u_2),U(u_1)]\subseteq (0,c]$ contains at least $\lfloor U(u_1)-L(u_2)\rfloor$ column offsets, so Lemma 4.7’s condition (and single-row nonemptiness) holds whenever $U(u_1)+u_1\ge f(u_2)+1$, where $f(u)=L(u)+u$ is strictly decreasing on $[c,r]$ and equals $u$ on $[r,R]$. Setting $u^*=\sqrt {R^2-c^2}>c$ (so $U(u)=c\iff u\le u^*$):

- $u_1\le u^*$: if $u_2\le r$ then $f(u_2)\le f(u_1)$ and $u_1\ge c+1$ gives $L(u_1)^2\le 2c^2-(c+1)^2<(c-1)^2$, so $c-L(u_1)\ge 1$; if $u_2>r$ then $f(u_2)\le R\le 2c-1<c+u_1-1$ (as $u_1>c$).
- $u_1\in (u^*,R-1]$: if $u_2\le r$ then $f(u_2)\le f(u_1)$ and $U(u_1)-L(u_1)=(R^2-r^2)/(\sqrt {R^2-u_1^2}+\sqrt {r^2-u_1^2})\ge R-r\ge 1$; if $u_2>r$, writing $t=R-u_1\in [1,R-u^*)\subset [1,R-c)$, $\sqrt {t(2R-t)}\ge t+1\iff q(t):=2Rt-2t^2-2t-1\ge 0$, which holds by concavity since $q(1)=2R-5>0$ ($R\ge 3$) and $q(R-c)=2(R-c)(c-1)-1>0$ ($c\ge 2$, $R-c>1$).
- $u_1>R-1$: $u_1=u_2$ is the single kept tip row, nonempty by construction.

Lemma 4.7 leaves at most two lines unmatched per side, giving $\tau \ge N-8$.

*Size of* $N$. Each side has at most $\lceil R-c\rceil \le R-c+1$ offsets in $(c,R]$, and every offset $u\in (c,R-1]$ has column-offset interval of length $\sqrt {R^2-u^2}-L(u)\ge 1$ (since $R-r\ge 1$ and $\sqrt {2R-1}>1$), contributing at least $\lfloor R-1-c\rfloor \ge R-c-2$ lines. Summing over the four sides gives $-8\le N-(4R-2\sqrt {2}\,r)\le 4$. □

**Corollary 4.9 (Uniform annulus profile and unit-width closed annulus).** Let $(a,b)\in {\mathbb{R}} ^2$ be any centre and $R\ge 6$ be an integer.

- **(a)** For every real $r\in [0,R-1]$, setting $T=\min (\tau _{\mathrm {disk}},\,4R-2\sqrt {2}\,r)$,

  $$
  -18 \le \tau \bigl (A_{R,r}(a,b)\bigr ) - T \le 4.
  $$

  In particular, for fixed $\mu \in (0,1)$ and large $R$, the $\mu$-annulus has exact term rank $\tau _{\mathrm {disk}}$ when $\mu <1/\sqrt {2}$, and linearly growing structural deficiency $(2\sqrt {2}\mu -2)R+O(1)$ when $\mu >1/\sqrt {2}$ (measured from $\tau _{\mathrm {disk}}$ or from the side of the minimal box, which differ by $O(1)$).
- **(b)** The unit-width closed annulus $(R-\tfrac 12)^2\le (i-a)^2+(j-b)^2\le (R+\tfrac 12)^2$ satisfies $\tau \ge (4-2\sqrt {2})R-14+\sqrt {2}$, hence $\tau =(4-2\sqrt {2})R+O(1)$ at every centre.

**Proof.** (a) Always $\tau (A_{R,r})\le \tau _{\mathrm {disk}}$ and the line cover by offsets $>r/\sqrt {2}$ gives $\tau (A_{R,r})\le 4\lceil R-r/\sqrt {2}\rceil \le 4R-2\sqrt {2}\,r+4$, proving $\tau -T\le 4$. For the lower bound: $r<(R-1)/\sqrt {2}$ gives $r<r_E$ (Theorem 4.6) and $\tau =\tau _{\mathrm {disk}}\ge T$; $r\ge (R+1)/\sqrt {2}>2\sqrt {2}$ gives $\tau \ge 4R-2\sqrt {2}\,r-16\ge T-16$ (Theorem 4.8); and for $(R-1)/\sqrt {2}\le r<r':=(R+1)/\sqrt {2}\le R-1$ ($R\ge 6$), monotonicity gives $\tau (A_{R,r})\ge \tau (A_{R,r'})\ge 2R-18\ge T-18$.

(b) The unit-width closed annulus contains $A_{R+\frac 12,R-\frac 12}(a,b)$, which satisfies Theorem 4.8 for $R\ge 6$, giving $\tau \ge 4(R+\tfrac 12)-2\sqrt {2}(R-\tfrac 12)-16=(4-2\sqrt {2})R-14+\sqrt {2}$; Theorem 4.4(b) matches from above. □

### 4.3 Ferrers filling invariants and zero-fill elimination

We record how the binary rank of Sections 2–3 and the term rank of Theorem 4.1 bound all fillings on the disk support. Recall that the *Boolean rank* of a $0/1$ matrix is the minimum number of all-ones combinatorial rectangles covering its support, and its *nonnegative real rank* is the minimum inner dimension $k$ in a factorisation $D=AB$ with entrywise nonnegative real matrices $A,B$. Both parts of the next proposition are general facts for Ferrers zero patterns (and part (b) holds for every finite zero pattern; see Deaett [5] and Fang et al. [7]).

**Proposition 4.10 (Filling invariants of the disk pattern).** Fix any centre $(a,b)\in {\mathbb{R}} ^2$, real radius $\rho \ge 0$, and field ${\mathbb{F}}$, and let $r=\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)$ and $\tau$ be the term rank of $D_\rho (a,b)$.

- **(a)** The indicator rank $r$ equals the Boolean rank of $D_\rho (a,b)$, the nonnegative real rank of $D_\rho (a,b)$, and the minimum rank over ${\mathbb{F}}$ of all fillings supported on $D_\rho (a,b)$.
- **(b)** If $|{\mathbb{F}} |\ge 3$, every integer rank in $[r,\tau ]$ is attained by some filling of $D_\rho (a,b)$ over ${\mathbb{F}}$, with $\tau$ attained on a nonempty Zariski-open subset of fillings when ${\mathbb{F}}$ is infinite (and by $\{\pm 1\}$ entries when $\operatorname {char}{\mathbb{F}} \ne 2$). Over ${\mathrm{GF}} (2)$, only rank $r$ occurs.

**Proof.** (a) In the $r\times r$ lower-triangular minor $T$ of Lemma 2.1, every diagonal cell is active and every strictly upper-triangular cell is zero. Thus $T$ remains invertible for every filling over ${\mathbb{F}}$ (forcing filling rank $\ge r$, attained by the indicator), and its $r$ diagonal positions form a fooling set (forcing Boolean rank $\ge r$). Grouping identical nonempty rows writes $D_\rho (a,b)=\sum _{p=1}^r u_p w_p^{\mathsf{T}}$ in $0/1$ vectors, giving both a Boolean cover and a nonnegative factorisation of size $r$, while nonnegative rank is at least real rank $r$.

(b) By Kőnig’s theorem, every filling has rank at most $\tau$. Conversely, fixing all active entries of a $\tau \times \tau$ matching minor outside a maximum matching to $1$ leaves a degree-$\tau$ determinant polynomial with coefficient $\pm 1$ on the product of the $\tau$ matched variables, so Alon’s Combinatorial Nullstellensatz [1] produces a filling of rank $\tau$ whenever $|{\mathbb{F}} ^\times |\ge 2$ (using $\{1,-1\}$ when $\operatorname {char}{\mathbb{F}} \ne 2$, and yielding a nonempty Zariski-open locus over infinite ${\mathbb{F}}$; see [5, 7]). Modifying entries one active position at a time from the indicator to a rank-$\tau$ filling changes the rank by at most $1$ per step, attaining every integer in $[r,\tau ]$. □

The same count governs flat structuring elements in mathematical morphology. Represent the disk as the matrix $S$ over ${\mathbb{R}} \cup \{-\infty \}$ with entries $0$ on the support of $D_\rho (a,b)$ and $-\infty$ elsewhere. Extending the separable rank that Sussner and Ritter [27, §§3.6–3.7] define for finite real matrices to matrices and factors over ${\mathbb{R}} \cup \{-\infty \}$, let it be the least $k$ with $S=\bigvee _{l=1}^k(u^l\oplus v^l)$, where $(u\oplus v)_{ij}=u_i+v_j$, $\bigvee$ is the entrywise maximum, and the empty maximum is $-\infty$. A term with $u\oplus v\le S$ is finite exactly on a combinatorial rectangle contained in the support, and the finite parts of the terms must cover the support; conversely, each rectangle of a cover gives a term equal to $0$ on that rectangle and $-\infty$ off it. Hence this max-plus rank of $S$ is the Boolean rank, which equals $r$ by Proposition 4.10(a). Moreover, each nonempty row of $D_\rho (a,b)$ is a single run of $1$s, and these runs are nested, so two rows of equal length coincide: $r$ is also the number of distinct horizontal chord lengths, the lengths used in constructing the lookup table of Urbach and Wilkinson’s algorithm for erosion and dilation by arbitrary flat structuring elements [30, §§II-C–II-D]. By Theorems 2.9 and 2.10, at integer radius $R$ the quarter shift has separable rank and distinct-chord count $4R-\lfloor \sqrt {8}R\rfloor$, nearly twice the $2R-\operatorname{round} (\sqrt {2}R)$ of the centre $(0,1/2)$.

Finally, the same nested row structure that drives Lemma 2.1 directly answers the elimination question of [26]. Call an $n\times n$ matrix $A$ over ${\mathbb{F}}$ *nested* if its row supports form a chain under inclusion (every square submatrix of a lattice disk matrix, in particular a square minimal box, is nested), and write $\ell (i)$ for the current structural support size of row $i$.

Golumbic and Goss [9, p. 158] identify zero-fill pivots with simplicial edges: the pivot row and column have neighbourhoods that induce a complete bipartite graph. Their matrix interpretation of a complete elimination scheme assumes that arithmetic creates no accidental zeros. Part (a) expresses their criterion in row lengths and proves that a numerically nonzero eligible pivot always exists for nonsingular nested matrices, even after cancellations. Part (b) counts the updates for a specific order.

**Proposition 4.11 (Zero-fill elimination on nested patterns).** Let $A$ be an $n\times n$ matrix over a field ${\mathbb{F}}$ whose support $\mathcal {Z}=\operatorname{supp} (A)$ is nested, and take $\mathcal {Z}$ as the initial structural pattern, so that every structural position of $A$ holds a nonzero entry before elimination begins.

- **(a)** Pivoting on $(i,j)\in \mathcal {Z}$ creates no structural fill if and only if

  $$
  \ell (i) = \min \bigl \{\ell (r) : (r,j)\in \mathcal {Z}\bigr \}, \tag{3}
  $$

  and deleting row $i$ and column $j$ preserves nesting. If $A$ is nonsingular, pivoting at each step on any numerically nonzero cell satisfying (3) in the current structural pattern never breaks down and produces $PAQ=LU$ (with $L$ unit lower triangular and $U$ upper triangular) satisfying $\operatorname{supp} (L-I)\cup \operatorname{supp} (U)\subseteq \operatorname{supp} (PAQ)$.
- **(b)** If $\mathcal {Z}$ has term rank $n$ and sorted row support sizes $\lambda _{(1)}\le \dots \le \lambda _{(n)}$, then the outside-in sequence—ordering rows by increasing support size and pivoting each row on its last remaining column when columns are ordered by decreasing support size—creates zero symbolic fill with $\sum _{k=1}^n(n-k)(\lambda _{(k)}-k)$ scheduled multiply-subtract updates (completing without pivoting for generic fillings over an infinite field). For any lattice disk matrix with a $2R\times 2R$ minimal box ($n=2R$), this count is

  $$
  \frac {n^3}{6} + O(n^2),
  $$

  half the $n^3/3+O(n^2)$ multiply-subtract updates of dense $LU$.

**Proof.** (a) Eliminating column $j$ with pivot row $i$ creates no new structural entry iff $\operatorname{supp} (i)\subseteq \operatorname{supp} (r)$ for every live row $r$ meeting column $j$, which by nesting is equivalent to (3); removing row $i$ and column $j$ preserves nesting. If $A$ is nonsingular, then by induction the active Schur complement $A^{(k)}$ stays nonsingular and supported inside the current nested structural pattern $\mathcal {Z}_k$. A live row $i^*$ minimising $\ell (i)$ over all live rows cannot be identically zero in $A^{(k)}$, so it contains a numerically nonzero entry $(i^*,j^*)$, which satisfies (3). Permuting into pivot order gives $PAQ=LU$ with row $k$ of $U$ and column $k$ of $L-I$ supported inside $\mathcal {Z}_k\subseteq \operatorname{supp} (A)$, hence $\operatorname{supp} (L-I)\cup \operatorname{supp} (U)\subseteq \operatorname{supp} (PAQ)$.

(b) Sort rows by increasing length $\lambda _{(1)}\le \dots \le \lambda _{(n)}$ and columns by decreasing support size, so row $k$ occupies $\{1,\dots ,\lambda _{(k)}\}$, with $\lambda _{(k)}\ge k$ by the Ferrers matching criterion. Inductively, all $k-1$ earlier pivot columns lie inside $\{1,\dots ,\lambda _{(k)}\}$, so row $k$’s last remaining column $j_k$ meets all $n-k+1$ live rows, satisfies (3), and schedules $(n-k)(\lambda _{(k)}-k)$ updates. Every diagonal entry of the permuted matrix lies in $\mathcal {Z}$, so no leading principal minor vanishes identically over an infinite field.

On a $2R\times 2R$ minimal box ($n=2R$), the $k$-th shortest row has distance $d_{(k)}=d_{2R+1-k}(a)\in [R-k/2,R-k/2+1/2]$, so its length $\lambda _{(k)}$ satisfies $|\lambda _{(k)}-2\sqrt {B_k}|\le 1$ where $B_k=R^2-d_{(k)}^2$. Setting $A_k=R^2-(R-k/2)^2=\tfrac {n^2}{4}(2t-t^2)$ with $t=k/n$, we have $A_k\ge Rk/2$ and $0\le A_k-B_k\le R$, whence $0\le 2\sqrt {A_k}-2\sqrt {B_k}\le 2\sqrt {n/k}$ and $|\lambda _{(k)}-n\sqrt {2t-t^2}|\le 1+2\sqrt {n/k}$. Weighting by $n-k$ and using $\sum _{k=1}^n k^{-1/2}<2\sqrt {n}$ bounds the approximation error by $\tfrac {9}{2}n^2$. Since $g(t)=(1-t)(\sqrt {2t-t^2}-t)$ has total variation at most $3/2$ on $[0,1]$ and $\int _0^1 g(t)\,dt=\tfrac 13-\tfrac 16=\tfrac 16$, the Riemann sum matches $n^3/6$ within $\tfrac {3}{2}n^2$, giving $\bigl |\sum _{k=1}^n(n-k)(\lambda _{(k)}-k)-n^3/6\bigr |\le 6n^2$. □

Note that Proposition 4.11 is a structural arithmetic result: zero-fill pivoting does not by itself bound element growth, and no wall-clock advantage over blocked dense solvers is claimed.

## 5 Radial Polynomial Fillings

Between the indicator filling of Sections 2–3 and the arbitrary fillings of Section 4 lie *radial polynomial fillings*, whose active entries are given by a polynomial in the squared distance to the centre. Throughout this section, $m\ge 0$ denotes the degree of that polynomial (not $\lfloor \sqrt {8}R\rfloor$ as in Section 2 and Subsection 3.3).

**Sampling convention and reduced Ferrers shape.** In this section, $D_\rho (a,b)$ is the closed Euclidean lattice disk on ${\mathbb{Z}} ^2$ of positive integer radius $R\ge 1$ (or, where stated, real radius $\rho \ge \sqrt {a^2+b^2}$ so the disk is nonempty), with centre reduced to $(a,b)\in \Omega$ as in Section 1. Given a polynomial $\phi (t)=\sum _{k=0}^m \alpha _k t^k$ of degree at most $m$ over a field ${\mathbb{F}}$ containing the squared offsets $(i-a)^2$ and $(j-b)^2$, the *radial polynomial lattice disk matrix* $A(\phi )$ has entries

$$
A(\phi )_{ij} = \phi \bigl ((i-a)^2+(j-b)^2\bigr )\,{\mathbf{1}}\bigl \{(i-a)^2+(j-b)^2\le \rho ^2\bigr \},
$$

cropped to the minimal box of nonempty rows and columns of the indicator $D_\rho (a,b)$, and $\operatorname{rank} _{\mathbb{F}} A(\phi )$ is ordinary matrix rank over ${\mathbb{F}}$. Calling $A(\phi )$ a *filling* requires $\phi$ to be nonzero on every occupied squared distance; all upper bounds below hold without that requirement.

Rows with equal $(i-a)^2$ are identical in $A(\phi )$, and columns with equal $(j-b)^2$ are identical. Deleting duplicate rows and columns and sorting the remaining nonempty squared distances into strictly increasing sequences $0\le u_1<\dots <u_N$ and $0\le v_1<\dots <v_M$ yields the *reduced matrix* $\tilde A(\phi )\in {\mathbb{F}} ^{N\times M}$ with $\operatorname{rank} _{\mathbb{F}} A(\phi )=\operatorname{rank} _{\mathbb{F}} \tilde A(\phi )$. Here the box, $N$, $M$ and the sequences $u,v$ are defined from the indicator support alone, independently of $\phi$. The *reduced shape* $\tilde D=\tilde D_\rho (a,b)=\{(i,j):u_i+v_j\le \rho ^2\}$, the support of the reduced indicator matrix, contains the support of $\tilde A(\phi )$, with equality when $A(\phi )$ is a filling; it is a nonempty $N\times M$ Ferrers shape with positive row lengths $M=\lambda _1\ge \dots \ge \lambda _N\ge 1$ and conjugate column lengths $N=\lambda '_1\ge \dots \ge \lambda '_M\ge 1$, where $\lambda '_j=\#\{i\le N:\lambda _i\ge j\}$. By Lemma 2.1, the indicator rank $r=\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)$ is the number of distinct row lengths $\#\{\lambda _1,\dots ,\lambda _N\}=N-\sum _{p=1}^{N-1}{\mathbf{1}}_{\Delta _p=0}$ (where $\Delta _p=\lambda _p-\lambda _{p+1}\ge 0$), and by Proposition 4.10(a) every nonvanishing filling has rank at least $r$.

**Geometric surplus.** For any nonempty $N\times M$ Ferrers shape $F_{\mathrm {sh}}$ with row lengths $M=\lambda _1\ge \dots \ge \lambda _N\ge 1$ and $r=\#\{\lambda _1,\dots ,\lambda _N\}$, define the *one-rectangle parameter* and *geometric surplus* by

$$
P_{\max }(F_{\mathrm {sh}}) = \max _{1\le p\le N}(p+\lambda _p), \qquad B(F_{\mathrm {sh}}) = N+M+1-P_{\max }(F_{\mathrm {sh}}), \qquad \delta (F_{\mathrm {sh}}) = B(F_{\mathrm {sh}})-r,
$$

and write $\delta _\rho (a,b):=\delta (\tilde D_\rho (a,b))$. Using $M-\lambda _{p^*}=\sum _{p=1}^{p^*-1}\Delta _p$ and $(\Delta _p-1)+{\mathbf{1}}_{\Delta _p=0}=\max (\Delta _p-1,0)$ yields the exact identity

$$
\delta (F_{\mathrm {sh}}) = B(F_{\mathrm {sh}})-r = \min _{1\le p^*\le N}\Bigl (\sum _{p=1}^{p^*-1}\max (\Delta _p-1,0)+\sum _{p=p^*}^{N-1}{\mathbf{1}}_{\Delta _p=0}\Bigr ) \ge 0. \tag{4}
$$

In particular, $\delta (F_{\mathrm {sh}})=0$ if and only if no drop $\Delta _{p_1}\ge 2$ precedes a repeat $\Delta _{p_2}=0$ ($p_1<p_2$).

Subsection 5.1 proves a min-max theorem for Ferrers-truncated polynomial kernels and derives the exact generic rank in characteristic $0$ (Theorem 5.1). Subsection 5.2 shows that for lattice disks and every $m\ge 1$ the min-max invariant equals $\min (N,M,B(\tilde D)+m)$ at every integer radius and stays within $2$ of it at real radii (Theorem 5.3). Subsection 5.3 shows that $\delta _\rho (a,b)$ vanishes precisely at the nine centres $\{0,1/4,1/2\}^2$ and otherwise grows linearly, so the generic radial slope is discontinuous (Theorem 5.4). Subsection 5.4 treats nonvanishing polynomials that miss the generic rank and gives an exact linear theory (Theorem 5.5 and Proposition 5.6). Beyond the results of Sections 2–4 cited by number, the only external inputs are Corollary 1 of Schoenberg and Whitney [25, §1, eqs. (1.7)–(1.8)], which characterises strictly positive truncated-power determinants $\det \bigl ((x_i-y_j)_+^m\bigr )$ via interlacing and is the analytic positivity input in Theorem 5.1(c), and Weyl equidistribution, used only for a density statement in Theorem 5.5.

### 5.1 Ferrers duality and the Schoenberg–Whitney theorem

For a nonempty $N\times M$ Ferrers shape $F_{\mathrm {sh}}$ with row lengths $M=\lambda _1\ge \dots \ge \lambda _N\ge 1$ and an integer $d\ge 1$, set $\kappa _0(F_{\mathrm {sh}}):=0$ and define two combinatorial invariants:

- *Rectangle-and-line partition number* $\kappa _d(F_{\mathrm {sh}})$: the minimum of $d\cdot r_{\mathrm {rect}}+r_{\mathrm {row}}+r_{\mathrm {col}}$ over all partitions of $F_{\mathrm {sh}}$ into pairwise disjoint sets consisting of $r_{\mathrm {rect}}$ full rectangles $S\times T\subseteq F_{\mathrm {sh}}$, $r_{\mathrm {row}}$ subsets of single rows, and $r_{\mathrm {col}}$ subsets of single columns. Equivalently, define the dynamic program $C_d(p,q)$ on sub-shapes $F_{\mathrm {sh}}\cap ((p,N]\times (0,q])$ by $C_d(p,q)=0$ if $p=N$ or $q=0$, $C_d(p,q)=C_d(p,\lambda _{p+1})$ if $q>\lambda _{p+1}$ (a *free shrink*), and otherwise

  $$
  C_d(p,q) = \min \bigl (1+C_d(p+1,q),\;1+C_d(p,q-1),\;d+C_d(p',q)\bigr ), \quad p':=\max \{i\le N:\lambda _i\ge q\}.
  $$
- *Schoenberg–Whitney packing number* $\mu _d(F_{\mathrm {sh}})$: the maximum $k$ for which there exist row indices $1\le i_1<\dots <i_k\le N$ and column indices $M\ge \gamma _1>\dots >\gamma _k\ge 1$ such that $(i_t,\gamma _t)\in F_{\mathrm {sh}}$ ($1\le t\le k$) and $(i_t,\gamma _{t-d})\notin F_{\mathrm {sh}}$ ($d+1\le t\le k$). With $I=(i_1,\dots ,i_k)$ and $J=(\gamma _k,\dots ,\gamma _1)$, the $k\times k$ sub-shape $F_{\mathrm {sh}}[I,J]$ has row lengths $k+1-t\le \beta _t\le k+d-t$.

**Theorem 5.1 (Universal min-max theorem for Ferrers-truncated polynomial kernels).** Let $F_{\mathrm {sh}}$ be a nonempty $N\times M$ Ferrers shape with row lengths $M=\lambda _1\ge \dots \ge \lambda _N\ge 1$, and fix $m\ge 0$, $d=m+1$.

- **(a)** Strong duality. $\mu _d(F_{\mathrm {sh}})=\kappa _d(F_{\mathrm {sh}})=C_d(0,M)$ (also if partitions are relaxed to covers), attained in $O(N+M)$ time by the greedy recurrence (with $i_0=0$ and $\gamma _s=M+1$ for $s\le 0$)

  $$
  i_t = \max \bigl (i_{t-1}+1,\;\min \{i:\lambda _i<\gamma _{t-d}\}\bigr ), \qquad \gamma _t = \min (\gamma _{t-1}-1,\lambda _{i_t}),
  $$

  stopping when no $i_t\le N$ exists or $\gamma _t<1$.
- **(b)** Universal upper bound. Over any field ${\mathbb{F}}$, for any $u_1,\dots ,u_N,v_1,\dots ,v_M\in {\mathbb{F}}$ and $\phi (t)=\sum _{k=0}^m \alpha _k t^k\in {\mathbb{F}} [t]$, write $A(\phi )=\bigl (\phi (u_i+v_j){\mathbf{1}}_{(i,j)\in F_{\mathrm {sh}}}\bigr )\in {\mathbb{F}} ^{N\times M}$ (for $F_{\mathrm {sh}}=\tilde D$ this is the reduced matrix $\tilde A(\phi )$, which has the rank of the disk matrix), let $H_\phi \in {\mathbb{F}} ^{(m+1)\times (m+1)}$ have $(H_\phi )_{st}=\alpha _{s+t}\binom {s+t}{s}$ for $s+t\le m$ and $0$ otherwise ($0\le s,t\le m$), and put $d'=\operatorname{rank} _{\mathbb{F}} (H_\phi )$. Then

  $$
  \operatorname{rank} _{\mathbb{F}} A(\phi ) \le \kappa _{d'}(F_{\mathrm {sh}}) \le \kappa _{m+1}(F_{\mathrm {sh}}).
  $$
- **(c)** Generic rank in characteristic $0$. Suppose $u_1<\dots <u_N$ and $v_1<\dots <v_M$ are real numbers with $F_{\mathrm {sh}}=\{(i,j):u_i+v_j\le T\}$ for some $T\in {\mathbb{R}}$. Put $K={\mathbb{Q}} (u_1,\dots ,u_N,v_1,\dots ,v_M)\subseteq {\mathbb{R}}$ and $\varepsilon _0=\min \{u_i+v_j-T : u_i+v_j>T\}$ ($+\infty$ if $F_{\mathrm {sh}}$ is full). For every $0<\varepsilon <\varepsilon _0$, the strictly-positive-on-$F_{\mathrm {sh}}$ degree-$m$ polynomial $\phi _\varepsilon (t)=(T+\varepsilon -t)^m$ satisfies $\det A[I,J](\phi _\varepsilon )\ne 0$ on the greedy minor $(I,J)$ of size $k=\kappa _{m+1}(F_{\mathrm {sh}})$. Consequently, over every field extension ${\mathbb{F}} \supseteq K$, $\operatorname{rank} _{\mathbb{F}} A(\phi )=\kappa _{m+1}(F_{\mathrm {sh}})$ on a nonempty Zariski-open subset of coefficient vectors $(\alpha _0,\dots ,\alpha _m)\in {\mathbb{F}} ^{m+1}$ (in particular, among nonvanishing degree-$m$ fillings).

**Proof.** (a) Every dynamic-program path from $(0,M)$ to $(N,0)$ yields a disjoint partition of $F_{\mathrm {sh}}$, so $\kappa _d\le C_d(0,M)$. Conversely, let $(i_1,\gamma _1),\dots ,(i_k,\gamma _k)$ be a packing and take any cover of $F_{\mathrm {sh}}$ by $r_{\mathrm {rect}}$ full rectangles, $r_{\mathrm {row}}$ row subsets, and $r_{\mathrm {col}}$ column subsets. Each row or column piece contains at most $1$ packing cell. A full rectangle $S\times T\subseteq F_{\mathrm {sh}}$ contains at most $d$ packing cells: if it contained $(i_s,\gamma _s)$ and $(i_t,\gamma _t)$ with $t-s\ge d$, then $(i_t,\gamma _s)\in S\times T\subseteq F_{\mathrm {sh}}$ would give $\lambda _{i_t}\ge \gamma _s\ge \gamma _{t-d}$, contradicting $(i_t,\gamma _{t-d})\notin F_{\mathrm {sh}}$. Hence $\mu _d\le \kappa _d$.

To show $C_d(0,M)\le \mu _d$, write $\psi (p,q)=C_d(p,q)$ and $k=\psi (0,M)$. From the DP: (1) $\psi (0,M)=k$, $\psi (N,M)=\psi (0,0)=0$; (2) $\psi$ is nonincreasing in $p$ and nondecreasing in $q$, both proved together by induction on $(N-p)+q$, comparing the option that attains $\psi (p,q)$ with the options available at $(p+1,q)$ and at $(p,q-1)$; (3) $\psi (p,M)-\psi (p+1,M)\in \{0,1\}$ and $\psi (0,q)-\psi (0,q-1)\in \{0,1\}$; and (4) if $(i,c)\in F_{\mathrm {sh}}$ then $\psi (0,c)\le d+\psi (p',c)\le d+\psi (i,c)\le d+\psi (i,M)$ (taking one rectangle step at $(0,c)$). For $t=1,\dots ,k$, define

$$
\begin{align*}
i_t &= 1+\max \bigl \{p\in \{0,\dots ,N-1\} : \psi (p,M)\ge k+1-t\bigr \}, \\ \gamma _t &= \min \bigl \{q\in \{1,\dots ,M\} : \psi (0,q)\ge k+1-t\bigr \}.
\end{align*}
$$

Then $1\le i_1<\dots <i_k\le N$, $M\ge \gamma _1>\dots >\gamma _k\ge 1$, $\psi (i_t-1,M)=\psi (0,\gamma _t)=k+1-t$, and $\psi (i_t,M)=\psi (0,\gamma _t-1)=k-t$. If $\lambda _{i_t}\le \gamma _t-1$, then a free shrink at $(i_t-1,M)$ and (2) would give $k+1-t=\psi (i_t-1,\lambda _{i_t})\le \psi (0,\gamma _t-1)=k-t$, impossible; thus $(i_t,\gamma _t)\in F_{\mathrm {sh}}$. For $t\ge d+1$, if $(i_t,\gamma _{t-d})\in F_{\mathrm {sh}}$, then (4) would give $k+1-t+d=\psi (0,\gamma _{t-d})\le d+\psi (i_t,M)=d+k-t$, impossible; thus $(i_t,\gamma _{t-d})\notin F_{\mathrm {sh}}$. Hence $C_d(0,M)=k\le \mu _d$. Induction on $t$ shows that any packing $(i'_t,\gamma '_t)$ satisfies $i_t\le i'_t$ and $\gamma _t\ge \gamma '_t$ for the greedy sequence, so the greedy recurrence attains $\mu _d$ in $O(N+M)$ time.

(b) If $d'=0$ then $\phi =0$ and $\operatorname{rank} _{\mathbb{F}} A(\phi )=0=\kappa _0$. For $d'\ge 1$, the binomial expansion $\phi (u+v)=\sum _{s+t\le m}\alpha _{s+t}\binom {s+t}{s}u^s v^t$ factors $(\phi (u_i+v_j))_{S\times T}=V_m(u_S)H_\phi V_m(v_T)^{\mathsf{T}}$ on every full rectangle $S\times T\subseteq F_{\mathrm {sh}}$, where $V_m$ denotes the Vandermonde matrix with columns $1,x,\dots ,x^m$, bounding its rank by $d'$. Subadditivity of rank over an optimal partition for $\kappa _{d'}(F_{\mathrm {sh}})$ yields $\operatorname{rank} _{\mathbb{F}} A(\phi )\le \kappa _{d'}(F_{\mathrm {sh}})\le \kappa _{m+1}(F_{\mathrm {sh}})$.

(c) Let $(I,J)$ be the greedy minor of size $k=\kappa _{m+1}(F_{\mathrm {sh}})$ with $I=(i_1<\dots <i_k)$ and $J=(\gamma _k<\dots <\gamma _1)$. Put $z_s=T+\varepsilon -u_{i_{k+1-s}}$ and $y_j=v_{\gamma _{k+1-j}}$ ($1\le s,j\le k$), both strictly increasing real sequences. Since $0<\varepsilon <\varepsilon _0$, we have $u_{i_t}+v_{\gamma _{k+1-j}}\le T\iff y_j<z_{k+1-t}$, so reversing the rows of $A[I,J](\phi _\varepsilon )$ gives the $k\times k$ truncated-power matrix $\mathcal {T}_{sj}=(z_s-y_j)_+^m$ (with $(x)_+^0={\mathbf{1}}\{x>0\}$). Under $s=k+1-t$, the packing conditions $(i_t,\gamma _t)\in F_{\mathrm {sh}}$ ($1\le t\le k$) and $(i_t,\gamma _{t-m-1})\notin F_{\mathrm {sh}}$ ($m+2\le t\le k$) read $y_s<z_s<y_{s+m+1}$ ($1\le s\le k$, with $y_j=+\infty$ for $j>k$), equivalently

$$
z_{\nu -m-1} < y_\nu < z_\nu \qquad (1\le \nu \le k),
$$

with $z_s=-\infty$ for $s<1$. For $m=0$, $y_s<z_s<y_{s+1}$ makes $\mathcal {T}_{sj}={\mathbf{1}}\{j\le s\}$ unit lower triangular, so $\det \mathcal {T}=1$. For $m\ge 1$, Corollary 1 of Schoenberg and Whitney [25, §1, eqs. (1.7)–(1.8)] states directly that $\det \bigl ((z_s-y_j)_+^m\bigr )_{1\le s,j\le k}>0$ if and only if $z_{\nu -m-1}<y_\nu <z_\nu$ for all $1\le \nu \le k$; hence $\det \mathcal {T}>0$ and $\det A[I,J](\phi _\varepsilon )=(-1)^{\lfloor k/2\rfloor }\det \mathcal {T}\ne 0$. Thus $\det A[I,J](\alpha _0+\dots +\alpha _m t^m)$ is a nonzero polynomial in $K[\alpha _0,\dots ,\alpha _m]$; over any extension ${\mathbb{F}} \supseteq K$, its product with $\alpha _m\prod _{(i,j)\in F_{\mathrm {sh}}}\phi (u_i+v_j)$ is nonzero, defining a nonempty Zariski-open set of degree-$m$ fillings attaining rank $k$. □

### 5.2 Disk reduction: integer exactness and the real-radius window

For general Ferrers shapes, $\kappa _d(F_{\mathrm {sh}})$ can fall well below $\min (N,M,B(F_{\mathrm {sh}})+d-1)$ (e.g. $\lambda =(10^5,5^5)$ has $B+1=7$ but $\kappa _2=4$ using two rectangles). For zero-surplus shapes and for lattice disks, however, $\kappa _d$ collapses cleanly.

**Proposition 5.2 (Zero-surplus Ferrers shapes).** If a nonempty $N\times M$ Ferrers shape $F_{\mathrm {sh}}$ satisfies $\delta (F_{\mathrm {sh}})=0$, then for every integer $d\ge 1$,

$$
\kappa _d(F_{\mathrm {sh}}) = \mu _d(F_{\mathrm {sh}}) = \min (N,M,r+d-1).
$$

**Proof.** Covering $F_{\mathrm {sh}}$ by all $N$ rows, all $M$ columns, or one maximal rectangle $\{1,\dots ,p^*\}\times \{1,\dots ,\lambda _{p^*}\}$ plus the remaining lines gives $\kappa _d\le \min (N,M,B+d-1)=\min (N,M,r+d-1)$. Conversely, put $k=\min (N,M,r+d-1)$; reducing $d$ to $k-r+1\le d$ (which only tightens the packing condition) lets us assume $k=r+d-1\le \min (N,M)$. By (4), $\delta =0$ provides $p^*\in \{1,\dots ,N\}$ with $\Delta _p\in \{0,1\}$ for $p<p^*$ and $\Delta _p\ge 1$ for $p\ge p^*$. Put $n_1=M-\lambda _{p^*}=\#\{p<p^*:\Delta _p=1\}$, so $r=n_1+1+(N-p^*)$, $\#\{p<p^*:\Delta _p=0\}=N-r\ge d-1$, and $\lambda _{p^*}+1-d\ge N-p^*+1$. Form $i_1<\dots <i_{n_1+d-1}$ from all $n_1$ indices $p<p^*$ with $\Delta _p=1$ and any $d-1$ indices $p<p^*$ with $\Delta _p=0$, set $i_{n_1+d+s}=p^*+s$ ($0\le s\le N-p^*$), and set $\gamma _t=M+1-t$ for $1\le t\le n_1+d$ and $\gamma _{n_1+d+s}=\min (\gamma _{n_1+d+s-1}-1,\lambda _{p^*+s})$ for $1\le s\le N-p^*$.

Induction on $s$ using $\lambda _{p^*+s}\ge 1+N-p^*-s$ gives $\gamma _k\ge 1$. For $t\le n_1+d$, at most $t-1$ rows before $i_t$ drop by $1$ and at least $t-d$ do so (when $t>d$), giving $\lambda _{i_t}\ge \gamma _t$ and $\lambda _{i_t}<\gamma _{t-d}$. For $t=n_1+d+s$ ($s\ge 1$), $(i_t,\gamma _t)\in F_{\mathrm {sh}}$ holds by definition; if $s\le d$, then $\gamma _{t-d}=\lambda _{p^*}+1-s>\lambda _{p^*+s}=\lambda _{i_t}$; if $s>d$, unrolling $\gamma _{n_1+d+s-d}$ gives $\gamma _{t-d}=\min (\gamma _{n_1+d}-(s-d),\min _{1\le j\le s-d}(\lambda _{p^*+j}-(s-d-j)))>\lambda _{p^*+s}$ (using $\Delta _p\ge 1$ for $p\ge p^*$). Thus $\mu _d\ge k$. □

For disks, write $x_1<\dots <x_N$ and $y_1<\dots <y_M$ for the distinct nonempty folded row and column distances ($x_k=\sqrt {u_k}$, $y_\ell =\sqrt {v_\ell }$), $f(x)=\sqrt {\rho ^2-x^2}$, and let $h_x=1$ if $a\in \{0,1/2\}$ and $h_x=1/2$ if $a\in (0,1/2)$ (and $h_y$ analogously for $b$). Two elementary folded-distance bounds hold for every $a\in [0,1/2]$ and $k\ge 1$:

$$
h_x(k-1) \le x_k < h_x k, \qquad x_{i+k}-x_i \begin {cases} = h_x k & \text {if } h_x=1 \text { or } k \text { even}, \\ \in \bigl (\tfrac {k-1}{2},\,\tfrac {k+1}{2}\bigr ) & \text {if } h_x=\tfrac 12 \text { and } k \text { odd}. \end {cases} \tag{5}
$$

**Theorem 5.3 (Disk reduction: integer exactness and real-radius window).** Let $\tilde D_\rho (a,b)$ be the reduced $N\times M$ Ferrers shape of a nonempty closed disk $D_\rho (a,b)$ with $(a,b)\in \Omega$, and let $d\ge 2$ ($m=d-1\ge 1$).

- **(a)** Integer radius (exact). For every positive integer radius $\rho =R\ge 1$,

  $$
  \kappa _d\bigl (\tilde D_R(a,b)\bigr ) = \min \bigl (N,\,M,\,B(\tilde D_R(a,b))+d-1\bigr ).
  $$

  Hence over every field extension ${\mathbb{F}} \supseteq {\mathbb{Q}} (a,b)\subseteq {\mathbb{R}}$, the generic rank of a degree-$m$ radial polynomial filling on $D_R(a,b)$ is $\min (N,M,r+m+\delta _R(a,b))$.
- **(b)** Real-radius counterexample. Exact equality fails for non-integer radii: at $\rho =3.02$ and $(a,b)=(0.01,0.01)$, $\tilde D$ has row lengths $\lambda =(7,5,5,5,5,1,1)$ ($N=M=7$, $r=3$, $P_{\max }=10$, $B=5$, $\delta =2$), giving $\min (N,M,B+d-1)=6,7,7$ for $d=2,3,4$ ($m=1,2,3$), whereas covering by row $1$, column $1$, and $\{2,3,4,5\}^2$ together with a greedy packing of the same size gives $\kappa _d(\tilde D)=4,5,6$, which is the generic rank over ${\mathbb{Q}}$ by Theorem 5.1(c) (deficit $2$ at $d=2,3$ and $1$ at $d=4$).
- **(c)** Universal real-radius window. For every real radius $\rho \ge \sqrt {a^2+b^2}$ and every $d\ge 2$, some optimal partition for $\kappa _d(\tilde D_\rho (a,b))$ uses at most one rectangle, and

  $$
  \min \bigl (N,\,M,\,B(\tilde D)+d-1\bigr ) - 2 \le \kappa _d\bigl (\tilde D_\rho (a,b)\bigr ) \le \min \bigl (N,\,M,\,B(\tilde D)+d-1\bigr ).
  $$

**Proof.** The upper bound $\kappa _d\le \min (N,M,B+d-1)$ is immediate from covering by all rows, all columns, or one maximal rectangle plus remaining lines.

*Step 1 (At most one rectangle, for all real* $\rho$). Choose an optimal DP path for $C_d(0,M)$ with the minimum number of rectangle steps, and suppose it uses at least two. Take two consecutive rectangle steps: $(p_0,q_1)\to (p_1,q_1)$ (cost $d$, $\lambda _{p_1}\ge q_1>\lambda _{p_1+1}$, with $\lambda _{N+1}:=0$), followed by $p_2-p_1$ row steps, $s_c$ paid column steps, and free shrinks to $(p_2,q_2)$ ($q_2\le \lambda _{p_2+1}$), followed by $(p_2,q_2)\to (p_3,q_2)$ (cost $d$, $\lambda _{p_3}\ge q_2>\lambda _{p_3+1}$).

Replacing $(p_0,q_1)\to (p_3,q_2)$ (cost $2d+(p_2-p_1)+s_c$) by $q_1-q_2$ paid column steps and one rectangle $(p_0,q_2)\to (p_3,q_2)$ costs $d+(q_1-q_2)$ with one fewer rectangle, so $q_1-q_2-s_c\ge (p_2-p_1+1)+d\ge 3$. In particular $q_1-q_2>s_c$, forcing at least one free shrink between $(p_1,q_1)$ and $(p_2,q_2)$. Let the last such free shrink occur at row $p\in [p_1,p_2]$ (to $q=\lambda _{p+1}$), with $s'_c\le s_c$ paid column steps afterwards, so $q_2=\lambda _{p+1}-s'_c\ge \lambda _{p_2+1}-s_c$. Setting $k_1=p_2+1-p_1\ge 1$ and $e_1=\lambda _{p_1}-\lambda _{p_2+1}$, we get $e_1\ge q_1-(q_2+s_c)\ge k_1+d$.

After the second rectangle step $(p_2,q_2)\to (p_3,q_2)$, either $p_3=N$ or a free shrink reaches $(p_3,\lambda _{p_3+1})$ at cost $0$. Replacing $(p,\lambda _{p+1})\to (p_3,\lambda _{p_3+1})$ (cost $(p_2-p)+s'_c+d$) by $p_3-p$ row steps (with triggered free shrinks) uses one fewer rectangle, so $k_2:=p_3-(p_2+1)\ge s'_c+d\ge 2$, and $e_2:=\lambda _{p_2+1}-\lambda _{p_3}\le \lambda _{p+1}-\lambda _{p_3}\le s'_c\le k_2-d$.

We record two secant-slope bounds that follow directly from (5) by checking even and odd $k$:

- Whenever $s<s'$ satisfy $k_2=s'-s\ge 2$, $\lambda _s<M$, and $e_2=\lambda _s-\lambda _{s'}\le k_2-2$, we have $0<f(x_s)-f(x_{s'})<y_{\lambda _s+1}-y_{\lambda _{s'}}$ (a sum of $e_2+1\le k_2-1$ gaps of $(y_\ell )$), yielding $(f(x_s)-f(x_{s'}))/(x_{s'}-x_s)<h_y/h_x$.
- Similarly, $\lambda _{p_2+1}+1<\lambda _{p_1}\le M$ gives $f(x_{p_1})-f(x_{p_2+1})>y_{\lambda _{p_1}}-y_{\lambda _{p_2+1}+1}$ (a sum of $e_1-1\ge k_1+1$ gaps), yielding $(f(x_{p_1})-f(x_{p_2+1}))/(x_{p_2+1}-x_{p_1})>h_y/h_x$.

Applying the first bound to $(p_2+1,p_3)$ contradicts concavity of $f$ on $x_{p_1}<x_{p_2+1}<x_{p_3}$. Thus an optimal partition uses at most one rectangle.

*Step 2 (Line-only covers:* $0$ *rectangles).* Put $n=\min (N,M)$. An anti-diagonal matching of size $L$ exists in $\tilde D$ iff $x_k^2+y_{L+1-k}^2\le \rho ^2$ ($1\le k\le L$).

- For integer $\rho =R\ge 1$, the box sizes are $N=R+1$ if $a=b=0$; $N=R$ if $a=1/2$, or $a=0,b>0$; and $N\in \{2R-1,2R\}$ if $a\in (0,1/2)$ (analogously for $M$). Checking the four cases: (i) $a=b=0$ gives $x_k+y_{R+2-k}=R$; (ii) $a,b\in \{0,1/2\}$ not both $0$ gives $x_k+y_{R+1-k}\le R$; (iii) $a\in \{0,1/2\},b\in (0,1/2)$ (or transpose) has $n=R$, $(x_R,y_1)\in \tilde D$, and $x_k+y_{R+1-k}<(R+k)/2<R$ for $k<R$; (iv) $a,b\in (0,1/2)$ has $x_k+y_{2R-k}<R$ if $n=2R-1$, while if $n=2R$ the endpoints $k=1,2R$ lie in $\tilde D$ and for $2\le k\le 2R-1$ ($R\ge 2$) convexity gives $x_k^2+y_{2R+1-k}^2<\frac {k^2+(2R+1-k)^2}{4}\le R^2-R+\tfrac 54<R^2$. Thus every line-only cover costs at least $n$.
- For arbitrary real $\rho$, $h_x(N-1)\le x_N\le \rho$ and $h_y(M-1)\le y_M\le \rho$. For $n\ge 3$ and $1\le k\le n-2$, (5) gives $x_k+y_{n-1-k}<h(n-1)\le \rho$ when $h_x=h_y=h$, and $x_k+y_{n-1-k}<(n-1+k)/2<N-1\le \rho$ when $h_x=1,h_y=\tfrac 12$ (and symmetrically). Thus every line-only cover costs at least $\max (0,n-2)$.

*Step 3 (One-rectangle covers).* Suppose an optimal cover uses one rectangle $S\times T\subseteq \tilde D$, deleted rows $R_{\mathrm {del}}$, and deleted columns $C_{\mathrm {del}}$, with cost $C=|R_{\mathrm {del}}|+|C_{\mathrm {del}}|+d$ strictly below every line-only cover. Let $\tilde D^*=\tilde D\setminus ((R_{\mathrm {del}}\times [M])\cup ([N]\times C_{\mathrm {del}}))\ne \emptyset$, with surviving row indices spanning $[i,p]$ and surviving column indices spanning $[j,q]$, so $(p,q)\in S\times T\subseteq \tilde D$. Every row in $\{1,\dots ,i-1\}\cup \{p+1,\dots ,\lambda '_j\}$ meets column $j\notin C_{\mathrm {del}}$ outside $\tilde D^*$, hence lies in $R_{\mathrm {del}}$; symmetrically $\{1,\dots ,j-1\}\cup \{q+1,\dots ,\lambda _i\}\subseteq C_{\mathrm {del}}$. Thus

$$
C \ge (i-1)+(\lambda '_j-p)+(j-1)+(\lambda _i-q)+d.
$$

Replacing $S\times T$ by the line-only cover $(R_{\mathrm {del}}\cup \{i,\dots ,p\},\,C_{\mathrm {del}}\setminus \{q+1,\dots ,\lambda _i\})$ covers all of $\tilde D$ at cost at most $C-d+(p-i+1)-(\lambda _i-q)$, which must strictly exceed $C$. Hence $\lambda _i-q\le p-i-d$, giving $p-i\ge d\ge 2$ and $\lambda _i-\lambda _p\le \lambda _i-q\le p-i-2$. Whenever $\lambda _i<M$, Step 1’s secant-slope upper bound and strict concavity of $f$ yield $|f'(x_i)|=x_i/f(x_i)<(f(x_i)-f(x_p))/(x_p-x_i)<h_y/h_x$.

For integer $\rho =R\ge 1$, if $M-\lambda _i>k:=i-1$ (forcing $k\ge 1$, $\lambda _i<M$, and $(i,M-k)\notin \tilde D$), then Step 2’s box sizes give $0<f(x_i)<y_{M-k}\le R-h_y k$, so $x_i^2>h_y k(2R-h_y k)>2h_y k f(x_i)$; combined with $x_i<h_x(k+1)\le 2h_x k$, this gives $x_i/f(x_i)>h_y/h_x$, contradiction. Thus $M-\lambda _i\le i-1$, and by transposition $N-\lambda '_j\le j-1$, yielding $C\ge N+M-(p+q)+d\ge B(\tilde D)+d-1$ (since $(p,q)\in \tilde D$). This proves (a).

For general real $\rho$, if $M-\lambda _i\ge i+1$ (forcing $i\ge 2$, $\lambda _i<M$, and $(i,M-i)\notin \tilde D$), then $i$ consecutive gaps of $(y_\ell )$ sum to at least $h_y(i-1)$ by (5), so $0<f(x_i)<y_{M-i}\le \rho -h_y(i-1)$ gives $x_i^2>2h_y(i-1)f(x_i)$, while $x_i<h_x i\le 2h_x(i-1)$ yields $x_i/f(x_i)>h_y/h_x$, contradiction. Hence $M-\lambda _i\le i$ and $N-\lambda '_j\le j$, giving $C\ge N+M-(p+q)+d-2\ge B(\tilde D)+d-3$. Combined with Steps 1 and 2, this proves (c).

*Step 4 (Counterexample (b)).* Scaling $\rho =3.02$ and $a=b=0.01$ by $100$ gives $\rho _{\mathrm {sc}}^2=91{,}204$ and folded distances $(1,99,101,199,201,299,301)$, yielding $\lambda =(7,5,5,5,5,1,1)$ ($P_{\max }=10$, $B=5$). Covering by row $1$, column $1$, and $\{2,3,4,5\}^2$ gives $\kappa _d\le d+2$, while the greedy packing has size $\mu _d=d+2$ for $d=2,3,4$ (explicitly $(1,7),(2,5),(3,4),(6,1)$ for $d=2$; inserting $(4,3)$ for $d=3$; and also $(5,2)$ for $d=4$). □

### 5.3 Uniform-gap centres and off-centre surplus

**Theorem 5.4 (Uniform-gap $r+m$ law and discontinuous radial slope).**

- **(a)** Uniform-gap centres. For every $(a,b)\in \{0,1/4,1/2\}^2$ (the bullets below list one centre of each transposed pair) and every real radius $\rho \ge \sqrt {a^2+b^2}$, $\delta _\rho (a,b)=0$. Hence for every integer $m\ge 0$ and every field extension ${\mathbb{F}} \supseteq {\mathbb{Q}} (a,b)\subseteq {\mathbb{R}}$, the generic rank of a degree-$m$ radial polynomial filling on $D_\rho (a,b)$ is $\min (N,M,r+m)$. For integer radius $R\ge 1$, this equals $r+m$ iff $m\le \min (N,M)-r$, namely:

  - $m\le \lfloor \sqrt {2}R\rfloor -R$ at $(0,0)$ and $(1/2,1/2)$;
  - $m\le \operatorname{round} (\sqrt {2}R)-R$ at $(0,1/2)$;
  - $m\le \lfloor \sqrt {8}R\rfloor -2R$ at $(1/4,1/4)$;
  - $m\le R-r$ at $(0,1/4)$ and $(1/2,1/4)$, where $R-r>(\sqrt {5}-2)R-2$ for all $R\ge 1$.
- **(b)** Linear off-centre surplus and radial slope. Define the piecewise-constant radial slope on $\Omega =[0,1/2]^2$ by

  $$
  c_{\mathrm {rad}}(a,b) = \frac {1}{h_x}+\frac {1}{h_y}-\sqrt {\frac {1}{h_x^2}+\frac {1}{h_y^2}} = \begin {cases} 2-\sqrt {2} & \text {if } a,b\in \{0,1/2\},\\ 3-\sqrt {5} & \text {if exactly one of }a,b\in \{0,1/2\},\\ 4-\sqrt {8} & \text {if } a,b\in (0,1/2). \end {cases}
  $$

  For every $(a,b)\in \Omega$ and every real $\rho \ge 1$,

  $$
  -4 \le B\bigl (\tilde D_\rho (a,b)\bigr ) - c_{\mathrm {rad}}(a,b)\,\rho \le 5, \qquad \delta _\rho (a,b) = \bigl (c_{\mathrm {rad}}(a,b)-c(a,b)\bigr )\rho + O(\rho ^{2/3}),
  $$

  where $c(a,b)$ is the indicator slope of Theorem 3.1. Moreover, $c_{\mathrm {rad}}(a,b)>c(a,b)$ if and only if $(a,b)\notin \{0,1/4,1/2\}^2$, so the nine uniform-gap centres $\{0,1/4,1/2\}^2$ are precisely the centres in $\Omega$ where $\delta _\rho (a,b)=0$ for all nonempty $\rho$ (equivalently, $\delta _\rho (a,b)=o(\rho )$). For every fixed $m\ge 1$, the generic radial polynomial rank over ${\mathbb{R}}$ is $c_{\mathrm {rad}}(a,b)\rho +O_m(1)$.

**Proof.** (a) At $(a,b)\in \{0,1/4,1/2\}^2$, the folded row and column distances have constant steps $h_x,h_y\in \{1/2,1\}$. If $\delta _\rho (a,b)>0$, then (4) yields $p_1<p_2$ with $\Delta _{p_1}\ge 2$ and $\Delta _{p_2}=0$; hence $(f(x_{p_1+1}),f(x_{p_1})]$ contains at least two column points (so $f(x_{p_1})-f(x_{p_1+1})>h_y$) while $(f(x_{p_2+1}),f(x_{p_2})]$ contains none (so $f(x_{p_2})-f(x_{p_2+1})<h_y$), contradicting concavity of $f$ at equal step $h_x$. Thus $\delta _\rho (a,b)=0$, and Proposition 5.2 with Theorem 5.1(c) gives generic rank $\min (N,M,r+m)$. For integer $R\ge 1$, the first three criteria follow from Propositions 2.3 and 2.5. At $(a,1/4)$ with $a\in \{0,1/2\}$, $N=R$, $M=2R$, and $R-r=R-B=P_{\max }-2R-1$; choosing $p=\lfloor R/\sqrt {5}+1-a\rfloor$ and $q=\lfloor 4R/\sqrt {5}+\tfrac 12\rfloor$ gives $x_p\le R/\sqrt {5}$ and $y_q\le 2R/\sqrt {5}$, so $(p,q)\in \tilde D_R$ whenever $p\ge 1$ (checking $(1/2,1/4)$ at $R=1$ directly via $p=1,q=2$), yielding $P_{\max }\ge p+q>\sqrt {5}R-a-\tfrac 12$ and $R-r>(\sqrt {5}-2)R-2$.

(b) Fix $\rho \ge 1$ and $(a,b)\in \Omega$. By (5), $N\le \rho /h_x+1$. Meanwhile $x_{N+1}^2+y_1^2>\rho ^2$ gives $x_{N+1}>\sqrt {\rho ^2-1/4}>\rho -1/4$, so $h_x(N+1)>\rho -1/4$ and $N>\rho /h_x-\tfrac 32$; identically $\rho /h_y-\tfrac 32<M\le \rho /h_y+1$. For any $(p,q)\in \tilde D_\rho$, Cauchy–Schwarz on $h_x(p-1)\le x_p$, $h_y(q-1)\le y_q$ yields $P_{\max }\le \rho \sqrt {h_x^{-2}+h_y^{-2}}+2$. Conversely, set $t_x=\rho h_x^{-1}/\sqrt {h_x^{-2}+h_y^{-2}}$ and $t_y=\rho h_y^{-1}/\sqrt {h_x^{-2}+h_y^{-2}}$ ($t_x^2+t_y^2=\rho ^2$). For $\rho \ge \sqrt {5}/2$, $t_x,t_y\ge \tfrac 12\ge x_1,y_1$, so maximal $p,q\ge 1$ with $x_p\le t_x$, $y_q\le t_y$ satisfy $(p,q)\in \tilde D_\rho$ and $h_x(p+1)>t_x$, $h_y(q+1)>t_y$, giving $P_{\max }>\rho \sqrt {h_x^{-2}+h_y^{-2}}-2$; for $1\le \rho <\sqrt {5}/2$, $\rho \sqrt {h_x^{-2}+h_y^{-2}}-2<\sqrt {10}-2<2\le P_{\max }$ directly. Combining these bounds in $B=N+M+1-P_{\max }$ gives $-4\le B-c_{\mathrm {rad}}(a,b)\rho \le 5$, and Theorem 3.1 yields $\delta _\rho =(c_{\mathrm {rad}}-c)\rho +O(\rho ^{2/3})$.

For strict positivity away from $\{0,1/4,1/2\}^2$: when $a,b\in (0,1/2)$, $c_{\mathrm {rad}}(a,b)=4-\sqrt {8}>c(a,b)$ for $(a,b)\ne (1/4,1/4)$ by Theorem 3.2(a); when $a\in \{0,1/2\}$ and $b\in (0,1/2)$, $c(a,b)=3-(\sqrt {1+(2b)^2}+\sqrt {1+(1-2b)^2})<3-\sqrt {5}=c_{\mathrm {rad}}(a,b)$ for $b\ne \tfrac 14$ by strict convexity of $t\mapsto \sqrt {1+t^2}$ (and symmetrically). Finally, since $c_{\mathrm {rad}}(a,b)<\min (h_x^{-1},h_y^{-1})$, Theorem 5.3(c) gives $\kappa _{m+1}(\tilde D_\rho )=c_{\mathrm {rad}}(a,b)\rho +O_m(1)$. □

Thus, whereas the $m=0$ indicator slope $c(a,b)$ varies continuously from $2-\sqrt {2}$ at the corners to $4-\sqrt {8}$ at $(1/4,1/4)$, for every fixed $m\ge 1$ the generic radial polynomial slope $c_{\mathrm {rad}}(a,b)$ (the limit of generic rank$/\rho$ at a fixed centre as $\rho \to \infty$) jumps discontinuously from $2-\sqrt {2}$ at $(0,0)$ to $4-\sqrt {8}$ at $(\varepsilon ,\varepsilon )$ for any $\varepsilon \in (0,1/2)$: rows at near-equal distances $k\pm \varepsilon$ usually have equal indicator rows but are separated by a generic polynomial of degree $m\ge 1$.

### 5.4 Non-generic polynomials and the exact linear theory

The generic rank in Theorem 5.1(c) does *not* hold for every polynomial $\phi$ that is nonvanishing (or even strictly positive) on the disk, even at $m=1$ and $m=2$; however, an exact characteristic-free determinant identity gives a sufficient condition for $m=1$: every linear $\phi$ with no root on the full sumset $\{u_i+v_j\}$, including unoccupied cells, attains the generic rank. It does not classify the exceptional nonvanishing linear fillings.

**Theorem 5.5 (Nonvanishing counterexamples and exact linear theory).**

- **(a)** Strictly positive counterexamples.

  - **(i)** ($m=1$, density $1/2$ of integer radii.) At $(0,0)$ and integer $R\ge 1$, put $s=\lfloor R/\sqrt {2}\rfloor$. The condition $s^2+(s+1)^2\le R^2<2(s+1)^2$ holds iff $\lfloor \sqrt {2}R\rfloor$ is odd (natural density $1/2$, starting $R=1,4,5,7,8,11,\dots$). For every qualifying $R$, the linear polynomial $\phi (t)=2(s+1)^2-t$ is strictly positive on $D_R(0,0)$ yet $\operatorname{rank} _{\mathbb{R}} A(\phi )=r$. This is below the generic rank for every qualifying $R\ge 4$ (capped at $R=4$, and an uncapped drop $r<r+1<N=R+1$ for $R\ge 5$); at $R=1$ the generic rank is already $r$, so there is no drop.
  - **(ii)** ($m=2$, positive coefficients.) On $D_2(1/4,1/4)$ ($N=M=4$, $r=3$, generic rank $4$ for $m=2$), the polynomial $\phi (t)=1+16\alpha _1t+256t^2$ has all positive coefficients for every $\alpha _1>0$, yet $\det \tilde A(\phi )$ equals $-558{,}907{,}253{,}056$ at $\alpha _1=1$ and $+99{,}938{,}374{,}784$ at $\alpha _1=10$, so some $\alpha _1^*\in (1,10)$ drops the rank to $3<4$.
- **(b)** Exact characteristic-free determinant identity for $m=1$. Let $\phi (t)=\alpha _0+\alpha _1t$. Every $k\times k$ Schoenberg–Whitney shape for $d=2$ ($k+1-t\le \beta _t\le k+2-t$) decomposes block-anti-triangularly (splitting at each $t\ge 2$ with $\beta _t=k+1-t$) into $1\times 1$ blocks and irreducible $\ell \times \ell$ Hessenberg blocks ($\ell \ge 2$) of shape $\beta =(\ell ,\ell ,\ell -1,\dots ,2)$, for which the polynomial identity

  $$
  \det \bigl (\phi (u_i+v_j){\mathbf{1}}_{j\le \beta _i}\bigr )_{1\le i,j\le \ell } = (-1)^{\binom {\ell +1}{2}}\,\alpha _1^2(u_2-u_1)(v_2-v_1)\prod _{q=3}^\ell \phi (u_q+v_{\ell +3-q})
  $$

  holds in ${\mathbb{Z}} [\alpha _0,\alpha _1,u_1,\dots ,u_\ell ,v_1,\dots ,v_\ell ]$. Consequently, over any field ${\mathbb{F}}$ (arbitrary characteristic) in which $u_1,\dots ,u_N$ are distinct and $v_1,\dots ,v_M$ are distinct, every degree-$1$ polynomial $\phi (t)=\alpha _0+\alpha _1t$ ($\alpha _1\ne 0$) with no root in $\{u_i+v_j : 1\le i\le N,\,1\le j\le M\}$—in particular, over ${\mathbb{R}}$ with $u_i,v_j\ge 0$, every positive-coefficient linear polynomial ($\alpha _0,\alpha _1>0$)—attains $\operatorname{rank} _{\mathbb{F}} A(\phi )=\kappa _2(F_{\mathrm {sh}})$ (hence $\min (N,M,B(\tilde D)+1)$ for every integer-radius disk and every uniform-gap real-radius disk).

**Proof.** (a)(i) Since $2(s^2+(s+1)^2)=(2s+1)^2+1$ and $2R^2$ is even, $s^2+(s+1)^2\le R^2<2(s+1)^2$ holds iff $(2s+1)^2<2R^2<(2s+2)^2$, i.e. $\lfloor \sqrt {2}R\rfloor =2s+1$ is odd (equivalently $\{R/\sqrt {2}\}\in (\tfrac 12,1)$, which has density $1/2$ by Weyl equidistribution). Then every cell of $\{0,\dots ,s+1\}^2\setminus \{(s+1,s+1)\}$ lies in $D_R(0,0)$, and since $\phi ((s+1)^2+(s+1)^2)=0$, $\tilde A(\phi )$ coincides entrywise with the restriction of $\phi (u+v)$ to the enlarged Ferrers shape $\tilde D'=\tilde D\cup \{(s+2,s+2)\}$ (the cell of the lattice point $(s+1,s+1)$). Here $P_{\max }(\tilde D')=P_{\max }(\tilde D)+1$, so $B(\tilde D')=B(\tilde D)-1=r-1$. Theorem 5.1(b) gives $\operatorname{rank} _{\mathbb{R}} A(\phi )\le B(\tilde D')+1=r$, while the $r\times r$ triangular minor of Lemma 2.1 gives $\operatorname{rank} _{\mathbb{R}} A(\phi )\ge r$ since $\phi >0$ on $D_R(0,0)$. For $R\ge 5$, $\lfloor \sqrt {2}R\rfloor \ge R+2$ gives $r+1\le R<R+1=N$.

(a)(ii) At $R=2$ and $(1/4,1/4)$, $16u=16v=(1,9,25,49)$ with $16R^2=64$, so $\phi (u_i+v_j)=1+\alpha _1(16u_i+16v_j)+(16u_i+16v_j)^2$. Direct integer evaluation of the $4\times 4$ determinant at $\alpha _1=1$ and $\alpha _1=10$ gives the stated opposite-sign values, and the intermediate value theorem yields $\alpha _1^*\in (1,10)$ with $\det \tilde A(\phi )=0$ (while the $3\times 3$ triangular minor stays invertible since $\phi >0$).

(b) Work first in the rational function field ${\mathbb{Q}} (\alpha _0,\alpha _1,u_1,\dots ,u_\ell ,v_1,\dots ,v_\ell )$. For $\ell =2$, the determinant is $-\alpha _1^2(u_2-u_1)(v_2-v_1)$, matching $(-1)^{\binom {3}{2}}$. For $\ell \ge 3$, subtract row $1$ from row $2$ to obtain $\alpha _1(u_2-u_1)(1,\dots ,1)$ in row $2$, then eliminate entry $(1,\ell )$ using row $2$ so row $1$ becomes $\alpha _1(v_1-v_\ell ,\dots ,v_{\ell -1}-v_\ell ,0)$. Expanding along column $\ell$ pulls out $(-1)^{\ell +2}\alpha _1(u_2-u_1)$ and leaves an $(\ell -1)\times (\ell -1)$ matrix $L_{\ell -1}$ whose top row is $\alpha _1(v_j-v_\ell )$ and whose remaining rows are $\phi (u_q+v_j){\mathbf{1}}_{j\le \ell +2-q}$ ($q=3,\dots ,\ell$).

We show by induction on $n\ge 2$ that the $n\times n$ matrix $L_n$ with top row $\alpha _1(v_j-w)$ and rows $2,\dots ,n$ equal to $\phi (u'_q+v_j){\mathbf{1}}_{j\le n+2-q}$ has determinant

$$
\det L_n = (-1)^{\binom {n-1}{2}+1}\,\alpha _1(v_2-v_1)\prod _{q=2}^n \phi (u'_q+w_q), \qquad w_2:=w,\;\; w_q:=v_{n+3-q}\;(q\ge 3).
$$

For $n=2$, writing $\phi (u'_2+v_j)=\phi (u'_2+w)+\alpha _1(v_j-w)$ and subtracting row $1$ from row $2$ gives $-\alpha _1(v_2-v_1)\phi (u'_2+w)$. For $n\ge 3$, only rows $1$ and $2$ are nonzero in column $n$; subtracting $\frac {\phi (u'_2+v_n)}{\alpha _1(v_n-w)}$ times row $1$ from row $2$ transforms row $2$ into $-\frac {\phi (u'_2+w)}{\alpha _1(v_n-w)}\cdot \alpha _1(v_j-v_n)$ ($1\le j\le n-1$), with $0$ in column $n$. Expanding along column $n$ multiplies $\det L_{n-1}$ (with $w$ replaced by $v_n$) by $(-1)^{1+n}\alpha _1(v_n-w)\cdot \bigl (-\frac {\phi (u'_2+w)}{\alpha _1(v_n-w)}\bigr )=(-1)^n \phi (u'_2+w)$, completing the induction since $n+\binom {n-2}{2}\equiv \binom {n-1}{2}\pmod 2$. Setting $n=\ell -1$, $w=v_\ell$, $u'_q=u_{q+1}$ and multiplying by $(-1)^{\ell +2}\alpha _1(u_2-u_1)$ gives the claimed identity (as $\ell +2+\binom {\ell -2}{2}+1\equiv \binom {\ell +1}{2}\pmod 2$), which therefore holds in ${\mathbb{Z}} [\alpha _0,\alpha _1,u,v]$ and specialises to every field ${\mathbb{F}}$.

Under the stated distinctness and nonvanishing hypotheses, every irreducible block of the greedy Schoenberg–Whitney minor of size $\mu _2(F_{\mathrm {sh}})=\kappa _2(F_{\mathrm {sh}})$ has nonzero determinant, so $\operatorname{rank} _{\mathbb{F}} A(\phi )=\kappa _2(F_{\mathrm {sh}})$. □

A natural candidate for an explicit witness of the generic rank is a fixed power such as $(1+t)^m$. It fails already for $m=3$ on a radius-$2$ disk.

**Proposition 5.6 ($(1+t)^3$ is not a universal witness).** Let $R=2$, centres $(a,a)$ with $a\in [1/4,1/3]$, and $\phi (t)=(1+t)^3$ ($m=3$), with rank over ${\mathbb{R}}$. For every such $a$, the reduced shape $\tilde D_2(a,a)$ has row lengths $(4,4,3,2)$, so $N=M=4$, $r=3$, $\delta _2(a,a)=0$, and the generic rank of a degree-$3$ radial polynomial filling is $\kappa _4(\tilde D_2(a,a))=4$. Exact integer evaluation gives

$$
\begin{align*}
4^{24}\det \tilde A(\phi )\big |_{a=1/4} &= 3{,}053{,}609{,}660{,}711{,}632{,}896,\\ 3^{24}\det \tilde A(\phi )\big |_{a=1/3} &= -2{,}198{,}819{,}347{,}750{,}800,
\end{align*}
$$

so some $a^*\in (1/4,1/3)$ has $\operatorname{rank} _{\mathbb{R}} A(\phi )=3<4$, although $\phi >0$ and all coefficients of $\phi$ are positive.

**Proof.** For $a\in [1/4,1/3]$ the folded distances are $a<1-a<1+a<2-a<2+a$, and $2+a>2$ excludes the fifth. With $u=v=(a^2,(1-a)^2,(1+a)^2,(2-a)^2)$ and $\rho ^2=4$: $u_4+v_1=4-4a+2a^2\le 4$; $u_2+v_4\le 4\iff 2a^2-6a+1\le 0$, which holds for $a\ge (3-\sqrt {7})/2\approx 0.177$; $u_3+v_3\le 4\iff a\le \sqrt {2}-1$; and $u_3+v_4=4+(2a^2-2a+1)>4$. Hence $\lambda =(4,4,3,2)$ throughout the interval, so $r=3$, $P_{\max }=6$, $B=3$ and $\delta =0$. Proposition 5.2 and Theorem 5.3(a) give generic rank $\min (4,4,3+3)=4$. Since the support is fixed on $[1/4,1/3]$, $\det \tilde A(\phi )$ is a polynomial in $a$ there. At $a=1/4$ the scaled squared distances are $16u=(1,9,25,49)$ and $16^3\phi (u_i+v_j)=(16+16u_i+16v_j)^3$; at $a=1/3$ they are $9u=(1,4,16,25)$ and $9^3\phi (u_i+v_j)=(9+9u_i+9v_j)^3$. Exact integer determinants of these $4\times 4$ matrices give the stated values, and the intermediate value theorem yields $a^*$ with $\det \tilde A(\phi )=0$. The $3\times 3$ triangular minor of Lemma 2.1 stays invertible since $\phi >0$, so the rank at $a^*$ is exactly $3$. □

The example lies in the capped regime ($r+m=6>4=\min (N,M)$), as does Theorem 5.5(a)(ii). Hence the family $(\alpha +t)^m$ does not attain the generic rank for every $\alpha >0$; whether some $\alpha$ depending on $m$ always does is not addressed here.

## 6 Open Problems

We close with seven open problems left by this study: four on rank geometry and supports, and three on radial polynomial fillings.

**Open Problem 6.1 (Fine shape of the maximising set).** Subsection 3.3 resolves the diameter and area scaling of $\mathcal {M}_R$ for integer radii $R\ge 1$. Two finer questions about $\mathcal {M}_R$ remain open: does $\mathcal {M}_R$ admit a limiting rescaled shape in the coordinates $\bigl (w_+/\min (R^{-1/2},1-\theta _R),\,w_-/\sqrt {\theta _R/R}\bigr )$ (depending on $\lfloor \sqrt {8}R\rfloor \bmod 2$ and the regime of $\theta _R$), and is $\mathcal {M}_R$ connected for all sufficiently large $R$? (At $R=5$, the closure of a thin maximising cell contains the corner $(0,0)$, which is not itself maximising.)

**Open Problem 6.2 (Maximum rank and localisation at non-integer radius).** As noted in Observation 2.8, the quarter shift $(1/4,1/4)$ fails to maximise $\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)$ at many non-integer radii $\rho$, and the sharp localisation of Subsection 3.3 relies on integer $R$. Find a closed form or sharp characterisation of $\max _{(a,b)\in {\mathbb{R}} ^2}\operatorname{rank} _{\mathbb{F}} D_\rho (a,b)$ for arbitrary real $\rho >0$, and sharpen the $O(\rho ^{-1/6})$ maximiser localisation of Theorem 3.2(a) at real radii.

**Open Problem 6.3 (Ellipses and $\ell _p$ disks).** Lemma 2.1 extends verbatim to axis-parallel ellipses and $\ell _p$ disks ($p>0$), and the main-term calculation of Theorem 3.1 formally predicts a slope $2(A+B)-\sum _{g,h}\sigma _K(h,g)$ in terms of the support function $\sigma _K$ of the quarter shape $K$ (with semi-axes $A,B$). Establish rigorous error terms for ellipses and $\ell _p$ disks ($p>1$), where the curvature profile differs from the circle’s. For axis-parallel ellipses with integer semi-axes the quarter shift need not maximise the rank: with semi-axis $3$ in the first coordinate and $8$ in the second, the rank is $5$ at $(1/4,1/4)$ but $6$ at $(3/8,1/8)$. Which centres maximise the rank of an ellipse?

**Open Problem 6.4 (Exact annulus term rank past the threshold).** Theorem 4.6 locates the exact inner radius $r_E$ where the annulus term rank $\tau (A_{R,r})$ first drops below $\tau _{\mathrm {disk}}$, and Corollary 4.9 determines $\tau (A_{R,r})$ up to an additive $O(1)$ error uniformly across $0\le r\le R-1$. Determine the exact term rank—and how far it falls immediately past $r_E$—for $r\ge r_E$.

**Open Problem 6.5 (Positive-coefficient counterexamples in the uncapped regime).** Theorem 5.5(b) proves that every positive-coefficient linear polynomial attains $\kappa _2$, whereas Theorem 5.5(a)(ii) and Proposition 5.6 give positive-coefficient counterexamples of degrees $2$ and $3$, both in the capped regime $r+m\ge \min (N,M)$ (the uncapped linear counterexample of Theorem 5.5(a)(i) has a negative coefficient). Does a positive-coefficient polynomial of degree $m\ge 2$ fail to attain $\kappa _{m+1}(\tilde D_\rho (a,b))$ in the uncapped regime $r+m<\min (N,M)$?

**Open Problem 6.6 (Positive characteristic for $m\ge 2$).** Theorem 5.1(b) gives the upper bound $\operatorname{rank} _{\mathbb{F}} A(\phi )\le \kappa _{m+1}(F_{\mathrm {sh}})$ over every field, and Theorem 5.5(b) gives a sufficient condition for attaining it at $m=1$ in arbitrary characteristic. Identify a sharp prime threshold for attaining $\kappa _{m+1}(\tilde D_R(a,b))$ over fields of characteristic $p>0$ when $m\ge 2$. (Here $(a,b)$ is rational, $p$ does not divide the denominators of $a$ and $b$, the squared offsets are reduced modulo $p$, and the support remains that of the real disk.)

**Open Problem 6.7 (Real-radius deficit locus).** Theorem 5.3(b)–(c) shows that $\kappa _d(\tilde D_\rho (a,b))$ stays within $2$ of $\min (N,M,B(\tilde D)+d-1)$ at every real radius $\rho$ and can drop by $2$ (at $\rho =3.02$, $a=b=0.01$). Characterise which triples $(\rho ,a,b)$ achieve deficit $1$ or $2$.

## Use of generative AI

This paper was produced with extensive use of multiple generative AI tools. Under my direction, these tools contributed substantially to developing the results and proofs, drafting the text, writing the verification and figure code, searching the literature, and reviewing the manuscript for errors. The mathematical results have been formally verified in the Lean 4 proof assistant, apart from the running-time remark in Theorem 5.1(a). The formal proofs were also written with these tools, some of them follow a different route from the proofs printed here, and the agreement between the formal statements and the text was checked with these tools. I take full responsibility for the contents of the paper, including any errors.

## Code availability

The Lean project and the scripts that check selected numerical examples and generate the figure data are available at [`https://github.com/joshbla/lattice-disk-matrices`](https://github.com/joshbla/lattice-disk-matrices) and archived on Zenodo together with this paper at [`https://doi.org/10.5281/zenodo.25515043`](https://doi.org/10.5281/zenodo.25515043).

## A Proof of Theorem 2.13

We first collect the counting obstructions forced by a unit-spaced sublattice of folded distances (Lemma A.1), then rule out maximal points at the lower height of a close pair, with one explicit exception (Lemma A.2), and finally construct a circle-avoiding path from any point of a minimising cell to $\partial \Omega$. The sampling convention is the default one: closed disks of integer radius $R\ge 1$ on ${\mathbb{Z}} ^2$. Points $(x,y)$ of $X_a\times Y_b$ are drawn in the plane, so in this appendix a *column* is a line of constant $x$ (a row distance of the matrix) and a *row* is a line of constant $y$.

For $(a,b)\in (0,1/2)^2$ and integer $R\ge 1$, write $P=P_{a,b}(R)$ and call two points $p,q\in P$ *incompatible* if their componentwise maximum $p\vee q=(\max (p_1,q_1),\max (p_2,q_2))$ lies outside the closed disk $B_R=\{(\xi ,\eta )\in {\mathbb{R}} ^2:\xi ^2+\eta ^2\le R^2\}$. Call a unit-spaced sublattice

$$
G = (c_x+{\mathbb{Z}} _{\ge 0})\times (c_y+{\mathbb{Z}} _{\ge 0}) \subseteq X_a\times Y_b \qquad \bigl (c_x\in \{a,1-a\},\ c_y\in \{b,1-b\}\bigr )
$$

*admissible* if $c_x+c_y\ge \tfrac 12$ and both $(c_x+R-1,c_y)$ and $(c_x,c_y+R-1)$ lie in $P$. For such a sublattice, write $p_{m,n}=(c_x+m,c_y+n)$, $P_G=G\cap P$, and $T_G=\max P_G$ (the maximal elements of $P_G$ under the componentwise order).

**Lemma A.1 (Unit-sublattice obstructions at minimum rank).** Let $R\ge 1$ be an integer and let $(a,b)\in (0,1/2)^2$ satisfy $|\max P_{a,b}(R)|<2R-\sqrt {2}R+\tfrac 12$. Then for every admissible unit sublattice $G=(c_x+{\mathbb{Z}} _{\ge 0})\times (c_y+{\mathbb{Z}} _{\ge 0})$:

- **(a)** Antichain and sum-cap bounds.

  - **(i)** No point $p\in P$ is incompatible with every $q\in T_G$.
  - **(ii)** No $q_0\in T_G$ and incompatible pair $p,p'\in P$ have both $p$ and $p'$ incompatible with every $q\in T_G\setminus \{q_0\}$.
  - **(iii)** There is no $g\in {\mathbb{R}}$ with $g+c_x+c_y\ge \tfrac 32$ such that $(c_x+u)+(c_y+v)\le \sqrt {2}R-g$ for every $p_{u,v}\in P_G$.
- **(b)** Cell obstruction. There is no $p=(x,y)\in P$ and $(m,n)\in {\mathbb{Z}} _{\ge 0}^2$ such that $c_x+m\le x\le c_x+m+1$, $c_y+n\le y\le c_y+n+1$, $(c_x+m+1)^2+y^2>R^2$, $x^2+(c_y+n+1)^2>R^2$, and $(x-(c_x+m))+(y-(c_y+n))\ge 1$.
- **(c)** Row-step obstruction. There are no $(m,n)\in {\mathbb{Z}} _{\ge 0}^2$, $p=(x,c_y+n)\in P$, and $y'\in Y_b$ such that $c_x+m\le x$, $c_y+n\le y'\le c_y+n+1$, $(c_x+m+1)^2+(c_y+n)^2>R^2$, $x^2+(y')^2>R^2$, and $(c_x+m)^2+(y')^2\le R^2$.
- **(d)** Near-diagonal row obstruction. There are no $(m,n)\in {\mathbb{Z}} _{\ge 0}^2$, $p=(x,c_y+n)\in P$, $y'\in Y_b$, and $g\in {\mathbb{R}}$ such that $c_x+m\le x$, $c_y+n\le y'\le c_y+n+1$, $(c_x+m+1)^2+(c_y+n)^2>R^2$, $x^2+(y')^2>R^2$, $(c_x+m)+(c_y+n)\le \sqrt {2}R-g$, $g+c_x+c_y\ge \tfrac 32$, and such that $(c_x+m)^2+(y')^2>R^2$ implies $|(c_x+m)-(c_y+n)|\le 2$.

**Proof.** (a) Any finite pairwise-incompatible subset $A\subseteq P$ satisfies $|A|\le |\max P|$: because $P$ is finite, each $p\in A$ is dominated by some $\phi (p)\in \max P$, and $\phi (p)=\phi (q)$ forces $p\vee q\le \phi (p)\in P$, hence $p=q$. Next, $T_G$ is pairwise incompatible: distinct $p_{m,n},p_{m',n'}\in T_G$ cannot be comparable, so without loss of generality $m<m'$ and $n>n'$; then $p_{m,n}\vee p_{m',n'}=p_{m',n}\ge p_{m+1,n}\notin P_G$, so $p_{m',n}\notin P$.

We bound $|T_G|$ below by the concavity argument of Proposition 2.3. Put $L=\max \{m\in {\mathbb{Z}} _{\ge 0}:p_{m,0}\in P_G\}$ and $h_m=\max \{n\in {\mathbb{Z}} _{\ge 0}:p_{m,n}\in P_G\}=\lfloor f(m)\rfloor$ for $0\le m\le L$, where $f(t)=\sqrt {R^2-(t+c_x)^2}-c_y$. Admissibility gives $L\ge R-1$ and $h_0\ge R-1$. Since $0<c_x<1$, we have $c_x+L<R$, so $f$ is smooth and strictly concave on $[0,L]$ ($f''(t)=-R^2(R^2-(t+c_x)^2)^{-3/2}<0$). The real drops $f(m)-f(m+1)$ strictly increase with $m$, so no repeat ($h_k=h_{k+1}$) can occur after any drop $h_m-h_{m+1}\ge 2$. Therefore $M:=\max _{0\le m\le L}(m+h_m)=\max \{u+v:p_{u,v}\in P_G\}$ equals $h_0$ plus the number of repeats. As in Lemma 2.1, $|T_G|$ equals the number of distinct values among $h_0\ge \dots \ge h_L\ge 0$, which is $(L+1)-(\text {number of repeats})$. Hence

$$
|T_G| = L + h_0 + 1 - M \ge 2R - 1 - M.
$$

For every $p_{u,v}\in P_G$, Cauchy–Schwarz yields $(c_x+u)+(c_y+v)\le \sqrt {2}R$, so $M\le \sqrt {2}R-c_x-c_y$ and

$$
|T_G| \ge 2R - 1 + c_x + c_y - \sqrt {2}R \ge 2R - \sqrt {2}R - \tfrac 12.
$$

Consequently $|T_G|+1\ge 2R-\sqrt {2}R+\tfrac 12>|\max P|$. If $p\in P$ were incompatible with every $q\in T_G$, then $p\notin T_G$ (since $p\vee p=p\in P$) and $T_G\cup \{p\}$ would be pairwise incompatible of size $|T_G|+1>|\max P|$, proving (i). If $q_0\in T_G$ and incompatible $p,p'\in P$ were both incompatible with $T_G\setminus \{q_0\}$, then $p\ne p'$ and $p,p'\notin T_G\setminus \{q_0\}$, so $(T_G\setminus \{q_0\})\cup \{p,p'\}$ would be pairwise incompatible of size $|T_G|+1>|\max P|$, proving (ii). If $(c_x+u)+(c_y+v)\le \sqrt {2}R-g$ for all $p_{u,v}\in P_G$ with $g+c_x+c_y\ge \tfrac 32$, then $M\le \sqrt {2}R-c_x-c_y-g$, giving $|T_G|\ge 2R-1+c_x+c_y+g-\sqrt {2}R\ge 2R-\sqrt {2}R+\tfrac 12>|\max P|$, contradicting $|T_G|\le |\max P|$ and proving (iii).

(b) Suppose such $p=(x,y)$ and $(m,n)$ exist.

- If $p_{m,n+1}\in P_G$, take any $q=p_{u,v}\in T_G$. If $u\ge m+1$, then $p\vee q\ge (c_x+m+1,y)\notin B_R$; if $u\le m$, then $p_{u,n+1}\in P_G$ by down-closure, so maximality of $q$ forces $v\ge n+1$ and $p\vee q\ge (x,c_y+n+1)\notin B_R$. This contradicts (a)(i).
- If $p_{m+1,n}\in P_G$, splitting on $v\ge n+1$ versus $v\le n$ symmetrically shows $p$ is incompatible with every $q\in T_G$, contradicting (a)(i).
- Otherwise $p_{m,n+1},p_{m+1,n}\notin P_G$. We claim $u+v\le m+n$ for every $p_{u,v}\in P_G$. Suppose for contradiction that $p_{u,v}\in P_G$ has $u+v\ge m+n+1$, and put $S=(c_x+m)+(c_y+n)+1$ and $B=(x,S-x)$. Since $c_x+m\le x\le c_x+m+1$ and $x+y\ge S$, we have $0\le c_y+n\le S-x\le y$, so $B\in B_R$. If $u\le m$, set $k=m-u\ge 0$; then $v\ge n+1+k$, so $A:=p_{u,n+1+k}\in P_G$ satisfies $A_1+A_2=S=B_1+B_2$ and $A_1=c_x+u\le c_x+m\le x=B_1$, placing $p_{m,n+1}$ on the segment $AB\subset B_R$ by convexity of $B_R$, a contradiction. If $u\ge m+1$, set $k=\min (u-m-1,n)\ge 0$ and $l=n-k\ge 0$; then $m+1+k\le u$ and $l\le v$ (trivially if $l=0$, and from $u+v\ge m+n+1$ if $k=u-m-1$), so $A:=p_{m+1+k,l}\in P_G$ satisfies $A_1+A_2=S=B_1+B_2$ and $B_1=x\le c_x+m+1\le A_1$, placing $p_{m+1,n}$ on the segment $BA\subset B_R$, a contradiction.

Thus every $p_{u,v}\in P_G$ has $(c_x+u)+(c_y+v)\le (c_x+m)+(c_y+n)\le x+y-1\le \sqrt {2}R-1$, contradicting (a)(iii) with $g=1$.

(c) Suppose such $p=(x,c_y+n)$, $m$, and $y'$ exist. If $p_{m,n+1}\in P_G$, then for every $q=p_{u,v}\in T_G$: if $u\ge m+1$ then $p\vee q\ge (c_x+m+1,c_y+n)\notin B_R$, while if $u\le m$ then down-closure from $p_{m,n+1}$ and maximality of $q$ force $v\ge n+1$, giving $p\vee q\ge (x,c_y+n+1)\ge (x,y')\notin B_R$, contradicting (a)(i). If $p_{m,n+1}\notin P_G$, then $p_{m,n}\le p$ gives $p_{m,n}\in P_G$, so $q_0:=p_{m,n}\in T_G$. Put $p'=(c_x+m,y')\in P$; then $p\vee p'=(x,y')\notin B_R$. For any $q=p_{u,v}\in T_G\setminus \{q_0\}$: if $u\ge m+1$, both $p\vee q$ and $p'\vee q$ are $\ge (c_x+m+1,c_y+n)\notin B_R$; if $u\le m$, incomparability with $q_0=p_{m,n}$ forces $v\ge n+1$, giving $p\vee q\ge (x,y')\notin B_R$ and $p'\vee q\ge p_{m,n+1}\notin B_R$. This contradicts (a)(ii).

(d) By (c) we must have $(c_x+m)^2+(y')^2>R^2$. Since $y'\le c_y+n+1$, this implies $p_{m,n+1}\notin P_G$; also $p_{m+1,n}\notin P_G$ and $|(c_x+m)-(c_y+n)|\le 2$. We claim $u+v\le m+n$ for every $p_{u,v}\in P_G$, which contradicts (a)(iii). Suppose $p_{u,v}\in P_G$ has $u+v\ge m+n+1$.

- If $u\le m$, set $k=m-u\ge 0$, so $A:=p_{u,n+1+k}\in P_G$; since $p_{m,n+1}\notin P_G$, we have $k\ge 1$. Its reflection $A^{\mathrm {refl}}:=(A_2,A_1)\in B_R$ has the same coordinate sum $(c_x+m)+(c_y+n+1)$ and satisfies $A_1=c_x+u<c_x+m\le c_y+n+1+k=A^{\mathrm {refl}}_1$ (since $(c_y+n)-(c_x+m)\ge -2$ and $k\ge 1$), placing $p_{m,n+1}$ on $AA^{\mathrm {refl}}\subset B_R$, contradiction.
- If $u\ge m+1$, set $k=\min (u-m-1,n)\ge 0$ and $l=n-k\ge 0$, so $A:=p_{m+1+k,l}\in P_G$ and $k\ge 1$ (since $p_{m+1,n}\notin P_G$). Again $A^{\mathrm {refl}}=(A_2,A_1)\in B_R$ has coordinate sum $(c_x+m+1)+(c_y+n)$ and satisfies $A^{\mathrm {refl}}_1=c_y+n-k\le c_x+m+1<A_1$ (since $(c_x+m)-(c_y+n)\ge -2$ and $k\ge 1$), placing $p_{m+1,n}$ on $A^{\mathrm {refl}}A\subset B_R$, contradiction. □

Observe that for $(a,b)\in (0,1/2)^2$, the folded distance sets are $X_a=\{a+m,\,1-a+m:m\in {\mathbb{Z}} _{\ge 0}\}$ and $Y_b=\{b+n,\,1-b+n:n\in {\mathbb{Z}} _{\ge 0}\}$. When $b$ is near $1/2$, consecutive close pairs in $Y_b$ have the form $(b+n,1-b+n)$; when $b$ is near $0$, they have the form $(1-b+n,b+n+1)$ (that is, $(k-b,k+b)$ with $k=n+1$). Note also that transposition preserves the hypotheses of Lemma A.1, since $|\max P_{b,a}(R)|=|\max P_{a,b}(R)|$.

**Lemma A.2 (Low corners at minimum rank).** Let $R\ge 1$ be an integer and let $(a,b)\in (0,1/2)^2$ satisfy $|\max P_{a,b}(R)|<2R-\sqrt {2}R+\tfrac 12$.

- **(a)** If $\tfrac 14\le b<\tfrac 12$, $a\le b$, and $a+b\ge \tfrac 12$, then no element of $\max P_{a,b}(R)$ has second coordinate $b+n$ ($n\in {\mathbb{Z}} _{\ge 0}$).
- **(b)** If $0<b\le a<\tfrac 12$ and $a+b\le \tfrac 12$, and $(x,1-b+n)\in \max P_{a,b}(R)$ ($n\in {\mathbb{Z}} _{\ge 0}$), then $x=R-a$ and $a^2+(R-b)^2>R^2$.

**Proof.** Write $G(c_x,c_y)=(c_x+{\mathbb{Z}} _{\ge 0})\times (c_y+{\mathbb{Z}} _{\ge 0})$ and $P=P_{a,b}(R)$. Throughout, we use $x^2+y^2\le R^2\implies x+y\le \sqrt {2}R$ and the fact that if $(x,y)\in \max P$, then $(x',y)\notin B_R$ for every $x'\in X_a$ with $x'>x$, and $(x,y')\notin B_R$ for every $y'\in Y_b$ with $y'>y$.

(a) Suppose for contradiction that $p=(x,b+n)\in \max P$. By maximality,

$$
x^2 + (1-b+n)^2 > R^2. \tag{6}
$$

First check that $G'=G(a,1-b)$ is admissible: $a+(1-b)=1-(b-a)>\tfrac 12$; since $1-b\le 1-a<1\le 2R-1+a$ we have $(a+R-1)^2+(1-b)^2=R^2-(1-a)(2R-1+a)+(1-b)^2\le R^2$; and since $a\le b<1\le 2R-b$ we have $a^2+(R-b)^2=R^2-b(2R-b)+a^2\le R^2$.

*Case 1:* $x=1-a+m$ ($m\ge 0$). Maximality gives $(a+m+1)^2+(b+n)^2>R^2$. If $n=0$, then for every $q=(a+u,1-b+v)\in T_{G'}$, $u\le m$ gives $p\vee q\ge (x,1-b)\notin B_R$ by (6) and $u\ge m+1$ gives $p\vee q\ge (a+m+1,b)\notin B_R$, contradicting Lemma A.1(a)(i). If $n=n'+1$ ($n'\ge 0$), then $p$ lies in cell $(m,n')$ of $G'$ with excess $(x-(a+m))+(b+n'+1-(1-b+n'))=(1-2a)+2b=1+2(b-a)\ge 1$, contradicting Lemma A.1(b).

*Case 2:* $x=a+m$ ($m\ge 0$). Maximality gives $(1-a+m)^2+(b+n)^2>R^2$.

*Subcase 2a:* $(R-a)^2+(1-b)^2\le R^2$. Then $G=G(1-a,1-b)$ is admissible: $(1-a)+(1-b)>1$, the first endpoint bound is the subcase hypothesis, and for $(1-a)^2+(R-b)^2\le R^2$, at $R=1$ this coincides with the hypothesis while for $R\ge 2$ we have $1-a\le \tfrac 12+b$ and $b(2R-b)-(\tfrac 12+b)^2\ge b(4-b)-(\tfrac 12+b)^2=2b(1-b)+(b-\tfrac 14)>0$. If $m=0$, every $q\in T_G$ has $p\vee q\ge (1-a,b+n)\notin B_R$, contradicting Lemma A.1(a)(i). If $m=m'+1$ and $n=0$, every $q=(1-a+u,1-b+v)\in T_G$ has $p\vee q\ge (a+m'+1,1-b)\notin B_R$ (for $u\le m'$) or $p\vee q\ge (1-a+m'+1,b)\notin B_R$ (for $u\ge m'+1$), again contradicting Lemma A.1(a)(i). If $m=m'+1$ and $n=n'+1$, then $p$ lies in cell $(m',n')$ of $G$ with excess $2a+2b\ge 1$, contradicting Lemma A.1(b).

*Subcase 2b:* $(R-a)^2+(1-b)^2>R^2$. We must have $n\ge 1$: if $n=0$, then $a+m\le R$ forces $m\le R-1$, so $(a+m)^2+(1-b)^2\le (a+R-1)^2+(1-b)^2\le R^2$ by admissibility of $G'$, contradicting (6). Write $n=n'+1$ ($n'\ge 0$).

- If $a+m\le b+n'+1$, apply Lemma A.1(d) to the transposed admissible grid $G'^{\mathsf{T}} =G(1-b,a)$ for $(b,a)$ at $p^{\mathsf{T}} =(b+n'+1,a+m)$, column $n'$, row $m$, $y'=1-a+m$, and $g=2b$ (noting $g+(1-b)+a=1+a+b\ge \tfrac 32$ and $(1-b+n')+(a+m)=(b+n'+1)+(a+m)-2b\le \sqrt {2}R-2b$). The right wall $(1-b+n'+1,a+m)$ and up wall $(b+n'+1,1-a+m)$ lie outside $B_R$. If $(1-b+n')^2+(1-a+m)^2>R^2$, subtracting $p\in B_R$ yields $(1-2a)(2m+1)>2b(2n'+2)$; since $0<1-2a\le 2b$, this forces $2m+1>2n'+2$, hence $m\ge n'+1$ and $(a+m)-(1-b+n')=(m-n'-1)+a+b\ge \tfrac 12>-2$, while $a+m\le b+n'+1$ gives $(a+m)-(1-b+n')\le 2b<2$. Contradiction.
- If $a+m>b+n'+1$, then $a\le b$ forces $m\ge n'+2$; write $m=m'+1$ with $m'\ge n'+1\ge 1$. Consider $p_1=(1-a+m',\,1-b+n'+1)\in X_a\times Y_b$. Since $1-2b\le 2a$ and $2n'+3<2m'+2$, we have

  $$
  (1-a+m')^2+(1-b+n'+1)^2 - \bigl ((a+m'+1)^2+(b+n'+1)^2\bigr ) = (1-2b)(2n'+3) - 2a(2m'+2) < 0,
  $$

  so $p_1\in P$. Apply Lemma A.1(d) to $G'$ at $p_1$, column $m'$, row $n'+1$, $y'=b+n'+2$, and $g=2b$ (with $(a+m')+(1-b+n'+1)=(a+m'+1)+(b+n'+1)-2b\le \sqrt {2}R-2b$ and $g+a+(1-b)=1+a+b\ge \tfrac 32$). The right wall $(a+m'+1,1-b+n'+1)$ is outside $B_R$ by (6). For the up wall, $a+m'+1\le R$ and the subcase hypothesis $2Ra-a^2<(1-b)^2\le \tfrac {9}{16}$ give $4a(m'+1)=4a(a+m'+1)-4a^2\le 2(2Ra-a^2)-2a^2<\tfrac 98<2\le 4b(n'+2)$, whence

  $$
  (1-a+m')^2+(b+n'+2)^2 - \bigl ((a+m'+1)^2+(1-b+n'+1)^2\bigr ) = 4b(n'+2)-4a(m'+1) > 0,
  $$

  putting $(1-a+m',b+n'+2)$ outside $B_R$. Finally, if $(a+m')^2+(b+n'+2)^2>R^2$, subtracting $p\in B_R$ gives $2(b+n')+3>2(a+m')+1$, i.e. $a+m'<b+n'+1<1-b+n'+1$, while $m'\ge n'+1$ gives $(a+m')-(1-b+n'+1)=(m'-n'-1)+a+b-1\ge -\tfrac 12>-2$. Contradiction.

(b) Let $p=(x,1-b+n)\in \max P$. Maximality gives

$$
x^2 + (b+n+1)^2 > R^2. \tag{7}
$$

The grid $G=G(1-a,b)$ is admissible: $(1-a)+b=1-(a-b)>\tfrac 12$, $(R-a)^2+b^2=R^2-a(2R-a)+b^2\le R^2$ (since $b\le a<1\le 2R-a$), and $(1-a)^2+(b+R-1)^2=R^2-(1-b)(2R-1+b)+(1-a)^2\le R^2$ (since $1-a\le 1-b<1\le 2R-1+b$).

*Case 1:* $x=a+m$ ($m\ge 0$). Maximality gives $(1-a+m)^2+(1-b+n)^2>R^2$. If $m=0$, every $q\in T_G$ has $p\vee q\ge (1-a,1-b+n)\notin B_R$, contradicting Lemma A.1(a)(i). If $m=m'+1$, then $p$ lies in cell $(m',n)$ of $G$ with excess $2a+(1-2b)=1+2(a-b)\ge 1$, contradicting Lemma A.1(b).

*Case 2:* $x=1-a+m$ ($m\ge 0$). Maximality gives

$$
(a+m+1)^2 + (1-b+n)^2 > R^2, \tag{8}
$$

and hence also $(1-a+m+1)^2+(1-b+n)^2>R^2$.

*Subcase 2a:* $1-a+m\le 1-b+n$. Apply Lemma A.1(d) to $G^{\mathsf{T}} =G(b,1-a)$ at $p^{\mathsf{T}} =(1-b+n,1-a+m)$, column $n$, row $m$, $y'=a+m+1$, and $g=1-2b$ (noting $(b+n)+(1-a+m)=(1-b+n)+(1-a+m)-(1-2b)\le \sqrt {2}R-(1-2b)$ and $g+b+(1-a)=2-a-b\ge \tfrac 32$). The right and up walls are outside $B_R$ by (7) and (8). If $(b+n)^2+(a+m+1)^2>R^2$, subtracting $p\in B_R$ gives $2a(2m+2)>(1-2b)(2n+1)$; since $0<2a\le 1-2b$, this yields $2m+2>2n+1$, so $m\ge n$ and $(1-a+m)-(b+n)=(m-n)+1-a-b\ge \tfrac 12>-2$, while $1-a+m\le 1-b+n$ gives $(1-a+m)-(b+n)\le 1-2b<2$. Contradiction.

*Subcase 2b:* $1-a+m>1-b+n$ *and* $a^2+(R-b)^2\le R^2$. Then $G_1=G(a,1-b)$ is admissible: $a+(1-b)\ge 1$, the second endpoint bound is the hypothesis, and for $(a+R-1)^2+(1-b)^2\le R^2$, at $R=1$ this coincides with the hypothesis while for $R\ge 2$ we have $(1-a)(2R-1+a)>\tfrac 12\cdot 3>(1-b)^2$. Apply Lemma A.1(d) to $G_1$ at $p$, column $m$, row $n$, $y'=b+n+1$, and $g=1-2a$ (noting $(a+m)+(1-b+n)=(1-a+m)+(1-b+n)-(1-2a)\le \sqrt {2}R-(1-2a)$ and $g+a+(1-b)=2-a-b\ge \tfrac 32$). The right and up walls lie outside $B_R$ by (8) and (7). If $(a+m)^2+(b+n+1)^2>R^2$, subtracting $p\in B_R$ gives $2b(2n+2)>(1-2a)(2m+1)$; since $0<2b\le 1-2a$, this forces $n\ge m$, so $(a+m)-(1-b+n)=(m-n)+a+b-1\le -\tfrac 12<2$, while $1-a+m>1-b+n$ gives $(a+m)-(1-b+n)>2a-1>-2$. Contradiction.

*Subcase 2c:* $1-a+m>1-b+n$ *and* $a^2+(R-b)^2>R^2$. Since $1-a+m\le R$, we have $m+1\le R$. If $m+1=R$, then $x=R-a$ and the claim holds. Suppose for contradiction that $m+2\le R$. Because $1-a+m>1-b+n$ and $b\le a$, we have $m\ge n+1\ge 1$; write $m=m'+1$, so $m'\ge n\ge 0$ and $m'+3\le R$.

We first show that $(a+m'+1)^2+(1-b+n+1)^2\le R^2$. Suppose not, and put $p_1=(a+m'+1,b+n+1)\in X_a\times Y_b$. Since $2b\le 1-2a$ and $2n+2<2m'+3$, we have

$$
(a+m'+1)^2+(b+n+1)^2 - \bigl ((1-a+m'+1)^2+(1-b+n)^2\bigr ) = 2b(2n+2)-(1-2a)(2m'+3) < 0,
$$

so $p_1\in P$. Apply Lemma A.1(d) to $G(1-a,b)$ at $p_1$, column $m'$, row $n+1$, $y'=1-b+n+1$, and $g=1-2b$ (with $(1-a+m')+(b+n+1)=(1-a+m'+1)+(1-b+n)-(1-2b)\le \sqrt {2}R-(1-2b)$ and $g+(1-a)+b=2-a-b\ge \tfrac 32$). The right wall is outside $B_R$ by (7) and the up wall by assumption. If $(1-a+m')^2+(1-b+n+1)^2>R^2$, subtracting $p\in B_R$ gives $2(1-b+n)+1>2(1-a+m')+1$, so $1-a+m'<1-b+n<b+n+1$, while $m'\ge n$ gives $(1-a+m')-(b+n+1)=(m'-n)-a-b\ge -\tfrac 12>-2$. Contradiction. Thus $(a+m'+1)^2+(1-b+n+1)^2\le R^2$; subtracting this from (7) yields

$$
(1-2b)(2n+3) < (1-2a)(2m'+3). \tag{9}
$$

Now consider the column $x_2=a+m'+2\in X_a$. Since $m'+3\le R$, we have $x_2\le R-1+a$, so $x_2^2+b^2\le R^2-(1-a)(2R-1+a)+b^2<R^2$ (as $b<\tfrac 12<1-a$ and $b<1\le 2R-1+a$). Hence $y_2:=Y(x_2)\ge b$ exists, $p_2:=(x_2,y_2)\in P$, and (8) gives $y_2<1-b+n$. We claim $(1-a+m'+2)^2+y_2^2>R^2$. Suppose to the contrary that $(1-a+m'+2)^2+y_2^2\le R^2$. Comparing with (7) gives

$$
(1-a+m'+2)^2+(b+n)^2 - \bigl ((1-a+m'+1)^2+(b+n+1)^2\bigr ) = 2(m'-n)+4-2(a+b) \ge 3 > 0,
$$

so $(1-a+m'+2)^2+(b+n)^2>R^2$, forcing $y_2<b+n$. Writing $y_2=b+j$ or $y_2=1-b+j$ ($j\ge 0$), we get $j\le n-1$ in both cases. Let $y_2^+\in Y_b$ be the successor of $y_2$ ($1-b+j$ or $b+j+1$); maximality of $y_2$ gives $x_2^2+(y_2^+)^2>R^2$, and subtracting $(1-a+m'+2)^2+y_2^2\le R^2$ gives

$$
(y_2^+)^2-y_2^2 > (1-a+m'+2)^2-(a+m'+2)^2 = (1-2a)(2m'+5).
$$

If $y_2=b+j$, then $(y_2^+)^2-y_2^2=(1-2b)(2j+1)<(1-2b)(2n+3)<(1-2a)(2m'+3)<(1-2a)(2m'+5)$ by (9); if $y_2=1-b+j$, then $(y_2^+)^2-y_2^2=2b(2j+2)\le (1-2a)(2n)<(1-2a)(2m'+5)$ (as $2b\le 1-2a$ and $j+1\le n\le m'$). Both contradict the inequality above, proving $(1-a+m'+2)^2+y_2^2>R^2$.

Finally, apply Lemma A.1 to $G(1-a,b)$ at $p_2=(a+m'+2,y_2)$:

- If $y_2=b+j$, then $b+j<1-b+n$ gives $j\le n$, so $1-b+j\le 1-b+n$ and hence $(1-a+m'+1)^2+(1-b+j)^2\le (1-a+m'+1)^2+(1-b+n)^2\le R^2$. With right wall $(1-a+m'+2,b+j)\notin B_R$ and up wall $(a+m'+2,1-b+j)\notin B_R$ (by maximality of $y_2$), Lemma A.1(c) at column $m'+1$, row $j$, and $y'=1-b+j$ yields a contradiction.
- If $y_2=1-b+j$, then $p_2$ lies in cell $(m'+1,j)$ of $G$ with right wall $(1-a+m'+2,1-b+j)\notin B_R$, top wall $(a+m'+2,b+j+1)\notin B_R$, and excess $2a+(1-2b)=1+2(a-b)\ge 1$, contradicting Lemma A.1(b). □

**Proof of Theorem 2.13.** Pick $(a,b)\in F\subseteq (0,1/2)^2\setminus \bigcup _{p\in {\mathbb{Z}} ^2}C_p$. Because $\sqrt {2}R$ is irrational, Lemma 2.1 gives $|\max P_{a,b}(R)|=2R-\operatorname{round} (\sqrt {2}R)<2R-\sqrt {2}R+\tfrac 12$, and because $(a,b)\notin \bigcup _{p\in {\mathbb{Z}} ^2}C_p$, no pair $(x,y)\in X_a\times Y_b$ satisfies $x^2+y^2=R^2$. By transposition symmetry across the diagonal $a=b$ (which preserves $\Omega$, $\partial \Omega$, $\bigcup _{p\in {\mathbb{Z}} ^2}C_p$, and $\operatorname{rank} _{\mathbb{F}} D_R$), we may assume $\min (b,\tfrac 12-b)\le \min (a,\tfrac 12-a)$.

To show $\overline {F}\cap \partial \Omega \ne \emptyset$, it suffices to exhibit a continuous curve $\gamma :[0,1]\to \Omega$ with $\gamma (1)=(a,b)$, $\gamma (0)\in \partial \Omega$, and $\gamma (t)\in (0,1/2)^2\setminus \bigcup _{p\in {\mathbb{Z}} ^2}C_p$ for all $t\in (0,1]$: then $\gamma ((0,1])$ is connected and contains $(a,b)\in F$, so $\gamma ((0,1])\subseteq F$ and $\gamma (0)\in \overline {F}\cap \partial \Omega$. Note that $(a',b')$ avoids $\bigcup _{p\in {\mathbb{Z}} ^2}C_p$ if and only if $x^2+y^2\ne R^2$ for all $x\in X_{a'}$ and $y\in Y_{b'}$.

Observe also the *split-pair principle*: if $y<y'$ are consecutive elements of $Y_b$ (no element of $Y_b$ lies strictly between them) and $x^2+y^2\le R^2<x^2+(y')^2$ for some $x\in X_a$, then any maximal element $(x',v)\in \max P_{a,b}(R)$ dominating $(x,y)$ satisfies $(x')^2+v^2\le R^2<x^2+(y')^2\le (x')^2+(y')^2$, hence $y\le v<y'$, so $v=y$ and $(x',y)\in \max P_{a,b}(R)$.

*Case 1:* $\tfrac 14\le b<\tfrac 12$ *(so* $a\le b$ *and* $a+b\ge \tfrac 12$). For every $n\in {\mathbb{Z}} _{\ge 0}$, $b+n$ and $1-b+n$ are consecutive in $Y_b$. By the split-pair principle and Lemma A.2(a), whenever $x\in X_a$ satisfies $x^2+(b+n)^2\le R^2$, we must have $x^2+(1-b+n)^2<R^2$ (strictly, as $(a,b)\notin \bigcup C_p$). Set

$$
\gamma (t) = \bigl (a,\;\tfrac 12-t(\tfrac 12-b)\bigr ), \qquad t\in [0,1],
$$

so $\gamma (1)=(a,b)$, $\gamma (0)=(a,\tfrac 12)\in \partial \Omega$, and $\gamma (t)=(a,b_t)\in (0,1/2)^2$ with $b\le b_t<\tfrac 12$ for $t\in (0,1]$. Every $y\in Y_{b_t}$ has the form $b_t+n$ or $1-b_t+n$ for some $n\in {\mathbb{Z}} _{\ge 0}$, so $b+n\le y\le 1-b+n$. If $x^2+y^2=R^2$ for some $x\in X_a$, then $x^2+(b+n)^2\le R^2$, forcing $x^2+(1-b+n)^2<R^2=x^2+y^2$, impossible. Thus $\gamma$ avoids $\bigcup C_p$ on $(0,1]$.

*Case 2:* $0<b\le \tfrac 14$ *(so* $b\le a$ *and* $a+b\le \tfrac 12$*), and no pair* $(k-b,k+b)$ ($k\in {\mathbb{Z}} _{\ge 1}$*) is split.* Here, for every $x\in X_a$ and every integer $k\ge 1$, $x^2+(k-b)^2\le R^2$ implies $x^2+(k+b)^2<R^2$. Take

$$
\gamma (t) = (a,\,tb), \qquad t\in [0,1],
$$

so $\gamma (1)=(a,b)$, $\gamma (0)=(a,0)\in \partial \Omega$, and $\gamma (t)\in (0,1/2)^2$ for $t\in (0,1]$. Fix $t\in (0,1]$ and suppose $x^2+y^2=R^2$ with $x\in X_a$ and $y\in Y_{tb}$. Every $y\in Y_{tb}$ is either $tb$ or $k\pm tb$ for some integer $k\ge 1$. If $y=k\pm tb$ ($k\ge 1$), then $k-b\le y\le k+b$, so $x^2+(k-b)^2\le R^2$ forces $x^2+(k+b)^2<R^2=x^2+y^2$, impossible. If $y=tb$, then $x\in X_a$ with $x<R$ satisfies $x\le R-a$ (as $a+i\le R$ or $1-a+i\le R$ both force $i\le R-1$), so

$$
x^2+(tb)^2 \le (R-a)^2+b^2 = R^2-2Ra+a^2+b^2 \le R^2-2a(1-a) < R^2,
$$

contradiction. Hence $\gamma$ avoids $\bigcup C_p$ on $(0,1]$.

*Case 3:* $0<b\le \tfrac 14$ ($b\le a$, $a+b\le \tfrac 12$*), and some pair* $(k-b,k+b)$ ($k\in {\mathbb{Z}} _{\ge 1}$*) is split.* Since $k-b$ and $k+b$ are consecutive in $Y_b$, the split-pair principle and Lemma A.2(b) produce a corner $(R-a,k-b)\in \max P_{a,b}(R)$ such that

$$
(R-a)^2+(k-b)^2 < R^2 < (R-a)^2+(k+b)^2. \tag{10}
$$

We first record two consequences of (10):

- *Size of* $k$: $(k-b)^2<R^2$ gives $k\le R$, so (10) yields $k^2+a^2+b^2<2Ra+2kb\le 2R(a+b)\le R$; since $a,b>0$ and $k,R\in {\mathbb{Z}}$, we obtain $k^2\le R-1$ and hence $k+1\le R$.
- *No other column splits a pair:* Suppose $x\in X_a$ with $x\le R$, $x\ne R-a$, and integer $K\ge 1$ satisfy $x^2+(K-b)^2<R^2<x^2+(K+b)^2$. Applying the split-pair principle and Lemma A.2(b) gives $(R-a)^2+(K-b)^2<R^2<(R-a)^2+(K+b)^2$. Comparing with (10) forces $|K-k|<2b<1$, so $K=k$. Moreover, every $x\in X_a$ with $x\le R$ and $x\ne R-a$ satisfies $x\le R-1+a$. Subtracting $(R-a)^2+(k-b)^2<R^2$ from $x^2+(k+b)^2>R^2$ then gives $4bk>(R-a)^2-(R-1+a)^2=(1-2a)(2R-1)$, impossible because $2b\le 1-2a$ and $2k\le 2R-2<2R-1$.

Define $u\in {\mathbb{R}}$ by $k+u=\sqrt {2Ra-a^2}>0$, so $(R-a)^2+(k+u)^2=R^2$. By (10), $-b<u<b$. For $t\in [0,1]$, set

$$
w(t) = k+tu, \qquad A(t) = R-\sqrt {R^2-w(t)^2}, \qquad \gamma (t) = \bigl (A(t),\,tb\bigr ).
$$

Both $k$ and $k+u$ are positive, with $k^2\le R-1<R-\tfrac 14$ and

$$
(k+u)^2 = 2Ra-a^2 = R-\tfrac 14 - \bigl (\tfrac 12-a\bigr )\bigl (2R-\tfrac 12-a\bigr ) < R-\tfrac 14.
$$

Since $w(t)$ lies between $k$ and $k+u$, we have $0<w(t)^2<R-\tfrac 14$, so $(R-\tfrac 12)^2<R^2-w(t)^2<R^2$ and therefore $0<A(t)<\tfrac 12$ for every $t\in [0,1]$. Thus $\gamma :[0,1]\to \Omega$ is continuous with $\gamma (1)=(a,b)$ (as $\sqrt {R^2-(k+u)^2}=R-a$), $\gamma (0)=(A(0),0)\in \partial \Omega$, and $\gamma (t)\in (0,1/2)^2$ for $t\in (0,1]$. Geometrically, $\gamma$ runs between $C_{(R,k)}$ and $C_{(R,-k)}$ to their intersection $(A(0),0)$ on $\partial \Omega$.

Fix $t\in (0,1]$, write $A'=A(t)\in (0,\tfrac 12)$, and suppose for contradiction that $x^2+y^2=R^2$ for some $x\in X_{A'}$ and $y\in Y_{tb}$. Note that $k-tb<w(t)<k+tb$ (since $t>0$ and $|u|<b$) and $(R-A')^2+w(t)^2=R^2$.

- If $x=R-A'$, then $y=w(t)\in (k-tb,k+tb)$, impossible because $2tb\le \tfrac 12<1$ implies that $(k-tb,k+tb)$ contains no element of $Y_{tb}$.
- Otherwise $x\ne R-A'$. Since $x\in X_{A'}$ and $x\le R$, either $x=i+A'$ ($0\le i\le R-1$) or $x=i-A'$ ($1\le i\le R-1$). In either case $x\le R-1+A'<R-A'$, so $y>w(t)>k-tb$. Writing $y=K\pm tb$ ($K\in {\mathbb{Z}} _{\ge 0}$, with only $+tb$ if $K=0$), $K\le k-1$ would give $y\le k-1+tb<k-tb$ (as $2tb<1$); hence $K\ge k\ge 1$ and $K-tb\le y\le K+tb$.

  Let $x_0\in X_a$ be the corresponding folded distance ($i+a$ or $i-a$), so $0\le x_0\le R-1+a<R-a$. Setting $D=A'-a$, we have $x^2-x_0^2=\pm D(2i\pm (A'+a))$, where in both cases $0<2i\pm (A'+a)<2R-A'-a$ (since $i\le R-1$ and $A'+a<1$). Subtracting $(R-A')^2+(k+tu)^2=R^2$ from $(R-a)^2+(k+u)^2=R^2$ gives

  $$
  D(2R-A'-a) = -(1-t)u\bigl (2k+(1+t)u\bigr ).
  $$

  Since $2R-A'-a>0$, $1-t\ge 0$, and $2k+(1+t)u>2-\tfrac 12>0$, taking absolute values and using $|u|<b$ yields

  $$
  |x^2-x_0^2| \le |D|(2R-A'-a) = (1-t)|u|\bigl (2k+(1+t)u\bigr ) \le (1-t)b\bigl (2k+(1+t)b\bigr ). \tag{11}
  $$

  Because $(a,b)\notin \bigcup C_p$, either $x_0^2+(K-b)^2<R^2$ or $x_0^2+(K-b)^2>R^2$. If $x_0^2+(K-b)^2<R^2$, then because $x_0\ne R-a$ splits no pair, we also have $x_0^2+(K+b)^2<R^2=x^2+y^2\le x^2+(K+tb)^2$, whence

  $$
  x^2-x_0^2 > (K+b)^2-(K+tb)^2 = (1-t)b\bigl (2K+(1+t)b\bigr ) \ge (1-t)b\bigl (2k+(1+t)b\bigr ),
  $$

  contradicting (11). If $x_0^2+(K-b)^2>R^2$, then since $x_0<R-a$ implies $x_0^2+(k-b)^2<(R-a)^2+(k-b)^2<R^2$, we have $K\ne k$ and therefore $K\ge k+1$. From $x_0^2+(K-b)^2>R^2=x^2+y^2\ge x^2+(K-tb)^2$ and $(1+t)b\le 2b\le \tfrac 12<1$, we obtain

  $$
  \begin{align*}
  x_0^2-x^2 &> (K-tb)^2-(K-b)^2 = (1-t)b\bigl (2K-(1+t)b\bigr ) \\ &\ge (1-t)b\bigl (2k+2-(1+t)b\bigr ) \ge (1-t)b\bigl (2k+(1+t)b\bigr ),
  \end{align*}
  $$

  again contradicting (11).

Therefore $\gamma$ avoids $\bigcup _{p\in {\mathbb{Z}} ^2}C_p$ on $(0,1]$, completing the proof. □

## References

- [1] Noga Alon. Combinatorial Nullstellensatz. *Combinatorics, Probability and Computing*, 8(1-2):7–29, 1999.
- [2] Partha Bhowmick and Bhargab B. Bhattacharya. Number-theoretic interpretation and construction of a digital circle. *Discrete Applied Mathematics*, 156(12):2381–2399, 2008.
- [3] Alberto Corso and Uwe Nagel. Monomial and toric ideals associated to Ferrers graphs. *Transactions of the American Mathematical Society*, 361(3):1371–1395, 2009. Preprint arXiv:math/0609371.
- [4] Giuseppe Cotardo, Anina Gruica, and Alberto Ravagnani. The diagonals of a (symmetric) Ferrers diagram with applications to matrix enumeration. *Electronic Journal of Combinatorics*, 33(4):P4.61, 2026.
- [5] Louis Deaett. Matroids and the minimum rank problem for matrix patterns. *The American Mathematical Monthly*, 127(9):771–788, 2020.
- [6] L. Dorst and A. W. M. Smeulders. Length estimators for digitized contours. *Computer Vision, Graphics, and Image Processing*, 40:311–333, 1987.
- [7] Wei Fang, Wei Gao, Yubin Gao, Fei Gong, Guangming Jing, Zhongshan Li, Yanling Shao, and Lihua Zhang. Minimum ranks of sign patterns and zero–nonzero patterns and point–hyperplane configurations. *Linear Algebra and its Applications*, 558:44–62, 2018.
- [8] D. R. Fulkerson and O. A. Gross. Incidence matrices and interval graphs. *Pacific Journal of Mathematics*, 15(3):835–855, 1965.
- [9] Martin Charles Golumbic and Clinton F. Goss. Perfect elimination and chordal bipartite graphs. *Journal of Graph Theory*, 2(2):155–163, 1978.
- [10] S. W. Graham and G. Kolesnik. *Van der Corput’s Method of Exponential Sums*, volume 126 of *London Mathematical Society Lecture Note Series*. Cambridge University Press, Cambridge, 1991.
- [11] James Haglund. $q$-rook polynomials and matrices over finite fields. *Advances in Applied Mathematics*, 20(4):450–487, 1998.
- [12] André Hoarau and Thierry Monteil. Persistent patterns in integer discrete circles. In *Discrete Geometry for Computer Imagery (DGCI 2013)*, volume 7749 of *Lecture Notes in Computer Science*, pages 35–46. Springer, 2013.
- [13] M. N. Huxley and J. Žunić. On the number of digitizations of a disc depending on its position. In *Combinatorial Image Analysis (IWCIA 2004)*, volume 3322 of *Lecture Notes in Computer Science*, pages 219–231. Springer, 2004.
- [14] M. N. Huxley and J. Žunić. Different digitisations of displaced discs. *Foundations of Computational Mathematics*, 6(2):255–268, 2006.
- [15] R. Klette and A. Rosenfeld. *Digital Geometry: Geometric Methods for Digital Picture Analysis*. Morgan Kaufmann, 2004.
- [16] L. Kuipers and H. Niederreiter. *Uniform Distribution of Sequences*. Wiley-Interscience, New York, 1974.
- [17] Z. Kulpa. On the properties of discrete circles, rings, and disks. *Computer Graphics and Image Processing*, 10:348–365, 1979.
- [18] Loïc Mazo and Étienne Baudrier. Object digitization up to a translation. *Journal of Computer and System Sciences*, 95:193–203, 2018.
- [19] Tim McGraw. Fast Bokeh effects using low-rank linear filters. *The Visual Computer*, 31(5):601–611, 2015.
- [20] M. D. McIlroy. Best approximate circles on integer grids. *ACM Transactions on Graphics*, 2(4):237–263, 1983.
- [21] OEIS Foundation Inc. The On-Line Encyclopedia of Integer Sequences, entry A001951 (comment by Bob de Boisvilliers). [`https://oeis.org/A001951`](https://oeis.org/A001951).
- [22] OEIS Foundation Inc. The On-Line Encyclopedia of Integer Sequences, entry A195119. [`https://oeis.org/A195119`](https://oeis.org/A195119).
- [23] OEIS Foundation Inc. The On-Line Encyclopedia of Integer Sequences, entry A195178. [`https://oeis.org/A195178`](https://oeis.org/A195178).
- [24] Son Pham. Digital circles with non-lattice point centers. *The Visual Computer*, 9(1):1–24, 1992.
- [25] I. J. Schoenberg and Anne Whitney. On Pólya frequency functions. III. The positivity of translation determinants with an application to the interpolation problem by spline curves. *Transactions of the American Mathematical Society*, 74:246–259, 1953.
- [26] Joshua Blake Smith. Efficiency of direct methods on circular matrices and quality of solutions. Course project manuscript, Introduction to Numerical Analysis (MATH 5610), Department of Mathematics, University of Utah; code at [`https://github.com/joshbla/math_5610`](https://github.com/joshbla/math_5610).
- [27] Peter Sussner and Gerhard X. Ritter. Decomposition of gray-scale morphological templates using the rank method. *IEEE Transactions on Pattern Analysis and Machine Intelligence*, 19(6):649–658, 1997.
- [28] Alex Townsend. Rapidly decreasing singular values. Lecture 17 of G. Strang, *Matrix Methods in Data Analysis, Signal Processing, and Machine Learning* (MIT 18.065), MIT OpenCourseWare, [`https://ocw.mit.edu/courses/18-065-matrix-methods-in-data-analysis-signal-processing-and-machine-learning-spring-2018/`](https://ocw.mit.edu/courses/18-065-matrix-methods-in-data-analysis-signal-processing-and-machine-learning-spring-2018/), 2018.
- [29] Sven Treitel and John L. Shanks. The design of multistage separable planar filters. *IEEE Transactions on Geoscience Electronics*, 9(1):10–27, 1971.
- [30] Erik R. Urbach and Michael H. F. Wilkinson. Efficient 2-D grayscale morphological transformations with arbitrary flat structuring elements. *IEEE Transactions on Image Processing*, 17(1):1–8, 2008.
- [31] A. M. Vossepoel and A. W. M. Smeulders. Vector code probability and metrication error in the representation of straight lines of finite length. *Computer Graphics and Image Processing*, 20:347–364, 1982.
