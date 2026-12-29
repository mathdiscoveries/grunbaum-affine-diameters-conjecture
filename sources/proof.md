# Four affine diameters at a Minkowski center and five near it

Let $d\ge 3$ be an integer and let $K\subset\mathbb R^d$ be compact and
convex with nonempty interior. An **affine diameter** is a closed segment
$[x,w]$ with $x,w\in K$ on distinct parallel supporting hyperplanes of $K$.
Thus some unit vector $n$ satisfies
$$
 n\cdot w\le n\cdot v\le n\cdot x\quad(v\in K),\qquad n\cdot w<n\cdot x.
$$
Count each segment once, regardless of its ordering or the choice of $n$.
Write $N(q)$ for the number through $q$, allowing infinity. A **Minkowski
center** is a point $p\in K$ that attains the least $r\ge1$ for which
$$
 K-p\subset -r(K-p).
$$
The minimum is taken over both $p$ and $r$. We prove existence below.

**Theorem A.** For every such $d,K$ and every Minkowski center $p$ of $K$,
$p\in\operatorname{int}K$ and $N(p)\ge4$.

**Theorem B.** For every such $d,K$ there exists $q\in\operatorname{int}K$
with $N(q)\ge5$.

The proof of A ends in Part I. Part II uses the lemmas of Part I and proves
B in every open neighborhood of any Minkowski center. It need not choose
the center as the witness. No regularity of the boundary or uniqueness of
a supporting plane is assumed. Grünbaum's interior-point conjecture asks
for $d+1$ diameters. The general case $d\ge5$ remains open.

## I. Theorem A

### Lemma A1. Supports, radial lengths and chords

For a compact convex body $C$ with nonempty interior put
$h_C(n)=\max_{x\in C} n\cdot x$. Every boundary point has a supporting
plane. Containment of two such bodies is equivalent to the corresponding
inequalities of their support functions on the unit sphere.

For $q\in\operatorname{int}K$ and $u\in S^{d-1}$ put
$$
 \rho_q(u)=\max\{t\ge0:q+tu\in K\}.
$$
This is positive and jointly continuous. A segment in $K$ parallel to $u$
is an affine diameter exactly when its length is
$L(u)=\rho^{K-K}_0(u)$, the radial length in the difference body
$K-K=\{x-w:x,w\in K\}$. Its line cuts $K$ in precisely that segment.
In particular affine diameters through $q$ correspond one-to-one to their
unoriented directions, and this incidence relation is closed as long as
the limiting point remains interior.

**Proof.** For $y\notin C$ take a nearest $x\in C$ by compactness.
Comparison with $x+t(v-x)$ for $v\in C$ and $t\downarrow0$ gives
$(y-x)\cdot(v-x)\le0$. This strictly separates $y$ from $C$, proving the
containment test. Approaching a boundary point by outside points, their
nearest points approach it too. Take a convergent subsequence of the unit
separating normals to obtain a support. Also $h_C$ is Lipschitz with
constant $\max_{x\in C}|x|$ by the defining maximum.

Each ray from $q$ meets $K$ in a compact interval of positive length.
Every point strictly before the far endpoint is interior, since the same
convex combination of that endpoint with a ball about $q$ contains a ball
about the point. For convergent $(q_j,u_j)\to(q,u)$ the radial lengths are
bounded by the diameter of $K$. Closedness bounds every subsequential limit
above by $\rho_q(u)$, while each smaller positive length still works for
all large $j$ by interiority. This proves continuity.

The difference body is compact and convex and contains a ball about zero.
The largest possible difference along the ray is $z=L(u)u$. If $x-w=z$,
a unit support $n$ there gives
$$
 n\cdot(x-w)=h_{K-K}(n)=h_K(n)+h_K(-n)>0.
$$
Both endpoint inequalities are equalities. Conversely an affine diameter
with difference a positive multiple of $u$ has that difference on the
boundary of $K-K$ by the same formula. The unique boundary point on the
ray is $z$. Extending the segment in either direction violates a support
inequality. For $q$ interior the chord in direction $u$ therefore qualifies
exactly when $\rho_q(u)+\rho_q(-u)=L(u)$. Continuity proves closedness,
with either sign of the unit representative. $\square$

### Lemma A2. Contacts at a center

A Minkowski center exists and every center is interior. Define
$$
 R_q(u)=\rho_q(u)/\rho_q(-u),\qquad f_q(u)=\log R_q(u)
 \quad(q\in\operatorname{int}K).
$$
At any center $p$, $\max R_p=r$ and $\min R_p=1/r$. If $r=1$ every
line through $p$ gives an affine diameter. If $r>1$, the maximizing
directions are pairwise
nonantipodal and each gives an affine diameter. If their number $m$ is
finite, $m\ge r+1$, in particular $m\ge3$.

**Proof.** A ball inside $K$ and a concentric ball containing $K$ give a
finite feasible ratio at their common center. For a minimizing sequence,
pass to a convergent subsequence of centers in $K$. For each $x\in K$,
$p-(x-p)/r\in K$ passes to the limit. A support at a boundary center
would put a point strictly on one side and its reflected contraction
strictly on the other. Thus every minimizer is interior.

Translate $p$ to zero and write $h=h_K$. Testing inclusion on rays gives
$R_0\le r$, with equality somewhere by minimality and
$R_0(-u)=1/R_0(u)$. At a maximizing endpoint $x=\rho_0(u)u$, the point
$-x/r$ is on the boundary. If $n$ supports $K$ there, then
$n\cdot(-v/r)\le n\cdot(-x/r)$ for every $v\in K$ by inclusion.
Thus $n\cdot v\ge n\cdot x$ and the two endpoints are oppositely supported.
This covers $r=1$ as well.
For $r>1$, reciprocity excludes antipodal maxima.

Suppose $m<r+1$, list the maximizing endpoints $x_i$, and set
$v=\sum_i x_i$. By Lemma A1 the inclusion is equivalent to
$h(n)\le r h(-n)$ for every unit $n$. At equality each point $x$ attaining
$h(n)$ has $-x/r$ attaining the opposite support, so $x$ is among the
$x_i$. All other summands have dot product at least $-h(-n)$. Hence
$$
 n\cdot v\ge h(n)\big(1-(m-1)/r\big)>0.
$$
Moving the origin to $tv$ changes the support difference to
$h(n)-rh(-n)-(1+r)t\,n\cdot v$. It is strictly negative for all small
$t>0$ simultaneously. Indeed $n\cdot v>0$ on an open neighborhood of the
equality set, and the original difference has uniform negative slack on
the compact complement if nonempty. Keep $tv$ interior. Compactness now
allows $r>1$ to decrease slightly, a contradiction. $\square$

### Lemma A3. A fixed improving shift

Fix any interior origin $q$, translated to zero. If the chord through it
in direction $u$ is not an affine diameter, there exist a vector $x$, an
open sphere neighborhood $V$ of $u$ and $\delta>0$ such that
$$
 f_0\left(\frac{y+tx}{|y+tx|}\right)>f_0(y)
 \qquad(y\in V,\ 0<t<\delta).
$$
In particular every local maximum gives an affine diameter.

**Proof.** Use the gauge $P(y)=\inf\{a>0:y\in aK\}$. It vanishes at zero
and equals $|y|/\rho_0(y/|y|)$ elsewhere. It is positively homogeneous.
Convexity gives $P(y+v)\le P(y)+P(v)$ by adding positive multiples of $K$.
If $K$ contains the ball of radius $b>0$ about zero, $P(y)\le |y|/b$,
so subadditivity in both orders gives continuity. The ratio
$P(-y)/P(y)$ equals $R_0(y/|y|)$ for $y\ne0$.

Take a longest parallel chord $[w,x]$ with $x-w=Lu$, $L=L(u)$.
By A1, $L>\rho_0(u)+\rho_0(-u)$ and $P(x)=P(w)=1$. For $t>0$,
$$
 P(y+tx)\le P(y)+t,\qquad
 (1+tL)P(-y)\le P(-y-tx)+t+tL P(u-y).
$$
The second inequality uses $-(1+tL)y=(-y-tx)+tw+tL(u-y)$.
Consequently
$$
 P(y)P(-y-tx)-P(-y)P(y+tx)
 \ \ge\ t\big[L P(y)P(-y)-P(y)-P(-y)-L P(y)P(u-y)\big].
$$
At $u$ the bracket is positive by the strict length inequality.
It stays positive on a neighborhood $V$. Take $\delta$ with
$\delta |x|<1$ to keep all denominators positive. Dividing and taking
logarithms proves the claim. $\square$

### Lemma A4. An intermediate path level

Fix $q$ interior and two distinct directions $a,b$ joined by paths on
the sphere. Write
$$
 c(q)=\sup_{\gamma}\ \min_{0\le t\le1} f_q(\gamma(t)),
$$
over all continuous paths from $a$ to $b$. If $c(q)<\min(f_q(a),f_q(b))$,
some direction at level $c(q)$ gives an affine diameter through $q$.
For fixed endpoints, $|c(q)-c(q')|\le\|f_q-f_{q'}\|_\infty$.

**Proof.** The estimate follows by taking minima and then suprema.
Write $c=c(q)$. Suppose there is no such direction. At each point of
the compact level $f_q=c$, take a neighborhood and shift from A3 away
from the endpoints. Choose a continuous bump $\varphi$ supported there,
positive at that point, with $0\le\varphi<\delta$. For example take a
small positive multiple of the positive part of the radius minus distance
to the point, with the closed ball inside the neighborhood.

Finitely many positive sets cover the level. Compose the maps
$y\mapsto(y+\varphi(y)x)/|y+\varphi(y)x|$ for these bumps. They fix the
endpoints and never lower the value. Each level point stays fixed until
its first positive bump and then rises strictly. The composition $T$
therefore sends $\{f_q\ge c\}$ into $\{f_q>c\}$. This also holds with
$c-\epsilon$ on the left for some $\epsilon>0$, since otherwise a
converging subsequence of violating points as $\epsilon\downarrow0$ would
contradict continuity. Apply $T$ to a path with minimum above $c-\epsilon$.
The new path has minimum strictly above $c$ by compactness, impossible.
$\square$

### Proof of Theorem A

Take any center $p$. A2 handles symmetry and infinitely many maxima,
including any accumulation of maximizing directions. Otherwise $r>1$,
$M=\log r>0$, and there are $m\ge3$ maxima. Join two of them by paths
as in A4. The minima are exactly the finitely many antipodes of the maxima.
The sphere minus these minima is path connected. Indeed stereographic
projection from one deleted point identifies the remainder with
$\mathbb R^{d-1}$ minus finitely many points. In coordinates with that pole
last, the projection is $(v,t)\mapsto v/(1-t)$ with inverse
$z\mapsto(2z,|z|^2-1)/(1+|z|^2)$. Choose a two-segment detour whose
intermediate vertex avoids the finitely many lines through either endpoint
and a forbidden point. This is possible in dimension at least two since
each line is closed with dense open complement. The resulting compact path
has minimum greater than $-M$.

A small closed cap centered at the first maximum excludes the others,
and its boundary has maximum strictly below $M$. Every path crosses that
boundary. Thus $-M<c(p)<M$. A4 gives another affine diameter, distinct
from the $m$ maximizing ones in either orientation since $f_p$ is odd.
This gives $m+1\ge4$ through $p$. $\square$

## II. Theorem B

Fix a Minkowski center and translate it to zero. Suppose there is an open
ball $U$ about zero in $\operatorname{int}K$ with
$$
                        N(q)\le4\quad(q\in U).                    \tag{1}
$$
We first derive four persistent directions. Then we realize their count
as a sum modulo two. The calculation at the end of this part proves that
the sum must be one.

Let $X$ be the space of unoriented lines through zero, identified with
the matrices $\pi_\ell=uu^{\mathsf T}$ for unit $u\in\ell$, with the
Euclidean matrix metric. This is a compact metric space as the continuous
image of the sphere. Near any given line with unit representative $u_0$,
a continuous choice of sign is
$u(\ell)=\pi_\ell u_0/|\pi_\ell u_0|$. Write $Q_\ell=I-\pi_\ell$.
A **root** is a line in $X$ giving an affine diameter through zero.

### Lemma B1. Four separate directions persist

Under (1) there are four roots $\ell_1,\ell_2,\ell_3,\ell_4$.
For any disjoint open neighborhoods $W_i$ of these roots there exists
$\delta>0$ such that $\overline B_\delta(0)\subset U$ and each $q$ in
that closed ball has exactly one affine diameter of direction in each
$W_i$, and none elsewhere.

**Proof.** Infinitely many diameters anywhere in $U$ already contradict
(1). By A2 and the proof of A we must have $r>1$ and exactly three
maximizers $u_1,u_2,u_3$ of $f_0$, with value $M=\log r$. They give
$\ell_1,\ell_2,\ell_3$. Take $a=u_1,b=u_2$ in A4. There is a fourth
direction $\ell_4$ represented at level $c(0)$, with $|c(0)|<M$.
These exhaust the roots.

For the three maximizing directions we use the persistence argument
of Soltan and Nguyên, as reproduced in Soltan's survey (Result 6.3,
pp. 55–56). The fourth direction comes from the pass level in A4.

Choose disjoint small closed caps about the $u_i$, $1\le i\le3$, missing
all three opposite caps, with projections inside the corresponding $W_i$.
Write $D$ for the largest boundary value of $f_0$ on the three caps.
Then $D<M$. Put $\eta=(M-\max(D,|c(0)|))/4$. By A1 and compactness of
the sphere, $\|f_q-f_0\|_\infty<\eta$ for $q$ close to zero. In each cap
the maximum of $f_q$ is interior since $f_q(u_i)>M-\eta>D+\eta$.
By A3 this gives three distinct diameters. Also $|c(q)|\le |c(0)|+\eta
<M-\eta$ by A4. Both fixed endpoints lie above $c(q)$, so A4 gives a
diameter at that level. It differs from the first three even up to sign.

The fourth direction tends to $\ell_4$. Otherwise along some $q_j\to0$
its unit representatives at level $c(q_j)$ have a subsequence converging
outside the inverse image of $W_4$. By A1 the limit represents a root,
and its value $c(0)$ excludes both orientations of the first three.
This contradicts the choice of $W_4$, even if $c(0)=0$. Thus all four
neighborhoods are occupied for every sufficiently close $q$. The bound
(1) gives uniqueness and excludes other directions. Shrink to a closed
ball inside this range. $\square$

### Lemma B2. Midpoints and the continuum alternative

For $\ell\in X$ choose a unit $u\in\ell$, put $z=L(u)u$, and define
$$
 D(\ell)=\{a:a+z/2\in K,\ a-z/2\in K\}.
$$
The set is independent of sign, nonempty, compact and convex in $K$.
Its graph is closed. It parametrizes all affine diameters parallel to
$\ell$. For $a\in D(\ell)$ and $q\in\operatorname{int}K$,
$$
 q\in[a-z/2,a+z/2]\quad\Longleftrightarrow\quad Q_\ell a=Q_\ell q.
                                                               \tag{2}
$$
If one of these diameters meets $U$ and $D(\ell)$ contains two different
points, a point of $U$ lies on a continuum of distinct affine diameters.

**Proof.** Symmetry of $K-K$ changes $z$ only by sign. A1 proves the
parametrization and (2), since the full intersection with the line is the
segment. Compactness and convexity follow from the two endpoint constraints.
The local continuous choice of $u$ and A1 give the closed graph.

Suppose $a,a+h\in D(\ell)$ with $h\ne0$ and $q_0=\lambda x+(1-\lambda)w$
in $U$, where $x=a+z/2$, $w=a-z/2$. Then $0<\lambda<1$ since the endpoints
are boundary points. A normal $n$ supporting $K-K$ at $z$ has $n\cdot z>0$.
By A1, $x,x+h$ are on the same upper support and $w,w+h$ on the lower
one. Hence $n\cdot h=0$. Choose $0<t<1$ so small that $q_0+th\in U$.
For $|s|<\min(t,1-t)$ set
$$
 x_s=x+\big(t+(1-\lambda)s\big)h,\qquad
 w_s=w+(t-\lambda s)h.
$$
The two coefficients of $h$ lie in $[0,1]$. Convexity keeps the endpoints
on the two supports and $\lambda x_s+(1-\lambda)w_s=q_0+th$. The vectors
$z+sh$ are pairwise nonparallel, since taking dot product with $n$ forces
any proportionality factor to be one. This proves the alternative.
$\square$

### Lemma B3. Single-valued neighborhoods

Under (1) there are disjoint open neighborhoods $V_i$ of the roots on
which $D(\ell)=\{a(\ell)\}$ and $a$ is continuous.

**Proof.** At each root B2 forces a singleton. If $\ell_j\to\ell_i$
and $a_j\in D(\ell_j)$, every limit point of $a_j$ belongs to that
singleton by the closed graph. Compactness of $K$ gives convergence.
Choose signs continuously near $\ell_i$. On each approaching chord use
the convex weights that give zero on the root chord. The resulting
points tend to zero, so every such chord meets $U$ for all sufficiently
close directions. Otherwise a sequence avoiding $U$ contradicts this
convergence. B2 now forces singleton values on a neighborhood. The same
closed graph argument proves continuity there. Shrink the neighborhoods
to make them disjoint. $\square$

### Lemma B4. A continuous perpendicular field with only the four roots

Under (1) there is a continuous $s:X\to\mathbb R^d$ with $s(\ell)\perp\ell$,
zero set precisely the four roots, and $s(\ell)=Q_\ell a(\ell)$ on
open neighborhoods $W_i$ of the roots with $\overline W_i\subset V_i$.

**Proof.** Let $V=\bigcup V_i$. Choose $W_i$ small open balls about the
roots and $\eta:X\to[0,1]$ equal to one on their closures and supported
in $V$, by linearly tapering each ball's cutoff to zero on a slightly
larger concentric ball inside $V_i$. Extend $\eta a$ by zero outside $V$.

For each $k\ge1$ cover $X$ by finitely many balls of radius $1/k$ with
centers $e_j$. Choose $a_j\in D(e_j)$. Normalize the weights
$\max(0,1/k-\operatorname{dist}(\ell,e_j))$ by their positive sum to
obtain continuous weights $\varphi_j$ summing to one. Set
$$
 A_k(\ell)=(\eta a)(\ell)+(1-\eta(\ell))\sum_j\varphi_j(\ell)a_j,
 \qquad s_k(\ell)=Q_\ell A_k(\ell).
$$
On $W=\bigcup W_i$ the fields $s_k$ give the exact projections, with precisely
the required zeros by (2).

If extra zeros exist for arbitrarily large $k$, pass to a subsequence
$\ell_k\to\ell_*\in X\setminus W$ of such zeros and take
$A_k(\ell_k)\to a_*\in K$ by compactness. For any $\epsilon>0$ all
$D(\ell')$ with $\ell'$ sufficiently close to $\ell_*$ are contained
in $D(\ell_*)+B_\epsilon(0)$. Otherwise a convergent sequence of violating
midpoints contradicts the closed graph. Each contributing direction is
within $1/k$ of $\ell_k$ or equals $\ell_k$. The indicated neighborhood
of $D(\ell_*)$ is convex, so it eventually contains the averages too.
Thus $a_*\in D(\ell_*)$ and $Q_{\ell_*}a_*=0$. By (2) this makes
$\ell_*$ a root outside $W$, impossible. Take $s=s_k$ for one sufficiently
large $k$. $\square$

### Lemma B5. The disk bundle and the local homeomorphisms

Let
$$
 T=\{(\ell,y):\ell\in X,\ y\in\ell,\ |y|\le1\},\qquad
 \Phi(\ell,y)=y+\chi(|y|)s(\ell),\quad
 \chi(t)=\min(1,2-2t).
$$
Then $T$ is a compact $d$-manifold with boundary $|y|=1$. On the boundary
$\Phi$ is a homeomorphism onto the unit sphere. Under (1) its zeros are
the four interior points $x_i=(\ell_i,0)$, and it maps disjoint open
neighborhoods of them homeomorphically onto one open ball about zero.

**Proof.** The equation $\pi_\ell y=y$ is closed, so $T$ is compact.
For a unit $u_0$, lines not perpendicular to $u_0$ are parametrized by
$v\in u_0^\perp$ as $\mathbb R(u_0+v)$. The inverse divides the chosen
unit vector by its dot product with $u_0$ and subtracts $u_0$.
Writing $y=t\,u(\ell)$ adds the coordinate $t\in[-1,1]$. These are
product charts, including half-space charts at the boundary. The inverse
of the boundary map is $y\mapsto(\mathbb Ry,y)$. Orthogonality gives
$|\Phi|^2=|y|^2+\chi(|y|)^2|s(\ell)|^2$, proving the zero assertion.

Choose closed neighborhoods $C_i$ of $\ell_i$ inside the exact regions
$W_i$ of B4. Put $K_i=\{(\ell,y)\in T:\ell\in C_i,\ |y|\le1/2\}$.
The compact complement of the union of their interiors has positive
minimum of $|\Phi|$. Take $\epsilon>0$ below this minimum and below $1/2$,
small enough that B1 applies on $\overline B_\epsilon(0)$ with neighborhoods
$\operatorname{int} C_i$.

For $|v|\le\epsilon$ every preimage belongs to some $\operatorname{int}K_i$.
There $\Phi=v$ holds exactly when $y=\pi_\ell v$ and $Q_\ell a(\ell)=Q_\ell v$.
By (2) and B1 there is exactly one such direction in each $C_i$,
and $|\pi_\ell v|\le\epsilon$ gives the required preimage there.
Thus $K_i\cap\Phi^{-1}(\overline B_\epsilon(0))$ maps continuously and
bijectively onto the closed ball. The inverse is continuous because
closed subsets of the compact domain have compact, hence closed, images.
Restricting to the open ball gives the asserted homeomorphisms on
$\operatorname{int}K_i\cap\Phi^{-1}(B_\epsilon(0))$. $\square$

### The parity calculation

We give the chain argument for this particular bundle to specify exactly
which class is counted. All coefficients are in $\mathbb F_2$. A singular
$n$-chain is a finite sum of continuous maps from the ordered standard
$n$-simplex, with boundary $\partial$ the sum of ordered face restrictions.
Each codimension-two face occurs twice, so $\partial^2=0$. Homology is
cycles modulo boundaries. For a pair $(Y,A)$ use chains in $Y$ modulo
chains in $A$. For reduced homology augment degree zero by the sum of
coefficients into $\mathbb F_2$ in degree $-1$. Continuous maps act by
composition, which commutes with the boundary. In particular, for $n\ge1$
the connecting map sends a relative cycle $c$ to $[\partial c]$ in
$\widetilde H_{n-1}(A)$. Adding a boundary or an $A$-chain changes this
by zero or a boundary, so it is well defined and commutes with maps of
pairs.

### Lemma B6. Prisms and small chains

Homotopic maps of pairs induce equal maps on homology, also on reduced
homology for spaces. For an open cover of a space $Y$, the chains spanned
by simplices each lying in a single cover member compute the same homology
as all chains. This holds also after quotienting by the corresponding
chains of any subspace $A$ with the induced cover.

**Proof.** Triangulate the prism over an ordered simplex $[v_0,\ldots,v_n]$
by the $n+1$ lists
$$
 [v_0^0,\ldots,v_i^0,v_i^1,\ldots,v_n^1],\quad 0\le i\le n,
 \qquad v_j^t=(v_j,t).
$$
Indeed at barycentric coordinates $\lambda_j$ the $i$th piece has heights
from $\sum_{j>i}\lambda_j$ to $\sum_{j\ge i}\lambda_j$.
Internal faces cancel in pairs with identical vertex orders. The remaining
faces are the two ends and the same prisms on the faces of the simplex.
Composing with a homotopy applied to each singular simplex therefore
gives an operator $P$ with $\partial P+P\partial=f_{0\#}+f_{1\#}$,
where $f_{t\#}$ denotes composition on chains. This also works modulo
subspace chains when the homotopy respects the pair. A contractible
nonempty space consequently has zero reduced homology, since the identity
is homotopic to a map factoring through a point. At a point the augmented
chain groups have one generator each and differentials alternate between
identity and zero.

For subdivision, split each simplex into the simplices of barycenters of
strictly nested nonempty faces, ordered by increasing dimension. This
triangulates it by coning the already subdivided boundary to its barycenter,
starting with vertices. Internal faces cancel and the face subdivisions
agree, giving a chain map $S$ by precomposition. It is chain homotopic
to the identity by an operator $H$ supported in the original simplex.
Here are details. Set $H=0$ on vertices. Recursively on the identity
simplex $\iota$ of dimension $n>0$, cone the cycle
$\iota+S\iota+H\partial\iota$ to the barycenter to obtain $H\iota$.
It is a cycle before coning by the lower-dimensional identity and
$\partial S=S\partial$. The cone joins a new first vertex by straight
segments to the given map. Its boundary is the original simplex plus the
cone on its boundary, by deleting each vertex in turn. Define $H$ on
each singular simplex by composing with this construction. This proves
$\partial H+H\partial=1+S$ and preserves subspace and small chains.

Each subdivided $n$-simplex for $n>0$ has diameter at most $n/(n+1)$ times
the original diameter. For nested faces the larger barycenter averages
the smaller one with the remaining vertices, giving this bound on every
edge. For each original simplex pull the cover back to its compact domain.
All sufficiently small subsets lie in some member, since otherwise sets
of diameter tending to zero have sample points converging along a
subsequence to a point in an open member that eventually contains the
whole sets. Iterated subdivision therefore makes any finite chain small.
Every cycle is homologous to a small one. If a small cycle bounds modulo
$A$, subdivide the bounding chain and the error chain in $A$ enough to
make both small. The given cycle and its subdivision are homologous
through small chains by the operator above. This proves injectivity as
well as surjectivity, including the relative assertion. $\square$

### Lemma B7. Excision at finitely many points

Let $Z=\{z_1,\ldots,z_k\}$ be distinct points in a metric space $Y$,
and let $O_i$ be disjoint open neighborhoods of them. Inclusion gives
$$
 \bigoplus_i H_n(O_i,O_i\setminus\{z_i\})
 \ \simeq\ H_n(Y,Y\setminus Z).
$$
The projection onto summand $i$ corresponds to forgetting all points
except $z_i$ and using the one-point version of the isomorphism.

**Proof.** Use B6 for the open cover by $Y\setminus Z$ and the $O_i$.
Modulo chains in $Y\setminus Z$, every surviving small simplex lies in
exactly one $O_i$ and meets $z_i$. Face restrictions stay in that same
piece or vanish in the quotient. This is the direct sum on the chain
level. Forgetting the other points kills exactly the other pieces.
$\square$

### Lemma B8. The local generator

For $n\ge1$ and $a\in\mathbb R^n$,
$H_n(\mathbb R^n,\mathbb R^n\setminus\{a\})=\mathbb F_2$ up to canonical
identification by its nonzero element. The connecting map is an
isomorphism onto $\widetilde H_{n-1}(\mathbb R^n\setminus\{a\})$.
An ordered embedded closed $n$-simplex in a metric space whose interior
is open there represents the nonzero local class at each of its interior
points. Here embedded means given by a homeomorphism onto its image.

**Proof.** For any contractible space $Y$ and nonempty subspace $A$ the
connecting map in degree $n\ge1$ is an isomorphism to
$\widetilde H_{n-1}(A)$. A reduced cycle in $A$ bounds in $Y$ by B6,
giving surjectivity. If $\partial c$ bounds in $A$, adding its filling
to $c$ gives a cycle in $Y$, which bounds there, giving injectivity.

We verify that the sum of the ordered facets of a closed $n$-simplex
$\Delta$ generates $\widetilde H_{n-1}(\partial\Delta)\cong\mathbb F_2$.
For $n=1$ this is the sum of the two points, by the augmented chain
definition. For $n\ge2$ choose a facet $F$ with barycenter $b$ and let $v$ be
the opposite vertex. Cover $\partial\Delta$ by
$U'=\partial\Delta\setminus\{v\}$ and $V'=\partial\Delta\setminus\{b\}$.
The first retracts by a deformation onto $F$ along rays from $v$.
In the second, radially deform $F\setminus\{b\}$ onto $\partial F$,
fixing the other facets, leaving a cone on $\partial F$ with apex $v$.
Both open sets are contractible. Their intersection deforms first
by the latter motion and then down the punctured cone to $\partial F$.

For this two-set cover the reduced homology in degree $j\ge1$ of the
union is isomorphic to reduced homology in degree $j-1$ of the intersection.
Indeed by B6 use small cycles, splitting a cycle as $a_1+a_2$ in the two
sets. Send it to the common boundary $\partial a_1=\partial a_2$ in the
intersection. A different splitting changes this by the boundary of an
intersection chain, and a small boundary maps to zero by splitting its
filling. Any reduced intersection cycle bounds in both sets, so the sum
of its fillings gives a preimage. If the common boundary bounds in the
intersection, add that filling to both parts. The resulting cycles bound
in the separate sets, proving injectivity. Splitting the facet sum into
$F$ and the other facets sends it to the boundary of $F$, a generator by
induction and the deformation just described.

For $a$ interior to $\Delta$, radial projection deforms
$\Delta\setminus\{a\}$ onto $\partial\Delta$ by sliding out along rays
(the exit length is continuous by A1 in the affine span). The single
identity simplex therefore maps under the connecting isomorphism to the
generator just computed. B7 applied to its open interior transfers this
local calculation to the ambient space of any embedding as stated, and
in particular to $\mathbb R^n$. $\square$

### Lemma B9. The relative fundamental class of this bundle

For the space $T$ of B5 there is a class $\mu\in H_d(T,\partial T)$
whose image in $H_d(T,T\setminus\{x\})$ is the nonzero generator at
every interior point $x$. Its connecting image is the nonzero generator
of $H_{d-1}(\partial T)$.

**Proof.** Take the boundary $P=\{u:\sum_j |u_j|=1\}$ of the cross-polytope.
Each facet has the ordered vertices $\sigma_1e_1,\ldots,\sigma_de_d$,
where $\sigma_j=\pm1$ and $e_j$ are the coordinate vectors. Write
$\widehat u=u/|u|$. Map $P\times[0,1]$ to $T$ by
$$
                 (u,t)\longmapsto(\mathbb Ru,t\widehat u).
$$
For $t>0$ the inverse uses $t=|y|$ and $u=y/\sum_j|y_j|$.
At $t=0$ exactly the pairs $u,-u$ are identified.

Take the sum $C$ of the images of the ordered prism simplices of B6 on
all facets. Internal prism faces cancel. Adjacent facets have identical
orders on their common faces, so side faces cancel too. At $t=0$ the
two opposite facets give identical singular simplices because the vertex
order is by coordinate index, hence cancel. Thus $\partial C$ is just
the facet sum at $t=1$, and $\mu=[C]$ is a relative class.

At a point inside any one top boundary facet, its interior is open in
$\partial T$ and all other facets avoid that point. B8 makes the boundary
sum nonzero in local homology there, so it cannot be a boundary in
$\partial T$. This group in degree $d-1$ is $\mathbb F_2$ by B5 and B8,
since the punctured Euclidean space retracts by radial deformation onto
the sphere and $d\ge3$. This proves the connecting claim.

At an interior point of one top-dimensional prism simplex with $0<t<1$,
the same local argument applies to $C$. Each such simplex is embedded
since its facet contains no antipodal pair, and its interior is open in
$T$ by the inverse formula. These interiors form a dense subset of
$\operatorname{int}T$. In the product one can approach every point by
points interior to the full-dimensional pieces of the finite prism
triangulation, and the map onto $T$ is continuous.

For completeness, the local assertion extends across every face and the
identified set $t=0$. In a chart about any interior $x$ center coordinates
at $x$ and choose a closed coordinate ball of radius $R>0$ inside the
chart. For $|v|<R/2$ the maps
$$
 z\longmapsto z+\tau\max(0,1-|z|/R)v,\qquad 0\le\tau\le1,
$$
are homeomorphisms of Euclidean space fixing the exterior of the ball.
The added term has Lipschitz constant $c\le |v|/R<1$. By the reverse
triangle inequality the new distance is at least
$(1-c)$ times the old one. Given a target, iteratively subtract the
added term at the current iterate from that target. Successive differences
are bounded by a geometric sequence of ratio $c$, giving a preimage
by completeness and continuity. The distance bound gives a continuous
inverse. Extend by the identity outside the chart. Choose $v$ so the final
map $h$ sends $x$ into a prism interior as above. It fixes the boundary
throughout the homotopy, so B6 gives $h_*\mu=\mu$. The induced isomorphism
on local groups sends the restriction at $x$ to that at $h(x)$ by
composition of maps of pairs. Hence the restriction at $x$ is nonzero
as well. $\square$

### Lemma B10. Parity for isolated local homeomorphisms

Let $T$ be as in B5. Let $G:T\to\mathbb R^d$ be continuous, mapping
$\partial T$ homeomorphically onto the unit sphere. Suppose the zero set
$Z$ is finite, and each zero has an open neighborhood mapped
homeomorphically onto an open neighborhood of zero. Then $|Z|$ is odd.

**Proof.** The image $G_*\mu$ in
$H_d(\mathbb R^d,\mathbb R^d\setminus\{0\})$ is the nonzero class.
Indeed its connecting image is the image of $[\partial C]$ by the
boundary homeomorphism followed by sphere inclusion. The latter induces
an isomorphism by radial deformation. Apply B9 and B8.

Factor this map of pairs through $(T,T\setminus Z)$. For empty $Z$ the
intermediate group would be zero. Otherwise choose disjoint open
neighborhoods of the zeros within the given homeomorphism neighborhoods.
Under B7 the restriction of $\mu$ has one nonzero component for each
zero by B9. Each component maps to the nonzero target generator, since
the corresponding homeomorphism induces an isomorphism of local pairs
and inclusion of the open image into Euclidean space is an isomorphism
on local homology by B7. The induced map adds these images, since the
direct-sum map in B7 is induced by the inclusions. Thus
$$
                   1=G_*\mu=\sum_{x\in Z}1=|Z|\pmod 2 .
$$
It is the local homeomorphism property in B5 that forces each summand
to be one. $\square$

### Proof of Theorem B

If (1) held, Lemmas B1–B5 would give a map $\Phi$ satisfying B10 with
exactly four zeros. This contradicts B10. Thus every ball about the
chosen center contained in the interior has a point on at least five
distinct affine diameters. Such balls exist by A2. $\square$

## Attribution and scope

Both proofs give the arguments they need. We credit the sources of the bounds and methods below.

- V. L. Klee, *The Critical Set of a Convex Body*, Amer. J. Math. **75**
  (1953), 178–188, DOI `10.2307/2372627`. We credit Klee with the
  bound $m \ge r+1$ on the number of chords divided in the critical
  ratio, following Soltan's survey (§5, p. 54). The argument here
  derives the bound directly. We checked the Crossref record and took
  the page range from Soltan's reference [40]. The original article
  remains unread. Guo and Toth, Pacific J. Math. **292** (2018), 117–137,
  [abstract](https://doi.org/10.2140/pjm.2018.292.117), credit Klee
  with the consequence that at least $d+1$ affine diameters meet at
  a critical point when the minimum Minkowski ratio satisfies $r>d-1$.
- The all-dimensional polytope case follows from Bárány, Hug and Schneider,
  [*Affine diameters of convex bodies*](https://arxiv.org/abs/1403.7158v2),
  Introduction and Theorem 1.1. For a full-dimensional polytope $P$ in
  $\mathbb R^d$, write $F_\pm$ for its exposed faces in opposite unit
  directions $\pm u$. General relative position of $P,-P$ here means
  that for every $u$, $\dim(F_++F_-)=d-1$ implies
  $\dim F_++\dim F_-=d-1$. Under this hypothesis their Theorem 1.1 gives
  a volume-average count strictly greater than $d$. Hence some interior
  point has count at least $d+1$. If the hypothesis fails, the dimension
  sum is greater than $d-1$ for some $u$ with $\dim(F_++F_-)=d-1$.
  Their Introduction gives infinitely many affine diameters through each
  point of a set of positive volume in this case. The boundary has zero
  volume since it lies in finitely many facet hyperplanes.
- For Grünbaum (1963, DOI `10.1090/pspum/007/0156259`), we checked
  Crossref metadata only. The original volume remains unread. We use
  Karasev (`arXiv:1106.6176v1`, Remark 2.5) and the Guo–Toth abstract
  for the conjecture.
- V. Soltan, [*Affine diameters of convex bodies—a survey*](https://doi.org/10.1016/j.exmath.2005.01.019),
  Expo. Math. **23** (2005), 47–63. We read §§1 and 5–6 (pp. 47–48,
  53–57) and the references (pp. 61–63) in full. Result 6.3 (pp. 55–56)
  gives the Soltan–Nguyên alternative and its proof, the source of the
  persistence argument in Lemma B1. For the original 1988 article we
  checked the [zbMATH review](https://zbmath.org/4103862)
  (Zbl 0674.52002). The article itself remains unread.
