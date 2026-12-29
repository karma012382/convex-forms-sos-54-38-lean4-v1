# Sums of Squares for Convex Quinary Quartics and Ternary Octics

Kangsu Kim · KΛRMA Research · ORCID 0009-0003-3133-8151 · KARMA082@proton.me

Version 1.0.1 · 2026-12-28

**Abstract.** We prove that every convex quartic form in at most five real variables is a sum of squares of quadratic forms and that every convex octic form in three real variables is a sum of squares of quartic forms. For a convex quartic F and a quadratic form q with q² ≤ F, the difference F − q²/295 is also a sum of squares. Writing (n, 2d) for the number of variables and the degree, these are the cases (5,4) and (3,8), which Mao and Wang (arXiv:2612.18636, Remark 6.2) list together with (4,6) as “the next unexplored low-dimensional cases”. The case (4,6) is proved in https://doi.org/10.5281/zenodo.25703147. For quartics we normalize a polarization tensor and construct a Gram form that allows subtraction of a controlled square. For octics we interpolate a square root at one complex point and deform extreme Hankel rays to weighted evaluations on twelve or thirteen points.

## 1. Two inclusions

A form is a homogeneous polynomial with real coefficients. Write $\Sigma_{n,2d}$ for the cone of finite sums of squares of forms of degree $d$ in $n$ variables. Convexity means ordinary convexity on all of $\mathbb R^n$. A convex form of positive even degree is nonnegative by symmetry.

**Theorem 1.** Let $1\le n\le5$ and let $F$ be a convex quartic. For every quadratic form $q$ with $q^2\le F$ pointwise,

```math
 F-q^2/295\in\Sigma_{n,4}.
```

In particular $F\in\Sigma_{n,4}$.

**Theorem 2.** Every convex ternary octic belongs to $\Sigma_{3,8}$.

Hilbert [9] proved that every nonnegative form in n variables of degree 2d is a sum of squares exactly when n ≤ 2, 2d = 2 or (n, 2d) = (3,4). Parrilo asked in 2007 whether every convex form is a sum of squares. Blekherman [10] proved that for each fixed degree 2d ≥ 4 there are convex forms in sufficiently many variables that are not, and Saunderson [7] constructed a convex quartic in 272 variables that is not. In low dimensions El Khadir [2] settled (4,4), and Zhu, Wei, Zou and Nie [8] and Mao and Wang [1] settled (3,6). Theorems 1 and 2 settle (5,4) and (3,8), two of the three cases listed in [1, Remark 6.2]. The third, (4,6), is settled in [11]. The distinct question of a sum of squares representation for the Hessian biform is studied in [6]. Our second proof uses the binary fourth-power cone of [5] and the viewpoint of positive Gorenstein ideals and extreme Hankel rays [3,4]. Lemma 5 gives a complete proof of a classification stated in [4], and Lemma 6 is the deformation needed for octics.

We use a closure observation several times. On degree $d$ forms, real evaluations span the dual since a polynomial vanishing everywhere is zero. Choose a basis of evaluations and use its dual basis of forms to write Gram matrices. The trace of a positive semidefinite Gram matrix is the sum of the represented polynomial's values at those points. Thus for a convergent sequence in $\Sigma_{n,2d}$ the matrices are bounded and a subsequence converges to a positive semidefinite Gram matrix. This proves closedness.

## 2. A quartic estimate

Write $F(x)=T(x,x,x,x)$ with $T$ symmetric and multilinear, obtained by symmetrizing the coefficient tensor. Use the contraction

```math
 T(A,B)=\sum_{i,j,k,l} T(e_i,e_j,e_k,e_l) A_{ij}B_{kl}.
```

By the second derivative test, $12T(x,x,y,y)=D^2F(x)[y,y]\ge0$.

**Lemma 1.** Let F be a convex quartic form in at most five variables with symmetric tensor T. For every real symmetric A,

```math
 118T(A,A)+29T(I,A^2)\ge0.
```

Work in an orthonormal eigenbasis with eigenvalues $\sigma_i u_i$, where $u_i\ge0$ and $\sigma_i=\pm1$. Replacing $A$ by $-A$ if necessary, take $t\ge1$ negative signs and $s$ positive signs. Zero eigenvalues may take either sign, and $s=0$ is allowed. Then $st\le6$. Put $b_{ij}=T(e_i,e_i,e_j,e_j)\ge0$ and define

```math
\begin{aligned}
 D_\pm&=\sum_{\sigma_i=\pm1} b_{ii}u_i^2,\qquad D=D_++D_-,\\
 S&=2\sum_{i<j,\ \sigma_i=\sigma_j}b_{ij}u_i u_j,\qquad
 C=2\sum_{i<j,\ \sigma_i\ne\sigma_j}b_{ij}u_i u_j,\\
 \Delta&=\sum_{i<j}b_{ij}(u_i-u_j)^2.
\end{aligned}
```

The contractions are $D+S-C$ and $D+S+C+\Delta$, respectively. For independent uniform signs $\epsilon_i$ take $x_i=\epsilon_i\sqrt{u_i}$ and $y_i=\sigma_i x_i$. Terms with odd multiplicities cancel. Of the six arrangements of two pairs of distinct indices, two contribute sign $1$ and four contribute $\sigma_i\sigma_j$. Hence

```math
 0\le\mathbb E T(x,x,y,y)=D+3S-C.
```

Symmetry gives the equality and convexity the inequality in

```math
 F(v)+F(w)-2T(v,v,w,w)=T(v+w,v+w,v-w,v-w)\ge0.
```

For $i$ positive and $j$ negative choose $v=7\sqrt{u_i}e_i$ and $w=\sqrt{20t u_j}e_j$. The left side is

```math
 P_{ij}=2401b_{ii}u_i^2+400t^2b_{jj}u_j^2-1960t b_{ij}u_i u_j.
```

Thus $49t(49D-20C)=\sum_{i:+,j:-}P_{ij}+t(2401-400st)D_-\ge0$. The desired expression equals

```math
 49(D+3S-C)+2(49D-20C)+29\Delta\ge0.
```

## 3. Normalization and proof of Theorem 1

Suppose first that $F(x)\ge\mu\|x\|^4$ for some $\mu>0$. Minimize $T(H,H)$ over positive definite symmetric matrices $H$ of determinant one. In an eigenbasis, diagonal terms give at least $\mu\operatorname{tr}(H^2)$ and all other terms are nonnegative. Thus sublevel sets are bounded and closed since a semidefinite limit of determinant one is definite. At a minimizer, differentiation along the determinant constraint gives

```math
 T(H,X)=\rho\operatorname{tr}(H^{-1}X),\qquad \rho=T(H,H)/n>0.
```

Indeed the tangent space is the kernel of the trace functional on the right. Substitute $H^{1/2}x$ for $x$ and divide $F,q$ by $\rho,\sqrt\rho$ respectively. These changes are reversible and preserve the hypotheses. In the resulting notation $T(I,X)=\operatorname{tr}X$.

On symmetric matrices define

```math
 \Gamma(A)=T(A,A)+\frac{147}{590}\big(\operatorname{tr}(A^2)-(\operatorname{tr}A)^2\big).
```

For $A=Z+cI$ with $\operatorname{tr}Z=0$ the cross terms vanish. Lemma 1 and normalization give

```math
 \Gamma(A)\ge\frac{2}{590}\operatorname{tr}(Z^2)
 +\left(1-\frac{147(n-1)}{590}\right)nc^2
 \ge\frac{\operatorname{tr}(A^2)}{295}.
```

Write $q(x)=x^\top Qx$ with $Q$ symmetric. Each unit eigenvector $v$ of $Q$ has $q(v)^2\le F(v)\le T(I,vv^\top)=1$, by completing $v$ to an orthonormal basis. Hence in that eigenbasis

```math
 \operatorname{tr}(QAQA)=\sum_{i,j}\lambda_i(Q)\lambda_j(Q)A_{ij}^2\le\operatorname{tr}(A^2).
```

The positive semidefinite quadratic form $\Gamma(A)-\operatorname{tr}(QAQA)/295$ is a sum of squares of linear functionals by diagonalization. Set $A=xx^\top$ to obtain the assertion. For general $F$ use $F+\epsilon\|x\|^4$. For $\epsilon>0$ this form is convex and positive definite, and it still dominates $q^2$. Take $\epsilon\downarrow0$ by closedness.

## 4. Binary octics

**Lemma 2.** Every convex binary octic $f$ is a sum of fourth powers of real quadratic forms.

The dual cone is studied in [5]. Lemma 3.5 there excludes definite zeros, and Proposition 3.3 treats functionals with infinitely many zeros. We include short proofs of what we use.

The cone generated by fourth powers is closed. On the coefficient unit sphere of quadratics the sum of fourth powers of the values at three distinct real projective points has a positive minimum. Thus the compact convex hull of these fourth powers stays away from zero. By separation it suffices to show $L(f)\ge0$ on extreme rays of the dual cone

```math
 G(a,b,c)=L((as^2+bst+ct^2)^4)\ge0\quad(a,b,c\in\mathbb R).
```

Indeed nine eighth powers of pairwise nonproportional linear forms are a basis by Vandermonde interpolation. Normalizing the sum of their nonnegative images to one gives a compact base. A strictly positive $G$ on the unit sphere gives an interior point in dimension nine. Thus at a nonzero extreme ray $G$ vanishes at some nonzero quadratic. Change coordinates in the primal and dual inversely, allowing also negation of that quadratic. Put $m_j=L(s^{8-j}t^j)$ and $f=\sum_{j=0}^8 f_j s^{8-j}t^j$.

**Definite zero.** If the quadratic is $s^2+t^2$, its fourth power is a positive multiple of the circular average of $(s\cos\theta+t\sin\theta)^8$ by rotation invariance. Nonnegativity and continuity force $L$ to annihilate all these powers, which is impossible.

**Rank one.** At $(1,0,0)$ the value and gradient vanish, so $m_0=m_1=m_2=0$. From $G(1,u,0)=4m_3u^3+m_4u^4\ge0$ obtain $m_3=0$ and $m_4\ge0$. In

```math
 G(1,u,\kappa u^2)=\sum_{j=0}^8 m_j u^j [T^j](1+T+\kappa T^2)^4
```

the fourth coefficient for $\kappa=-1$ is $-5m_4$, forcing $m_4=0$. The fifth for $\kappa=1$ is $16m_5$, forcing $m_5=0$. Now $G(1,0,u)=4m_6u^3+m_8u^4$ and $G(0,u,1)=4m_7u+m_8$ give $m_6=m_7=0$. Thus $L(f)=m_8f_8\ge0$.

**Indefinite zero.** At $(0,1,0)$ the same first-order condition gives $m_3=m_4=m_5=0$. Nonnegativity of $G(1,u,0)=m_0+4m_1u+6m_2u^2$ and positivity in the semidefinite sense of the Hessian of $f$ at $(1,0)$ give

```math
 3m_0m_2\ge2m_1^2,\qquad
 \begin{pmatrix}56f_0&7f_1\\7f_1&2f_2\end{pmatrix}\succeq0,\qquad
 16f_0f_2\ge7f_1^2.
```

The four outer factors are nonnegative. Hence $4m_0m_2f_0f_2\ge(7/6)(m_1f_1)^2$ and $m_0f_0+m_1f_1+m_2f_2\ge0$ by the inequality of arithmetic and geometric means. Swapping the variables treats the last three terms. This proves the lemma.

## 5. Interpolation at one complex point

**Lemma 3.** Let $N$ be a real norm in finite dimension, $x,y$ independent, $E=\operatorname{span}(x,y)$ and $z=x+iy$. If a real quadratic form $Q$ on $E$ satisfies $|Q|\le N^2$, there is a real quadratic form $R$ on the whole space with $|R|\le N^2$ and $R(z)=Q(z)$. We evaluate forms by complexification.

In coordinates $sx+ty$, a positive semidefinite $Q$ can be reduced to rank at most one by subtracting its smaller eigenvalue times $s^2+t^2$. This preserves the value at $z$ and the bound. Extend the linear form whose square remains by Hahn--Banach, dominated by $N$. Negation treats negative semidefinite forms.

Otherwise write $Q(u)=B(u,u)$ with $B$ symmetric. On the unit ball in $E$ let the maximum $a>0$ and minimum $-b<0$ occur at $u_+,u_-$. Both $a,b\le1$. Differentiation toward each point of the ball and its negative shows that

```math
 \ell_+=B(u_+,\cdot)/a,\qquad \ell_-=-B(u_-,\cdot)/b
```

are bounded in absolute value by $N$. Taking the $B$-orthogonal decomposition along each extremizer gives $-b\ell_-^2\le Q\le a\ell_+^2$, since the orthogonal complement has opposite sign. These functionals are independent by nondegeneracy and the opposite signs of the two vectors. Extend both by Hahn--Banach. Their extended values specify a projection $P$ to $E$ in the coordinates $(\ell_+,\ell_-)$. The bounds give $R=Q\circ P$ as required.

**Lemma 4.** For a positive definite convex octic $F$ in any number of variables and each complex vector $z$, there is a real quartic $p$ with $p^2\le F$ on real vectors and $p(z)^2=F(z)$.

The gauge $N=F^{1/8}$ of the convex symmetric unit sublevel set is a norm. If $z=cu$ for real $u\ne0$, take $p=\ell^4$ with $\ell(u)=N(u)$ and $|\ell|\le N$ by Hahn--Banach. At zero take zero. Otherwise use the plane and notation of Lemma 3. By Lemma 2,

```math
 F|_E=\sum_j q_j^4,\qquad w_j=q_j(z),\qquad \eta_j=\operatorname{Re}(w_j^2).
```

Put $P_\pm=\{j : \pm \eta_j>0\}$ and $S_\pm=\sum_{j\in P_\pm}\eta_j^2$. Put $d_{j,+}=\operatorname{Re} w_j$ and $d_{j,-}=\operatorname{Im} w_j$. Define

```math
 Q_\pm=\sum_{j\in P_\pm}
 \frac{\operatorname{sgn}(d_{j,\pm})|\eta_j|^{3/2}}{S_\pm^{3/4}}q_j
```

with empty sums zero. Each nonempty coefficient vector has $\ell^{4/3}$ norm one, so Hölder's inequality gives $|Q_\pm|\le N^2$.

On $a\ge|b|$, the function $\sqrt{a^2-b^2}$ is superadditive. Indeed for $c\ge|d|$ we have $ac-bd\ge0$ and

```math
 (ac-bd)^2-(a^2-b^2)(c^2-d^2)=(ad-bc)^2.
```

Apply this to the complex summands of $Q_+(z)$ and of $-iQ_-(z)$ using their real and imaginary parts. For each nonempty group the sum of the individual square roots is $\sum |\eta_j|^2/S_\pm^{3/4}=S_\pm^{1/4}$. Thus $\pm\operatorname{Re}(Q_\pm(z)^2)\ge\sqrt{S_\pm}$. Extend the two values by Lemma 3 and put $p=R_+^2-R_-^2$. On real vectors $|p|\le\max(R_+^2,R_-^2)\le N^4$. For any $w$ with $w^2=F(z)$ we have

```math
\begin{aligned}
 (\operatorname{Re} w)^2
 &=(|F(z)|+\operatorname{Re} F(z))/2\\
 &\le\sum_j (|w_j|^4+\operatorname{Re} w_j^4)/2=\sum_j \eta_j^2,\\
 \operatorname{Re}p(z)&\ge\sqrt{S_+}+\sqrt{S_-}\ge|\operatorname{Re} w|.
\end{aligned}
```

The set of real quartics satisfying $p^2\le F$ is convex, closed and bounded by evaluation on a dual basis. Its image $K$ at $z$ is compact and convex in the complex plane. Apply the last estimate at $e^{i\theta/4}z$ with square root $e^{i\theta}w$. The rotated point spans the same plane $E$. The quartic $p$ may depend on $\theta$. Homogeneity gives $\sup_{a\in K}\operatorname{Re}(e^{i\theta}a)\ge|\operatorname{Re}(e^{i\theta}w)|$ for every $\theta$. Separation now gives $w\in K$, proving Lemma 4.

## 6. Ranks of ternary Hankel forms

Write $V_j$ for ternary forms of degree $j$ and $N(j)=\binom{j+2}{2}$ for $j\ge0$, zero otherwise. Products of spaces denote spans. A functional $L$ on $V_8$ belongs to the dual of $\Sigma_{3,8}$ precisely when $H(p,q)=L(pq)$ is positive semidefinite on $V_4$. Put

```math
 I_j=\{p\in V_j:L(pV_{8-j})=0\},\quad h_j=N(j)-\dim I_j,\quad W=I_4,\quad r=h_4.
```

These spaces are closed under multiplication up to degree eight and $h_j=h_{8-j}$ by transposition.

**Lemma 5.** A nonzero extreme ray is either a positive real evaluation or has $(r,h_3)=(10,9)$ or $(11,10)$.

The rank bounds are known. An extreme ray is a point evaluation or has rank at least 3d − 2 = 10 [3, Theorem 2.1 and Corollary 2.2], and its rank is at most 11 [4, Theorem 2.3]. Blekherman and Sinn construct rays with the Hilbert functions (1,3,6,9,10,9,6,3,1) and (1,3,6,10,11,10,6,3,1) and state that no others occur [4, Introduction]. We give a complete proof. The criterion dim WV₄ = 44 is [3, Proposition 4.2] and [4, Proposition 2.1].

Products of quartics span $V_8$. Extremality is equivalent to $\dim WV_4=44$. Indeed a second independent functional vanishing there permits small perturbations of both signs on the positive definite quotient. Conversely both summands of any positive semidefinite splitting kill $W$.

If $r=1$ write $H_{\alpha\beta}=u_\alpha u_\beta$ in the monomial basis. Among nonzero $u_\alpha$ maximize $\sum\alpha_i^2$. If two exponents are positive, the entries at $\alpha\pm(e_i-e_j)$ have product $u_\alpha^2$ and one has larger squared length. Hence $u_{4e_i}\ne0$ for some $i$. With $a_j=u_{3e_i+e_j}/u_{4e_i}$, transferring one exponent at a time using equality of products with equal summed indices yields $u_\alpha=u_{4e_i}a^\alpha$. This is a positive multiple of evaluation at $a$.

For $r>1$ there is no common complex projective zero of $W$. Its evaluation would span the complex annihilator of $WV_4$ and have rank one. The symmetric matrices killing $W$ have dimension $r(r+1)/2$ and intersect the 45-dimensional Hankel space in a line inside dimension 120. Hence $r(r+1)/2\le76$ and $r\le11$.

**Elimination.** Over $\mathbb C$, if $a,b$ are coprime of positive degrees $i,j$ and $c$ of degree $k>0$ avoids their common projective zeros, then $(a,b,c)_s=V_s$ for $s\ge i+j+k-2$, using complexified spaces. Indeed the common points are finite. In each affine chart the Euclidean algorithm over the rational function field in one coordinate gives a nonzero polynomial in that coordinate after clearing denominators. A whole common fiber would give a common factor. Choose a linear form $\ell$ avoiding the points. In $B=\mathbb C[X,Y,Z]/(a,b)$ multiplication by $\ell$ is injective. Both restrictions of $a,b$ to the line are nonzero and coprime because $\ell$ avoids the common zeros of $a$ and $b$. Restricting $\ell f=au+bv$ to the line gives a relation between coprime binary forms, hence a multiple of $(\bar b,-\bar a)$. Subtract a lift and cancel $\ell$.

All relations on $a,b$ are multiples of $(b,-a)$, so

```math
 \dim B_s=N(s)-N(s-i)-N(s-j)+N(s-i-j)=ij\quad(s\ge i+j-2).
```

Identify these spaces by $\ell$. The three coordinate multiplications become commuting operators $T$ with $\ell(T)=1$ and $a(T)=b(T)=0$. If $c(T)$ were singular its kernel would contain a common eigenvector by successive eigenspace restriction, producing a forbidden point. Thus multiplication by $c$ is onto in the asserted degrees.

Factors and points are taken over $\mathbb C$. If $0\ne a\in I_i$ with $1\le i\le2$, choose $b\in W$ avoiding each irreducible factor of $a$, then $c\in W$ avoiding their common points. These choices avoid finitely many proper subspaces by absence of common zeros of $W$. Elimination forces $I_8=V_8$, impossible. Two independent cubics in $I_3$ would have the form $ha,hb$ with $a,b$ coprime and $\deg h=e\le2$. Choose $c\in W$ avoiding their common points after cancellation. Since $2(3-e)+4-2\le8-e$, elimination gives $hV_{8-e}\subset I_8$. Thus $h\in I_e$, which is zero for $e=1,2$ by the previous step. For $e=0$ this would force $I_8=V_8$, again impossible. Thus $h_3\ge9$.

**Strict growth.** Back over $\mathbb R$, choose multiplication by a linear $\ell$ of maximal rank from $V_3/I_3$ to $V_4/W$. If $[p]$ lies in its kernel, for every linear $a$ choose a differentiable kernel vector $p(t)$ for $\ell+ta$ through $p$. The rank is constant near $t=0$, since it is maximal at $t=0$ and lower semicontinuous. A maximal minor stays invertible locally, so one can fix the free coordinates. Differentiation gives $ap+\ell p'(0)\in W$, whence

```math
 \|[ap]\|_H^2=-L((\ell p)(a p'(0)))=0.
```

Thus $p\in I_3$ and multiplication is injective. Were it bijective, the operators $T_a[\ell p]=[ap]$ would be self-adjoint and commute since $\langle T_aT_b[\ell p],[\ell q]\rangle=L(abpq)$. A common eigenvector $v$ has eigenvalue coordinates $\lambda$ with $\ell(\lambda)=1$. Replacing each linear factor in turn gives $\langle v,[f]\rangle=f(\lambda)\langle v,[\ell^4]\rangle$ for quartics $f$. The constant is nonzero, contradicting absence of common zeros. Thus $9\le h_3<r\le11$. If $r=11$ and $I_3$ contains a cubic $a\ne0$, then $W=aV_1+\mathbb R p$. The forms $a,p$ share a projective zero, either by a common factor or by the commuting operators of the elimination step on the stable quotient of dimension twelve. This proves Lemma 5.

## 7. A deformation to evaluations

**Lemma 6.** Every extreme ray of rank $r>1$ is a limit of extreme rays of the same rank represented on $r+2$ distinct projective points. Either all are real with just one negative weight, or there is one nonreal conjugate pair and the real weights are positive.

For ternary sextics, Mao and Wang [1, Proposition 4.2 and Lemma 5.1] perturb an extreme ray to a weighted sum of nine real evaluations with one negative weight. Here a nonreal conjugate pair can also occur. By [2, Theorem 3.4] the Cauchy–Schwarz inequality with constant 1 that holds for quartics and sextics fails for octics, and Lemma 4 takes its place.

**The two ideals.** For $r=10$ write $W=aV_1+\operatorname{span}(p,q)$ with $a$ cubic and $p,q$ quartic. Put $J=(a,p)$. For $r=11$, $\dim I_5=21-10=11$. The twelve products of four basis quartics of $W$ by three coordinates give a linear relation. Its coefficient matrix cannot have rank one since the polynomial ring is a domain. Rank two would yield $Xg_1+Yg_2=0$ after basis changes, with $g_1=Yp,g_2=-Xp$ for a nonzero cubic $p$. The functional $f\mapsto L(Zpf)$ on quartics kills every monomial involving $X$ or $Y$, hence is a multiple of evaluation at $(0,0,1)$. It kills $W$, so that multiple is zero and $p\in I_3$, impossible. Thus we have $x\cdot g=0$ for $x=(X,Y,Z)$ and three independent quartics $g_i$. Euler's identity gives

```math
 x\times(\nabla\times g)=\nabla(x\cdot g)-g-(x\cdot\nabla)g=-5g.
```

Write $h=-(\nabla\times g)/5$, so $g=x\times h$. Put $J=(g_1,g_2,g_3)$ and complete these quartics by $q$ to a basis of $W$.

In both cases $W=J_4+\mathbb R q$ and $WV_4=J_8+qV_4$. For $B_s=V_s/J_s$ the following lower bounds follow from the relation $(p,-a)$ in the first case and the two relations $x,h$ in the second. The latter are independent over the fraction field since $x\times h\ne0$.

```math
\begin{array}{c|l|ccccc}
r&\text{lower bound on }\dim B_s &4&5&6&7&8\\ \hline
10&N(s)-N(s-3)-N(s-4)+N(s-7)&11&12&12&12&12\\
11&N(s)-3N(s-4)+N(s-5)+N(s-7)&12&13&13&13&13
\end{array}
```

While the displayed quartic generators of $W$ remain independent, $\dim B_4=r+1$. Since $qJ_4\subset J_8$, we have $\dim WV_4\le45-(r+2)+(r+1)=44$.

**Models.** For rank ten take

```math
 a=Y(Y-X)(Y-2X),\qquad p=Z(Z-X)(Z-2X)(Z-3X)
```

and use the twelve points $(1,j,k)$ for $0\le j\le2$, $0\le k\le3$. Set $\ell=X$, $u=4Y+Z$. The monomials $Y^i Z^j$ with $i<3,j<4,i+j\le s$, homogenized by $X$, span the quotient by reduction. They evaluate independently by univariate interpolation in each variable. This gives equality in the table.

For rank eleven take $h=(X^3,Y^3,Z^3)$ and the thirteen points of $\{-1,0,1\}^3$ whose first nonzero coordinate is one. Take $\ell=X+3Y+9Z$ and $u=2Y+Z$. To check the table, group monomials by their nonempty support and the parities of their exponents. Within a group they agree modulo $J$ since $X^3Y=XY^3$ and its permutations move pairs of exponents between occupied coordinates. Their distinct representatives evaluate independently. Indeed a homogeneous relation vanishing at the thirteen points vanishes on the whole cube by homogeneity. Replacing positive odd exponents by one and positive even ones by two produces distinct monomials of individual degrees at most two, independent by interpolation. At degree four there are three singleton groups, six two-coordinate groups and three full-support groups. From degree five on there are four full-support groups and the other counts persist, since every admissible parity pattern has minimal degree at most six and can be raised by twos. This proves equality here too.

In each model $\ell$ never vanishes and $u/\ell$ separates the points. In the second model the ratios, grouped by the first nonzero coordinate, are

```math
 \{3/11,1,-1/7,1/8,0,1/10,-1/5,1/2,3/13\},\quad
 \{-1/6,2/3,1/4\},\quad \{1/9\}.
```

Take $q=\ell^4$ for the model endpoint. Multiplication by $\ell$ is injective from $B_4$ to $B_5$ and bijective between successive spaces from $B_5$ through $B_8$, by the evaluation ranks.

**Moving the generators.** Interpolate the coefficients of $(a,p,q)$ or $(h,q)$ linearly from the given data at $t=0$ to the model at $t=1$, forming $g=x\times h$ throughout the second deformation. Outside finitely many parameters the table and the multiplication ranks just established persist. Each property is the nonvanishing of a minor or discriminant that is a rational function of $t$ and is nonzero at $t=1$. Indeed the lower bounds persist when the indicated relations are independent, and maximal independent columns of generator products at the model remain independent away from zeros of nonzero minors. Complementary monomials give quotient bases with rational function multiplication matrices. On $B_5$ put

```math
 T_b=(\ell:B_5\to B_6)^{-1}(b:B_5\to B_6)
```

for linear $b$. These operators commute since $\ell^2T_bT_c v=bcv$ in $B_7$ and multiplication by $\ell^2$ is injective. The discriminant of $T_u$ is nonzero at the model, so it has simple spectrum outside another finite set.

Each complex left eigenvector $\varphi$ of $T_u$ is a common left eigenvector, with eigenvalue coordinates $\lambda$ satisfying $\ell(\lambda)=1$. Thus $\varphi([bp])=b(\lambda)\varphi([\ell p])$ for quartics $p$. Here $T_b[\ell p]=[bp]$, since $\ell[bp]=b[\ell p]$ in $B_6$. Iteration gives $\varphi([f])=f(\lambda)\varphi([\ell^5])$ for quintics $f$ with nonzero final constant. Multiplying generators by powers of $\ell$ shows that they vanish at $\lambda$. We obtain $r+2$ distinct points closed under conjugation. Their evaluations are independent in degree five, hence also in degree eight by multiplying by $\ell^3$. In degree four they have rank $r+1$ by injectivity of multiplication by $\ell$.

Near zero, independence of the original quartic generators persists and a nonzero minor of size 44 for $WV_4$ stays nonzero. The upper bound proves equality. Choose a continuous annihilator $L_t$ with $L_0=L$ by solving against these columns with one fixed normalization. The Hankel matrix kills $W_t$ and stays positive definite on a fixed complement of $W_0$, so is positive semidefinite of rank $r$ with kernel $W_t$. This holds in a full neighbourhood of $t=0$, whether or not $0$ is exceptional: the bound $\dim W_tV_4\le44$ uses only the independence of the generators. The exceptional set matters only for the representation by points. In particular $L_t$ is extreme of rank $r>1$, so $W_t$ has no common zero. Let real $t$ approach zero outside the finite exceptional set.

**Counting signs.** Since $L_t$ annihilates $J_8$, it is a unique weighted sum of the evaluations, with conjugate weights at conjugate points. No weight vanishes. Indeed $q$ is nonzero at each point by absence of common zeros of $W_t$. Multiplying each weight by the corresponding value of $q$ gives the unique quartic evaluation relation up to scale. A zero weight would place the corresponding coordinate vector in the quartic evaluation image over $\mathbb C$. Its preimage would lie in the complex kernel of the Hankel form. But the kernel evaluates to the line generated by the values of $q$, all nonzero.

On the real space of conjugation-compatible values, each nonreal pair contributes one negative and one positive direction since $2\operatorname{Re}(\gamma(a+ib)^2)$ has determinant $-4|\gamma|^2$. The quartic evaluation image has real codimension one and the form there is positive semidefinite of rank $r$. Two negative directions would meet this hyperplane nontrivially. All weights are nonzero, so the form on the space of values is nondegenerate, and without a negative direction it would be positive definite. No negative direction would give rank $r+1$. This proves Lemma 6.

## 8. Proof of Theorem 2

First suppose $F$ is positive definite. Real evaluations are nonnegative on $F$. For each approximating functional of Lemma 6, choose the negative real point or one member of the nonreal pair as $z$. By Lemma 4 there is a real quartic $p$ such that $F-p^2$ is nonnegative on the real space and vanishes at $z$, hence also at its conjugate. All remaining weights are positive and real. Thus

```math
 L_t(F)=L_t(F-p^2)+L_t(p^2)\ge0.
```

Passing to the limit gives nonnegativity on every extreme ray. The trace-one section of positive semidefinite Hankel matrices in the monomial basis is compact, and the map from functionals is injective. A cone with a compact base is generated by its extreme rays, so $F$ is nonnegative under every functional in the dual cone. Finite-dimensional separation and closedness now give $F\in\Sigma_{3,8}$. Finally apply this argument to $F+\epsilon(X^2+Y^2+Z^2)^4$ and let $\epsilon\downarrow0$.

## 9. Formal scope

For (5,4), Lean 4.35.0 with Mathlib v4.35.0 formalizes the full real theorem, including the margin 1/295. Lean 4.37.1 also formalizes the quartic integer inequality without Mathlib or axioms. The octic theorem is proved in Sections 4 to 8. Lean 4.37.1 checks integer versions of five algebraic steps of that proof, the three cases of Lemma 2, the superadditivity and the bound for (Re w)² in Lemma 4, and the curl identity of Section 7, without Mathlib or axioms.

AI-assisted research disclosure: Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References

[1] Y. Mao and J. Wang. [Every Convex Ternary Sextic Is a Sum of Squares](https://arxiv.org/abs/2612.18636). arXiv:2612.18636

[2] B. El Khadir. [On Sum of Squares Representation of Convex Forms and Generalized Cauchy-Schwarz Inequalities](https://arxiv.org/abs/1909.07546). arXiv:1909.07546

[3] G. Blekherman. [Positive Gorenstein Ideals](https://arxiv.org/abs/1203.3775). arXiv:1203.3775

[4] G. Blekherman and R. Sinn. [Extreme Rays of Hankel Spectrahedra for Ternary Forms](https://arxiv.org/abs/1406.1873). arXiv:1406.1873

[5] T. Kowalczyk and J. Vill. [On Higher Pythagoras Numbers of Real Polynomial Rings](https://arxiv.org/abs/2311.07356). arXiv:2311.07356

[6] A. A. Ahmadi and P. A. Parrilo. [A Complete Characterization of the Gap between Convexity and SOS-Convexity](https://arxiv.org/abs/1111.4587). arXiv:1111.4587

[7] J. Saunderson. [A convex form that is not a sum of squares](https://arxiv.org/abs/2105.08432). arXiv:2105.08432

[8] W. Zhu, J. Wei, K. Zou and P. Nie. [Convex Ternary Sextics and a Counterexample to Blekherman's Conjecture 7.3](https://github.com/erenup/convex-ternary-sextics-sos). GitHub, 2026.

[9] D. Hilbert. Über die Darstellung definiter Formen als Summe von Formenquadraten. Math. Ann. 32 (1888), 342–350.

[10] G. Blekherman. Convex Forms that are not Sums of Squares. arXiv:0910.0656 (2009).

[11] K. Kim. Convex Quaternary Sextics Are Sums of Squares. KΛRMA Research, 2026. doi:10.5281/zenodo.25703147.
