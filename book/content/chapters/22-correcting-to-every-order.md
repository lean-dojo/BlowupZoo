---
number: 22
slug: correcting-to-every-order
title: Correcting to every order
summary: The leading field of Theorem 4.6 leaves residuals of relative size q^{2h}. Following the paper, I expand the flow in powers of q^{2h}, solve each order by a nilpotent Volterra system at the axis, cancel five total radial integrals so the new stresses stay in a finite annulus, sum the series by a Borel cutoff that keeps the velocity divergence free, and collect the result as the realized base field.
phases: [ns-corrections]
---

::: plain
The leading flow solves the equations only up to terms that are smaller by the slowly vanishing factor {{c22.small}}. The correction removes those terms one order at a time. Each order is a linear problem, its new stress is again confined to the ring around the core, and the resulting series, which need not converge, is summed with cutoffs into one smooth incompressible field. What remains is the push of a stress in the ring plus an error smaller than every power of $q$.
:::

The leading flow of [The leading order flow](#/chapter/the-leading-order-flow) leaves out axial viscosity, the non-leading radial terms and the time derivative of the radial velocity, and each is smaller than the retained terms by exactly $q^{2h}$. With $h=1/200$ that factor is $0.9616$ at $q=0.02$ and still $0.631$ at $q=10^{-20}$. One correction gains a few percent, so no finite number of them reaches an error below a fixed power of $q$. That is why the paper corrects to every order, and why it never claims that the full series converges. Proposition 5.5 gives, for every $N$ and $m$, a smooth, axisymmetric, divergence-free field $u_B$ ([[NavierStokes.AnnularSlowBase.velocity]]) whose Navier–Stokes residual is minus the divergence of a stress that to leading order is $q^{-A-1/2}T_0$, in the admissible directions and supported in the annulus. The waves of [The auxiliary torus](#/chapter/the-auxiliary-torus) and [Oscillations that carry momentum](#/chapter/oscillations-that-carry-momentum) supply that stress.

## Higher coefficients near the axis

::: plain
Order $n$ of the correction has the same form as the leading field, with an extra factor {{c22.lambda}}. Inserting the sum into the equations sorts the terms by these powers, so each order becomes a linear problem driven by the orders below it.
:::

The corrections are indexed by $n\ge1$ with exponents $\lambda_n=2nh$:

$$
u_{\theta,n}=q^{-A+\lambda_n}E_n,\qquad u_{z,n}=q^{-A+\lambda_n}U_n,\qquad (ru_r)_n=q^{\lambda_n}V_n,\qquad p_n=q^{-2A+\lambda_n}\Pi_n,\qquad E_n=\sqrt{2X}\phi_n/C. \tag{5.1}
$$

Each entry is the leading ansatz of Chapter 21 times $q^{\lambda_n}$, so order $n$ has the physical scaling of the leading flow and is smaller by $(q^{2h})^n$. The last relation is there because $\sqrt{2X}=r/\sqrt q$ and a smooth swirl vanishes linearly in $r$ at the axis. The paper solves for $\phi_n$, which is smooth at $X=0$.

The spacing is $2h$ because $1-2D=2h$: by Lemma 4.1 two axial derivatives cost $q^{-2D}$ and two radial ones cost $q^{-1}$, so axial viscosity acting on order $n-1$ has the size of a radial term at order $n$. The time derivative of $ru_r$ and the axial transport of $u_r$ in the radial equation gain the same factor. So the order $n$ equations are the leading equations linearized around $(E,U)$, with a source built from orders below $n$. Transport products keep their order because $A+D=1$. Lean expands the Navier–Stokes residual of the truncated sum $\sum_{n\le N}$ in exactly these powers as [[NavierStokes.SlowExpansionResidual.navierStokesResidual_slowVelocity]].

::: details Why the order $n$ problem is linear

The products in the paper's equations (5.2) to (5.6) are sums over $i+j=n$. The pairs $(0,n)$ and $(n,0)$ are linear in the unknown with the fixed leading coefficient, and the pairs with $1\le i,j<n$ are known. For the pressure this reads $\Pi_n'=2C^{-2}\phi_0\phi_n+C^{-2}\sum_{i=1}^{n-1}\phi_i\phi_{n-i}-\Omega_{n-1}/(2X)$, with an empty sum when $n=1$.

:::

Incompressibility again fixes the radial velocity, now with a shifted average,

$$
\frac{V_n}X=L^{-1}\Bigl(2\eta U_n-2(D+\lambda_n)\eta\,\mathcal A_X(U_n)-d\,\partial_\eta\mathcal A_X(U_n)\Bigr),
$$

which is [[NavierStokes.SlowDivergence.radialFlux_div_radial]]. The extra $\lambda_n$ comes from the axial derivative of $q^{\lambda_n}$: incompressibility gives $\partial_XV_n=-Z_{-A+\lambda_n}U_n$ by (4.2). So $V_n$ is not a new unknown. Compared with the leading formula (4.7), only $D$ becomes $D+\lambda_n$.

### The first-order system in the radial variable

::: plain
Near the axis the order $n$ equations are second order in the radius with a singular point at the axis, much like Bessel's equation. As a first-order system they have six unknowns, four values and two slopes, and the height derivative can only turn a value into a slope.
:::

Near the axis, $X\le X_a$, the correction must be smooth in $X$ and analytic in $\eta$, and the equations (5.2) to (5.6) are second order in $X$ with a regular singular point at $X=0$. I pass to $\xi=\sqrt X$ and the vector

$$
W_n=(\phi_n,\ U_n,\ K_n,\ \Pi_n,\ \partial_\xi\phi_n,\ \partial_\xi U_n), \tag{5.7}
$$

where $K_n$ is the average entering $V_n$. The system becomes $\xi\partial_\xi W_n+\Lambda W_n=\xi A_0W_n+\xi A_1\partial_\eta W_n+G_n$ with $\Lambda=\mathrm{diag}(0,0,2,0,3,1)$. Lean's form of these equations is [[NavierStokes.PositiveAxisSystem.jetSystem_iff_expanded]], and [[NavierStokes.PositiveAxisSystem.expanded_iff_positiveOrder]] identifies them with the order $n$ equations. The $\eta$-derivative sits only in $A_1$, and $A_1$ has a special shape: it maps the first four coordinates into the last two and kills the last two,

$$
(A_1)_{ij}=0\quad\text{unless } i\ge4 \text{ and } j<4,
$$

which is [[NavierStokes.PositiveAxisSystem.coefficient1_shape]]. Indices count from zero, as in Lean, so rows $4,5$ are the slopes $\partial_\xi\phi_n,\partial_\xi U_n$ and columns $0$ to $3$ the values.

::: details Where the entries of Lambda come from

The entries of $\Lambda$ come from the paper's choices. It takes $K_n=\mathcal A_X(U_n)-U_n$, which satisfies $\partial_\xi K_n+2K_n/\xi=-\partial_\xi U_n$. This replaces the radial integral in $V_n$ by a local equation and gives the entry $2$. In $\xi$ the radial operators become $(\partial_{\xi\xi}+3\xi^{-1}\partial_\xi)/2$ for the swirl and $(\partial_{\xi\xi}+\xi^{-1}\partial_\xi)/2$ for the axial velocity, the radial Laplacians in four and two dimensions, which give $3$ and $1$ in the slope rows.

:::

### Why the Picard series converges

::: plain
The solution near the axis is a {{c22.picard}}: a sum of repeated integrals from the axis, each term a {{c22.word}} in two letters, one of which also takes a derivative in the height variable. Height derivatives of analytic functions can grow factorially, but a derivative letter can never directly follow another, so the factorial gained from integrating wins. As a result the radial interval of the axis problem does not shrink as the order grows, even though the constants do.
:::

**Lemma 5.1.** For analytic sources $G_n$ the system has a unique solution regular at $\xi=0$, analytic in $\eta$ on a fixed complex neighborhood of $[-1,1]$, given by a convergent Picard series. Because $A_1$ only involves $\phi_n$, $U_n$, $K_n$, $\Pi_n$ through even powers of $\xi$ at the axis, the solution is smooth in $X=\xi^2$.

Write $\mathcal K$ for the Volterra inverse of $\xi\partial_\xi+\Lambda$. The Picard iterates are sums of words in two letters: $\mathcal K\xi A_0$, which costs nothing in $\eta$, and $\mathcal K\xi A_1\partial_\eta$, which costs one $\eta$-derivative. An $\eta$-derivative on an analytic function on a strip of width $\Delta$ costs a factor about $p/\Delta$ when it is the $p$th derivative, so a word of length $k$ with $k$ derivative letters would grow like $k!$ and cancel the $1/k!$ from $\mathcal K$. The shape of $A_1$ stops this. The output of a derivative letter lies in the last two coordinates, and the next derivative letter reads only the first four, so two adjacent derivative letters give zero:

$$
\mathcal K\xi A_1\partial_\eta\,\mathcal K\xi A_1\partial_\eta=0.
$$

This holds because $\mathcal K$ and $\partial_\eta$ act coordinate by coordinate, so a vector whose first four coordinates vanish keeps that form, and $A_1$ then kills it.

::: details The word bound (5.8) and the Lean declarations

The inverse is explicit: with $c=(0,0,2,0,3,1)$ the paper's operator is $(Gg)_i(\xi)=\int_0^\xi(s/\xi)^{c_i}g_i(s)\,ds$. Its kernel is at most one, and $k+1$ nested integrals run over an ordered simplex of volume $a^{k+1}/(k+1)!$, which is the factorial below.

This is [[NavierStokes.VolterraAnalyticBounds.adjacent_derivative_letters_zero]]. Nonzero words are the [[NavierStokes.VolterraAnalyticBounds.GoodWord]] words with no two adjacent derivative letters, and such a word of length $k$ has at most $\lceil k/2\rceil$ derivative letters ([[NavierStokes.VolterraAnalyticBounds.losses_le_half]], where Lean's [[NavierStokes.VolterraAnalyticBounds.halfLength]] is $(k+1)/2$ in natural numbers). The resulting bound is (5.8),

$$
\|\mathcal K^kGf\|\le\frac{C^{k+1}a^{k+1}}{(k+1)!}\Bigl(\max\Bigl\{1,\frac{p_k}\Delta\Bigr\}\Bigr)^{p_k},\qquad p_k\le\lceil k/2\rceil,
$$

and $(k/2)^{k/2}/k!$ is summable for every $a$. In Lean the word bound is [[NavierStokes.VolterraAnalyticBounds.norm_word_le]] with the common majorant

```lean
-- from NavierStokes.Analysis.Volterra.AnalyticBounds
noncomputable def wordMajorant (a b : ℝ) (k : ℕ) : ℝ :=
  a ^ k * (b * (max 1 (halfLength k) : ℕ)) ^ halfLength k / (k.factorial : ℝ)
```

that is [[NavierStokes.VolterraAnalyticBounds.wordMajorant]], dominated by a half exponential ([[NavierStokes.VolterraAnalyticBounds.wordMajorant_le_exponential]]) and hence summable ([[NavierStokes.VolterraAnalyticBounds.summable_wordMajorant]]). The regular solution itself is [[NavierStokes.NilpotentVolterra.integralSolution_spec_open]], unique by [[NavierStokes.NilpotentVolterra.integral_solution_unique]], and [[NavierStokes.VolterraParity.sideSolution_spec]] shows that its lift is jointly continuous, holomorphic in the parameter, solves the integral equation and vanishes on the axis.

By Stirling, $(k/2)^{k/2}/k!$ is about $(e^2/(2k))^{k/2}$, which beats every geometric sequence: it is $8.6\times10^{-4}$ at $k=10$. So the series converges for every $a$, whatever the size of $C$. Without the nilpotency the loss $(k/\Delta)^k\approx k!\,(e/\Delta)^k$ would leave a geometric series in $Cae/\Delta$, convergent only for small $a$, and since $C$ grows with the order the interval would shrink with $n$. Smoothness in $X$ comes from parity: the first four coordinates are even in $\xi$ and the last two odd, and an even smooth function of $\xi$ is smooth in $\xi^2$.

:::

### Counting words

Take $k=10$. There are $2^{10}=1024$ words, but only those with no two adjacent derivative letters survive, and they are counted by Fibonacci numbers: $F_{12}=144$. Each has at most $\mathrm{halfLength}(10)=5$ derivative letters, so with $a=b=2$

$$
\mathrm{wordMajorant}(2,2,10)=\frac{2^{10}\,(2\cdot5)^5}{10!}=\frac{1024\cdot10^5}{3628800}=28.22.
$$

The count is Fibonacci because a good word starts either with the cheap letter and any good word of length $k-1$, or with a derivative letter, a cheap letter and any good word of length $k-2$. From $2$ words of length one and $3$ of length two this gives $2,3,5,8,\dots,144$.

Without the nilpotency a word with ten derivative letters would contribute about $2^{10}(2\cdot10)^{10}/10!\approx2.9\times10^9$, and the terms would stop decaying. [Figure 22.1](#/chapter/correcting-to-every-order/figure-ch22-picard) shows the count and the summed majorant. A larger $a$ moves the peak to longer words and raises it, but every curve turns over and falls ever more steeply, which is convergence for every $a$.

![Left: on a log scale, the count of all binary words growing like 2 to the k and the count of good words growing like the golden ratio to the k. Right: log base ten of the good-word count times the majorant, for three values of a, each rising to a peak and then falling steeply.](assets/ch22-picard.png "The Picard series of Lemma 5.1. Left: all $2^k$ words against the $F_{k+2}$ good words with no adjacent derivative letters. Right: $\log_{10}\bigl(F_{k+2}\cdot\mathrm{wordMajorant}(a,a,k)\bigr)$ for $a=1.5,2,3$. The terms peak at $k=11$, $29$ and $97$ and the sums are about $2.0\times10^3$, $1.2\times10^7$ and $1.3\times10^{22}$. Every $a$ gives a convergent series, as [[NavierStokes.VolterraAnalyticBounds.summable_wordMajorant]] states.")

## Canceling the total radial residual integrals

::: plain
Away from the axis each correction's stress is again found by integrating its residual outward. That stress is zero beyond the residual only if two total integrals vanish, and these totals depend on five quantities, the {{c22.moments}}. Bumps on a reserved interval, where the profile is an exact power law, make them vanish. I picture each correction as a rearrangement of momentum, and the five conditions say it leaves nothing net that could be felt far away.
:::

Outside the axis region each correction is built by integrating its residual radially, as in Section 4.1. The order $n$ residual has tangential components $R_{\theta,n}$, $R_{z,n}$, and the stress primitives are

$$
T_{\theta,n}(R)=-R^{-2}\int_0^RR'^2\,R_{\theta,n}(R')\,dR',\qquad T_{z,n}(R)=-R^{-1}\int_0^RR'\,R_{z,n}(R')\,dR'. \tag{5.9}
$$

The weights invert the cylindrical stress divergences: $(\partial_R+2/R)(R^{-2}F)=R^{-2}F'$ for the angular part, and likewise $R^{-1}$ and $R$ for $\partial_R+1/R$. Past the support of the residual the integrals are constant, so the stresses are $R^{-2}$ and $R^{-1}$ times the totals.

They vanish beyond the support of the residual only if the two totals vanish. The totals are linear in the five quantities

$$
m_1=\int RU_n,\quad m_2=\int R^2E_n,\quad m_3=\int\partial_R\Pi_n,\quad m_4=\int R^2\sum_{i+j=n}U_iE_j,\quad m_5=\int\Bigl(R\sum_{i+j=n}U_iU_j-\tfrac12R^2\partial_R\Pi_n\Bigr), \tag{5.10}
$$

the order $n$ analogues of the five moments (4.15).

**Lemma 5.2.** After a cutoff $\kappa$ that turns the correction off beyond $X_+$, adding two $U$ bumps and three $E$ bumps supported on the reserved interval $J_{\rm pos}$ makes all five totals vanish. The corrected profiles are supported in $[0,X_+]$, vanish on the mean patch, and the stress has the backward representation, so it vanishes for $X\ge X_+$.

The radii $X_a<X_-<X_+<X_b$ are the same at every order, which lets the induction continue, and after cutting the paper recomputes $V_n$, $F_n$, $\Pi_n$ from the axis, so only the moments need adjusting.

::: details Proof of Lemma 5.2 and the Lean declarations

The paper gives each moment a role. Since $dX=R\,dR$, $m_1$ is the exterior value of the streamfunction coefficient $F_n=\int_0^XU_n\,dx$, and since $\Pi_n$ vanishes on the axis, $m_3$ is its exterior value, so $m_1=m_3=0$ remove the exterior streamfunction and pressure. The conditions $m_1=m_2=0$ cancel the integrated time and viscosity terms, and $m_4=m_5=0$ the integrated momentum fluxes.

The bumps enter the moments through power weights. For $U$ bumps the exponents are $1$ and $1-2\lambda$. For $E$ bumps they are $2$, $-2-2\lambda$ and $-2\lambda$ (5.14). They are distinct, so the matrices of Lemma 4.7 are invertible and (5.16) has a solution. Only $m_4$ and $m_5$ are quadratic, and their quadratic parts involve lower orders, so at fixed $n$ the system is linear. The profile $E=c_{\rm patch}(1+\eta^2)^{-1}X^{-1/2-\lambda}$ on the reserved patches is what makes these exponents explicit.

In the $R$ coordinate the patch has $U_0=0$ and $E_0=e_*f(\eta)R^{-1-2\lambda}$. A $U$ bump enters $m_1$ with weight $R$ and $m_4$ through $R^2U_nE_0\propto R^{1-2\lambda}U_n$. An $E$ bump enters $m_2$ with $R^2$, $m_3$ through $\partial_R\Pi_n=2E_0E_n/R+\dots$ with $E_0/R\propto R^{-2-2\lambda}$, and $m_5$ through $E_0E_n$ against $dX=R\,dR$, with $E_0R\propto R^{-2\lambda}$. Since $U_0=0$ there, the system splits into a $2\times2$ block for the $U$ bumps and a $3\times3$ block for the $E$ bumps.

Lean splits the five totals linearly with [[NavierStokes.SlowStressSupport.moment_five]], proves the vanishing of the angular and axial totals as [[NavierStokes.SlowStressSupport.angular_integral_zero]] and [[NavierStokes.SlowStressSupport.axial_integral_zero]], and concludes that the stress vanishes beyond the support ([[NavierStokes.SlowStressSupport.stress_exterior]], [[NavierStokes.SlowStressSupport.support_eventually_zero]]). The first-order stress keeps the edge shape of Lemma 4.9 (5.22): [[NavierStokes.SlowFirstOrderEdge.profileStress_factorization]] writes it as $e^{-4/y^2}y^{-3}$ times a smooth factor, and [[NavierStokes.SlowFirstOrderEdge.physicalSource_scaled]] records the physical scaling $q^{-A-1+2h}$ of the source, one radial integration before the stress order $q^{-A-1/2+2h}$. The two differ by $q^{1/2}$, the radial length scale.

:::

## Coefficient induction

**Proposition 5.3.** There are profiles $(E_n,U_n,\Pi_n)$ for every $n\ge1$ such that the truncation $U^{[N]}=\sum_{n\le N}q^{\lambda_n}(\cdots)_n$ has slow residual

$$
|F_{\rm slow}(U^{[N]})|_m\le C_{N,m}\,q^{2h(N+1)-K_m}, \tag{5.25}
$$

with a fixed loss $K_m$ for $m$ derivatives (5.26), and with all stresses of order $\le N$ supported in the annulus and in the admissible directions of order zero.

The exponent $2h(N+1)$ says that the first terms left over are of order $N+1$. The paper's example is $N=1$: the product of two order-one velocities and axial viscosity applied to order one first appear at order two.

::: details The induction step

The induction is: take the source from orders below $n$, solve the axis system of Lemma 5.1 for $X\le X_a$, continue radially with the stress primitives, cancel the five totals by Lemma 5.2, and put what is left into the order $n$ stress. The derivative loss $K_m$ comes from the $q$-powers of Lemma 4.1: each physical derivative costs at most $q^{-1}$. The finite identities that close the induction are [[NavierStokes.ConstructedSlowBase.repaired_finiteIdentities]].

In the paper's (5.26) a transverse derivative costs $q^{-1/2}$, an axial one $q^{-D}$ and a time derivative $q^{-1}$. These powers depend only on the derivatives taken, never on $N$. Differentiating $q^{\lambda_n}$ produces powers of $n$, which go into $C_{N,m}$.

:::

For $h=1/200$ and $N=10$ the residual is $O(q^{0.11-K_m})$. Taking $N$ larger improves the exponent without bound, but the constants $C_{N,m}$ grow with $N$, so the series $\sum_nq^{\lambda_n}(\cdots)_n$ need not converge.

## Divergence-preserving summation

::: plain
To turn a possibly divergent series into one field, each term is multiplied by a {{c22.cutoff}} that switches it off unless $q$ is below a threshold, and the thresholds shrink so fast that the cut terms add up. This is a {{c22.borel}}, and to keep the field incompressible the paper cuts the {{c22.stream}} instead of the velocity.
:::

The goal is a single smooth field whose residual is below every power $q^{2hN}$, a Borel sum of the coefficient series. The standard device multiplies the $j$th term by a cutoff $\chi(a_jq)$ that turns it off for $q\ge1/a_j$ and chooses $a_j$ growing fast. Applied to the velocity components directly, this would destroy incompressibility, since $\nabla\chi(a_jq)$ does not vanish: $\nabla\cdot(\chi u)=\nabla\chi\cdot u$. So I cut the stream function instead.

The axisymmetric velocity is determined by the Stokes streamfunction and the swirl. At order $n$,

$$
\mathcal S_n=q^{1-A+\lambda_n}F_n,\qquad F_n=X\mathcal A_X(U_n),\qquad u_z=\partial_s\mathcal S,\qquad ru_r=-\partial_z\mathcal S. \tag{5.27}
$$

The power of $q$ matches (5.1). Since $q$ depends only on $(z,t)$ and $s=qX$, at fixed $z,t$ one has $\partial_s=q^{-1}\partial_X$, and $\partial_XF_n=U_n$ gives $\partial_s\mathcal S_n=q^{-A+\lambda_n}U_n$. The swirl is cut directly, which is harmless because $b(r,z,t)e_\theta$ is divergence free.

::: details Why the cut sum stays divergence free, and the Lean declarations

Any function of this form gives $\partial_s(ru_r)+\partial_zu_z=0$. Cutting $\mathcal S_n$ by $\chi(a_nq)$ keeps that form, so the summed field is exactly divergence free. Lean's summed velocity [[NavierStokes.SlowBorelBase.baseVelocity]] is built from [[NavierStokes.SlowBorelBase.streamFactor]] and the stream potential [[NavierStokes.SlowBorelBase.integratedStream]], and [[NavierStokes.SlowBorelBase.baseVelocity_divergence_zero]] proves it divergence free for every $t<1$.

The first identity is the divergence $r^{-1}\partial_r(ru_r)+\partial_zu_z$ rewritten with $\partial_s=r^{-1}\partial_r$. Substituting (5.27) gives $-\partial_s\partial_z\mathcal S+\partial_z\partial_s\mathcal S=0$. The paper's potential is $\mathbf A_n=(\mathcal S_n/r)e_\theta=\tfrac12q^{-A+\lambda_n}(F_n/X)(-x_2,x_1,0)$, smooth across the axis because $F_n/X=\mathcal A_X(U_n)$ is.

:::

**Lemma 5.4.** There are scales $a_j$ with $a_{j+1}\ge2a_j$ for which the cut sum of the stages (5.34) is locally finite, smooth and divergence free, and its tail after $J$ terms satisfies

$$
\bigl|U-U^{[J]}\bigr|_m\le2^{-J}q^{g_{J+1}/2-\ell'_m}\qquad\Bigl(0<q<\frac1{2a_J},\ J\ge\max(1,m)\Bigr), \tag{5.35}
$$

with $\ell'_m$ independent of $J$. Under the residual hypothesis (5.33), the residual $F(U)$ vanishes to infinite order as $q\downarrow0$ (5.36). A tail after finitely many terms is not flat in general, and only the residual is, under (5.33).

The scales spend half of each stage's decay. The factor $q^{g_j/2}$ is kept, and the other half, on the support $q\le1/a_j$, beats the constant and the logarithms of $f_j$ and produces the summable $2^{-j}$. Doubling the scales makes the supports shrink geometrically, so each point with $q>0$ sees finitely many stages.

::: details Proof of Lemma 5.4 and the Lean structure

The point of the proof is that derivatives of $\chi(a_jq)$ cost $a_j^m\le q^{-m}$ on its support $q\le1/a_j$, so the cutoff costs nothing beyond the $q^{-m}$ already allowed. The scales are chosen so that

$$
\hat C_{j,m}\,\Lambda_{\log}(q)^{\hat P_{j,m}}\,q^{g_j/2}\le2^{-j}\qquad\bigl(0<q\le a_j^{-1},\ 0\le m\le j\bigr), \tag{5.37}
$$

which is possible because a positive power of $q$ beats every fixed power of $\Lambda_{\log}(q)=1+|\log q|$ as $q\downarrow0$. Then derivatives through order $m\le j$ of the $j$th cut stage are at most $2^{-j}q^{g_j/2-\ell'_m}$. Lean encodes the choice as a structure,

```lean
-- from NavierStokes.Base.Slow.Base.Borel
structure AdmissibleScales (h : ℝ) (f : ℕ → Inner → V) (K : Set Inner)
    (a : ℕ → ℕ) : Prop where
  positive : ∀ j, 0 < a j
  doubling : ∀ j, 2 * a j ≤ a (j + 1)
  strictMono : StrictMono a
  ordinary : ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q : ℝ, 0 < q → q ≤ 1 →
    ∀ w ∈ K, ‖iteratedFDeriv ℝ m (slowStage a h f j) (q, w)‖ ≤
      (1 / 2 : ℝ) ^ j * q ^ (h * j - m)
```

which is [[NavierStokes.SlowBorelBase.AdmissibleScales]]. Every smooth family on a compact set has such scales ([[NavierStokes.SlowBorelBase.exists_admissibleScales]]), the stages and the sum are [[NavierStokes.SlowBorelBase.powerStage]], [[NavierStokes.SlowBorelBase.slowStage]] and [[NavierStokes.SlowBorelBase.slowSum]], and the tail bound after $J$ terms is [[NavierStokes.SlowBorelBase.blown_tail_bound]]. The cutoff is [[NavierStokes.SmoothCutoffs.cutoff]], rescaled as [[NavierStokes.SmoothCutoffs.scaledCutoff]], equal to one for $|x|\le1/2$ ([[NavierStokes.SmoothCutoffs.cutoff_one_of_abs_le]]) and zero for $x\ge1$ ([[NavierStokes.SmoothCutoffs.cutoff_zero_of_one_le]]).

For the tail, when $q<1/(2a_J)$ the first $J$ cutoffs are one, and for $J\ge\max(1,m)$ every later stage obeys the bound through order $m$, so $\sum_{j>J}2^{-j}q^{g_j/2-\ell'_m}\le2^{-J}q^{g_{J+1}/2-\ell'_m}$, since $g_j$ is nondecreasing and $q<1$.

:::

### A toy family of scales

::: plain
A scalar toy shows the mechanism: a power series whose coefficients grow so fast that it diverges for every positive $q$, while each cut term stays below a geometric bound that keeps half of the term's power of $q$. The geometric factor makes the cut sum converge, and the half power kept makes it agree near zero with every finite partial sum to that sum's order, which is all an asymptotic expansion needs.
:::

Let the $j$th term be $c_jq^j$ with $c_j=2^{j(j-1)}$, so $\sum c_jq^j$ diverges for every $q>0$: $c_jq^j=(2^{j-1}q)^j$, and the base eventually exceeds one.

Starting from $a_0=1$, the recipe $a_j=\max(2a_{j-1},2c_j^{1/j})=2^j$ would keep every cut stage below $2^{-j}$, but it spends all of each stage's decay. At $q=2^{-j-1}$ the cutoff of stage $j$ is still one and the stage alone is $2^{-2j}=4q^2$, and just inside the cutoff, at $q=\tfrac34\,2^{-j}$, the cutoff of the figure is $\tfrac12$ and the stage is $\tfrac89\bigl(\tfrac32\bigr)^jq^2$. So the cut sum is $q+o(q)$, but its difference from $q$ is not even $O(q^2)$.

So I keep half of the decay, as the scale choice (5.37) of Lemma 5.4 does, and ask for $c_jq^j\le2^{-j}q^{j/2}$ on the support $q\le1/a_j$. There $c_jq^j\le c_ja_j^{-j/2}q^{j/2}$, so this holds once $a_j\ge(2^jc_j)^{2/j}=4^j$, and the recipe $a_j=\max(2a_{j-1},(2^jc_j)^{2/j})$, again from $a_0=1$, gives $a_j=4^j$. On $q\le4^{-j}$

$$
c_jq^j=c_jq^{j/2}\,q^{j/2}\le2^{j(j-1)}2^{-j^2}q^{j/2}=2^{-j}q^{j/2}.
$$

For $q<1/(2a_J)$ the first $J$ stages are uncut, and the others add up to at most $\sum_{j>J}2^{-j}q^{j/2}\le2^{-J}q^{(J+1)/2}$. With $J=2N+1$ the cut sum differs from $\sum_{j\le N}c_jq^j$ by $O(q^{N+1})$ for every $N$, which is the asymptotic property.

At $q=3\times10^{-3}$ the cut stages with $4^jq\ge1$, that is $j\ge5$, are exactly zero, while the uncut value at $j=12$ is $2^{132}(3\times10^{-3})^{12}\approx2.9\times10^9$. The exponent $j$ here stands in for $\lambda_j$, which in the real construction is $2jh$ and much smaller. With this toy's coefficients and the exponent $2jh$, the same rule needs $a_j\ge2^{j/h}$, far faster than $4^j$ when $h$ is small. The paper's own scales come from (5.37) and its constants, but the logic is the same.

In Figure 22.2 the stages switch off in order, each at a quarter of the $q$ of the previous one, so the doubling $a_{j+1}\ge2a_j$ holds with room to spare. Every cut stage stays below its bound $2^{-j}q^{j/2}$, while the uncut terms climb to about $2.9\times10^9$ at $j=12$.

![Left: the cut stages against q on log scales, each a bump that is zero beyond one over a_j, with the stage number j printed above the point one over a_j. Right: bar chart at q equal 0.003 comparing cut and uncut stages for j from 1 to 12 with the bound 2 to the minus j times q to the j over 2, the cut values below the bound and zero from j equal 5, while the uncut values climb to about 2.9 times 10 to the 9.](assets/ch22-borel.png "The Borel cutoff on the toy family $c_jq^j$, $c_j=2^{j(j-1)}$, $a_j=4^j$. Left: the cut stages $\chi(a_jq)c_jq^j$ against $q$, each below $2^{-j}q^{j/2}$. Right: cut and uncut stages at $q=3\times10^{-3}$ against the bound $2^{-j}q^{j/2}$ there. The cut stages vanish for $j\ge5$.")

![Animation of the Borel cutoff as q decreases.](assets/ch22-borel.gif "Animation of Figure 22.2. As $q$ decreases more stages switch on, each staying below its bound $2^{-j}q^{j/2}$.")

### The streamfunction

[Figure 22.4](#/chapter/correcting-to-every-order/figure-ch22-streamlines) draws level sets of a leading-order streamfunction $\psi=q^{1-A}\eta K(X)$ with a model axial profile $U=k(X)\eta$ and $k=4(1-\sigma(\log(1+X)/3))$ in place of the constructed one. Level sets of $\psi$ are streamlines of the meridional flow, and the divergence of the plotted field, computed numerically, is $5\times10^{-7}$ relative to its gradient. With $h=1/200$ and $\tau=0.02$, the plane $z=0$ has $q=0.02$, while $z=0.3$ has $q=0.108$, so the cutoffs $\chi(a_jq)$ switch the higher terms on first in a thin region around the origin.

At $\tau=0.02$ the flow sits within a radius of about one around the origin. The axial velocity is positive above $z=0$ and negative below, so near the axis fluid is pushed away from the plane, and incompressibility makes the radial velocity near the plane point inward.

![Two panels of streamlines in the r z half plane. At tau equal 1 the streamlines are broad loops. At tau equal 0.02 they concentrate near the origin, with the colour showing the axial velocity normalized by tau to the A.](assets/ch22-streamlines.png "Streamlines of the model leading streamfunction $\psi=q^{1-A}\eta K(X)$ at $\tau=1$ and $\tau=0.02$, on $r\in[0,6]$, $z\in[-1.5,1.5]$, with $h=1/200$. Colour is $u_z\tau^A$. The axial profile is a model, not the profile of Theorem 4.6.")

## The realized base field

::: plain
Proposition 5.5 collects the corrected field as the {{c22.base}}. Far out and on one reserved patch it equals the leading profile, so what the later chapters use from Chapter 21 there is untouched.
:::

**Proposition 5.5.** For every $N$ and $m$ there is a smooth, axisymmetric, divergence-free field $u_B$ with pressure $p_B$ on $t<1$ such that:

1. $u_B-u^{(0)}$ is $O(q^{2h})$ after normalization by $q^{-A}$ (5.42).
2. The Navier–Stokes residual of $u_B$ equals $-\nabla\cdot$ of a stress which to leading order is $q^{-A-1/2}T_0$, in the admissible directions and supported in the annulus (5.43).
3. On the mean patch the field is exactly the patch profile (5.44).
4. The radial velocity is cut as in (5.45), and the remainder is below $2^{-n}q^{nh}$ (5.46).

In the paper, item 2 bounds $q^{A+1/2}T_{\rm phys}-T_0$ by $q^{2h}$ times the flat weight, which keeps the stress in the admissible cone, and in item 4 the $n$th coefficient keeps half of its decay $q^{2nh}$. The cut radial flux in (5.45) has an extra term with $\chi'$ from $-\partial_z$ hitting the cutoff. The axial velocity has none, because $\partial_s$ does not see a cutoff in $(z,t)$.

The proof splits the Borel sum at $J=\max\{2N+2,m+1\}$. The first $J$ terms are finite and carry the residual identities of Proposition 5.3, and the tail is controlled by Lemma 5.4.

For $N=10$ and $m=3$ the split is at $J=22$, and the finite part leaves a residual of order $q^{2h\cdot23}=q^{0.23}$ before derivative losses.

::: details The Lean declarations

In Lean the base field has pressure [[NavierStokes.AnnularSlowBase.pressure]] and stress force [[NavierStokes.AnnularSlowBase.stressForce]]. Its leading stress equals the stress of Theorem 4.6 ([[NavierStokes.AnnularSlowBase.leading_stress_eq]]) and is bounded below by a multiple of the weight [[NavierStokes.AnnularSlowBase.weight]] on the annulus ([[NavierStokes.AnnularSlowBase.leading_lowerBound]]). The scales are admissible ([[NavierStokes.AnnularSlowBase.scales_admissible]]) and satisfy the weighted stress bound ([[NavierStokes.AnnularSlowBase.weighted_bound]]). Off the axial plane $z=0$ the velocity extends smoothly across $t=1$ ([[NavierStokes.SlowBaseEndpoint.velocityNonzeroAxial]]).

The weight is the flat edge weight of the active annulus, so the lower bound says the leading stress never vanishes inside it. The endpoint statement assumes $z\ne0$, where $q$ stays positive at $t=1$ because only the origin reaches $q=0$.

:::
