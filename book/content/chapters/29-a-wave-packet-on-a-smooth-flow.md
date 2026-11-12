---
number: 29
slug: a-wave-packet-on-a-smooth-flow
title: A wave packet on a smooth flow
summary: Proposition 3.1 of the Euler paper, step by step. Given a smooth odd Euler flow and a prescribed transverse velocity, I build an exact Euler solution that differs from the parent by a localized high-frequency packet, with an explicit leading gradient and pressure Hessian, factorial bounds on the new particle map, and initial data of controlled support and size. The ingredients are order-two Gevrey bookkeeping, two linear inverses, an expansion of length k to the power one millionth, and a final correction on the product space R³ × T.
phases: [euler-packet]
---

::: plain

I start with a smooth Euler flow and the leading oscillation of the previous chapter, which solves Euler's equation only approximately. Corrections are added in powers of one over the {{c29.frequency}}, each found by solving one of two linear problems, until the leftover error is fantastically small. A last nonlinear correction removes it exactly. The result is an exact solution whose gradient and pressure Hessian differ from the parent's by explicit leading terms. The expansion has millions of terms, and the proof only works because each term costs the same fixed price.

:::

The result is Proposition 3.1 of OpenAI's Euler paper, the packet estimate. It starts from a smooth odd Euler velocity $u$ on $\mathbb R^3\times[0,S]$ with pressure $p$, a localization length $\ell$, a frequency $k$ and a prescribed primary velocity coefficient $v$. It produces another exact solution $u_{\rm new}$ that agrees with $u$ to leading order except for the oscillation (2.5) of [How Euler amplifies](#/chapter/how-euler-amplifies). It also supplies what the iteration feeds on: the leading gradient and pressure Hessian, a particle-map bound of the same shape as the one assumed for the parent, and small, localized initial data. [Amplification and transfer](#/chapter/amplification-and-transfer) constructs the $v$ it needs, and [Scales and iteration](#/chapter/scales-and-iteration) applies it at every stage. In Lean a full packet choice at every admissible frequency is [[Euler.ParentPacketFrames.exists_geometryJoinedChoice]].

## Norms, cutoffs, and factorial estimates

::: plain

Every function is measured by how fast its derivatives grow, against one fixed bound with a single growth constant $R$. Each loss from a derivative, a product or a linear inverse is recorded as a whole-number {{c29.shift}}. The shifts form a ledger: at the end they are added up and compared with a budget that grows linearly in the order, and $R$ never changes along the way.

:::

The expansion has $N_k=\lfloor k^\vartheta\rfloor$ terms, with $\vartheta=10^{-6}$, so every constant that grows with the expansion order must be tracked. I use the derivative norms $|f|_n$ and $|a|_{n,\infty}$ of (2.8), with $s=6$. For $R\ge1$ and an integer $d\ge0$, $f$ has *shift $d$ with profile $h(t)>0$* if

$$
\sum_{|I|=n}\sup_t h(t)^{-1}\|\partial^If(t)\|_{H^s}\le R^{n+d}\bigl((n+d)!\bigr)^2\qquad(n\ge0). \tag{3.1}
$$

The right side is the Lean function [[Euler.Gevrey.majorant]] $R\,d\,n=R^{n+d}((n+d)!)^2$.

The shape of (3.1) is chosen so that a derivative is exactly one shift: the bound for $\partial f$ at order $n$ is the majorant with $d$ replaced by $d+1$. The profile $h(t)$ carries the size of the function in time, for example the amplitude $\alpha$ times the growth weight $g(t)$, so the shift never has to record the amplitude.

### Products

If $f_i$ has shift $d_i$ and profile $h_i$ with the same $R$, the product $f_1f_2$ has shift $d_1+d_2$ and profile $h_1h_2$, up to a fixed constant. Leibniz's rule reduces this to a ratio of binomial weights whose sum over $l$ is at most $3$, which is [[Euler.Gevrey.sum_inv_choose_le_three]]. Multiplication by a coefficient $a$ with $\sum_{|I|=n}\sup_t\|\partial^Ia(t)\|_{W^{s,\infty}}\le P^cR_c^n(n!)^2$, $R_c=P^c$, costs one more shift once $R$ is a large enough fixed power of $P$.

::: details The binomial weights behind the product rule

$$
\frac{\binom nl((l+d_1)!)^2((n-l+d_2)!)^2}{((n+d_1+d_2)!)^2}=\frac{\binom nl}{\binom{n+d_1+d_2}{l+d_1}^2}\le\binom nl^{-1},\qquad\sum_{l=0}^n\binom nl^{-1}\le3. \tag{3.2}
$$

The left side is what Leibniz's rule produces: $\binom nl$ ways to send $l$ of the $n$ derivatives to $f_1$, times the two majorants, divided by the majorant of the product. The inequality uses $\binom{n+d_1+d_2}{l+d_1}\ge\binom nl$, and the powers of $R$ match because $(l+d_1)+(n-l+d_2)=n+d_1+d_2$.

For $n=4$ the reciprocal row sums to $1+\tfrac14+\tfrac16+\tfrac14+1=2.667$, and as $n\to\infty$ the sum tends to $2$. So a product costs a factor of at most $3$ times the Sobolev product constant, independent of $n$, and the shifts add.

:::

### Triangular estimates

::: plain

Solving a linear equation with variable coefficients gives a bound on each derivative in terms of the lower ones. This rule turns such a recursive bound into a closed one, at the cost of a single extra shift, provided the growth constant is chosen large once and for all.

:::

Suppose nonnegative sequences satisfy

$$
Z_n\le P^c\Bigl(F_n+\sum_{l=1}^n\binom nl R_c^l(l!)^2Z_{n-l}\Bigr). \tag{3.3}
$$

Here $Z_n$ is the size of $n$ derivatives of the solution, $F_n$ the size of $n$ derivatives of the force, and the sum collects the Leibniz terms where $l\ge1$ derivatives land on a coefficient with growth constant $R_c$. If $F_n\le R^{n+d-1}((n+d-1)!)^2$ for all $n$ then $Z_n\le R^{n+d}((n+d)!)^2$. In Lean this is [[Euler.Gevrey.triangular_inverse_majorant]], which states the choice explicitly: with the prefactor $A\ge1$, it suffices that $2A(R_c+1)\le R$. The estimate producing (3.3) is always at the fixed Sobolev index $s$, so the choice of $R$ never depends on the expansion length.

::: details The induction behind the triangular estimate

Dividing by $R^{n+d}((n+d)!)^2$, the data term is at most $P^c/R$ and the sum is at most $P^c\sum_{l\ge1}(R_c/R)^l$ times the largest earlier normalized bound. $R$ is chosen so that the two add to at most one. The geometric series is $R_c/(R-R_c)$, so both pieces are of size $P^c/R$ up to the fixed ratio $R_c/R$, and taking $R$ a large fixed multiple of $P^c(R_c+1)$ closes the induction. The extra shift is where the factor $1/R$ in the normalized data term comes from, and it is what gives room to absorb the prefactor $P^c$.

:::

### Cutoffs and the profile

::: plain

The packet is localized by smooth cutoff functions that vanish outside a ball. No such function can be analytic, so its derivatives cannot be bounded by $C^n n!$ for any fixed $C$. They can be kept below $C^n(n!)^2$, and that is why the whole chapter works with order-two bounds. The oscillation uses a profile whose slope has a tall spike and a bounded floor.

:::

I fix even smooth cutoffs $\chi_1,\chi_o$ on $\mathbb R^3_y$ with

$$
0\le\chi_1\le1,\quad\operatorname{supp}\chi_1\subset\{|y|<1/2\},\quad\chi_1(0)=1,\qquad\chi_o=1\text{ on }\{|y|\le1\},\quad\operatorname{supp}\chi_o\subset\{|y|\le2\},
$$

with derivative bounds $C^{n+1}(n!)^2$. The inner cutoff $\chi_1$ shapes the packet, and the outer $\chi_o$ is a plateau that later localizes the mean correction at time zero. They come from the extension by zero of $e^{-1/z}$, whose derivatives satisfy an order-two bound and no order-one bound ([Figure 29.1](#/chapter/a-wave-packet-on-a-smooth-flow/figure-ch29-factorial-bounds), left). The right panel is the splitting (3.40) used in the truncation step.

::: details Where the square comes from

Cauchy's estimate on the complex circle of radius $z/2$ gives $n!(2/z)^ne^{-c/z}\le C^{n+1}(n!)^2$, and integration, products and rescalings give the cutoffs. The factor $(2/z)^n$ blows up as $z\to0$, but the factor $e^{-c/z}$ kills it, and the supremum over $z$ of $z^{-n}e^{-c/z}$ is about $(n/c)^ne^{-n}$, which is of the size of $n!$ again. That second $n!$ is where the square comes from.

:::

![Left: log of the supremum of the n-th derivative of exp of minus one over z against n, compared with n factorial times 4 to the n and with n factorial squared times 2 to the n. Right: a heat map of log2 of a binomial coefficient over 2 to the n plus d, all nonpositive.](assets/ch29-factorial-bounds.png "Left: the n-th derivative of the cutoff building block exp(−1/z), computed as P_n(w)e^(−w) with w = 1/z. Its supremum outgrows n!Cⁿ for every fixed C (the dashed curve is C = 4) but stays below (n!)²2ⁿ, the order-two bound of Section 2.4. Right: log₂ of C(n + d, n)/2^(n+d) for 0 ≤ n, d ≤ 80. It is never positive, which is the splitting (3.40).")

::: details The Lean cutoffs

Lean builds $\chi_1$ as a tensor product of a normalized one-dimensional bump ([[Euler.SpatialCutoffs.normalizedBump]], [[Euler.SpatialCutoffs.innerCutoff]]), proves its support is in the open ball of radius $1/2$ ([[Euler.SpatialCutoffs.innerCutoff_support]]), and proves the Gevrey bound with radius $64$, $\|D^n\chi_1\|\le(9/g(0))^3\,64^n(n!)^2$ ([[Euler.SpatialCutoffs.innerCutoff_gevrey]]). The outer plateau is [[Euler.SpatialCutoffs.outerCutoff]], with [[Euler.SpatialCutoffs.outerCutoff_gevrey]].

:::

The profile needs, for small $\delta>0$,

$$
f_\delta'(0)=\delta^{-1},\qquad-C\le f_\delta'\le\delta^{-1},\qquad\|\partial_\theta^nf_\delta\|_{H^{s+2}(\mathbb T)}\le\delta^{-c}(C\delta^{-c})^n(n!)^2. \tag{3.4}
$$

The first condition is the spike, whose slope $\delta^{-1}$ becomes the size of the leading gradient in (3.13). The second says the slope is never very negative. The third is the order-two bound of the cutoffs, with polynomial losses in $\delta^{-1}$ that hypothesis (i) absorbs into powers of $P$.

::: details The Lean profile

Lean uses the closed form $\arctan(\sin\theta/(1+\delta-\cos\theta))$ from the previous chapter, with $f_\delta'\ge-1$ and $|f_\delta^{(n)}|\le100\delta^{-2}(40\delta^{-2})^n(n!)^2$ ([[Euler.PeriodicProfile.profile_gevrey]]), which is (3.4) with $c=2$ and $C=40$.

Near $\theta=0$ the argument of the arctangent is about $\theta/\delta$, so the slope at zero is $\delta^{-1}$, and the most negative slope is at $\theta=\pi$, where it equals $-1/(2+\delta)$. So the Lean floor $-1$ has room.

:::

## Coordinates and hypotheses

::: plain

The packet is described in coordinates that move with the parent's particles and are stretched by the localization length. The phase becomes an extra periodic variable, and only at the very end is it restricted to the graph where this variable equals the physical phase. Upstairs the coefficients have derivative bounds that do not depend on the frequency, which is the point of the {{c29.lift}}.

:::

I write the velocity increment as $\ell W(t,y,\theta)$ at $x=X(t,\ell y)$ and keep $\theta\in\mathbb T$ independent until the end. With

$$
\Xi(t,y)=\ell^{-1}X(t,\ell y),\quad F=\nabla_y\Xi,\quad M=(\nabla u)(t,X(t,\ell y)),\quad H=(\nabla^2p)(t,X(t,\ell y)), \tag{3.5}
$$

differentiating the particle equation and Euler's equation gives

$$
\det F=1,\qquad F(0)=I,\qquad F_t=MF,\qquad F_{tt}=-HF. \tag{3.6}
$$

So $M$ and $H$ are the parent's velocity gradient and pressure Hessian read along the paths, and they are the only parent quantities the packet sees.

::: details Why (3.6) holds

The rescaling in $\Xi$ does not change the gradient, $F(t,y)=(\nabla_aX)(t,\ell y)$. Incompressibility makes the particle map volume preserving, so $\det F=1$, and $X(0,a)=a$ gives $F(0)=I$. Differentiating $X_t=u(t,X)$ in the label gives $F_t=MF$. Differentiating $X_{tt}=-\nabla p(t,X)$, which is Euler's equation along a path, gives $F_{tt}=-HF$.

:::

Set $d_i=\sum_j(F^{-1})_{ji}\partial_{y_j}$. These are the commuting derivatives in the coordinates $\Xi$, and the Jacobian identity gives $d\cdot W=\operatorname{div}_y(F^{-1}W)$. Fix a unit vector $m_0$ and $k>0$ and put

$$
m=F^{-T}m_0,\qquad D_m=|m|^2,\qquad\tilde d=d+km\,\partial_\theta,\qquad\kappa=k^{-1}. \tag{3.7}
$$

The phase is $k\,m_0\cdot y$ in labels, so $m$ is the current wave covector per unit frequency and $D_m$ its squared length. The operator $\tilde d$ is the chain rule for a function of $y$ and of the phase.

The graph restriction of $a(t,y,\theta)$ is $a(t,y,km_0\cdot y)$. Its derivative in the normalized physical coordinate $\Xi$ is the graph restriction of $\tilde da$, and its physical derivative is the restriction of $\ell^{-1}\tilde da$. Adding $\ell W$ and $\ell^2q$ on this graph preserves Euler's equation whenever

$$
W_t+MW+W\cdot\tilde dW+\tilde dq=0,\qquad\tilde d\cdot W=0 \tag{3.8}
$$

on $\mathbb R^3\times\mathbb T$. The factor $\ell$ on the velocity and $\ell^2$ on the pressure makes (3.8) free of $\ell$: one physical derivative costs $\ell^{-1}$ and the velocity carries $\ell$. The term $MW$ is the stretching by the parent gradient. Transport by the parent is built into the time derivative, because $t$ is taken at fixed label.

[Figure 29.2](#/chapter/a-wave-packet-on-a-smooth-flow/figure-ch29-graph-restriction) shows why I lift: the lifted coefficient $\chi_1(y)f_\delta'(\theta)$ has derivative bounds independent of $k$, while its restriction to the line $\theta=ky$ oscillates faster as $k$ grows. Everything I estimate before the last step lives upstairs, where $k$ enters only through $\tilde d$.

![Left: a heat map of chi times f prime over y from minus one half to one half and theta over one period, with black diagonal lines of slope k. Right: the restriction to those lines, an oscillation of height four under a bump envelope.](assets/ch29-graph-restriction.png "The lifted coefficient χ₁(y)f′_δ(θ) on [−1/2, 1/2] × T, with the Lean profile at δ = 1/4, and the physical phase graph θ = ky mod 2π for one line of labels (left). The restriction χ₁(y)f′_δ(ky), the leading gradient profile of (3.13) (right).")

![Animation of the graph restriction as k grows.](assets/ch29-graph-restriction.gif "Animation of Figure 29.2. As k increases the graph lines steepen and the restriction oscillates faster, while the lifted function on the left does not change.")

### The primary coefficient

::: plain

The leading transverse velocity is chosen in two parts. Before the {{c29.activation}} it is the velocity of a displacement that starts at zero and makes an action stationary. After activation it follows the transport equation of the previous chapter, which keeps it perpendicular to the phase normal. The history part lets the packet start with a tiny initial velocity yet arrive at the activation time with a prescribed displacement.

:::

Fix $t_0\in[0,S)$, a constant $3\times2$ matrix $R_\perp$ whose columns are an orthonormal basis of $m_0^\perp$, and $\alpha>0$. If $t_0>0$, choose $\xi_T\in\mathbb R^2$ with $|\xi_T|\le P^{c_0}$ and, for each $y$, a path $\xi(t,y)$ with $\xi(0)=0$ and $\xi(t_0)=\xi_T$ making the action

$$
\int_0^{t_0}\bigl(|\eta_t|^2-H\eta\cdot\eta\bigr)\,dt,\qquad\eta=FR_\perp\xi,
$$

stationary under variations vanishing at both ends. Set $v=FR_\perp\xi_t$ on $[0,t_0]$. If $t_0=0$, prescribe $v(0)$ as a constant unit vector in $m_0^\perp$. In either case continue by

$$
v_t=-Mv+2m\frac{m\cdot Mv}{D_m}. \tag{3.9}
$$

The action is kinetic energy minus the work of the pressure Hessian, and its stationary paths solve the linearized Euler equation for a transverse displacement.

::: details Why v stays transverse

The displacement $\eta=FR_\perp\xi$ is transverse by construction: $m\cdot FR_\perp\xi=m_0\cdot R_\perp\xi=0$. After activation, using $m_t=-M^Tm$ from the previous chapter,

$$
\frac d{dt}(m\cdot v)=-M^Tm\cdot v-m\cdot Mv+2\,m\cdot Mv=0,
$$

so the added term along $m$ is exactly the pressure force that cancels the normal part of the stretching.

:::

The quadratic forms of $|Fz|^2$ and $|FR_\perp b|^2$ have matrices

$$
K=F^TF,\qquad G=K^{-1}=F^{-1}F^{-T},\qquad K_R=R_\perp^TKR_\perp. \tag{3.10}
$$

$K_R$ is $K$ restricted to the transverse plane, and the three matrices are the leading coefficients of both inverse problems.

### The three hypotheses

::: plain

The proposition needs three things from the parent. All its coefficients, and the inverses of its time and length scales, are bounded by powers of a single number {{c29.p}}. The {{c29.hessian}} is bounded above, so that the displacement action is coercive. And the transverse velocity grows at most like a given weight.

:::

*(i) Coefficient and scale bounds.* Every $A\in\{F,F^{-1},F_t,F_{tt},M,H\}$ satisfies $\sum_{|I|=n}\sup_{t\le S}\|\partial_y^IA(t)\|_{W^{s,\infty}}\le P^{c_0}(P^{c_0})^n(n!)^2$. The eigenvalues of $K,G,K_R$ and the scalar $D_m$ are at least $P^{-c_0}$, and their inverses satisfy bounds of the same form. The inverses of $S$ and, when positive, of $t_0$ are at most $P^{c_0}$, and so are $\ell^{-1}$ and $\delta^{-1}$. Every loss below is some power of $P$.

*(ii) Quadratic forms and coercivity.* For nonnegative $K_+,B_e,B_c$,

$$
H\le K_+I,\qquad\operatorname{sym}M(0)\ge-B_eI\text{ if }|\ell y|\ge r,\qquad\operatorname{sym}M(0)\ge-B_cI\text{ if }|\ell y|<r,
$$

with $0<r<1/4$. A scalar $L\ge0$ weights the displacement boundary term of (3.21) and compensates for the possibly very negative initial gradient in the core $|\ell y|<r$. With the dimensional constants $C_1,C_2$ of (3.23),

$$
\frac{K_+S^2}2+B_eS+C_2B_cr^3S\le\frac12,\qquad L\ge C_1B_c,\qquad0\le L\le P^{c_0}. \tag{3.11}
$$

Each term on the left of (3.11) is one way the action of (3.21) can fail to be positive: the pressure Hessian over the time interval, the initial gradient outside the core, and the initial gradient inside the core, where only the fraction $r^3$ of the mass can sit.

If $\operatorname{sym}M(0)\ge-B_eI$ everywhere, take $B_c=0$. In the iteration the core bound $B_c$ is huge. Lean's `core_bound` caps it by the base gradient constant times $x_0^{1000}$ plus a sum of initial increments, and the radius $r$ is correspondingly tiny.

*(iii) Transverse propagation and amplitude.* For $|y|\le1/2$ write transverse solutions of (3.9) as $A=FR_\perp a$ with $a\in\mathbb R^2$. For $t_0\le s'\le t\le S$, the map $a(s')\mapsto a(t)$ has norm at most $P^{c_0}g(t)/g(s')$, where $g>0$ and $g(t_0)=1$, and $\alpha,\sup_{[t_0,S]}\alpha g\le P^{c_0}$. The weight $g$ is the growth of the transverse solution. The next chapter constructs it ([[Euler.ContinuousTimeWeight.weight]]). Hypothesis (iii) replaces any Gronwall estimate. The weight $g$ is supposed to be enormous, and the proof pays only a polynomial factor on top of this true growth.

### The statement

**Proposition 3.1.** There is a finite exponent $Q=Q(c_0)$, uniform over smooth data satisfying (i) to (iii), such that for every $k\ge k_0(c_0)$ with

$$
P^Q\le k^{\vartheta/100},\qquad\vartheta=10^{-6}, \tag{3.12}
$$

there is a smooth odd exact Euler solution $u_{\rm new}$ on $[0,S]$ with pressure $p_{\rm new}$ satisfying the following.

1. At $x=X(t,\ell y)$ with $\theta=km_0\cdot y$, uniformly in space and on $[0,S]$,
$$
\nabla u_{\rm new}-\nabla u=\alpha\chi_1\,v\otimes m\,f_\delta'(\theta)+O(k^{-1/4}), \tag{3.13}
$$
$$
\nabla^2p_{\rm new}-\nabla^2p=-2\alpha\chi_1(m\cdot Mv)\frac{m\otimes m}{D_m}f_\delta'(\theta)+O(k^{-1/4}). \tag{3.14}
$$
2. If the parent particle map satisfies
$$
\sum_{|I|=n}\sup_{t\le S}\|\partial_a^I(X-\mathrm{id},X_t,X_{tt})\|_{H^s}\le K_h^{n+1}(n!)^2,\qquad1\le K_h\le P^{c_0}, \tag{3.15}
$$
then the new particle map satisfies
$$
\sum_{|I|=n}\sup_{t\le S}\|\partial_a^I(X_{\rm new}-\mathrm{id},X^{\rm new}_t,X^{\rm new}_{tt})\|_{H^s}\le(k^{C_*})^{n+1}(n!)^2,\qquad C_*=10(s+2). \tag{3.16}
$$
3. The initial increment splits as $u_{\rm high,0}+u_{\rm mean,0}$, supported in $\{|a|\le\ell/2\}$ and $\{|a|\le2\}$, and for each $m\ge0$
$$
\|u_{\rm high,0}\|_{H^m}\le\ell^{-m}\alpha k^mP^{cm},\qquad\|u_{\rm mean,0}\|_{H^m}\le\ell^{-m}k^{-2}P^{cm}. \tag{3.17}
$$
If $t_0=0$ and $L=0$ then $u_{\rm mean,0}=0$ and, with $\phi_\delta$ the mean-zero primitive of $f_\delta$,
$$
u_{\rm high,0}(a)=-\frac{\ell^2\alpha}{k^2}\operatorname{curl}_a\bigl[\chi_1(a/\ell)(m_0\times v(0))\,\phi_\delta(km_0\cdot a/\ell)\bigr]. \tag{3.18}
$$

The leading gradient in (3.13) is a rank-one matrix $v\otimes m$ of size $\alpha\chi_1\delta^{-1}$ at the phase $\theta=0$, the shear of the previous chapter, now exact up to $O(k^{-1/4})$. The pressure Hessian in (3.14) is also rank one, along $m\otimes m$, because a fast pressure can only push along the wave covector. With $s=6$ the exponent in (3.16) is $C_*=80$.

Condition (3.12) says that every polynomial cost of the packet is a tiny power of the frequency. This is affordable because the frequencies in Section 5 are towers, $\log k_j=x_{j-1}/j^2$ with $x_{j-1}$ astronomically large. In Lean the exponent is [[Euler.PacketSourceFrequency.theta]], the expansion length $\lfloor k^\vartheta\rfloor$ is [[Euler.PacketSourceFrequency.truncation]], and the absorbing power $k^{\vartheta/100}$ is [[Euler.PacketSourceFrequency.smallPower]].

In (3.17) the oscillatory bound carries $\alpha$, and the next chapter makes $\alpha\le P^ce^{-bx_{\rm prev}}$. The mean bound carries $k^{-2}$. Both are summable across stages. Claim 2 is what makes the next stage possible: (3.16) is the hypothesis (3.15) for the child with $K_h=k^{C_*}$, so the particle-map growth constant is a polynomial in the frequency, and (i) holds again with a larger $P$. The factor $k^m$ in the oscillatory bound is harmless because $\alpha$ is exponentially small compared with any fixed power of $k$ in the iteration.

## A linear inverse with compactly supported initial velocity

::: plain

The first linear problem produces the mean (angle-independent) part of each correction. It is a linearized Euler equation around the parent, and its solution must have compact support at time zero, because the initial data of the final solution is the sum of all the stage increments and each must sit in a known ball.

:::

Given an angle-independent force $f\in L^2((0,S);L^2(\mathbb R^3;\mathbb R^3))$, I look for $B$ and $\bar q$ with

$$
B_t+MB+d\bar q=f,\qquad d\cdot B=0,\qquad\operatorname{supp}B(0)\subset\{|\ell y|\le2\}. \tag{3.19}
$$

Only $B(0)$ has to be compactly supported. At positive times the mean velocity and pressure may be nonlocal, and they will be, since they solve an elliptic problem.

### The displacement form

::: plain

Writing the velocity as the time derivative of a displacement along particle paths makes the equation the Euler-Lagrange equation of an action. A boundary term at time zero, built from a nonnegative {{c29.boundaryop}} whose output lives in a fixed ball, forces the initial velocity to be supported there.

:::

Write $B$ through a displacement $\eta=Fz$ with $\operatorname{div}_yz=0$ and $z(S)=0$. Since $F_t=MF$,

$$
B=\eta_t-M\eta=Fz_t,\qquad d\cdot B=\operatorname{div}_yz_t=0.
$$

The first identity is the product rule, and the second is the Jacobian identity with $W=Fz_t$.

I will impose $z_t(0)=L\mathcal Az(0)$ with an operator $\mathcal A$ whose output has compact support. With the Newton operator $N=(-\Delta_y)^{-1}$ and $\chi(y)=\chi_o(\ell y)$,

$$
\mathcal A=\operatorname{curl}_y\chi N\chi\operatorname{curl}_y. \tag{3.20}
$$

The outer curl makes $\mathcal Av$ divergence free and the outer $\chi$ puts it in $\{|\ell y|\le2\}$. It is nonnegative, $\langle\mathcal Av,v\rangle=\|N^{1/2}\chi\operatorname{curl}_yv\|_2^2$. In Lean $\mathcal A$ is [[EulerMeanBoundary.boundaryOperator]], built as $T_\chi T_\chi^*$, and it is nonnegative ([[EulerMeanBoundary.boundaryOperator_positive]]) and commutes with reflection ([[EulerMeanBoundary.boundaryOperator_reflection]]), which keeps the mean correction odd. Since $B(0)=Fz_t(0)=z_t(0)$ by $F(0)=I$, the boundary condition makes the initial mean velocity equal to $L\mathcal Az(0)$, which lives where $\chi$ lives.

On $V=\{z\in H^1((0,S);L^2_\sigma):z(S)=0\}$ with $\|z\|_V=\|z_t\|_{L^2_tL^2_y}$, I look for $z$ with

$$
a(z,b)=\int_0^S\!\!\int\bigl((Fz)_t\cdot(Fb)_t-HFz\cdot Fb\bigr)+\langle M(0)z(0),b(0)\rangle+L\langle\mathcal Az(0),b(0)\rangle=-\int_0^S\langle f,Fb\rangle \tag{3.21}
$$

for all $b\in V$. The bulk integral is the same action as for the primary coefficient, now for divergence-free fields. The term with $M(0)$ appears because the velocity is $\eta_t-M\eta$ rather than $\eta_t$, and integrating by parts in time leaves it at the free end $t=0$.

### Boundedness of the boundary operator

The boundary operator is bounded on square-integrable fields, and so are its commutators with derivatives, with factorial bounds. This is what the higher derivative estimates need.

::: details Proof of the bound (3.22)

For a scalar multiplier $\psi$,

$$
\|\psi\operatorname{curl}z\|_{\dot H^{-1}}\le C(\|\psi\|_\infty+\|\nabla\psi\|_3)\|z\|_2, \tag{3.22}
$$

by pairing with $\varphi$, moving the curl ($\langle z,\psi\operatorname{curl}\varphi+\nabla\psi\times\varphi\rangle$), Hölder, and $\|\varphi\|_6\le C\|\nabla\varphi\|_2$. The second term pairs $\nabla\psi\in L^3$ with $\varphi\in L^6$ and $z\in L^2$, and $\tfrac13+\tfrac16+\tfrac12=1$, which is why the $L^3$ norm of $\nabla\psi$ appears. Pairing two such factors shows $\operatorname{curl}\psi_1N\psi_2\operatorname{curl}$ is bounded on $L^2$. Since $\|\partial^I\chi\|_\infty+\|\nabla\partial^I\chi\|_3\le C^{n+1}(n!)^2$ (the $L^3$ scaling $\ell^{-1}$ cancels one factor of $\ell$), the commutators $[\partial^I,\mathcal A]$ are sums of bounded operators with factorial bounds.

:::

### Controlling the core

::: plain

Near the centre the parent gradient at time zero can be very negative, which threatens coercivity. There the initial displacement is a harmonic function plus a piece that the boundary term controls. The fraction of the mass in the core is the volume ratio of the core to the ball where the harmonic part lives, the cube of the core radius.

:::

::: details Proof of the core estimate

I bound the $L^2$ mass of $z(0)$ on $\{|\ell y|<r\}$ by the boundary form. Put $Z=\|N^{1/2}\chi\operatorname{curl}z(0)\|_2$ and $w=N\operatorname{curl}(\chi\operatorname{curl}z(0))$. The multiplier of $N^{1/2}\operatorname{curl}$ has norm one, so $\|w\|_2\le Z$. Because $z(0)$ is divergence free and $\chi=1$ on $|y|\le\ell^{-1}$, the difference is harmonic there:

$$
-\Delta(z(0)-w)=0\quad\text{on }|y|<\ell^{-1}.
$$

The reason is the vector identity $\operatorname{curl}\operatorname{curl}=-\Delta+\nabla\operatorname{div}$: for a divergence-free field, $-\Delta z(0)=\operatorname{curl}\operatorname{curl}z(0)$, and where $\chi=1$ this equals $\operatorname{curl}(\chi\operatorname{curl}z(0))=-\Delta w$. The interior estimate on the concentric ball of half the radius gives $\sup|z(0)-w|^2\le C\ell^3\|z(0)-w\|^2_{L^2(|y|<\ell^{-1})}$. Integrating over $\{|y|<r/\ell\}$, of volume $Cr^3\ell^{-3}$, the $\ell$'s cancel. Splitting $z(0)=(z(0)-w)+w$ and using $\|w\|_2\le Z$ for the second piece gives the estimate below.

:::

The outcome is the core estimate

$$
\|z(0)\|^2_{L^2(|\ell y|<r)}\le C_1Z^2+C_2r^3\|z(0)\|_2^2. \tag{3.23}
$$

In Lean this is [[EulerMeanHarmonic.mean_boundary_lower_bound]], with hypotheses $C_1B_c\le L$ and $r\le1/4$, exactly as in (3.11).

### Coercivity

With the pressure bound, the core estimate and the budget (3.11), the action controls half the kinetic energy of the displacement. The Lax-Milgram theorem then gives a unique solution.

::: details Proof of coercivity

Let $E=\int_0^S\|(Fz)_t\|_2^2$. From $z(S)=0$, $Fz(t)=-\int_t^S(Fz)_\tau$, so Cauchy-Schwarz and $F(0)=I$ give $\int_0^S\|Fz\|^2\le\frac{S^2}2E$ and $\|z(0)\|_2^2\le SE$. With $H\le K_+I$, the core bound, and (3.23),

$$
a(z,z)\ge\Bigl(1-\frac{K_+S^2}2-B_eS-C_2B_cr^3S\Bigr)E+(L-C_1B_c)Z^2\ge\frac12E
$$

by (3.11). Term by term: the pressure part of the bulk integral is at least $-K_+\int\|Fz\|^2\ge-\frac{K_+S^2}2E$. The boundary term with $M(0)$ is at least $-B_e\|z(0)\|^2$ outside the core and $-B_c$ times the core mass inside, which (3.23) turns into $-C_1B_cZ^2-C_2B_cr^3\|z(0)\|^2$, and $\|z(0)\|^2\le SE$ converts both $\|z(0)\|^2$ terms into multiples of $E$. The $L$ term contributes $+LZ^2$. Since $z_t=F^{-1}(Fz)_t-F^{-1}F_tz$, I get $\|z_t\|^2\le P^cE$, and Lax-Milgram gives a unique solution whether or not $M(0)$ is symmetric.

:::

In Lean the coercivity is [[Euler.MeanVariationalOperator.meanOperator_coercive]] (with constant $1/2$), the solver is [[Euler.MeanVariationalOperator.meanSolver]], and [[Euler.MeanSourceInverse.sourceMeanSolver]] specializes it to the packet coefficients under the hypothesis `K*(T^2/2) + Be*T + boundaryLocalizationC2*Bc*r^3*T ≤ 1/2`, which is (3.11) verbatim.

### Recovering the equation and the support

From the weak solution the argument recovers the linearized equation, a pressure, and the boundary condition at time zero.

::: details Derivation of (3.24) to (3.26)

Testing with compactly supported $b$ gives $\bigl(P_\sigma F^TFz_t\bigr)_t=P_\sigma F^Tf+\bigl[(F^TF)_t-2F^TF_t\bigr]z_t$. The terms in $z$ cancel because $F_{tt}=-HF$. The operator $T(t)=P_\sigma F^TF$ is positive on $L^2_\sigma$ with inverse norm $P^c$ and $C^1$ inverse, so $z_t\in H^1((0,S);L^2_\sigma)$ and

$$
P_\sigma(F^TFz_{tt})=P_\sigma(F^Tf-2F^TF_tz_t). \tag{3.24}
$$

Integration by parts in (3.21) leaves $\langle-z_t(0)+L\mathcal Az(0),b(0)\rangle=0$ for all $b(0)\in L^2_\sigma$, since the two $M(0)z(0)$ terms cancel by $F(0)=I$, $F_t(0)=M(0)$. Hence

$$
z_t(0)=L\mathcal Az(0). \tag{3.25}
$$

Both sides are divergence free, so testing against all divergence-free $b(0)$ is enough to identify them. Setting

$$
B=Fz_t,\qquad d\bar q=f-B_t-MB, \tag{3.26}
$$

(3.24) says $F^T(f-B_t-MB)$ is a gradient $\nabla_y\bar q\in L^2$, so (3.19) holds, and $B(0)=L\mathcal Az(0)$ is supported in $\{|\ell y|\le2\}$. The factor $F^T$ is the change from the moving derivative $d$ to the label gradient, since $d=F^{-T}\nabla_y$.

:::

## The transverse inverse and its derivative bounds

::: plain

The second linear problem produces the oscillating part of each correction. It has no derivatives in space or phase, so it is an ordinary differential equation along each particle path, a boundary value problem before activation and a forward problem after it. The {{c29.transinv}} is therefore local: the solution stays inside the support of the forcing and keeps zero phase average.

:::

For a force $f(t,y,\theta)$ with zero angle mean I look for

$$
A_t+MA+m\,\partial_\theta\pi=f,\qquad m\cdot A=0.
$$

The pressure term $m\,\partial_\theta\pi$ is the leading part of $\tilde d$ applied to a pressure one order higher in $\kappa$, which is why it has a phase derivative and no label derivative.

::: details The history problem and its coercivity

On the history interval ($t_0>0$) I work at each fixed $(y,\theta)$ with $\xi\in H^1_0((0,t_0);\mathbb R^2)$, $\eta=FR_\perp\xi$, and require

$$
\int_0^{t_0}(\eta_t\cdot\zeta_t-H\eta\cdot\zeta)\,dt=-\int_0^{t_0}f\cdot\zeta\,dt,\qquad\zeta=FR_\perp b,\quad b(0)=b(t_0)=0. \tag{3.27}
$$

Since $\eta(t_0)=0$, the one-dimensional Poincaré inequality gives

$$
\int_0^{t_0}(|\eta_t|^2-H\eta\cdot\eta)\ge\Bigl(1-\frac{K_+t_0^2}2\Bigr)\int_0^{t_0}|\eta_t|^2\ge\frac12\int_0^{t_0}|\eta_t|^2,
$$

which is coercivity, since $t_0<S$ and (3.11) gives $K_+S^2/2\le1/2$. The paper points to a precedent: Brenier's short-time action-minimization criterion for Euler flows also uses an upper bound on the pressure Hessian [@brenier2008]. Integrating by parts with $F_{tt}=-HF$,

$$
K_R\xi_{tt}=R_\perp^TF^T(f-2F_tR_\perp\xi_t),\qquad A=FR_\perp\xi_t. \tag{3.28}
$$

Uniqueness gives $\xi=0$ wherever $f=0$, and averaging in $\theta$ gives $\langle\xi\rangle_\theta=0$ when $\langle f\rangle_\theta=0$, because the coefficients do not depend on $\theta$.

:::

### The pressure is the normal component of the residual

::: plain

The part of the error along the phase normal is exactly what a fast-oscillating pressure can absorb, so the pressure coefficient is read off from it by integrating in the phase. That needs zero phase average, which is why the mean part of every forcing is handed to the other inverse.

:::

Equation (3.28) says $(FR_\perp)^T(f-A_t-MA)=0$. The columns of $FR_\perp$ span $m^\perp$ (because $m\cdot FR_\perp=m_0\cdot R_\perp=0$), so the residual is parallel to $m$. Differentiating $m\cdot A=0$ with $m_t=-M^Tm$ gives $m\cdot A_t=m\cdot MA$, and the coefficient of $m$ in the residual is $(m\cdot f-2m\cdot MA)/D_m$. Therefore

$$
A_t+MA+m\,\partial_\theta\pi=f,\qquad\pi=\partial_\theta^{-1}\Bigl(\frac{m\cdot f-2m\cdot MA}{D_m}\Bigr), \tag{3.29}
$$

where $\partial_\theta^{-1}$ divides the $j$th Fourier coefficient by $ij$ and kills $j=0$. In Lean the fixed-endpoint solver on the cylinder is [[Euler.CylinderDirichlet.Coefficients.coordinateSolver]], and the statement that the residual is almost everywhere $m$ times the scalar source of (3.29) is [[Euler.CylinderDirichlet.Coefficients.physical_balance_ae]]. The primitive $\partial_\theta^{-1}$ with its mean removed is [[Euler.AngleMeanZeroPrimitive.primitive]].

For $t\ge t_0$ I write $A=FR_\perp a$ and solve the first-order equation

$$
K_Ra_t+2R_\perp^TF^TF_tR_\perp a=R_\perp^TF^Tf, \tag{3.30}
$$

with $a(t_0)=\xi_t(t_0)$ when $t_0>0$ and $a(0)=0$ when $t_0=0$. Equation (3.30) is the projection of the transverse equation onto the plane spanned by the columns of $FR_\perp$. With zero force it is (3.9) written in the coordinates $a$, so hypothesis (iii) enters here: the propagator of (3.30) grows at most like $P^{c_0}g(t)/g(s')$.

### Lemma 3.2

::: plain

Lemma 3.2 packages both inverses in the shift language: a force with a certain shift gives a solution with ten more shifts, with the same growth constant for every order of the expansion. That uniformity is what lets the expansion run to an enormous number of terms.

:::

**Lemma 3.2.** Under (i) to (iii) there is $R=P^c$ such that for every $d\ge10$ and $h_0>0$:

(a) An angle-independent force of shift $d-10$ with constant profile $h_0$ gives, through (3.21), fields $B,B_t,d\bar q$ of shift $d$ with the same profile, satisfying (3.19), with $B(0)=L\mathcal Az(0)$.

(b) A force with zero angle mean, supported in $|y|\le1/2$, of shift $d-10$ with profile $h=h_0$ on $[0,t_0]$ and $h=h_0g$ on $[t_0,S]$, gives $A,A_t,\pi,Q_A,C_A,C_{A,t},d\pi$ of shift $d$ with profile $h$, where $Q_A=-\partial_\theta^{-1}(m\times A/D_m)$ and $C_A=d\times Q_A$. The solution is transverse, keeps zero angle mean, and keeps every closed spatial set containing the support of the force.

In (b) the profile switches from $h_0$ to $h_0g$ at the activation time: before activation the solution is no larger than the force, and after it the solution may grow by the transverse weight.

::: details Proof of Lemma 3.2

The proof has three layers. At the fixed Sobolev order $s$, coercivity gives $\|z_t\|_{L^2_tL^2}\le P^c(\|g_1\|+\|g_0\|+\|g_b\|)$ for general weak data, and difference quotients raise this to $H^s$ one order at a time, with every coefficient difference moved to the right side. For higher derivative words, each commutator places a nonempty set of derivatives on a coefficient, which is (3.3), and [[Euler.Gevrey.triangular_inverse_majorant]] closes it. In time, the trace inequality

$$
\sup_t\|w(t)\|\le C\bigl(S^{-1/2}\|w\|_{L^2_t}+S^{1/2}\|w_t\|_{L^2_t}\bigr) \tag{3.31}
$$

turns $L^2_t$ bounds into suprema. Since $S^{-1}\le P^{c_0}$, the constant is a power of $P$. For the forward transverse equation, Duhamel with the propagator bound gives $\sup_t\|a(t)\|/g(t)\le P^c(\|a(t_0)\|+\int\|f\|/g)$, and differentiated equations have the same propagator with lower derivatives in the forcing. The shift accounting for the mean inverse is

$$
\begin{array}{c|ccccc}
\text{quantity}&z_t\in L^2_t&z_{tt}\in L^2_t&z_t\in L^\infty_t&z_{tt}\in L^\infty_t&B,B_t,d\bar q\\\hline
\text{shift}&d-9&d-8&d-7&d-6&\le d-4
\end{array} \tag{3.32}
$$

The triangular estimate turns the force at $d-10$ into $z_t$ at $d-9$, the equation (3.24) gives $z_{tt}$ one shift later, the trace inequality (3.31) moves to suprema in time, and multiplying by $F$, differentiating, and forming $d\bar q$ from (3.26) cost the rest. And for the transverse one: $a(t_0)$ at $d-7$, the forward inverse at $d-6$, $A$ at $d-5$, $A_t$ at $d-4$, $\pi,Q_A$ at $d-4$, $Q_{A,t}$ at $d-3$, $C_A,d\pi$ at $d-2$, $C_{A,t}$ at $d-1$. Ten shifts cover everything. In Lean the mean bound is [[Euler.MeanFixedSobolevGevrey.solution_translation_block_gevrey]], which estimates the spatial translation orbit of the mean solution with grade-independent constants, and the transverse forward bound is [[Euler.FixedEvolutionSobolev.velocityPath_block_gevrey]]. The two parts of the lemma are [[Euler.MeanPacketProvider.Budget.grade_profile_bounds]] and [[Euler.TransversePacketJoin.Budget.corrector_time_bound]].

In these Lean bounds the pressure Hessian is not a coefficient of the two variational problems. One integration by parts, [[Euler.TimeH1JacobiForm.productDerivative_inner_jacobi]], writes the form $\int(\eta_t\cdot\zeta_t-H\eta\cdot\zeta)\,dt$ of (3.21) and (3.27), for a frame with $F_{tt}=-HF$, through $F$ and $F_t$ alone, with one boundary term at $t=0$. In the transverse problem that term vanishes, because the displacement is zero at both ends ([[Euler.TransverseFixedSpaceInverse.fixedFrameOperator_eq_momentum]]). In the mean problem it cancels the $M(0)$ term of (3.21), the cancellation behind (3.25) ([[Euler.MeanFixedSpaceInverse.fixedMeanOperator_eq_momentum]], and [[Euler.MeanPacketProvider.Data.sourceForm_eq_momentum]] for the data of the construction). So the derivative bounds of both inverses assume the Jacobi equation $F_{tt}=-HF$ and no bound on $H$, $F_{tt}$ or $M(0)$. The upper bound on $H$ from (3.11) is still what makes the forms coercive. The original Lean proof estimated the forms with $H$ as a coefficient, under a bound on $H$ and without the Jacobi equation. It is kept in the library `EulerOriginal`, with the two parts of the lemma as `Euler.Original.mean_grade_profile_bounds` in `Euler/Original/Mean.lean` and `Euler.Original.transverse_corrector_time_bound` in `Euler/Original/Transverse.lean`.

A terminal displacement $\xi(t_0)=\xi_T$ is handled by writing $\xi=\xi_0+t\xi_T/t_0$ with $\xi_0$ vanishing at both ends, which moves $\xi_T$ into the force. With $f=0$ this recovers the primary coefficient $v$ on the history interval.

:::

## Cancelling the coefficients of the oscillatory expansion

::: plain

The approximate solution is a sum of {{c29.nk}} terms, one per power of one over the frequency, with $N_k$ a tiny power of the frequency. The reason for so many terms is that each one improves the error by one power of the frequency, and the goal is an error smaller than any power, small enough to be removed by a crude final correction.

:::

Let $N_k=\lfloor k^\vartheta\rfloor$. For $1\le p\le N_k$ I look for zero-mean transverse $A_p$ and angle-independent $B_p$ with $m\cdot A_p=0$, $d\cdot B_p=0$, and define

$$
Q_p=-\partial_\theta^{-1}\frac{m\times A_p}{D_m},\qquad C_p=d\times Q_p,\qquad V_p=A_p+B_p+C_{p-1},\quad C_0=0. \tag{3.33}
$$

The curl remainder makes the expansion exactly incompressible. Since $m\times\partial_\theta Q_p=A_p$ (because $m\cdot A_p=0$), $\kappa^pA_p+\kappa^{p+1}C_p=\kappa^{p+1}\tilde d\times Q_p$, a $\tilde d$-curl. A $\tilde d$-curl has zero $\tilde d$-divergence, because $\tilde d$ has commuting components.

::: details The two curl identities

For the first, $\partial_\theta Q_p=-m\times A_p/D_m$, and $m\times(m\times A_p)=m(m\cdot A_p)-D_mA_p=-D_mA_p$. The second is the definition of $\tilde d$: $\tilde d\times Q_p=d\times Q_p+k\,m\times\partial_\theta Q_p=C_p+kA_p$, and multiplying by $\kappa^{p+1}$ gives the left side.

:::

The approximation is

$$
W^a=\sum_{p=1}^{N_k}\bigl(\kappa^p(A_p+B_p)+\kappa^{p+1}C_p\bigr),\qquad q^a=\sum_{p=1}^{N_k}\bigl(\kappa^p\bar q_p+\kappa^{p+1}\pi_p\bigr), \tag{3.34}
$$

and $\tilde d\cdot W^a=0$ identically. The mean parts need no curl correction because $d\cdot B_p=0$ and they do not depend on $\theta$. The sequence starts with $B_1=0$, $\bar q_1=0$, $A_1=\alpha\chi_1vf_\delta$ and $\pi_1=-2\partial_\theta^{-1}((m\cdot MA_1)/D_m)$. When $t_0>0$ the history displacement is multiplied by $\alpha\chi_1f_\delta$, a time-independent factor that commutes with (3.28).

### Extracting the order-$p$ equation

::: plain

Putting the expansion into Euler's equation and collecting each power of one over the frequency gives an equation for the new coefficients whose forcing depends only on earlier ones, with a single exception. That exception has zero phase average, so the mean part is solved first and the oscillating part second.

:::

::: details Derivation of the forcing at order p

Set $V_{N_k+1}=C_{N_k}$ and $V_p=0$ outside $1\le p\le N_k+1$. The quadratic term $W\cdot\tilde dW$ contributes $\sum_{i+j=p}V_i\cdot dV_j$ from label derivatives and $\sum_{i+j=p+1}(V_i\cdot m)\partial_\theta V_j$ from phase derivatives, since $km\partial_\theta$ lowers the power of $\kappa$ by one. So for $2\le p\le N_k$ the forcing for $A_p+B_p$ is

$$
f_p=-C_{p-1,t}-MC_{p-1}-d\pi_{p-1}-\sum_{i+j=p}V_i\cdot dV_j-\sum_{i+j=p+1}(V_i\cdot m)\partial_\theta V_j. \tag{3.35}
$$

The first three terms are the linear part of (3.8) applied to the known pieces $C_{p-1}$ and $\pi_{p-1}$ of order $\kappa^p$. No phase term of order zero exists, and the order-one term vanishes because $V_1=A_1\perp m$. In the phase sum, order $p$ unknowns appear only at $(i,j)=(1,p)$, which vanishes, and $(p,1)$, where $V_p\cdot m=B_p\cdot m+C_{p-1}\cdot m$. So the only unknown term is $-(B_p\cdot m)\partial_\theta A_1$:

$$
f_p=f_p^{\rm known}-(B_p\cdot m)\partial_\theta A_1,\qquad\bar f_p=\langle f_p^{\rm known}\rangle_\theta. \tag{3.36}
$$

:::

The unknown term has zero angle mean, because $\partial_\theta A_1$ does and $B_p\cdot m$ does not depend on $\theta$. So I can solve the mean first:

$$
B_{p,t}+MB_p+d\bar q_p=\bar f_p,\qquad d\cdot B_p=0, \tag{3.37}
$$

by (3.21), and then, with $B_p$ known,

$$
A_{p,t}+MA_p+m\partial_\theta\pi_p=f_p^{\rm known}-\bar f_p-(B_p\cdot m)\partial_\theta A_1,\qquad m\cdot A_p=0, \tag{3.38}
$$

with zero displacement at $0$ and $t_0$ (or $A_p(0)=0$ if $t_0=0$) and forward continuation by (3.30). In Lean the recursion is [[Euler.PacketProfileRecursion.profiles]], built by strong recursion from [[Euler.PacketProfileRecursion.step]], which solves the mean first and then the high part. The grade-$p$ mean is the mean solve of the forcing ([[Euler.PacketProfileRecursion.profiles_mean]]) and the grade-$p$ corrector is the curl corrector of the high part ([[Euler.PacketProfileRecursion.profiles_corrector]]).

Three structural facts follow by induction. All oscillatory coefficients are supported in $|y|\le1/2$, because every term of the transverse forcing contains an oscillatory factor. The history and forward pieces match smoothly at $t_0$. Oddness of $u$ makes $F,M,H$ even in $y$, and since $d$ and $\partial_\theta$ both reverse parity under $(y,\theta)\mapsto(-y,-\theta)$, uniqueness of the inverses makes $A_p,B_p,C_p$ odd and $Q_p,\pi_p,\bar q_p$ even.

### Shifts grow linearly in the order

::: plain

The coefficient of order $p$ loses about a hundred shifts per order. Linear growth of the shift is what the truncation step can afford: it turns into a factorial of the order, which a tiny power of the frequency absorbs.

:::

The coefficient bounds are proved with

$$
a_p=100p-80,\qquad b_p=100p-140,\qquad\gamma(t)=\begin{cases}\alpha,&t\le t_0,\\\alpha g(t),&t\ge t_0,\end{cases}\qquad H_0=\max(1,\alpha,\sup\alpha g). \tag{3.39}
$$

The oscillatory fields $A_p,A_{p,t},\pi_p,Q_p,C_p,C_{p,t},d\pi_p$ have shift $a_p$ and profile $\gamma H_0^{2p-2}$. The mean fields $B_p,B_{p,t},d\bar q_p$ have shift $b_p$ and profile $H_0^{2p-2}$. To apply Lemma 3.2 the mean force needs shift $b_p-10=100p-150$ and the oscillatory force $a_p-10=100p-90$. The mean fields lag the oscillatory ones by $60$ shifts at every order. The reason is that a mean force at order $p$ comes from products of two oscillatory coefficients whose orders add to $p$: their shifts add to $a_i+a_j=100p-160$, and with the two shifts for $d$ and $F^{-1}$ that is $100p-158$, which fits under $b_p-10=100p-150$. The paper's table shows each forcing term fits:

::: details The shift table and the check at p = 2

| forcing term at order $p$ | shift bound | part |
|---|---|---|
| $V_i\cdot dV_j$, $i+j=p$ | $100p-158$ | mean or oscillatory |
| $(B_i\cdot m)\partial_\theta A_j$, $i+j=p+1$ | $100p-118$ | oscillatory |
| $(B_i\cdot m)\partial_\theta C_{j-1}$, $i+j=p+1$ | $\le100p-118$ | oscillatory |
| $(C_{i-1}\cdot m)\partial_\theta(A_j+C_{j-1})$ | $\le100p-158$ | mean or oscillatory |
| $C_{p-1,t}$, $MC_{p-1}$, $d\pi_{p-1}$ | $\le100p-178$ | oscillatory |

At $p=2$: $a_2=120$ and $b_2=60$, so the mean force needs shift $50$ and the oscillatory force $110$. The worst mean term has $a_1+a_1+2=42\le50$, and the worst oscillatory term $b_1+a_2+2$ does not occur since $B_1=0$, while $(B_2\cdot m)\partial_\theta A_1$ has $b_2+a_1+2=82\le110$. The margins $8$ and $28$ are the same at every order, since both sides grow by $100$ per order, so the check at one order is the check at every order. The profiles also fit, since replacing $B_i$ by $C_{i-1}$ trades one $H_0^2$ for a $\gamma\le H_0$. There are $O(p)$ products, and raising the shift from $d_{\rm target}-1$ to $d_{\rm target}$ gains $R(n+d_{\rm target})^2\ge R(25p)^2$, which pays for them with $R=P^c$ independent of $p$.

:::

### Truncation

::: plain

After all orders up to $N_k$ are cancelled, the leftover error has only high powers of one over the frequency. Losses that grow with the expansion length cost at most a hundredth of a power of the frequency, so the {{c29.residual}} is smaller than any power of the frequency by a wide margin.

:::

::: details Separating derivative order from expansion order

After orders $1,\dots,N_k$ cancel, the residual of (3.8) contains orders $N_k+1$ to $2N_k+2$, with shifts at most $110(p+1)$. The elementary inequality

$$
(n+d)!\le2^{n+d}n!\,d! \tag{3.40}
$$

separates derivative order from expansion order: $R^{n+d}((n+d)!)^2\le(4R)^n(n!)^2\cdot(4R)^d(d!)^2$. It is the binomial bound $\binom{n+d}n\le2^{n+d}$, the right panel of Figure 29.1. With $d\le110(p+1)$ and $p\le2N_k+2$, $(d!)^2\le(CN_k)^{220(p+1)}$, and summing $CN_k$ products per order gives the bound $(P^c)^n(n!)^2[P^c(CN_k)^{300}]^{p+1}$ for each coefficient. Since $N_k\le k^\vartheta$ and $300\vartheta<0.01$, enlarging $Q$ gives

$$
P^c(CN_k)^{300}\le k^{0.01}. \tag{3.41}
$$

Here $300\vartheta=3\times10^{-4}$, so $(CN_k)^{300}\le C^{300}k^{3\times10^{-4}}$, and the remaining $k^{0.0097}$ absorbs $P^cC^{300}$ by (3.12).

:::

The first two velocity coefficients have fixed shifts ($a_1=20$, $a_2=120$, $b_2=60$) and are estimated separately. Define the lifted velocity and transport coefficient

$$
z^a=\kappa^{-1}F^{-1}W^a,\qquad b^a=(\kappa z^a,m_0\cdot z^a), \tag{3.42}
$$

and the weighted norm

$$
\|f\|_\rho=\sum_{n\ge0}\frac{\rho^n|f|_n}{(n!)^2} \tag{3.43}
$$

with $\rho=P^{-c}$. The norm (3.43) is finite exactly for functions of order-two growth with constant below $\rho^{-1}$, so a single number now stands for the whole sequence of derivative bounds. Summing over $n$ and over $p$ with (3.41),

$$
\|z^a\|_\rho+\|z^a_t\|_\rho+\|\nabla_{y,\theta}z^a\|_\rho\le P^c,\qquad\|b^a\|_\rho\le k^{-1}P^c+O(k^{-1.9}). \tag{3.44}
$$

The last component of $b^a$ has no transverse contribution because $m_0\cdot F^{-1}A_p=m\cdot A_p=0$, which is why the angular transport is small.

::: details Why both transport components are small

The rescaling by $\kappa^{-1}$ in (3.42) makes $z^a$ of order one, since $W^a$ starts at $\kappa$. The first component of $b^a$ then carries $\kappa$ explicitly. The second is $\kappa^{-1}m\cdot W^a$, since $m_0\cdot F^{-1}=m\cdot$. The transverse parts drop out, the first surviving terms are $\kappa^2m\cdot B_2$ and $\kappa^2m\cdot C_1$, and after dividing by $\kappa$ it is also of order $k^{-1}$.

:::

The normalized residual $r^a=\kappa^{-1}F^{-1}(W^a_t+MW^a+W^a\cdot\tilde dW^a+\tilde dq^a)$ satisfies $\|r^a\|_\rho\le P^c\sum_{p=N_k+1}^{2N_k+2}k^{1-p+0.01(p+1)}$, hence

$$
\|r^a\|_\rho\le\exp(-0.7k^\vartheta\log k)=:R_k. \tag{3.45}
$$

The sum is dominated by its first term $p=N_k+1$, roughly $\exp(-0.99k^\vartheta\log k)$, and the paper states the bound with $0.7$ to leave room for $P^c$, for the number of terms, and for the floor. In Lean the normalized residual bound for the source packet is [[Euler.PacketCylinderField.sourceResidual_normalized_bound]], and the scalar envelope is [[Euler.PacketCorrectionScalar.residual]], defined as $2\exp(-\tfrac7{10}X\log k)$ with $X=k^\vartheta$.

## Correcting the approximate solution

::: plain

The residual is removed by solving a nonlinear equation for a correction on space times the phase circle, where the transport is slow, starting from zero initial velocity. The correction, of size {{c29.delta}}, ends up much larger than the residual but still smaller than any power of the frequency, and it does not change the initial data. The gap between the two sizes pays for the exponential Gronwall factor in the energy estimate.

:::

Differentiating along the physical graph costs a factor $k$, so I solve for the correction upstairs on $\mathbb R^3_y\times\mathbb T_\theta$, where the transport is small by (3.44), and restrict at the end. With $s=6$,

$$
D_i=\kappa\partial_{y_i}+(m_0)_i\partial_\theta,\qquad G=F^{-1}F^{-T},\qquad K=G^{-1}=F^TF. \tag{3.46}
$$

These are constant-coefficient operators, and $\tilde d=\kappa^{-1}F^{-T}D$, $\tilde d\cdot(\kappa Fz)=\operatorname{div}_Dz$. The symbol $\kappa\xi+jm_0$ of $D$ never involves the parent. The residual has size $R_k$ and I aim for a correction of size $\Delta_k=\exp(-k^{\vartheta/2})$.

**Lemma 3.3.** There are smooth $e$ and $p_e$ on $[0,S]\times\mathbb R^3_y\times\mathbb T_\theta$ with $e(0)=0$, $\operatorname{div}_De=0$, $D\times p_e=0$, and $\sup_t(\|e\|_{\rho_*}+\|e_t\|_{\rho_*}+\|p_e\|_{\rho_*})\le P^c\Delta_k$ at a fixed radius $\rho_*=P^{-c}$. There is a smooth $q_e(t,y)$ with $\nabla_yq_e=\kappa p_e(t,y,km_0\cdot y)$, and

$$
u_{\rm new}(t,X(t,\ell y))=u(t,X(t,\ell y))+\ell[W^a+\kappa Fe](t,y,km_0\cdot y), \tag{3.47}
$$

$$
p_{\rm new}(t,X(t,\ell y))=p(t,X(t,\ell y))+\ell^2\bigl[q^a(t,y,km_0\cdot y)+q_e(t,y)\bigr] \tag{3.48}
$$

form an exact smooth odd Euler solution on $[0,S]$ whose initial increment is $\ell W^a(0,y,km_0\cdot y)$.

### The pressure inverse

The pressure of the correction is found by projecting onto gradient fields in the lifted variables, the lifted analogue of the Leray projection.

::: details The projection and the rescaled equation (3.50)

Let $\mathcal G$ be the $L^2$ closure of the fields $D\varphi$. Its complement is $\{\operatorname{div}_Dv=0\}$, and the projection $P_{\mathcal G}$ has symbol $(\kappa\xi+jm_0)\otimes(\kappa\xi+jm_0)/|\kappa\xi+jm_0|^2$, so it commutes with derivatives and has norm one on every $H^r$. For a field $f$ I look for $p\in\mathcal G$ with $\operatorname{div}_D(Gp-f)=0$. Since $G\ge P^{-c}I$ this is coercive, with solution $Tf=(P_{\mathcal G}G|_{\mathcal G})^{-1}P_{\mathcal G}f$ and bounds

$$
|p|_{n,r}\le P^c\Bigl(|f|_{n,r}+\sum_{l=1}^n\binom nlR_0^l(l!)^2|p|_{n-l,r}\Bigr),\qquad r=s-1,s. \tag{3.49}
$$

This is again the triangular shape (3.3): the lower-order terms come from derivatives landing on the variable coefficient $G$. Substituting $W=\kappa Fz$ into (3.8) and multiplying by $\kappa^{-1}F^{-1}$ gives

$$
z_t+2F^{-1}F_tz+z\cdot Dz+\kappa F^{-1}(z\cdot\nabla_yF)z+Gp=0,\qquad\operatorname{div}_Dz=0, \tag{3.50}
$$

with vector pressure $p=\kappa^{-2}Dq$. The factor $2$ in $2F^{-1}F_tz$ collects $MW$ and the time derivative of $F$ in $W_t=\kappa(F_tz+Fz_t)$, both equal to $\kappa MFz$.

:::

### The correction equation and its energy

::: plain

An energy estimate with a weight on all derivatives keeps the correction small. One derivative is lost through the transport term, and it is paid for by letting the weight's radius shrink slowly in time.

:::

With $z=z^a+e$ and $p=p^a+p_e$, and a viscosity $0<\nu\le1$ added for existence,

$$
e_t+b\cdot\nabla_{y,\theta}e+Z(e)+Gp_e=-r^a+\nu\Delta_{y,\theta}e,\qquad\operatorname{div}_De=0, \tag{3.51}
$$

::: details The weighted energy estimate

with $b=(\kappa(z^a+e),m_0\cdot(z^a+e))$, $\operatorname{div}b=0$, and $Z(e)$ containing no derivative of $e$. Split $p_e=p_0+p_1$ with $p_0=-T(Z(e)+r^a)$ and $p_1=-T(b\cdot\nabla e)$. The weighted pressure bounds are

$$
\sum_{n\le m}w_n|p_0|_{n,s}\le P^c(X_m+X_m^2+R_k), \tag{3.52}
$$
$$
\sum_{n\le m}w_n|p_1|_{n,s-1}\le P^c(B_0+X_m)X_m, \tag{3.53}
$$
$$
\sum_{j<m}(j+1)w_{j+1}|p_1|_{j,s}\le P^c(B_0+X_m)Y_m, \tag{3.54}
$$

where $E_n$ are $K$-weighted energies of $n$ extra derivatives, $w_n=\rho(t)^n/(n!)^2$, $X_m=\sum_{n\le m}w_nE_n$, $Y_m=\sum_{n\le m}nw_nE_n$, and $B_0\le k^{-1/2}$ bounds the transport field. The shifted estimate (3.54) rests on the weight ratio $(j+1)w_{j+1}\binom jl/(w_l(j-l+1)w_{j-l+1})=\binom{j+1}l^{-1}\le1$. In the energy identity the top pressure term vanishes, $\langle K\partial e,G\partial p_e\rangle=\langle\partial e,\partial p_e\rangle=0$, because $KG=I$ and $\partial p_e\in\mathcal G$ is orthogonal to $D$-divergence-free fields. The transport term integrates by parts since $\operatorname{div}b=0$. Summing,

$$
X_m'\le P^c(X_m+X_m^2+R_k)+\Bigl[\frac{\rho'}\rho+P^c(\rho^{-1}+R_0)(B_0+X_m)\Bigr]Y_m, \tag{3.55}
$$

with constants independent of $m$ and $\nu$. The term $\rho'/\rho\cdot Y_m$ comes from differentiating the weights: $w_n'=n(\rho'/\rho)w_n$. The loss of one derivative through $Y_m$ is paid by letting the radius shrink: $\rho(0)=(P^cR_0)^{-1}$, $\rho'=-CP^c(B_0+\Delta_k)$. Since $B_0\le k^{-1/2}$ and (3.12) holds, $\rho(t)\ge\rho(0)/2$ on $[0,S]$. Under the bootstrap $X_m\le\Delta_k$ the bracket is nonpositive, and Gronwall from $X_m(0)=0$ gives

$$
X_m(t)\le P^cSe^{P^cS}R_k<\tfrac12\Delta_k,
$$

because $\log(P^cSe^{P^cS}R_k)=\log(P^cS)+P^cS-0.7k^\vartheta\log k$ is below $-k^{\vartheta/2}-\log2$. The strict inequality with the factor one half closes the bootstrap: the bound $X_m\le\Delta_k$ can never be reached, so it holds on all of $[0,S]$. The Lean arithmetic behind this last step is [[Euler.PacketCorrectionScalar.residual_small]]: for $X\ge64$, $\log k\ge1$ and $3CT\le X/4$, it proves $2\,\mathrm{residual}(k,X)\,e^{3CT}\le\mathrm{delta}(X)/2$, where [[Euler.PacketCorrectionScalar.delta]] is $e^{-\sqrt X}$.

:::

### Numbers for the three margins

::: plain

The residual, the correction size and the gradient error of Proposition 3.1 live on wildly different scales. The residual is never the bottleneck. The constraint that bites is the comparison between the correction and the gradient error.

:::

The correction contributes $P^c\Delta_k$ to (3.13), so the paper needs $k$ large enough that $\Delta_k\le k^{-1/4}$, which happens once $\sqrt X\ge\frac14\cdot10^6\ln X$, around $X\approx6.3\times10^{13}$. The stage frequencies of Section 5 exceed this by an unimaginable margin. [Figure 29.4](#/chapter/a-wave-packet-on-a-smooth-flow/figure-ch29-margins) plots the residual, the correction size and the gradient error against $X$.

::: details The three scales at the smallest admissible X

Take $X=k^\vartheta=64$, the smallest value the Lean lemma allows, so $\log k=10^6\ln64=4.16\times10^6$. Then

$$
-\log_{10}R_k\approx8.0\times10^7,\qquad-\log_{10}\Delta_k=\frac8{\ln10}=3.47,\qquad-\log_{10}k^{-1/4}=4.5\times10^5.
$$

The residual is absurdly small, the correction target is only $3\times10^{-4}$, and the gradient error $k^{-1/4}$ in (3.13) is smaller than the correction.

:::

![Log-log plot of minus log10 of three smallness scales against X from 8 to 10 to the 18: the residual line far above the others, the gradient error line in the middle, and the correction line rising slowly and crossing the gradient line near X equal to 6 times 10 to the 13.](assets/ch29-margins.png "Minus log₁₀ of the truncation residual R_k = 2exp(−0.7X log k) of (3.45), the correction size Δ_k = exp(−√X) of Lemma 3.3, and the gradient error k^(−1/4) of (3.13), with the expansion length N_k = ⌊X⌋ for scale, as functions of X = k^ϑ, ϑ = 10⁻⁶. The grey band marks X < 64, excluded by Euler.PacketCorrectionScalar.residual_small.")

### Existence, vanishing viscosity, and restriction

The correction is first found with a small artificial viscosity, where existence is standard, and the uniform energy bound survives the limit of zero viscosity. Finally everything is restricted to the physical phase graph, giving an exact Euler solution.

::: details Vanishing viscosity and the restriction to the graph

For $\nu>0$ the equation (3.51), projected by $\mathcal P(t)=I-G\mathcal T$ onto $D$-divergence-free fields, is a semilinear heat equation, solved by contraction in $H^{s+m}$ and continued by the uniform energy bound. In the paper heat maximal regularity justifies the energy identity. Uniform $H^j$ bounds, local compactness and equicontinuity give a subsequence $\nu_l\downarrow0$ converging to an inviscid solution with $e(0)=0$, and lower semicontinuity keeps $X_m(e(t))\le\Delta_k$. Reflection invariance and uniqueness make $e$ odd. In Lean the global inviscid correction is [[Euler.DriftGlobalInviscidGevrey.exists_inviscid_correction]], its smooth representative is [[Euler.AllOrderDriftCorrection.Budget.pointField_smooth]], and [[Euler.AllOrderDriftCorrection.Budget.commonPath_odd]] makes it odd by uniqueness.

The Lean proof of the viscous step uses no maximal regularity. [[Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction]] solves the viscous equation one Sobolev order above the energy estimate, in $H^{q+2}$. The truncation of a partial solution to $H^{q+1}$ is a mild solution of the lower equation with a continuous representative one order higher, so the energy inequality holds for it and bounds its $H^{q+1}$ norm uniformly in the viscosity. The quadratic part of the source is tame, that is, bounded by the lower norm of one factor. The higher norm therefore obeys a linear Volterra inequality with the integrable kernel $1+C_\nu r^{-1/2}$ of the heat semigroup, a singular Grönwall bound closes it ([[Euler.VolterraConvolution.scalar_bound]]), and the solution continues in $H^{q+2}$ across the whole interval ([[Euler.CorrectionContinuation.exists_global_correction_of_truncate_bound]]). Its truncation is the viscous correction on $[0,S]$. The constant of the Grönwall bound depends on $\nu$, and only its finiteness is used. The original Lean proof continued in $H^{q+1}$ and took the extra derivative from heat maximal regularity, as the paper does. It is kept in the library `EulerOriginal`, as `Euler.Original.exists_global_gevrey_correction` in `Euler/Original/Correction/Drift/Global/GevreyCorrection.lean`.

For the restriction, put $v^{\rm diag}(y)=v(y,km_0\cdot y)$. The chain rule gives $\nabla_yv^{\rm diag}=\kappa^{-1}(Dv)^{\rm diag}$, so $D\times p_e=0$ makes $p_e^{\rm diag}$ curl free, and since $\mathbb R^3$ is simply connected there is $q_e$ with $\nabla_yq_e=\kappa p_e^{\rm diag}$. Adding the restricted approximate and correction equations gives (3.8) on the graph, with $\tilde d\cdot W=\tilde d\cdot W^a+\operatorname{div}_De=0$. The trace bound $\int|v(y,km_0\cdot y)|^2dy\le C\int\|v(y,\cdot)\|^2_{H^1(\mathbb T)}dy$ gives finite physical Sobolev norms. In Lean the gradient of the exact packet pressure is identified with the packet force in [[Euler.ParentPacketFrames.Parent.exactPacketPressure_gradient]].

:::

## The leading gradient and pressure Hessian

::: plain

One derivative on the fast phase cancels the factor of one over the frequency and gives the leading gradient. Two give the leading pressure Hessian, a rank-one matrix along the phase normal. These two terms are the only information about the packet the next chapter uses.

:::

For $W=W^a+\kappa Fe$, differentiating the leading term on the graph gives

$$
\tilde d_j(\kappa A_{1,i})=\alpha\chi_1v_im_jf_\delta'+\kappa d_j(\alpha\chi_1v_i)f_\delta.
$$

The first term is the leading gradient of (3.13), the second is $O(k^{-1}P^c)$. The rest of $W^a$ satisfies $\|W^a-\kappa A_1\|_\rho\le k^{-2}P^c$, so one graph derivative gives $k^{-1}P^c$, and the correction gives $P^c\Delta_k$. By (3.12) the total is $O(k^{-1/4})$.

For the pressure, (3.29) with zero forcing gives $\pi_1=-2\alpha\chi_1\frac{m\cdot Mv}{D_m}\partial_\theta^{-1}f_\delta$. The term of $\tilde d_i\tilde d_j(\kappa^2\pi_1)$ with both derivatives on the angle is

$$
\kappa^2k^2m_im_j\partial_\theta^2\pi_1=-2\alpha\chi_1(m\cdot Mv)\frac{m_im_j}{D_m}f_\delta',
$$

the leading Hessian of (3.14). Every other term has at most one factor $km\partial_\theta$ and is $O(k^{-1}P^c)$. The higher oscillatory pressures start at $\kappa^3\pi_2$, the mean pressures at $\kappa^2\bar q_2$ (their Hessians are bounded through $d\bar q_p$ without estimating potentials), and the correction pressure gives $P^c\Delta_k$ after one more graph derivative. Restoring $\ell$ and $\ell^2$ cancels the factors from one and two physical derivatives.

The paper uses the sign of (3.14): the geometric construction of the next chapters arranges $m\cdot Mv>0$ after a short initial part of the amplification interval, and then the large positive slope $f_\delta'(0)=\delta^{-1}$ makes the leading pressure increment negative semidefinite, while the bounded negative slope $f_\delta'\ge-C$ limits its positive part. That is how the upper bound $H\le K_+I$ of hypothesis (ii) survives from one stage to the next.

::: details The Lean declarations

In Lean, the physical gradient of a graph-restricted pressure is [[Euler.PacketPressure.gradient_physical_covector]], and [[Euler.PacketGraphHessian.fastForce_hasFDerivAt]] differentiates its leading part $k^{-1}a\,n$: the derivative is the angular derivative of $a$ times the rank-one $n\otimes n$ for the transported normal, plus the lower-order [[Euler.PacketGraphHessian.fastHessianRemainder]], which is the split above. The final error statements for the exact packet are [[Euler.PacketTerminalDatum.initializedExactPhysicalVelocity_global_gradient_error]] (gradient differs from the shear by at most its cost over $k$ plus the correction gradient) and [[Euler.PacketTerminalDatum.initializedExactPhysicalPressure_hessian_error]] (the same for the Hessian and the rank-one term).

:::

## Factorial bounds for the new particle map

::: plain

The next stage needs the child's particle map to satisfy the same kind of bounds as the parent's. The argument follows the slow flow upstairs, whose gradients are small, and composes it with the parent's particle map.

:::

The naive route, estimating the Lipschitz norm of $u_{\rm new}$ (which is of size $\alpha\delta^{-1}$ or more) and exponentiating, would produce $e^{Ck^c}$ and destroy the frequency bounds. Instead I flow the small field $b=(\kappa z,m_0\cdot z)$, $z=z^a+e$, on $\mathbb R^3\times\mathbb T$. Its derivatives are bounded by $BR_b^n(n!)^2$ with $B\le2k^{-1/2}$ and $R_b=P^c$, so $BR_b\ll1$. The factor $e^{Ck^c}$ in the naive route comes from derivatives of $u_{\rm new}$ in physical space, each of which costs $k$. Upstairs no derivative costs $k$, because the frequency sits only in the graph.

### Composition

Composing maps with factorial derivative bounds keeps factorial bounds, with nothing lost in the growth constant: the number of ways to split derivatives among the factors is exactly offset by the factorials in the bounds.

::: details The composition estimate

For the flow $\Phi$ of $b$ I need the Faà di Bruno estimate in Gevrey-two form. Grouping a word of length $n$ into $q$ blocks of sizes $j_1,\dots,j_q$ and inserting factorial bounds leaves the ratio

$$
\frac{q!\prod_{i=1}^qj_i!}{n!}\le1. \tag{3.56}
$$

It equals one when every $j_i=1$, and raising one $j_i$ multiplies it by $(j_i+1)/(n+1)\le1$. With the generating function $U(t,\zeta)=d\zeta+\sum_{n=1}^J\|\partial^n(\Phi(t)-\mathrm{id})\|_\infty\zeta^n/(n!)^2$,

$$
U(t,\zeta)\le d\zeta+\int_0^tB\frac{R_bU(t',\zeta)}{1-R_bU(t',\zeta)}\,dt'\qquad\text{while }R_bU<1. \tag{3.57}
$$

The fraction $x/(1-x)$ is the generating function of all the ways the field $b$ can be differentiated through the flow, summed with the bounds $BR_b^n(n!)^2$. At $\zeta=(4dR_b)^{-1}$ the starting value of $R_bU$ is $1/4$, and while $R_bU\le1/2$ the integral adds at most $BR_bS$, so the bootstrap closes. Here $BR_bS\le1/4$ holds because $B\le2k^{-1/2}$ while $R_b$ and $S$ are powers of $P$. This gives $\|\partial^n(\Phi-\mathrm{id})\|_\infty\le CBS\zeta^{-n}(n!)^2$ uniformly in the cutoff $J$, and the same in $L^2$ by volume preservation.

:::

### Graph invariance and the physical map

Along the lifted flow, $\frac d{dt}(\theta-km_0\cdot y)=m_0\cdot z-k\kappa m_0\cdot z=0$, so $\Phi$ preserves the physical phase graph. Define

$$
Y(t,a)=\ell\,\pi_y\Phi\Bigl(t,\frac a\ell,\frac{km_0\cdot a}\ell\Bigr). \tag{3.58}
$$

Its velocity in $y$ is $\kappa z(t,y,km_0\cdot y)$, whose divergence is $\operatorname{div}_Dz=0$, so $Y$ preserves volume, and each graph derivative costs $Ck$, giving $Y-\mathrm{id},Y_t,Y_{tt}$ polynomial size and growth constant $k\ell^{-1}P^c$. Then

$$
X_{\rm new}(t,a)=X(t,Y(t,a)), \tag{3.59}
$$

::: details Why (3.59) holds, and the resulting bounds

since $\frac d{dt}X(t,Y)=u(t,X(t,Y))+\ell\kappa F(t,y)z(t,y,\theta)=u_{\rm new}(t,X(t,Y))$ by (3.47). The second term is the chain rule: $\nabla_aX$ at $\ell y$ is $F$, and $Y_t=\ell\kappa z$. On the other side, $\ell\kappa Fz=\ell(W^a+\kappa Fe)$ by the definition $z=\kappa^{-1}F^{-1}W^a+e$. The composition estimate with inner map $g=Y$ ($A_i\le P^c$, $R_i\le kP^c$) and outer maps from the parent (3.15), applied to $X_{\rm new}-\mathrm{id}=(Y-\mathrm{id})+(X-\mathrm{id})\circ Y$ and its time derivatives, gives growth constant $kP^c$. Passing to $H^s$ costs $s$ shifts, and (3.12) bounds the result by $(k^{C_*})^{n+1}(n!)^2$. In Lean the child particle-map data with block sizes of (3.16) are [[Euler.PhysicalChildFields.exists_source_child_fields]], whose inner map is the forward graph flow.

:::

## Initial support and the completion of the packet estimate

::: plain

The initial increment is read off from the expansion. Its oscillating part keeps the factor of the amplitude and sits in a ball of half the localization length. Its mean part is of size about the inverse square of the frequency, up to polynomial factors, and sits in the fixed ball of radius two.

:::

At $t=0$ the correction vanishes and $X(0,a)=a$. With $y_a=a/\ell$ and $\theta_a=km_0\cdot a/\ell$,

$$
u_{\rm high,0}(a)=\ell\sum_{p=1}^{N_k}\bigl(\kappa^pA_p+\kappa^{p+1}C_p\bigr)(0,y_a,\theta_a),\qquad u_{\rm mean,0}(a)=\ell\sum_{p=2}^{N_k}\kappa^pB_p(0,y_a). \tag{3.60}
$$

The mean sum starts at $p=2$ because $B_1=0$, which is where the factor $k^{-2}$ in (3.17) comes from.

In Lean the packet velocity at each time is split into its oscillatory and mean parts by [[Euler.PacketInitial.packet_split]], and the parts vanish outside their supports by [[Euler.PacketInitial.high_zero_outside]] and [[Euler.PacketInitial.mean_zero_outside]].

::: details Proof of the initial bounds (3.17) and (3.18)

Every oscillatory coefficient keeps the factor $\alpha$ at time zero. For fixed $m$ I apply (3.40) only at $n\le m+s+1$, so the $m$-dependence is a prefactor $P^{cm}$ and (3.41) sums the expansion. Two elementary estimates finish the bound: the graph trace

$$
\|T_kf\|_{H^m(\mathbb R^3)}\le C_mk^m\|f\|_{H^{m+1}(\mathbb R^3\times\mathbb T)},\qquad T_kf(y)=f(y,km_0\cdot y),
$$

and the rescaling $\|\ell g(\cdot/\ell)\|_{H^m}\le\ell^{5/2-m}\|g\|_{H^m}\le\ell^{-m}\|g\|_{H^m}$. Together they give $\|u_{\rm high,0}\|_{H^m}\le\ell^{-m}\alpha k^mP^{cm}$. The mean part starts at $\kappa^2B_2(0)$ with no angle derivatives, which gives $\ell^{-m}k^{-2}P^{cm}$. The supports are $|a|\le\ell/2$ for the oscillation (from $\chi_1$) and $|a|\le2$ for the mean (from (3.25) and $\chi_o$).

If $t_0=0$ and $L=0$, every forced coefficient starts at zero, $B_p(0)=0$, and the initial increment is $\ell(\kappa A_1+\kappa^2C_1)(0)$. Since $F(0)=I$ and $v(0)$ is constant, $Q_1(0)=-\alpha\chi_1(m_0\times v(0))\phi_\delta$, and $\ell\kappa^2(\tilde d\times Q_1)(0)=\ell^2\kappa^2\operatorname{curl}_a[Q_1(0,y_a,\theta_a)]$ gives (3.18). The velocity at $t=0$ is a curl of a compactly supported field, hence divergence free. The factor $\ell^2$ appears because $a=\ell y$ gives $\operatorname{curl}_y=\ell\operatorname{curl}_a$, which turns the prefactor $\ell$ into $\ell^2$.

:::

Only finitely many polynomial exponents entered the proof: the fixed-$s$ inverses, the common growth constant, the splitting (3.40), the weighted correction estimate, and the graph and flow estimates. The only growth with the expansion length was $(CN_k)^{300(p+1)}$, absorbed because $300\vartheta<0.01$. So one finite $Q(c_0)$ serves every use of (3.12), and each term of the expansion costs the same fixed price.
