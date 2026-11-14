---
number: 23
slug: the-auxiliary-torus
title: The auxiliary torus
summary: Dyadic charts in the concentration scale, a hyperbolic integer matrix whose two eigenvalues set the fast radial and fast temporal rates, the phase map that evaluates torus-valued fields, disjoint rectangles for overlapping labels, a common torus for neighbouring bands, and the coefficient classes that record powers of the small parameter.
phases: [ns-torus]
---

::: plain
The pulses of the next chapter cancel a stress on a thin annulus around the axis, where pulses at neighbouring scales overlap. A product of two of them would be a new error of the same size. So every wave is built as a function of an extra variable {{c23.y}} on a torus, labels get disjoint pieces of that torus, and only then is the wave read off along one fixed map. Distinct labels then multiply to zero, and the map makes the waves fast in time while their radial derivatives stay of chart size.
:::

The stress to be cancelled is left by [Correcting to every order](#/chapter/correcting-to-every-order) on an annulus that shrinks as $q\downarrow0$. OpenAI's argument, section 6 of the paper, builds every wave as a field $\tilde w(r,\theta,z,t,Y)$ with $Y\in\mathbb T^2$ and restricts it along the phase map (6.3). Lemma 6.1 (6.13) gives labels with overlapping slow supports disjoint rectangles in $Y$, so after restriction the products of distinct labels vanish pointwise, which is [[NavierStokes.PartitionedCovariance.SlotSystem.wave_cross_zero]]. Harmonics of one label still interact. The band tori (6.5) and (6.6) set the derivative scales, the bound (6.7) lets the inverses of [Mean corrections](#/chapter/mean-corrections) lose only finitely many torus derivatives, and Proposition 6.6 (6.32) is the algebra of coefficient classes used by [Oscillations that carry momentum](#/chapter/oscillations-that-carry-momentum) and every later chapter.

## Dyadic charts and derivatives after phase evaluation

::: plain
The annulus shrinks toward the axis at different rates in radius, height and time, so the paper cuts the range of the concentration scale {{c23.q}} into dyadic bands and stretches each {{c23.band}} to unit size. Inside a band the small parameter {{c23.eps}} and the slow scale {{c23.sstar}} are constants.
:::

With $A=\frac12+h$ and $D=\frac12-h$ from [The leading order flow](#/chapter/the-leading-order-flow), on a region where $q\asymp Q$ I rescale each coordinate to unit size:

$$
Q=2^{-\ell},\qquad \varepsilon=Q^h,\qquad S_*=\ell^2,\qquad R=\frac{r}{\sqrt Q},\quad Z=\frac{z}{Q^D},\quad T=\frac{\tau}{Q}. \tag{6.1}
$$

Here $\tau=1-t$ is the remaining time. The chart radius uses the fixed $Q$ and the profile radius of earlier chapters the local $q$, and they differ by $\sqrt{q/Q}\in[2^{-1/2},2^{1/2}]$.

Velocity, pressure and residual are normalized by $Q^A$, $Q^{2A}$ and $Q^{2A+1/2}$. The parameter $\varepsilon=2^{-h\ell}$ is small only slowly, while $S_*$ grows like $\ell^2$: with $h=1/200$ the product $S_*\varepsilon=\ell^2 2^{-\ell/200}$ first drops below one at $\ell=4904$. The proof uses only that $S_*^a\varepsilon^b\to0$ for every real $a$ and every $b>0$, which is [[NavierStokes.ChartScales.slow_power_epsilon_tendsto_zero]], and takes the lowest band index large enough.

### A hyperbolic matrix and its two directions

::: plain
The waves need a torus variable that changes quickly in time but slowly in radius. The integer matrix {{c23.jg}} maps the torus onto itself and stretches its two eigendirections at different rates, the larger setting the time scale of the waves and the smaller their radial scale. It has to be an integer matrix, since only those descend to the torus.
:::

Fix the integer matrix

$$
J_g=\begin{pmatrix}3&1\\1&5\end{pmatrix},\qquad \Lambda_g=4-\sqrt2,\quad T_g=4+\sqrt2,\quad b_g=\sqrt2-1, \tag{6.2}
$$

with eigenvectors $v_r=(1,-b_g)$ for $\Lambda_g$ and $v_t=(b_g,1)$ for $T_g$. Its determinant is $14$, so $J_g$ is a $14$-fold covering of $\mathbb T^2$ by itself. Both eigenvalues exceed one, and they differ. Set

$$
\rho_g=\frac{\log\Lambda_g}{\log T_g}\approx0.56247,\qquad \kappa_s=10^{-5},\qquad d_r=2\big((1+h)\rho_g-h\kappa_s\big)>0.
$$

The eigenvalues solve $\lambda^2-8\lambda+14=0$, so $\Lambda_g\approx2.586$ and $T_g\approx5.414$, and $\Lambda_g=T_g^{\rho_g}$. With $h=1/200$ the radial exponent is $d_r\approx1.1306$. Its form is explained by the band coefficient $M_i$ below, where it cancels every power of $Q$ except $\varepsilon^{-\kappa_s}$. In Lean the covering matrix is `cover` in `NavierStokes.SlotGeometry`, and [[NavierStokes.ChartScales.rho_mem_Ioo]] places $\rho_g$ in the certified rational interval $(0.56247137,\,0.56247138)$.

### The phase map

::: plain
Physical fields are read off from torus fields along one fixed map. As time runs the point {{c23.y}} slides along the faster eigendirection {{c23.vt}}, and changing the radius shifts it along the other eigendirection {{c23.vr}}.
:::

The physical evaluation map is

$$
Y=v_r\,r^{d_r}+v_t\,t\pmod{\mathbb Z^2}. \tag{6.3}
$$

For a field on the extended domain, the chain rule for $f(r,t,Y(r,t))$ turns physical derivatives of the restriction into

$$
N_{\rm abs}=v_t\cdot\partial_Y,\quad L_{\rm abs}=v_r\cdot\partial_Y,\qquad \partial_t\mapsto\partial_t+N_{\rm abs},\quad \partial_r\mapsto\partial_r+d_r\,r^{d_r-1}L_{\rm abs}. \tag{6.4}
$$

Here $\partial_t$ and $\partial_r$ on the right hold $Y$ fixed. The time derivative of (6.3) is $v_t$ and its radial derivative is $d_r\,r^{d_r-1}v_r$, each paired with the torus gradient.

These operators commute, because the only variable coefficient is a function of $r$ multiplying a constant torus direction. All auxiliary fields are supported away from the axis, so the nonsmoothness of $r^{d_r}$ at $r=0$ never enters. The auxiliary periodicity in $Y$ imposes no periodicity in space or time after restriction.

### Band tori

::: plain
In band $\ell$ the paper replaces $Y$ by its image under a fixed power of the matrix, the {{c23.bandtorus}}. The power is chosen so that the waves change over about $S_*$ turnover times of the swirl while their radial derivatives stay essentially of chart size.
:::

The absolute torus variable oscillates too slowly in time for the band $\ell$, so I pass to the band representative

$$
Y_i=J_g^{\,i}Y\pmod{\mathbb Z^2},\qquad i=i(\ell)=\Big\lfloor\log_{T_g}\frac{Q^{-1-h}}{S_*}\Big\rfloor. \tag{6.5}
$$

The floor makes $T_g^{\,i}$ fall short of the target $Q^{-1-h}/S_*$ by a factor between $1$ and $T_g$. Only large $\ell$ are used, where $i(\ell)\ge0$.

A function of $Y_i$ pulled back to $Y$ is unchanged by the deck translations $a$ with $J_g^{\,i}a\in\mathbb Z^2$. Writing $N_i=v_t\cdot\partial_{Y_i}$ and $L_i=v_r\cdot\partial_{Y_i}$, the eigenvector identities give $N_{\rm abs}=T_g^{\,i}N_i$ and $L_{\rm abs}=\Lambda_g^{\,i}L_i$. In chart variables,

$$
\partial_{t,*}=-\varepsilon\partial_T+c_iN_i,\quad c_i=T_g^{\,i}Q^{1+h}\asymp S_*^{-1},\qquad D_r=\partial_R+M_i\,d_rR^{d_r-1}L_i,\quad M_i=\Lambda_g^{\,i}Q^{d_r/2}\asymp\varepsilon^{-\kappa_s}S_*^{-\rho_g}, \tag{6.6}
$$

with $D_z=\varepsilon\partial_Z$ and $D_\theta=R^{-1}\partial_\theta$.

In time the slow part $-\varepsilon\partial_T$ is small and the fast part $c_iN_i$ has size $1/S_*$. In radius the fast coefficient $M_i$ is below one by the factor $S_*^{-\rho_g}$ up to the loss $\varepsilon^{-\kappa_s}$, so the pulse varies in time without making radial derivatives large.

::: details From (6.4) to (6.6)

The chart derivatives are the physical ones multiplied by the scale of the coordinate: $\partial_{t,*}=Q^{1+h}\partial_t$, $D_r=\sqrt Q\,\partial_r$ and $D_z=\sqrt Q\,\partial_z$. The time factor $Q^{1+h}$ is $Q^{2A+1/2}Q^{-A}$, the ratio of the residual normalization to the velocity normalization.

For the slow parts: since $T=(1-t)/Q$, $Q^{1+h}\partial_t=-Q^{h}\partial_T=-\varepsilon\partial_T$. Since $R=r/\sqrt Q$, $\sqrt Q\,\partial_r=\partial_R$. Since $Z=z/Q^D$, $\sqrt Q\,\partial_z=Q^{1/2-D}\partial_Z=Q^h\partial_Z=\varepsilon\partial_Z$.

For the fast parts: $J_g$ is symmetric, so $\partial_Y\big(f(J_g^{\,i}Y)\big)=J_g^{\,i}(\partial_{Y_i}f)$, and pairing with an eigenvector gives $v_t\cdot J_g^{\,i}\partial_{Y_i}f=T_g^{\,i}\,v_t\cdot\partial_{Y_i}f$. This is $N_{\rm abs}=T_g^{\,i}N_i$, and likewise $L_{\rm abs}=\Lambda_g^{\,i}L_i$. Multiplying $N_{\rm abs}$ by $Q^{1+h}$ gives $c_iN_i$. For the radius, $\sqrt Q\,d_r r^{d_r-1}\Lambda_g^{\,i}L_i$ with $r=\sqrt Q\,R$ equals $Q^{d_r/2}\Lambda_g^{\,i}\,d_rR^{d_r-1}L_i=M_i\,d_rR^{d_r-1}L_i$.

:::

::: details Why the two coefficients have these sizes

The floor in (6.5) gives $T_g^{-1}Q^{-1-h}/S_*<T_g^{\,i}\le Q^{-1-h}/S_*$, which is $c_i\asymp S_*^{-1}$. The same normalizations give the viscous factor $Q^{2A+1/2}Q^{-A}Q^{-1}=\varepsilon$ in front of the Laplacian.

For $M_i$, write $\Lambda_g^{\,i}=(T_g^{\,i})^{\rho_g}=\big(c_iQ^{-1-h}\big)^{\rho_g}$. Then $M_i=c_i^{\rho_g}\,Q^{-(1+h)\rho_g+d_r/2}$, and $d_r/2=(1+h)\rho_g-h\kappa_s$ turns the power of $Q$ into $Q^{-h\kappa_s}=\varepsilon^{-\kappa_s}$. So $M_i=\varepsilon^{-\kappa_s}c_i^{\rho_g}$ exactly, which is [[NavierStokes.ChartScales.radialCoefficient_eq]], and $c_i\asymp S_*^{-1}$ gives the stated size.

The Lean versions are [[NavierStokes.ChartScales.timeCoefficient_bounds]], which proves $1/(T_gS_*)\le c_i\le1/S_*$ for $\ell\ge4$, and [[NavierStokes.ChartScales.radialCoefficient_bounds]], which proves $\varepsilon^{-\kappa_s}S_*^{-\rho_g}/\Lambda_g\le M_i\le\varepsilon^{-\kappa_s}S_*^{-\rho_g}$.

:::

![Left: a unit torus with four small tilted rectangles and three parallel lines crossing it along the expanding direction. Right: three bump profiles, one per line, showing where each line passes through a rectangle.](assets/ch23-phase-map.png "The phase map (6.3) on a band torus. Left: for three fixed radii the image of $t\mapsto Y_i$ is a line along $v_t$, offset along $v_r$ by the change in $r^{d_r}$. Right: the product of transverse and temporal cutoffs met along each line, against distance along $v_t$. Schematic: rectangle size enlarged for visibility.")

![Animation of the phase map as time runs.](assets/ch23-phase-map.gif "Animation of Figure 23.1. Time advances the three lines along $v_t$. Each passes through the rectangles and picks up a pulse when it does.")

In [Figure 23.1](#/chapter/the-auxiliary-torus/figure-ch23-phase-map) each passage of a line through a rectangle is one pulse in time. A change of radius shifts the line sideways along $v_r$, and that sensitivity is the fast radial derivative $M_iL_i$.

### Small divisors in both directions

::: plain
Later chapters invert derivatives along the two torus directions, which divides each Fourier mode by its rate along the direction. Both directions involve $\sqrt2$, which is badly approximated by fractions, so the inverses lose only a few torus derivatives.
:::

On the Fourier mode $e^{2\pi in\cdot Y}$, integrating along $v_r$ or $v_t$ divides by $v_r\cdot n$ or $v_t\cdot n$. Both are bounded below:

$$
|v_r\cdot n|\ge\frac{c}{1+|n|},\qquad |v_t\cdot n|\ge\frac{c}{1+|n|}\qquad(n\in\mathbb Z^2\setminus\{0\}). \tag{6.7}
$$

So the inverse multiplies the mode of frequency $n$ by at most $(1+|n|)/c$, which on a smooth torus function costs one torus derivative.

::: details Proof of (6.7)

The proof multiplies by the algebraic conjugate. I write $v_r\cdot n=(n_1+n_2)-\sqrt2\,n_2$, and

$$
\big((n_1+n_2)-\sqrt2 n_2\big)\big((n_1+n_2)+\sqrt2n_2\big)=(n_1+n_2)^2-2n_2^2,
$$

a nonzero integer because $\sqrt2$ is irrational. The conjugate factor has size at most $C|n|$, so the first factor is at least $1/(C|n|)$. For $v_t$ the same argument uses $(n_2-n_1)+\sqrt2n_1$.

The integer has absolute value at least one, which is [[NavierStokes.DiophantineGraph.conjugate_product_lower]]. The conjugate $n_1+(1+\sqrt2)n_2$ is at most $3(|n_1|+|n_2|)\le6(1+|n|)$ in absolute value, and that is where the Lean constant $6$ comes from.

:::

::: details The Lean declarations

In Lean, `quadraticForm p q` is $p+\sqrt2q$, [[NavierStokes.DiophantineGraph.radialSymbol]] is $v_r\cdot(m,n)$ written as `quadraticForm (m + n) (-n)`, and the constant is explicit:

```lean
-- from NavierStokes.Torus.Charts.DiophantineGraph
/-- (6.7) for `v_r`: `|1/(v_r · n)| ≤ 6(1 + |n|)`. -/
theorem radial_reciprocal_bound (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    |1 / radialSymbol m n| ≤ 6 * (1 + frequencyLength m n) := by
```

The companion for $v_t$ is [[NavierStokes.DiophantineGraph.time_reciprocal_bound]]. There the symbol is $v_t\cdot(m,n)=(n-m)+\sqrt2\,m$, written as `quadraticForm (n - m) m`.

:::

![Left: scatter of the weighted small divisor against frequency length, all points above a horizontal line at one sixth, with the lowest points labelled by continued fraction convergents. Right: the integer norm, never zero.](assets/ch23-diophantine.png "The bound (6.7) for all $0<|n|\le200$. Left: $(1+|n|)\,|v_r\cdot n|$. The set for $v_t$ is the same set, since $v_t\cdot(m,n)=v_r\cdot(n,-m)$. The lowest values sit at the convergents of $\sqrt2$, and all lie above the Lean constant $1/6$. Right: $|p^2-2q^2|$ with $p=m+n$, $q=-n$, which is at least one.")

In [Figure 23.3](#/chapter/the-auxiliary-torus/figure-ch23-diophantine) the lower envelope is flat, which is the content of (6.7): the minimum of $(1+|n|)|v_r\cdot n|$ over $0<|n|\le200$ is $0.38478$, well above the $1/6$ of the Lean statement. The smallest values come from the Pell pairs, the solutions of $p^2-2q^2=\pm1$ such as $(5,12)$ read as frequencies, and decrease toward $\sqrt{4-2\sqrt2}/(2\sqrt2)\approx0.38268$.

## Slow cutoffs and disjoint auxiliary rectangles

::: plain
Each wave is confined to a small piece of space-time called a {{c23.label}}: a dyadic band, a small box in chart coordinates, and one of two signs. Labels whose pieces overlap receive disjoint {{c23.rect}}s on the torus, so their waves multiply to zero at every point.
:::

### Squared partitions

The cutoffs are squares of functions whose squares add up to one, because a covariance is quadratic in the wave: if each wave carries one factor of its cutoff, the covariances carry its square and reassemble the target stress with weights summing to one. I follow the paper in covering the region $0<q<q_{\rm big}$ with squared dyadic cutoffs, $\sum_\ell\chi_\ell(q)^2=1$ with $\chi_\ell$ supported where $q/Q\in[1/2,2]$. Inside each band the chart coordinates $(R,Z,T)$ are cut into boxes of mesh $S_*^{-3}$, again with a squared partition $\eta_{\ell,a}^2$. A label is $\gamma=(\ell,a,\sigma)$: a band, a box, and a sign $\sigma=\pm$ selecting one of the two phases of each box.

The paper builds both partitions by dividing translates of one smooth bump by the square root of their squared sum. At mesh $S_*^{-3}$ each derivative of a box cutoff costs a factor $S_*^3$, one source of the polynomial losses in $S_*$.

![Left: squared dyadic cutoffs summing to one with band indices marked. Right: the concentrating annulus in scaled coordinates, coloured by the band with the largest cutoff.](assets/ch23-dyadic-bands.png "The squared dyadic partition. Left: $\chi_\ell(q)^2$ against $\log_2q$. Each point lies in at most two bands. Right: the annulus $X_a<X<X_b$ at $\tau=2^{-20}$ in the scaled plane, coloured by dominant band. $q$ varies with $z$ along the annulus, so several bands meet it ($h=1/200$, $X_a=1$, $X_b=2$ illustrative).")

[Figure 23.4](#/chapter/the-auxiliary-torus/figure-ch23-dyadic-bands) shows one time slice of the annulus meeting several bands, so labels from neighbouring bands sit next to each other, and the separation below has to handle them.

### Rectangles on the band torus

::: plain
A rectangle has one coordinate across it and one along the time direction, the fast time {{c23.v}}, measured in turnover times. The sides are aligned with the two eigendirections so that time moves the torus point straight along the rectangle and radius moves it straight across.
:::

For each label the paper picks a centre $c_\gamma\in\mathbb T^2$ and a rectangle with sides of half length $r_0$ along $v_r$ and $v_t$:

$$
R_\gamma=\{c_\gamma+\xi v_r+\eta v_t:\ |\xi|,|\eta|<r_0\}\subset\mathbb T^2_{Y_i}, \tag{6.10}
$$

with an enlargement $R^+_\gamma$ by a fixed factor (the paper uses half length $2r_0$). The radius $r_0$ is small enough that these parallelograms do not wrap onto themselves on the torus. On each lift I use coordinates $\xi_g$ across and

$$
v=\frac{\eta_g+r_0}{c_i}\in[0,L_s],\qquad L_s=\frac{2r_0}{c_i}\asymp S_*, \tag{6.11}
$$

along the pulse. The coordinate $v$ is fast time: along the phase map

$$
\partial_{t,*}v=1,\qquad D_rv=D_zv=0. \tag{6.12}
$$

These identities follow from (6.6): $N_i\eta_g=1$ and $L_i\eta_g=0$, so $\partial_{t,*}$ acts on $v$ through $c_iN_i$ and gives $c_i\cdot1/c_i=1$, while $D_r$ acts through $L_i$ and $D_z$ has no torus part. So one pulse lasts a normalized time of order $S_*$, and [[NavierStokes.ChartScales.slotLength_bounds]] proves $2r_0S_*\le L_s\le2r_0T_gS_*$, the time coefficient bounds of (6.6) inverted.

### Lemma 6.1: the separation

::: plain
This is a map colouring argument. Overlapping labels form a graph of bounded degree, so finitely many colours suffice, and each colour gets its own centre on the torus that no small power of the matrix carries onto another. The powers enter because neighbouring bands use different band tori.
:::

Lemma 6.1 says that centres and one radius $r_0$ can be chosen so that, whenever two labels have overlapping slow supports, their lifted rectangles are disjoint on the common torus of the next section:

$$
\gamma\ne\gamma',\ \ \operatorname{supp}\eta_\gamma\cap\operatorname{supp}\eta_{\gamma'}\neq\emptyset\ \Longrightarrow\ R^{H,+}_\gamma\cap R^{H,+}_{\gamma'}=\emptyset. \tag{6.13}
$$

Labels whose slow supports are disjoint may share a rectangle, since the slow cutoffs already kill their product. Disjointness of the enlarged rectangles lets the conclusion survive differentiation.

::: details Proof of Lemma 6.1

**Step 1: a bounded graph.** Join two labels if their bands differ by at most four and their enlarged boxes meet, and join the two signs of one box. The degree is bounded independently of the band, so finitely many colours suffice. For bands within four of each other the covering indices also differ by a bounded amount,

$$
|i(\ell)-i(\ell')|\le1+\frac{4(1+h)\log2+8/\ell_0}{\log T_g}\le\Delta_{\max}. \tag{6.14}
$$

Two dyadic supports meet only when $|\ell-\ell'|\le2$, so the margin of four is generous. In the unfloored index $\big((1+h)\ell\log2-2\log\ell\big)/\log T_g$, a change of four in $\ell$ moves the first term by $4(1+h)\log2/\log T_g$ and, by the mean value theorem, the second by at most $(8/\ell_0)/\log T_g$. The floor adds one.

**Step 2: separate the centres.** Give each colour $\nu$ one rational centre $c_\nu$, subject to $c_\mu\ne J_g^{\Delta}c_\nu$ modulo $\mathbb Z^2$ for $0\le\Delta\le\Delta_{\max}$, except the trivial case $\Delta=0$, $\mu=\nu$. For $\mu=\nu$ and $\Delta>0$ this uses that $J_g^\Delta-I$ is invertible: $c_\nu$ must avoid the $|\det(J_g^\Delta-I)|=(T_g^\Delta-1)(\Lambda_g^\Delta-1)$ fixed points of $J_g^\Delta$ on the torus, which I compute as $7$, $161$ and $2569$ for $\Delta=1,2,3$.

**Step 3: shrink the rectangles.** A common point of lifted rectangles at levels $i$ and $i+\Delta$ would give $c_\mu-J_g^\Delta c_\nu$ within $Cr_0$ of the lattice, which fails for small $r_0$ since there are finitely many constraints.

:::

::: details The Lean colouring

The Lean colouring is explicit. [[NavierStokes.SlotColoring.colorData_proper]] colours by band mod $9$, the three grid coordinates mod $5$, and the sign, so [[NavierStokes.SlotColoring.palette_card]] gives $9\cdot5^3\cdot2=2250$ colours. The count of at most $2250$ labels whose windows contain a point is proved inside [[NavierStokes.LabelSumBounds.finite_sum_jet_bound]], which uses it to bound the jets of a finite label sum by $2250$ times the largest jet among those labels.

The gap is [[NavierStokes.SlotColoring.nativeGap]], defined as $\lceil b(h)\rceil+1$ with [[NavierStokes.SlotColoring.nativeGapBudget]] $b(h)=(4(1+h)\log2+2\log5)/\log T_g$. The $2\log5$ bounds $2|\log\ell-\log\ell'|$ for all $\ell,\ell'\ge1$ within four of each other, for every $\ell\ge1$.

Step 2 with explicit centres $((i+1)/((m+1)6^D),0)$ is [[NavierStokes.SlotGeometry.centers_avoid_covering]], Step 3 is [[NavierStokes.SlotGeometry.exists_oriented_slots]], and [[NavierStokes.PartitionedCovariance.exists_slotSystem]] assembles a slot system for any $h\ge0$. The consequence used later is [[NavierStokes.PartitionedCovariance.SlotSystem.wave_cross_zero]]: for distinct labels, slow mask times a profile in one slot, multiplied by the same for the other label, is zero at every point.

:::

![Left: the unit torus with three centres on the horizontal axis, their images under the matrix, and the fourteen preimages of one centre. Right: a zoom showing the small rectangles and the hatched images of the rectangles under the matrix, all disjoint.](assets/ch23-auxiliary-rectangles.png "The Lean construction for $m=3$ colours and gap $D=1$. Left: the centres $((i+1)/(4\cdot6),0)$, their images under $J_g$, and the $14$ preimages of one centre. Right: rectangles $R_i$ of half side $r=0.00541$, the largest radius the search found keeping all constraints, and the hatched $J_gR_i$. No rectangle meets another or any image.")

In [Figure 23.5](#/chapter/the-auxiliary-torus/figure-ch23-auxiliary-rectangles) the images under $J_g$ are longer, tilted parallelograms, stretched by $T_g$ along $v_t$ and by $\Lambda_g$ along $v_r$. The rectangles must avoid these stretched copies too, and that is what limits the radius.

After Lemma 6.1 the paper fixes a transverse cutoff $\chi_g\in C_c^\infty((-r_0,r_0))$ and a time cutoff $\psi$ with $\psi=1$ on $|v-L_s/2|\le L_s/5$ and support in $|v-L_s/2|<L_s/3$ (6.16). Both sit strictly inside the enlarged rectangle, so Lemma 6.1 still applies after the time cutoff.

## A common torus for overlapping bands

::: plain
Waves from neighbouring bands live on different band tori, related by powers of the matrix. Near any point the powers differ by a bounded amount, so every band variable can be written as a function of one variable {{c23.h}}, the lowest of them, at a bounded cost.
:::

Near a point with $0<q<q_{\rm big}$ I take a neighbourhood $U$ whose bands differ by at most four, and set $i_0=\min_{\ell\in L(U)}i(\ell)$ and $H=J_g^{\,i_0}Y$. Then $\Delta_\ell=i(\ell)-i_0\le\Delta_{\max}$ and $Y_{i(\ell)}=J_g^{\Delta_\ell}H$, so every band field is a function of the one variable $H$:

$$
\sum_{\ell\in L(U)}f_\ell(Y_{i(\ell)})=\sum_{\ell\in L(U)}f_\ell\big(J_g^{\Delta_\ell}H\big). \tag{6.18}
$$

The lowest index is used because $J_g^{\Delta}$ with $\Delta\ge0$ maps the torus to itself, while $J_g^{-1}$ has non-integer entries and does not. The identity (6.18) changes the representation only, not the physical values.

Lemma 6.2 records what this costs. The derivative factors of $H\mapsto Y_i$ are bounded because $\Delta_\ell$ is. A rectangle $R_\gamma$ on the band torus has $|\det J_g|^{\Delta}=14^{\Delta}$ disjoint preimages on the common torus. Haar averages agree,

$$
\int_{\mathbb T^2}f(J_g^\Delta H)\,dH=\int_{\mathbb T^2}f(Y_i)\,dY_i, \tag{6.19}
$$

since a character of frequency $n$ pulls back to frequency $(J_g^\Delta)^{\mathsf T}n$, which is zero only for $n=0$. In Lean this is [[NavierStokes.TorusAverages.squareAverage_covering_iterate]], stated for unit-square averages. I found no Lean statement of the $14^\Delta$ count itself.

On the common torus $c_{i_0}=T_g^{-\Delta}c_i$ and $M_{i_0}=\Lambda_g^{-\Delta}M_i$. Since $\Delta$ is bounded, no power of $\varepsilon$ changes.

::: details A path inside one lifted rectangle

A source built from several bands may differ at different preimages of one band torus point, so to integrate the pulse equation from $v=0$ I need a path that stays on one lifted rectangle. With $\lambda_t(w)=v_t\cdot w/(1+b_g^2)$ and $\eta_g(H)=\lambda_t(J_g^\Delta H-c_\gamma-k_{\rm copy})$,

$$
H_w=H+T_g^{-\Delta}\big(c_iw-v(H)\big)v_t \tag{6.21}
$$

has the same slow and transverse coordinates as $H$ and pulse coordinate $w$. A source is evaluated along $H_w$ without averaging over the other preimages, and a solution with zero initial data descends to the common torus. The coordinate change has $D_Hv=T_g^\Delta\lambda_t/c_i=O(S_*)$ and no power of $\varepsilon$ (6.22).

The functional $\lambda_t$ reads off the $v_t$ component: $\lambda_t(v_t)=1$ and $\lambda_t(v_r)=0$. The path moves $H$ only along $v_t$, so $\xi_g$ stays fixed, and $J_g^\Delta$ multiplies the step by $T_g^\Delta$, so the pulse coordinate moves from $v(H)$ to $w$.

:::

Lemma 6.3 counts labels. At a point, boundedly many labels are relevant. A mesh of size $S_*^{-3}$ has $O(S_*^3)$ positions on a bounded interval, so a compact chart set meets $O(S_*^9)$ boxes and a radial line $O(S_*^3)$. With the $14^{\Delta_{\max}}$ lifts this gives polynomial growth in $S_*$ for the radial integrals of section 8. Along a radial integration $q=q(z,t)$ is fixed, so the set of bands does not change.

## Coefficient bounds and their algebra

::: plain
The iteration sorts every quantity by its size in powers of {{c23.eps}}, allowing polynomial losses in $S_*$, into three {{c23.classes}}. Means and amplitudes also vanish at the edges of the annulus through a weight {{c23.zeta}} flatter than any power, and Proposition 6.6 says how products and derivatives move between classes.
:::

The flat edge weight on $X_a<X<X_b$ is

$$
\zeta(X)=\exp\Big(-\frac{a_a}{\log^2(X/X_a)}-\frac{a_b}{\log^2(X_b/X)}\Big),\qquad\delta(X)=\min\{1,\log(X/X_a),\log(X_b/X)\}, \tag{6.23}
$$

so $\zeta^b\delta^{-N}\to0$ faster than any power at either edge, for every $b>0$. Here $a_a,a_b>0$ are fixed. Near the lower edge $\zeta^b\approx\exp(-ba_a/\delta^2)$, and $e^{-c/\delta^2}$ beats any $\delta^{-N}$, so derivatives that bring down inverse powers of $\delta$ never destroy the vanishing at the edges.

Three classes record sizes. Each allows every fixed derivative to cost a polynomial in $S_*$ and a power of $\delta^{-1}$:

- $f\in\mathcal M_\alpha$ (mean coefficients, Definition 6.4): $\partial_\theta f=0$, $|\partial^If|\le C\varepsilon^\alpha S_*^{b}\zeta\delta^{-d}$.
- $F(Z,T)\in\mathcal S_\alpha$ (radial moments): $|\partial^I_{Z,T}F|\le C\varepsilon^\alpha S_*^{b}$.
- $a_{\gamma,m}\in\mathcal W_\alpha$ (wave amplitudes, Definition 6.5): supported in the labelled domain, with $|\partial^Ia_{\gamma,m}|\le C\varepsilon^\alpha S_*^{b}\sqrt\zeta\,\delta^{-d}P_v$ for an envelope $0<P_v\le1$.

The derivatives $\partial^I$ run over the chart variables and the two coordinates of $H$, with constants uniform in band, label and point. Amplitudes carry $\sqrt\zeta$ because a wave enters the stress quadratically, so a product of two amplitudes carries $\zeta$, the weight of a mean coefficient. The envelope $P_v$ records the decay of a pulse in fast time, (7.12) of the paper.

The wave phase is $\Phi_\gamma=p_\gamma\theta+\phi_\gamma$ with $k=\lceil\varepsilon^{-1/2}\rceil$ and $kp_\gamma\in\mathbb Z\setminus\{0\}$ (6.27), and a wave is $\sum a_{\gamma,m}e^{ikm\Phi_\gamma}$ over a finite harmonic set. The integrality of $kp_\gamma$ makes each harmonic single valued in $\theta$ with zero angular average. The wave number $k$ is of order $\varepsilon^{-1/2}$ so that the viscous term $\varepsilon k^2$ is of order one: [[NavierStokes.ChartScales.carrier_viscosity_bounds]] proves $1\le\varepsilon k^2\le4$.

Proposition 6.6 is the algebra. Products add exponents, $\mathcal M_\alpha\mathcal M_\beta\subset\mathcal M_{\alpha+\beta}$ and $\mathcal M_\alpha\mathcal W_\beta\subset\mathcal W_{\alpha+\beta}$ (6.30). Two harmonics of one label multiply to a wave of harmonic $m+m'$, or to a mean coefficient if $m+m'=0$ (6.31). The weights work because $\sqrt\zeta\cdot\sqrt\zeta=\zeta$ and $P_v^2\le P_v$. Distinct labels give $(\partial^Iw_\gamma)(\partial^Jw_{\gamma'})=0$ after the time cutoff, by Lemma 6.1. The operators shift exponents as follows:

$$
\partial_{R,Z,T}:\ \mathcal C_\alpha\to\mathcal C_\alpha,\quad D_r:\ \mathcal C_\alpha\to\mathcal C_{\alpha-\kappa_s},\quad D_z=\varepsilon\partial_Z:\ \mathcal C_\alpha\to\mathcal C_{\alpha+1},\quad c_{i_0}N_{i_0}:\ \mathcal C_\alpha\to\mathcal C_\alpha,\quad-\varepsilon\partial_T:\ \mathcal C_\alpha\to\mathcal C_{\alpha+1}. \tag{6.32}
$$

The loss $\kappa_s=10^{-5}$ under $D_r$ is the price of the fast radial term $M_iL_i$, and every other operator keeps or gains its exponent. [[NavierStokes.ChartScales.kappa_small]] records the bound $\kappa_s\le1/200$ that every cycle estimate assumes.

::: details Reading (6.32) off (6.6)

The class bounds already allow $\partial_R$, $\partial_Z$, $\partial_T$ and $\partial_H$ at polynomial cost in $S_*$. The operators $D_z$ and $-\varepsilon\partial_T$ carry an explicit $\varepsilon$, and $c_{i_0}N_{i_0}$ has coefficient at most $1/S_*$. Only $D_r$ carries a negative power, through $M_i\le\varepsilon^{-\kappa_s}S_*^{-\rho_g}$.

:::

## Worked example: the scales at $\ell=40$

Take $h=1/200$ and the band $\ell=40$. Then $Q=2^{-40}$, $\varepsilon=2^{-0.2}=0.8706$ and $S_*=1600$, so the small parameter is still far from small. The covering index is

$$
i(40)=\Big\lfloor\frac{40.2\log2-\log1600}{\log(4+\sqrt2)}\Big\rfloor=\Big\lfloor\frac{27.865-7.378}{1.689}\Big\rfloor=\lfloor12.13\rfloor=12.
$$

So $c_{12}=T_g^{12}2^{-40.2}=5.024\times10^{-4}$ and $c_{12}S_*=0.804$, inside the interval $[1/T_g,1]=[0.185,1]$ of [[NavierStokes.ChartScales.timeCoefficient_bounds]]. The radial coefficient is $M_{12}=\Lambda_g^{12}Q^{d_r/2}=0.01394$ against $\varepsilon^{-\kappa_s}S_*^{-\rho_g}=0.0158$, a ratio $0.88$ inside $[1/\Lambda_g,1]$. The wave number is $k=\lceil0.8706^{-1/2}\rceil=2$, and the viscous factor is $\varepsilon k^2=3.48$, inside $[1,4]$.

At $\ell=41$ the index is still $12$ while $Q$ halves, so $c_{12}S_*$ drops to $0.421$, still inside its Lean interval. The factor $T_g$ of slack in (6.6) absorbs this jump of the floor.

::: details The gap at this band

The Lean budget is $(2.7864+3.2189)/1.689=3.556$, with $4(1+h)\log2=2.7864$ and $2\log5=3.2189$, so [[NavierStokes.SlotColoring.nativeGap]] gives $\lceil3.556\rceil+1=5$ for every $\ell\ge1$. A band rectangle then has at most $14^5=537824$ lifts on the common torus, a number independent of the band.

:::
