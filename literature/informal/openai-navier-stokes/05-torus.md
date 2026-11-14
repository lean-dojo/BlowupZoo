# The auxiliary torus

## What it does and why it is needed

The waves of Section 6 are small pulses, each living in a box of space and time, and the boxes
overlap. The average of a product of two different pulses would be an extra stress that nobody
asked for. The remedy is geometric: give the pulses one more variable in which overlapping pulses
are simply disjoint. The same variable does a second job. A pulse must vary fast in time, on the
scale of its own life, but it must not vary fast in the radius, because radial derivatives enter
the residual. A curve that winds around a torus at two very different rates gives both.

This step is the bookkeeping for everything that follows: the charts, the labels, the supports,
and the classes in which the sizes of all later corrections are measured.

## The evaluation map

Let $Y \in \mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$ be a new periodic variable. Fields are functions of
the physical variables and of $Y$, and the physical field is obtained by putting
[(6.3), p. 63](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=63)

$$
Y = v_r \, r^{d_r} + v_t \, t \pmod{\mathbb{Z}^2} .
$$

Here $v_r = (1, -b_g)$ and $v_t = (b_g, 1)$, with $b_g = \sqrt2 - 1$, are the eigenvectors of the
integer matrix

$$
J_g = \begin{pmatrix} 3 & 1 \\ 1 & 5 \end{pmatrix}, \qquad J_g v_r = \Lambda_g v_r, \quad J_g v_t = T_g v_t, \qquad \Lambda_g = 4 - \sqrt2 < T_g = 4 + \sqrt2 ,
$$

and $d_r$ is the exponent
[(6.2), p. 63](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=63)

$$
d_r = 2 \, \big( (1 + h) \, \rho_g - h \, \kappa_s \big) > 0, \qquad \rho_g = \frac{\log \Lambda_g}{\log T_g}, \qquad \kappa_s = 10^{-5} .
$$

The value of $d_r$ is chosen for the size of the radial derivative, which is computed below. An
integer matrix maps the torus to itself, so a function of
$J_g^i Y$ is again a function on the torus, and it varies faster: by the factor $T_g^i$ along $v_t$
and only by $\Lambda_g^i$ along $v_r$. By the chain rule a time derivative of the evaluated field
is $\partial_t + v_t \cdot \partial_Y$, and a radial derivative is $\partial_r + d_r r^{d_r - 1} \, v_r \cdot \partial_Y$.

The construction is organized in dyadic bands. In the band $\ell$ the scale $q$ is comparable to
$Q = 2^{-\ell}$, and one writes $\varepsilon = Q^h$ and $S_* = \ell^2$, and rescales radius, height
and time left to $R = r / Q^{1/2}$, $Z = z / Q^D$, $T = \tau / Q$
[(6.1), p. 62](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=62).
The band uses the variable $Y_i = J_g^i Y$ with the power
[(6.5), p. 63](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=63)

$$
i = i(\ell) = \Big\lfloor \log_{T_g} \frac{Q^{-1 - h}}{S_*} \Big\rfloor ,
$$

which is nonnegative for the large bands that the construction uses. By the definition of the
floor, $T_g^{-1} \, Q^{-1 - h} / S_* < T_g^{i} \le Q^{-1 - h} / S_*$. So in the rescaled variables
the fast time factor is $c_i = T_g^i Q^{1 + h}$, with $T_g^{-1} < c_i S_* \le 1$. For the radial
factor, $\Lambda_g^i = (T_g^i)^{\rho_g}$ by the definition of $\rho_g$, so
$\Lambda_g^i = c_i^{\rho_g} \, Q^{-(1 + h) \rho_g}$, and the choice of $d_r$ cancels this power of $Q$
up to $Q^{-h \kappa_s} = \varepsilon^{-\kappa_s}$
[(6.6), p. 63](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=63):

$$
M_i = \Lambda_g^i \, Q^{d_r / 2} = \varepsilon^{-\kappa_s} \, c_i^{\rho_g} \asymp \varepsilon^{-\kappa_s} \, S_*^{-\rho_g} .
$$

The term $-h \kappa_s$ of $d_r$ is deliberate. With the exponent $2 (1 + h) \rho_g$ the power of
$Q$ would cancel exactly. The paper keeps the small growth $\varepsilon^{-\kappa_s}$, and it is used
in both directions: a radial derivative loses this factor, and an integration by parts along the
radial direction of the torus gains $M_i^{-1} \le C \varepsilon^{\kappa_s} S_*^{\rho_g}$, which is what
makes the remainders of the radial inverse of Section 7 flat. So a pulse has a life of length
about $S_*$ in the rescaled time, and a radial derivative costs only the small power
$\varepsilon^{-\kappa_s}$. The exponents of the later sections are chosen to absorb this loss.

Later steps integrate along $v_r$ and along $v_t$ on the torus. On the Fourier mode $n \in
\mathbb{Z}^2 \smallsetminus \{0\}$ this divides by $v_r \cdot n$ or $v_t \cdot n$, and both satisfy
$|v \cdot n| \ge c / (1 + |n|)$ because $\sqrt2$ is a quadratic irrational
([(6.7), p. 64](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=64)).
So these inverses lose a fixed number of derivatives in $Y$ and nothing else.

## Labels and disjoint rectangles

Each pulse has a *label* $\gamma = (\ell, a, \sigma)$: a band $\ell$, a box $a$ of a grid in
$(R, Z, T)$ with mesh $S_*^{-3}$, and a sign $\sigma$, because the two pulse families of Section 6
come in pairs. The label carries a slow cutoff $\eta_\gamma$, the product of a cutoff in $q$ and a
cutoff of the box. The squares of the cutoffs add up to one on the annulus, which is what will
make the stresses of the pulses add up to the target. Write $K_\gamma$ for the support of
$\eta_\gamma$ in $(r, z, t)$.

In the torus the label receives a small rectangle with sides along the two eigenvectors,
$R_\gamma = \{ c_\gamma + \xi v_r + \eta v_t : |\xi|, |\eta| < r_0 \}$, and an enlarged one with $2 r_0$
in place of $r_0$. A pulse of the band $\ell$ is supported in the rectangle as a function of
$Y_{i(\ell)}$, that is, in the preimage $R_\gamma^{\mathrm{abs}, +}$ of the enlarged rectangle under
$Y \mapsto J_g^{i(\ell)} Y$.

**Lemma 6.1** ([Lemma 6.1, p. 65](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=65)).
There are centers $c_\gamma$ and one radius $r_0 > 0$, the same for all labels and bands, such
that the enlarged rectangles are injectively parametrized and

$$
\gamma \ne \gamma', \quad K_\gamma \cap K_{\gamma'} \ne \emptyset \quad \Longrightarrow \quad \overline{R_\gamma^{\mathrm{abs}, +}} \cap \overline{R_{\gamma'}^{\mathrm{abs}, +}} = \emptyset .
$$

Consequently, if each $F_\gamma$ is supported in $K_\gamma \times R_\gamma^{\mathrm{abs}, +}$, then
$F_\gamma F_{\gamma'} = 0$ for $\gamma \ne \gamma'$: where the slow supports meet the rectangles are
disjoint, and elsewhere one factor vanishes already. Only the harmonics of one and the same pulse
interact. [§](lemmas.json#lemma-6-1) has the Lean form.

*Idea of the proof.* Join two labels by an edge when their slow supports can meet. Such labels
are in bands at distance at most four, and a box meets boundedly many boxes of a nearby band, so
the graph has bounded degree and can be colored with finitely many colors. All labels of one
color get the same center. The powers $i(\ell)$ of two joined labels differ by at most a fixed
$\Delta_{\max}$, so it is enough that the finitely many centers satisfy
$c_\mu \ne J_g^\Delta c_\nu \pmod{\mathbb{Z}^2}$ for $0 \le \Delta \le \Delta_{\max}$, except for the
trivial case $\Delta = 0$, $\mu = \nu$
([(6.15), p. 66](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=66)).
Such centers exist. Each forbidden equality $c_\mu = J_g^\Delta c_\nu \pmod{\mathbb{Z}^2}$ is a
closed condition on the finite tuple of centers, and its set of solutions has empty interior.
For $\mu \ne \nu$ this is clear, since the equality determines $c_\mu$ from $c_\nu$. For a
self-pair, $\mu = \nu$ and $\Delta \ge 1$, the equality says $(J_g^\Delta - I) \, c_\nu \in \mathbb{Z}^2$,
and $J_g^\Delta - I$ is invertible because the eigenvalues $\Lambda_g^\Delta$ and $T_g^\Delta$ of
$J_g^\Delta$ are larger than one; so only finitely many points of the torus satisfy it. The
complement of finitely many closed sets with empty interior is open and dense, and so it contains
a tuple of rational points. Finally the conditions are finitely many and each is open, so they
persist on small rectangles around the centers, and that gives the radius.

## A common torus, and the classes

Fields of neighbouring bands are functions of different powers $J_g^{i} Y$. Near any point only
bands at distance at most four occur, so all of them can be written on the torus of the smallest
power, with bounded derivative factors, and with the same averages over the torus
([Lemma 6.2, p. 67](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=67)).

Sizes are recorded in three classes, at every order of differentiation
([Definition 6.4, p. 69](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=69)
and [Definition 6.5, p. 70](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=70)).
A mean coefficient is in $M_\alpha$ when each of its derivatives is bounded by
$C \, \varepsilon^\alpha \, S_*^{b} \, \zeta \, \delta^{-d}$, with the flat edge weight $\zeta$ and the edge
distance $\delta$ of Section 3. A wave amplitude is in $W_\alpha$ when the same holds with
$\sqrt{\zeta} \, P_v$ in place of $\zeta$, where $0 < P_v \le 1$ is the envelope of the pulse along its
life; the square root is there because the stress is quadratic in the waves. A function of
$(Z, T)$ is in $S_\alpha$ when its derivatives are bounded by $C \varepsilon^\alpha S_*^{b}$. Only the
exponent $\alpha$ of $\varepsilon$ matters in the end: powers of $S_* = \ell^2$ are logarithmic in
$Q$, and powers of $\delta^{-1}$ are absorbed by $\zeta$.

The rules are as one expects
([Proposition 6.6, p. 71](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=71)).
Exponents add under products, $M_\alpha M_\beta \subset M_{\alpha + \beta}$ and
$M_\alpha W_\beta \subset W_{\alpha + \beta}$. The product of two harmonics $m, m'$ of one label is a wave
with harmonic $m + m'$, or a mean coefficient when $m + m' = 0$. The rescaled derivatives preserve
the classes, except the radial one, which loses $\varepsilon^{-\kappa_s}$.

## In Lean

The comparisons of (6.6) are proved with explicit constants,
$1 / T_g \le c_i S_* \le 1$ and $1 / \Lambda_g \le M_i \, \varepsilon^{\kappa_s} S_*^{\rho_g} \le 1$,
for the bands $\ell \ge 4$, and the identity $M_i = \varepsilon^{-\kappa_s} c_i^{\rho_g}$ for every
band. The covering index is defined with the floor of the natural numbers, which is zero for a
negative argument:

$$
i(\ell) = \max \Big( 0, \ \Big\lfloor \log_{T_g} \frac{Q^{-1 - h}}{S_*} \Big\rfloor \Big) .
$$

The argument of the floor is $( \ell (1 + h) \log 2 - 2 \log \ell ) / \log T_g$. It is negative only
in the band $\ell = 3$, where $2^{3 (1 + h)} < 9$ for the small $h$ of the construction. So Lean's
index is the one of the paper in every band $\ell \ge 1$ except the third, where the formula of the
paper gives $-1$ and Lean has $0$. The paper uses large bands only.

The two choices that the paper leaves open are made explicitly, so the existence argument above
is not needed. A label is colored by its band
modulo $9$, the three coordinates of its box modulo $5$, and its sign, which gives
$9 \cdot 5^3 \cdot 2 = 2250$ colors. The centers are the points $c_\nu = \big( (\nu + 1) / ((m + 1) \, 6^{\Delta_{\max}}), \, 0 \big)$,
$\nu = 0, \dots, m - 1$, on the first axis, for $m$ colors. They work for an elementary reason: $J_g$ expands the sup norm by
at most $6$ and keeps the first coordinate positive and the second nonnegative, so all images
$J_g^n c_\nu$ with $n \le \Delta_{\max}$ stay in the unit square, where equality modulo $\mathbb{Z}^2$ is
equality; and $J_g^n$ with $n \ge 1$ moves a point of the first axis off it. The bound $\Delta_{\max}$
is also explicit. The classes are stated on an open strip as bounds of all orders; the support
conditions of the two definitions are kept as separate statements about the fields.

**Lean.** [`NavierStokes.PartitionedCovariance.exists_slotSystem`](../../../NavierStokes/Waves.lean#L461),
Lemma 6.1 for all labels;
[`NavierStokes.PartitionedCovariance.SlotSystem.wave_cross_zero`](../../../NavierStokes/Waves.lean#L623),
products of waves with different labels vanish;
[`NavierStokes.SlotGeometry.cover`](../../../NavierStokes/Torus.lean#L185),
the matrix $J_g$;
[`NavierStokes.ChartScales.radialExponent`](../../../NavierStokes/Torus/Charts/ChartScales.lean#L74),
the exponent $d_r$;
[`NavierStokes.SlotColoring.nativeIndex`](../../../NavierStokes/Torus/Coloring.lean#L169),
the covering index $i(\ell)$;
[`NavierStokes.ChartScales.timeCoefficient_bounds`](../../../NavierStokes/Torus/Charts/ChartScales.lean#L175)
and
[`NavierStokes.ChartScales.radialCoefficient_bounds`](../../../NavierStokes/Torus/Charts/ChartScales.lean#L205),
the two comparisons of (6.6), with
[`NavierStokes.ChartScales.radialCoefficient_eq`](../../../NavierStokes/Torus/Charts/ChartScales.lean#L194),
the identity $M_i = \varepsilon^{-\kappa_s} c_i^{\rho_g}$;
[`NavierStokes.DiophantineGraph.radial_reciprocal_bound`](../../../NavierStokes/Torus/Charts/DiophantineGraph.lean#L162)
and
[`NavierStokes.DiophantineGraph.time_reciprocal_bound`](../../../NavierStokes/Torus/Charts/DiophantineGraph.lean#L172),
the small divisors (6.7);
[`NavierStokes.SquaredPartition.dyadicMask_sum_sq`](../../../NavierStokes/Torus/Patches/SquaredPartition.lean#L387)
and
[`NavierStokes.SquaredPartition.physicalSlowMask_sum_sq`](../../../NavierStokes/Torus/Patches/SquaredPartition.lean#L500),
the squared partitions;
[`NavierStokes.SlotColoring.color_proper`](../../../NavierStokes/Torus/Coloring.lean#L155),
the coloring;
[`NavierStokes.SlotColoring.nativeIndex_gap`](../../../NavierStokes/Torus/Coloring.lean#L182),
the bound $\Delta_{\max}$ of (6.14);
[`NavierStokes.SlotGeometry.centers_avoid_covering`](../../../NavierStokes/Torus.lean#L283),
the conditions (6.15) for the explicit centers;
[`NavierStokes.SlotGeometry.exists_common_radius`](../../../NavierStokes/Torus.lean#L338)
and
[`NavierStokes.SlotGeometry.exists_oriented_slots`](../../../NavierStokes/Torus.lean#L439),
one radius for all colors and levels;
[`NavierStokes.TorusAverages.squareAverage_covering_iterate`](../../../NavierStokes/Torus/Averages.lean#L117),
averages agree under the covering (6.19);
[`NavierStokes.PhysicalWaveSum.downLift_jet_bound`](../../../NavierStokes/Waves/Physical/Sum.lean#L140),
the bounded derivative factors of Lemma 6.2;
[`NavierStokes.CommonCoverSolve.LinearData.copySolve_deck`](../../../NavierStokes/Torus/CommonCover/Solve.lean#L288),
a solve along a rectangle descends to the common torus;
[`NavierStokes.PhysicalWaveSum.waveRegion_card_le`](../../../NavierStokes/Waves/Physical/Sum.lean#L417),
boundedly many pulses at a point;
[`NavierStokes.WeightedClasses.MeanClass`](../../../NavierStokes/Analysis/Calculus/WeightedClasses.lean#L218)
and
[`NavierStokes.WeightedClasses.WaveClass`](../../../NavierStokes/Analysis/Calculus/WeightedClasses.lean#L222),
the classes $M_\alpha$ and $W_\alpha$;
[`NavierStokes.WeightedClasses.MemClass.bilinear`](../../../NavierStokes/Analysis/Calculus/WeightedClasses.lean#L317),
the product rule;
[`NavierStokes.WeightedClasses.MemClass.graphDerivative`](../../../NavierStokes/Analysis/Calculus/WeightedClasses.lean#L430),
the loss of the radial derivative;
[`NavierStokes.HarmonicFields.angularMean_product`](../../../NavierStokes/Torus/Harmonics/Fields/Basic.lean#L236),
the angular average of a product of two harmonics.

**Code.** [`NavierStokes/Torus/`](../../../NavierStokes/Torus),
[`NavierStokes/Torus.lean`](../../../NavierStokes/Torus.lean), and
[`NavierStokes/Actual/Carrier/`](../../../NavierStokes/Actual/Carrier), the supports for the data
chosen in Section 8.

**Paper.** [§6, pp. 62–72](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=62).
