# The limiting datum and its finite lifespan

## What it does and why it is needed

The iteration gives infinitely many solutions with different initial data. The theorem needs one
datum. This section takes the limit of the initial velocities, and shows that the solution from
the limit cannot exist on the whole base interval $[0, S_{\mathrm{base}}]$. Nothing here is hard
once the two bounds of Section 8 on the initial increment and the scales of Section 10 are in
hand, and that is the point: all the difficulty was put into making the increments small.

## The limit of the initial data

At a normal stage $j$ the initial velocity changes by $u_{\mathrm{high}, 0} + u_{\mathrm{mean}, 0}$. Insert
the scales into the bounds (3.17) of Section 8, with $\alpha_j \le P_j^c e^{-b x_{j-1}}$ from
Section 9. For every fixed $m$ the logarithms of the two $H^m$ norms are at most
[(6.1) and (6.2), p. 54](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=54)

$$
- b \, x_{j-1} + \frac{m \, x_{j-1}}{j^2} + \frac{m \, x_{j-1}}{j^{7/2}} + C_m \log P_j
\qquad \text{and} \qquad
- \frac{2 \, x_{j-1}}{j^2} + \frac{m \, x_{j-1}}{j^{7/2}} + C_m \log P_j .
$$

In the first, the exponential smallness of the amplitude beats the $m$ derivatives at frequency
$k_j$ and at scale $\ell_j$. In the second there is no frequency to pay, because the mean part does
not oscillate, and $k_j^{-2}$ beats the scale $\ell_j^{-m}$ since $j^{-2} \gg j^{-7/2}$. Since
$\log P_j = o(x_{j-1} / j^2)$ both bounds are eventually below $-b x_{j-1} / 2$ and $-x_{j-1} / j^2$,
which are summable. So $U_j(0)$ is a Cauchy sequence in every $H^m$, and
[(6.3), p. 54](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=54)

$$
u_0 = \lim_{j \to \infty} U_j(0) \qquad \text{in every } H^m (\mathbb{R}^3)
$$

is smooth. It is divergence free and odd as a limit of such fields, and it is compactly supported
because all increments are: the oscillating ones in $|a| \le \ell_j / 2$, the mean ones in
$|a| \le 2$, and the base datum in a fixed ball. This is [§](lemmas.json#limit).

## Non-persistence

Let $T_\infty = \lim t_j$ be the accumulation time of the target times, and let $u$ be the maximal
smooth solution from $u_0$, with lifespan $T_*$. Suppose, for a contradiction, that $T_* > T_\infty$.
The strict inequality is the point of the hypothesis. It puts the closed interval $[0, T_\infty]$
inside the lifespan, so every Sobolev norm of $u$ is bounded on it; smoothness on the half-open
interval $[0, T_\infty)$, which already contains every target time, would give no such bound.
Compare $u$ with a late stage solution on $[0, t_j]$, where the latter exists. The difference
$w = U_j - u$ solves

$$
\partial_t w + u \cdot \nabla w + w \cdot \nabla u + w \cdot \nabla w + \nabla ( p_j - p ) = 0, \qquad \operatorname{div} w = 0 .
$$

Apply a derivative $\partial^I$ with $|I| \le 3$ and pair with $\partial^I w$ in $L^2$. Two terms
vanish. The principal transport term, in which all derivatives fall on $w$, is
$\langle \partial^I w, (u + w) \cdot \nabla \partial^I w \rangle = 0$, because $u + w$ is divergence
free; and the pressure term has zero inner product with the divergence-free field $\partial^I w$.
The commutators of the transport do not vanish. They are products in which at least one derivative
falls on $u$ or on the transporting $w$, and Sobolev product estimates bound those that contain
$u$, together with the term $w \cdot \nabla u$, by $C \| u \|_{H^4} \| w \|_{H^3}^2$, and those that
contain only $w$ by $C \| w \|_{H^3}^3$. Hence
[(6.5), p. 55](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=55)

$$
y' \le C_u \, y + C \, y^2, \qquad y(t) = \| w(t) \|_{H^3} ,
$$

where $C_u$ depends on $\sup_{[0, T_\infty]} \| u \|_{H^4}$, and not on $j$. While $y \le 1$ this gives
$y(t) \le y(0) \, e^{(C_u + C) T_\infty}$. Since $y(0) \to 0$ as $j \to \infty$, the right side is below
$1/2$ for large $j$, so there is no first time with $y = 1$ and the bound holds on all of
$[0, t_j]$: $\sup_{0 \le t \le t_j} \| U_j(t) - u(t) \|_{H^3} \to 0$. By the embedding
$H^3 \subset C^1$ the gradients at the origin at the time $t_j$ then differ by an amount that tends
to zero. But the gradient of $u$ is bounded on $[0, T_\infty]$, and the central gradients of the
stages tend to infinity. This is a contradiction, so $T_* \le T_\infty$. The argument does not
decide whether $T_* = T_\infty$ or $T_* < T_\infty$. With local existence,
which gives a positive lifespan,
[(6.6), p. 55](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=55)

$$
0 < T_* (u_0) \le T_\infty \le S_{\mathrm{base}} < \infty .
$$

The scales give $S_{\mathrm{base}} \le 1$, so the lifespan is at most one. This is
[§](lemmas.json#no-base).

## In Lean

The paper assumes that the solution lives past the accumulation time $T_\infty = \lim t_j$ and
concludes $T_* \le T_\infty \le S_{\mathrm{base}}$. The Lean proof assumes an evolution on all of
$[0, S_{\mathrm{base}}]$ and concludes $T_* \le S_{\mathrm{base}}$, which is the bound the theorem needs.
Each stage is compared with the hypothetical solution on its own horizon $[0, S_{j-1}]$, which lies
inside the base interval, and the gradient is read at the activation time $t_{j-1}$ of the stage.
The same comparison, started from an evolution on the horizon of one stage, gives
$T_* \le S_{j-1}$ for every $j$
([`lifespan_le_packet_horizon`](../../../Euler/Vorticity/Confinement/Horizons.lean#L77)). This is
the Lean form of $T_* \le T_\infty$, and [§](13-statement.md) uses it.
Local existence for $u_0$ is obtained as a limit of the stage solutions on a common interval, and
the lifespan is then a record `FiniteLifespan`: a time $T_* > 0$ such that an evolution from $u_0$
exists on $[0, T]$ for every $0 < T < T_*$ and on no $[0, T]$ with $T > T_*$. That none exists on
$[0, T_*]$ itself is proved in [§](12-continuation.md). The support of $u_0$ lies in the closed
ball of radius $2$.

**Lean.** [`EulerPacketInduction.initialDatum`](../../../Euler/Breakdown.lean#L151),
the datum $u_0$;
[`Euler.PacketInitial.highIncrement_summable`](../../../Euler/Breakdown/Limit/Convergence.lean#L73)
and
[`Euler.PacketInitial.meanIncrement_summable`](../../../Euler/Breakdown/Limit/Convergence.lean#L99),
the summability (6.1) and (6.2);
[`EulerPacketInduction.Stage.initialDataLimit_Hm`](../../../Euler/Breakdown/Limit.lean#L306)
and
[`EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum`](../../../Euler/Breakdown.lean#L155),
the convergence (6.3) in every $H^s$;
[`EulerPacketInduction.initialDatum_support`](../../../Euler/Breakdown.lean#L191),
the support;
[`EulerPacketInduction.initialDatum_divergence`](../../../Euler/Breakdown.lean#L186),
zero divergence;
[`EulerPacketInduction.Stage.exists_local_evolution`](../../../Euler/Breakdown/Limit/LocalExistence.lean#L69)
and
[`EulerPacketInduction.initialDatum_local`](../../../Euler/Breakdown.lean#L164),
local existence for $u_0$;
[`EulerPacketInduction.Stage.false_of_evolution`](../../../Euler/Breakdown/Limit.lean#L100),
the contradiction of §6.2 for a family of stages;
[`EulerPacketInduction.initialDatum_no_base`](../../../Euler/Breakdown.lean#L172),
no evolution of $u_0$ on $[0, S_{\mathrm{base}}]$;
[`EulerPacketInduction.initialDatum_finite_lifespan`](../../../Euler/Breakdown.lean#L198),
[`EulerPacketInduction.lifespan`](../../../Euler/Breakdown.lean#L208)
and
[`EulerPacketInduction.lifespan_le_base`](../../../Euler/Breakdown.lean#L211),
the lifespan with $0 < T_* \le S_{\mathrm{base}}$.

**Code.** [`Euler/Breakdown/`](../../../Euler/Breakdown),
[`Euler/Breakdown.lean`](../../../Euler/Breakdown.lean),
[`Euler/Outline.lean`](../../../Euler/Outline.lean).

**Paper.** [§6.1 and §6.2, pp. 54–55](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=54).
