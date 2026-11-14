# One packet: what the exact solution gives

## What it does and why it is needed

Sections 4 to 7 produce, for a parent that satisfies the hypotheses of Section 3 and a frequency
with $P^Q \le k^{\vartheta/100}$, an exact smooth odd Euler solution $u_{\mathrm{new}}$ on $[0, S]$.
The iteration does not look inside that construction again. It uses three conclusions about
$u_{\mathrm{new}}$, the three claims of Proposition 3.1
([Proposition 3.1, p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13)):
what its gradient and pressure Hessian are, to leading order; that its particle map is again
controlled, so that it can serve as a parent; and how large its initial increment is.
[§](lemmas.json#proposition-3-1) has the first two, and
[§](lemmas.json#proposition-3-1-initial) the third.

## Claim 1: the gradient and the pressure Hessian

At the point $x = X(t, \ell y)$, with $\theta = k \, m_0 \cdot y$,

$$
\begin{aligned}
\nabla u_{\mathrm{new}} - \nabla u &= \alpha \chi_1 \, v \otimes m \, f_\delta'(\theta) + O(k^{-1/4}), \\
\nabla^2 p_{\mathrm{new}} - \nabla^2 p &= - 2 \alpha \chi_1 \, (m \cdot M v) \, \frac{m \otimes m}{D_m} \, f_\delta'(\theta) + O(k^{-1/4}),
\end{aligned}
$$

uniformly in space and on $[0, S]$
[(3.13) and (3.14), p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13).
Both formulas come from the first order of the expansion. A derivative on the phase graph is
$\ell^{-1} \tilde d$ with $\tilde d = d + k \, m \, \partial_\theta$. Applied to the leading velocity
$\ell \kappa A_1 = \ell \kappa \, \alpha \chi_1 v f_\delta$, the part $k \, m \, \partial_\theta$ cancels the
factor $\kappa$ and gives $\alpha \chi_1 v \otimes m \, f_\delta'$; the part $d$ keeps the factor
$\kappa$. For the pressure, the leading coefficient is
$\pi_1 = -2 \alpha \chi_1 (m \cdot M v) D_m^{-1} \, \partial_\theta^{-1} f_\delta$, and two phase
derivatives of $\kappa^2 \pi_1$ give the displayed rank-one matrix. Everything else is smaller. For
the velocity, the rest of the expansion is of size $k^{-2} P^c$ in the weighted norm, and one graph
derivative leaves at most $k^{-1} P^c$. For the pressure, the other terms of the two derivatives of
$\kappa^2 \pi_1$ have at most one phase derivative, the oscillating remainder starts at order
$\kappa^3$, and the mean pressure, of order $\kappa^2$, has no phase derivative. The correction
contributes $P^c \Delta_k$. The frequency condition turns $k^{-1} P^c$ into $k^{-1/4}$.

These two formulas carry the mechanism of Section 2. The gradient increment is a rank-one matrix
in the directions $v$ and $m$, with the large factor $f_\delta'$ at phase zero. The Hessian increment
is a multiple of $m \otimes m$ whose sign is that of $-(m \cdot M v) f_\delta'$.

## Claim 2: the new particle map

Suppose the particle map of the parent obeys the label bound of Section 3 with a constant
$K_h \le k$. Then the particle map $X^{\mathrm{new}}$ of $u_{\mathrm{new}}$ obeys the label bound with
the constant $k^{C_*}$, $C_* = 10 (s + 2) = 80$: for each of the three fields
$f = X^{\mathrm{new}} - \mathrm{id}$, $X^{\mathrm{new}}_t$, $X^{\mathrm{new}}_{tt}$, every time
$0 \le t \le S$ and every $n \ge 0$,

$$
\sum_{|I| = n} \| \partial_a^I f(t) \|_{H^6} \le ( k^{C_*} )^{n + 1} (n!)^2 .
$$

This is the form in which the Lean proof states the claim. Its proof bounds the sum of the three
fields at each time by the right side, and the record of the child keeps the three bounds
separately. The form is weaker than the one of the paper on both sides. The paper assumes (3.15) with $K_h \le P^{c_0}$, which with the frequency
condition gives $K_h \le k$, and concludes
[(3.16), p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13):
the same bound for the sum over the words of the suprema over time, with the three fields in one
norm and the same constant $k^{C_*}$. By the comparison of Section 3, the hypothesis here follows
from (3.15), and the conclusion here gives (3.16) with $3 k^{C_*}$ in place of $k^{C_*}$. It does
not state (3.16) with $k^{C_*}$ itself. The iteration is not affected: a stage hands the bound to
the next packet in the form in which that packet assumes it.

The obvious proof, bounding the Lipschitz norm of the new velocity and exponentiating, would lose
the bound in powers of the frequency. The proof uses the structure of the packet instead. On the cylinder the corrected velocity $z = z^a + e$ defines the
transport field $b = (\kappa z, \, m_0 \cdot z)$, which is small, of size $2 k^{-1/2}$, with Gevrey
bounds. Its flow $\Phi$ is close to the identity with factorial bounds, by a composition estimate
whose combinatorial heart is the inequality $q! \prod_i j_i! \le n!$ for block sizes
$j_1 + \dots + j_q = n$
[(3.56), p. 31](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=31).
The flow preserves the phase graph, since $\tfrac{d}{dt} ( \theta - k \, m_0 \cdot y ) = m_0 \cdot z - k \kappa \, m_0 \cdot z = 0$
along it. So it restricts to a volume-preserving map $Y(t, \cdot)$ of the labels, and

$$
X^{\mathrm{new}} (t, a) = X (t, Y(t, a)) .
$$

The new particle map is the old one composed with a map that is close to the identity. Each
derivative of the restriction to the graph costs a factor $k$, which gives the growth constant
$k P^c$ and, after the frequency condition, $k^{C_*}$. No exponential of the frequency appears.

## Claim 3: the initial increment

Because the correction vanishes at time zero, the initial increment is the expansion at time zero.
It splits as $u_{\mathrm{high}, 0} + u_{\mathrm{mean}, 0}$: the oscillating coefficients $A_p$, $C_p$
restricted to the graph, supported in $|a| \le \ell / 2$, and the mean coefficients $B_p(0)$,
supported in $|a| \le 2$. For every fixed $m$
[(3.17), p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13)

$$
\| u_{\mathrm{high}, 0} \|_{H^m} \le \ell^{-m} \, \alpha \, k^m \, P^{c_m}, \qquad
\| u_{\mathrm{mean}, 0} \|_{H^m} \le \ell^{-m} \, k^{-2} \, P^{c_m} .
$$

The first bound has the factor $\alpha$ because every oscillating coefficient carries the profile
$\gamma$ of Section 6, which equals $\alpha$ at time zero; the factor $k^m$ is the cost of $m$
derivatives on the graph. The second has no such cost, since the mean part does not oscillate, and
it starts at order $\kappa^2$ because $B_1 = 0$. If $t_0 = 0$ and $L = 0$ the mean increment
vanishes. These two bounds are what [the limit](11-limit.md) sums: the amplitude $\alpha$ will be
exponentially small, and $k^{-2}$ is summable.

## In Lean

Claims 1 and 2 are one theorem for a packet with a history, $t_0 = \tau > 0$, and one for a packet
without, $t_0 = 0$. The data bound $P$ is a number `W` that bounds the times and their inverses,
the Gram lower bound, the radii and constants of the two inverses, $\delta^{-1}$ and the endpoint;
the frequency condition is the hypothesis `hfrequency`; and the conclusion is stated for the
normalized points, with $\chi_1 v$ as `canonicalVelocity`, $f_\delta$ as `profile δ` and the
coefficient $-2 \alpha \chi_1 (m \cdot M v) / D_m$ as `PacketPrimaryPressure.coefficient`. The theorems
also bound the displacement of $Y$ by $k^{-1/4}$, which the proposition does not state and the
iteration uses. The new parent is `Parent.child`, the composition $X \circ Y$, and its label
constant is $k^{80}$. The formula of the paper for $u_{\mathrm{high}, 0}$ as a curl when $t_0 = 0$
and $L = 0$ ((3.18)) is not stated in Lean; the iteration uses the supports, the two bounds and the
vanishing of the mean increment.

**Lean.** [`Euler.ParentPacketFrames.LabelData.joined_uniform_child`](../../../Euler/Packets.lean#L294),
Claims 1 and 2 for $t_0 > 0$;
[`Euler.ParentPacketFrames.LabelData.forward_uniform_child`](../../../Euler/Packets.lean#L394),
Claims 1 and 2 for $t_0 = 0$;
[`Euler.PacketTerminalDatum.initializedExactPhysicalVelocity_global_gradient_error`](../../../Euler/Packets/Exact/Global/Shear.lean#L196),
the error of (3.13);
[`Euler.PacketTerminalDatum.initializedExactPhysicalPressure_hessian_error`](../../../Euler/Packets/Exact/PressureError.lean#L183),
the error of (3.14);
[`Euler.PacketSourceFrequency.liftedAmplitude_small_of_costs`](../../../Euler/Packets/Scales/Uniform/FrequencyMargin.lean#L98),
the size $2 k^{-1/2}$ of the transport field;
[`Euler.PhysicalGraphFlowBounds.Data`](../../../Euler/Analysis/Physical/Graph/FlowBounds.lean#L90),
the transport field $b$ with its bounds, the data of the graph flow $Y$;
[`Euler.ParentPacketFrames.Parent.child`](../../../Euler/Packets/Child/Physical/Parent.lean#L190),
the new particle map $X \circ Y$;
[`Euler.PhysicalChildFields.exists_source_child_fields`](../../../Euler/Packets/Child/Physical/SourceBound.lean#L179),
the label bound of the child, at each time and for the sum of its three fields;
[`Euler.ParentPacketFrames.LabelData.child`](../../../Euler/Packets/Parent/Data/LabelData.lean#L132),
the label data of the child;
[`Euler.PacketInitial.Input.initial_bounds`](../../../Euler/Construction/Stage/InitialInput.lean#L233),
the bounds (3.17);
[`Euler.PacketInitial.Input.sameQ_initial`](../../../Euler/Construction/Stage/InitialInput.lean#L266),
the velocity of the packet at time zero is the sum of the two increments;
[`Euler.PacketTerminalDatum.initializedInitialHigh_support`](../../../Euler/Packets/Initialized/Initial.lean#L76)
and
[`Euler.PacketTerminalDatum.initializedInitialMean_support`](../../../Euler/Packets/Initialized/Initial.lean#L87),
the supports;
[`Euler.PacketTerminalDatum.forwardInitializedInitialMean_zero`](../../../Euler/Packets/Forward/InitialSupport.lean#L69),
the mean increment vanishes when $t_0 = 0$ and $L = 0$.

**Code.** [`Euler/Packets/Lifted/`](../../../Euler/Packets/Lifted),
[`Euler/Packets/Graph/`](../../../Euler/Packets/Graph),
[`Euler/Packets/Child/`](../../../Euler/Packets/Child),
[`Euler/Packets/Initial/`](../../../Euler/Packets/Initial),
[`Euler/Packets/Initialized/`](../../../Euler/Packets/Initialized),
[`Euler/Packets/Forward/`](../../../Euler/Packets/Forward),
[`Euler/Packets.lean`](../../../Euler/Packets.lean).

**Paper.** [§3.7, p. 30](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=30);
[§3.8, pp. 30–33](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=30);
[§3.9, p. 33](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=33).
