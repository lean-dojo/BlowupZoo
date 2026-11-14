# The scales and the iteration

## What it does and why it is needed

Sections 8 and 9 are conditional: a packet can be added to a parent that satisfies certain bounds,
and a wave grows in a parent that has a certain shear. This section chooses all sizes in advance so
that every stage satisfies the hypotheses of both, and runs the induction. Its output is the
sequence of exact solutions $U_j$ with the two properties of Section 2: central gradients that
tend to infinity, and initial increments that are summable in every Sobolev norm.

## The base flow and the first packet

The construction starts from an explicit datum. Fix an orthonormal basis $(p, q, n)$ and the
trace-free linear map $L_B$ with $L_B q = p + x_0^{-2} n$, $L_B p = L_B n = 0$, and put
[(5.1), p. 44](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=44)

$$
u_{B, 0}(a) = \operatorname{curl} \big( - \tfrac13 \, \chi_B(a) \, a \times L_B a \big) ,
$$

with an even compactly supported cutoff $\chi_B$ equal to one near the origin. This field is
smooth, odd, divergence free, compactly supported, and equal to $L_B a$ near the origin. Its local
Euler solution $U_B$ has factorial bounds on a fixed short interval, uniformly in $x_0 \ge 1$, by a
Gevrey energy estimate with a shrinking radius of the kind used in Section 7. Its central gradient
gives the parameters $a = 1$ and $\beta = x_0^{-2}$ of Section 9, but it has no large shear yet.

A first packet over $U_B$ creates the shear. It is Proposition 3.1 with activation time zero,
phase normal $m_0 = p$, initial amplitude direction $v(0) = q$, growth profile $g = 1$ and boundary
coefficient $L = 0$; no amplification is involved, and its initial increment is supported in a small
ball. The result $U_{J-1}$ has at the origin the gradient $M_B + h \, q p^T + E$ with
$h(0) = h_{J-1}$.

## The scales

Four constants $D_0, D_k, J, x_0$ determine everything
[(5.3), p. 46](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=46).
The scale parameter grows faster than geometrically, $x_{J-1} = x_0$ and $x_j = j^2 x_{j-1}$. The
first packet has shear $h_{J-1} = x_0^{D_0}$, frequency $k_{J-1} = x_0^{D_k}$, support scale
$\ell_{J-1} = r = x_0^{-D_0}$ and profile width $\delta_{J-1} = x_0^{-(D_0 + 10)}$. For a normal stage
$j \ge J$,

$$
\log h_j = \frac{x_{j-1}}{j^5}, \qquad \log k_j = \frac{x_{j-1}}{j^2}, \qquad
\log \delta_j^{-1} = \frac{x_{j-1}}{j^3}, \qquad \log \ell_j^{-1} = \frac{x_{j-1}}{j^{7/2}} .
$$

The pattern to notice is the ordering of the powers of $j$. The frequency is the largest scale
($j^{-2}$), so that it dominates every polynomial in the others, as the frequency condition
requires. The amplification factor $e^{b x_{j-1}}$ of Section 9 is larger still, with no power of
$j$ at all; this is what makes $\alpha_j k_j^m$ small for every fixed $m$. The shear is the
smallest ($j^{-5}$), yet $h_j \gg h_{j-1}^2$.

The constants are chosen in a fixed order: $D_0 = 1000$; then $D_k$, large against the exponent $Q$
of the frequency condition; then $J$, large enough that the normal-stage formulas satisfy the
frequency condition, the smallness condition (4.5) and the summability below; and $x_0$ last. The
time scales follow from the shears: with the widths $W_j = 3 x_j x_{j-1} / \sqrt{h_{j-1}}$, the base
interval is $[0, S_{\mathrm{base}}]$ with $S_{\mathrm{base}} = 2 W_J = 6 J^2 x_0^{2 - D_0/2}$, and
[(5.8), p. 48](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=48)

$$
t_j = t_{j-1} + \frac{x_j}{\sqrt{\beta \, a \, h_{j-1}}}, \qquad S_j = t_j + 2 W_{j+1} .
$$

The target times depend on the frame coefficients $a, \beta$ of the stage, so they are fixed as the
stages are built. They increase and stay below $S_{\mathrm{base}}$, the horizons $S_j$ decrease,
and $S_{\mathrm{base}} \le 1$.

## The invariant

The induction carries the following state at stage $j$
([§5.4, p. 48](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=48)).

- The parent $U_{j-1}$ and the older solution $U_{j-2}$ are smooth odd exact Euler solutions on
  $[0, S_{j-1}]$. At the origin the parent has the shear form of Section 9 with $B = M_{j-2}$,
  $|E| \le k_{j-1}^{-1/4}$ and $h(t_{j-1}) = h_{j-1}$.
- At activation $a$ and $\beta x_{j-1}^2$ lie in $[\tfrac12, 2]$, and for $j > J$ the conditions
  $\bar B_{pp} < 0$ and $\| \bar B \| \le \zeta h_{j-1}$ of Section 9 hold.
- $\| M_i \| \le C_M h_i$ and $\| H_i \| \le C_H h_i h_{i-1}$
  [(5.4), p. 46](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=46),
  and the one-sided bounds
  [(5.5), p. 46](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=46)
  $$
  \lambda_{\max} ( H_i ) \le K_B + 1, \qquad \operatorname{sym} M_i(0) \ge - B_c \ \text{ for } |x| < r, \qquad
  \operatorname{sym} M_i(0) \ge - B_e \ \text{ for } |x| \ge r ,
  $$
  with $B_c = C_M h_{J-1} + 2$ and the boundary coefficient $L = C_1 B_c + 1$.
- The particle map of $U_{j-1}$ obeys the label bound with $K_h = k_{j-1}^{C_*}$. The paper asks
  for it in the form (3.16); the Lean proof carries it in the form of Section 3, at each time and
  for each field, which is the form that the next packet assumes.

## The inductive step

Given the state at stage $j$, apply Proposition 4.1 with $h_* = h_{j-1}$,
$x_{\mathrm{prev}} = x_{j-1}$ and $x_{\mathrm{tar}} = x_j$. It gives the wave and its growth profile.
Set the amplitude so that the new shear at the target is $h_j$
[(5.18), p. 52](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=52),

$$
\alpha_j = \frac{\delta_j \, h_j}{|m(t_j, 0)| \, |v(t_j, 0)|} ,
$$

and apply Proposition 3.1 with $\ell_j, k_j, \delta_j$ and $L$. It gives the exact solution $U_j$ on
$[0, S_j]$. Then verify the state at stage $j + 1$:

- *The frame.* At the origin $\chi_1 = 1$ and $f_{\delta_j}' = \delta_j^{-1}$, so by Claim 1
  $M_j = M_{j-1} + h(t) \, q_2 p_2^T + E_j$ with $h(t_j) = h_j$ and $|E_j| \le k_j^{-1/4}$. The frame
  transfer of Section 9 gives the new $a$ and $\beta$; the relative changes of $a$ are summable, so
  the product of the ratios stays in $[\tfrac12, 2]$. The compression estimate and $h_j \gg h_{j-1}^2$
  give the two activation conditions.
- *The pressure.* Where $f_{\delta_j}' \ge 0$ the leading Hessian increment is negative semidefinite,
  by the pressure sign. Where $f_{\delta_j}' < 0$ it is at most $C \delta_j h_j h_{j-1}$, since
  $f_\delta' \ge -C$ and $\alpha_j |m| |v| \le C \delta_j h_j$. On the history and before $\tau = 1$,
  where the sign is not known, the increment is at most
  $b_j = C h_j h_{j-1} K_h^c \Theta^c \varepsilon^{-c} e^{-b x_{j-1}}$ by the size comparison. So
  [(5.15) and (5.16), p. 50](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=50)
  $$
  \lambda_{\max} ( H_j ) \le \lambda_{\max} ( H_{j-1} ) + C \delta_j h_j h_{j-1} + C b_j + k_j^{-1/4},
  $$
  with $\delta_j h_j h_{j-1} \le e^{- x_{j-1} / (2 j^3)}$ and $b_j \le e^{- b x_{j-1} / 2}$,
  and the sum of all these costs over all stages is less than one. The same costs bound the change
  of the initial gradient. This keeps the one-sided bounds, with the same constants, forever.
- *The sizes.* The increments of $M$ and $H$ are at most $C h_j$ and $C h_j h_{j-1}$, which with
  $h_j \gg h_{j-1}^2$ gives the two-sided bounds; the new particle map has the label bound with
  $K_h = k_j^{C_*}$ by Claim 2, in the same form; and the frequency condition at the next stage holds because
  $\log P_{j+1} / \log k_{j+1}$ is small
  [(5.12), p. 49](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=49).

The first normal stage $j = J$ is activated at time zero and has no history; the later ones have
the history $[0, t_{j-1}]$. At the target the leading increment $h_j q_2 p_2^T$ has norm $h_j$, so

$$
\| \nabla U_j (t_j, 0) \| \ge h_j - C_M h_{j-1} - k_j^{-1/4} \longrightarrow \infty .
$$

## In Lean

The scales are a record `Scales` that holds the constants $J$, $D_k$, $x_0$ together with every
inequality and every small series that the stages consume; [§](lemmas.json#scales) says
that such a record exists. The construction takes one by choice and never evaluates a constant.
The invariant is the record `Stage S n` for the paper's stage $j = J + n$;
[§](lemmas.json#stages) lists its fields. The inductive step is the definition
`Stage.successor`, which is `forwardNext` at $n = 0$ and `joinedNext` for $n \ge 1$, and the family
`packets` is defined by recursion. The gradient that tends to infinity is that of the parent
$U_{j-1}$ at its activation time $t_{j-1}$, at least $h_{j-1} / 2$ for $j > J$.

**Lean.** [`Euler.PacketInductionScales.exists_scales`](../../../Euler/Construction/Scales.lean#L221),
a choice of scales exists;
[`EulerPacketInduction.constructionScales`](../../../Euler/Construction.lean#L194),
the scales of the construction;
[`Euler.BaseDatum.velocity`](../../../Euler/Construction/Base/Euler/Data/Datum.lean#L77),
the base datum (5.1), with
[`Euler.BaseDatum.velocity_fderiv_plateau`](../../../Euler/Construction/Base/Euler/Data/Datum.lean#L116),
its gradient near the origin, and
[`Euler.BaseDatum.solutionLabelData`](../../../Euler/Construction/Base/Euler/Data/Input.lean#L80),
the factorial bounds of its solution;
[`Euler.BaseDatum.exists_firstPacketChoice`](../../../Euler/Construction/Base/FirstPacket/Choice.lean#L274),
the first packet;
[`Euler.PacketInductionScales.Scales.firstStage`](../../../Euler/Construction/Base.lean#L61),
the state at $j = J$;
[`EulerPacketInduction.Stage.forwardGuards`](../../../Euler/Construction/Stage/Guards.lean#L172)
and
[`EulerPacketInduction.Stage.joinedGuards`](../../../Euler/Construction/Stage/Guards.lean#L91),
the hypotheses of Proposition 4.1 at a stage;
[`Euler.ParentPacketFrames.exists_geometryForwardChoice`](../../../Euler/Construction/Parent/Geometry/ForwardChoice.lean#L194)
and
[`Euler.ParentPacketFrames.exists_geometryJoinedChoice`](../../../Euler/Construction/Parent/Geometry/JoinedChoice.lean#L106),
Proposition 3.1 applied at a stage;
[`EulerPacketInduction.Stage.forwardNext`](../../../Euler/Construction/Stage/Successor/Forward.lean#L239)
and
[`EulerPacketInduction.Stage.joinedNext`](../../../Euler/Construction/Stage/Successor/Joined.lean#L256),
the two inductive steps;
[`EulerPacketInduction.stages_time`](../../../Euler/Construction.lean#L171),
the target time (5.8);
[`EulerPacketInduction.stages_initial_step`](../../../Euler/Construction.lean#L177),
the initial velocity of the next stage;
[`EulerPacketInduction.Stage.gradient_lower`](../../../Euler/Construction/Stage/Growth.lean#L82)
and
[`EulerPacketInduction.packets_gradient_atTop`](../../../Euler/Construction.lean#L207),
the central gradients tend to infinity.

**Code.** [`Euler/Construction/`](../../../Euler/Construction),
[`Euler/Construction.lean`](../../../Euler/Construction.lean).

**Paper.** [§5, pp. 44–54](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=44).
