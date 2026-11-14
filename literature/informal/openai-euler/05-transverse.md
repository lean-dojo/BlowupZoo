# The transverse inverse

## What it does and why it is needed

The oscillating part of each order of the expansion is governed by a second linear problem. For a
force $f(t, y, \theta)$ of mean zero in $\theta$, find a velocity coefficient $A$ and a pressure
coefficient $\pi$ with
[(3.29), p. 16](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=16)

$$
A_t + M A + m \, \partial_\theta \pi = f, \qquad m \cdot A = 0 .
$$

The constraint $m \cdot A = 0$ is incompressibility at leading order: in $\tilde d \cdot W$ the largest
term is $k \, m \cdot \partial_\theta W$. The pressure term $m \, \partial_\theta \pi$ plays the role of
its Lagrange multiplier. Notice what the problem does not contain once the pressure is
eliminated, as it is below: derivatives of the unknown in $y$ or in $\theta$. It is a problem in
time at each point $(y, \theta)$, with coefficients that do not depend on $\theta$. That is why the
solution keeps the spatial support of the force and its zero mean, and it is why the primary
$v$, which solves the same equation with $f = 0$, can be localized by a cutoff.

## The idea: two intervals

The time interval is split at the activation time $t_0$ of the packet.

*On the history $[0, t_0]$*, when $t_0 > 0$, the problem is again a boundary value problem for a
displacement. Seek $\xi(t) \in \mathbb{R}^2$ vanishing at $0$ and at $t_0$, put $\eta = F R_\perp \xi$, and
require
[(3.27), p. 16](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=16)

$$
\int_0^{t_0} ( \eta_t \cdot \zeta_t - H \eta \cdot \zeta ) \, dt = - \int_0^{t_0} f \cdot \zeta \, dt
\qquad \text{for all } \zeta = F R_\perp b, \ b(0) = b(t_0) = 0 .
$$

Since $\eta$ vanishes at an endpoint, $\int |\eta|^2 \le \tfrac12 t_0^2 \int |\eta_t|^2$, and the
upper bound $H \le K_+ I$ with $K_+ t_0^2 \le 1$ gives

$$
\int_0^{t_0} ( |\eta_t|^2 - H \eta \cdot \eta ) \, dt \ge \tfrac12 \int_0^{t_0} |\eta_t|^2 \, dt .
$$

So the form is coercive and the problem has a unique solution. This is the same use of the upper
bound on the pressure Hessian as in the mean inverse, now for a two-component unknown at each
point. Integrating by parts with $F_{tt} = -HF$ gives the strong equation
$K_R \, \xi_{tt} = R_\perp^T F^T ( f - 2 F_t R_\perp \xi_t )$ with $K_R = R_\perp^T F^T F R_\perp$, and
the velocity is $A = F R_\perp \xi_t$.

*After $t_0$*, write $A = F R_\perp a$ and solve the first-order equation
$K_R \, a_t + 2 R_\perp^T F^T F_t R_\perp \, a = R_\perp^T F^T f$ forward, from $a(t_0) = \xi_t(t_0)$, or
from zero when $t_0 = 0$. The forward equation is where the wave grows, and it is estimated with
hypothesis 3 of Section 3: the propagator from $s'$ to $t$ is bounded by $P^{c_0} g(t) / g(s')$, so

$$
\sup_{t_0 \le t \le S} \frac{\| a(t) \|}{g(t)} \le P^{c} \Big( \| a(t_0) \| + \int_{t_0}^{S} \frac{\| f(t) \|}{g(t)} \, dt \Big) .
$$

No Gronwall factor exponential in the size of $M$ appears. This matters: the shear of the parent is
large, and the scale choices of the iteration never ask the frequency to dominate an exponential
of the data.

In both intervals the residual $f - A_t - M A$ is orthogonal to the columns of $F R_\perp$, which span
$m^\perp$. So it is parallel to $m$, and its coefficient defines the pressure:
$\partial_\theta \pi = (m \cdot f - 2 \, m \cdot M A) / D_m$.

## The curl correction

The coefficient $A$ satisfies $m \cdot A = 0$ but not the full constraint $\tilde d \cdot A = 0$. The
remedy is algebraic. Put

$$
Q_A = - \partial_\theta^{-1} \Big( \frac{m \times A}{D_m} \Big), \qquad C_A = d \times Q_A ,
$$

where $\partial_\theta^{-1}$ is the primitive of mean zero. Then $m \times \partial_\theta Q_A = A$, and
$A + k^{-1} C_A = k^{-1} \, \tilde d \times Q_A$ is exactly divergence free. The correction $C_A$ enters
the expansion one order later.

## The statement

[§](lemmas.json#lemma-3-2b) is Lemma 3.2(b). Let the force have zero angle mean, spatial
support in $|y| \le 1/2$, and shift $d - 10$ with the profile $h = h_0$ on $[0, t_0]$ and
$h = h_0 \, g$ on $[t_0, S]$. Then $A$, $A_t$, $\pi$, $Q_A$, $C_A$, $C_{A,t}$ and $d \pi$ have shift
$d$ with the profile $h$; $A$ is transverse; all these fields have zero angle mean; and they are
supported in every closed set that contains the support of the force at all times. The growth
constant $R = P^c$ does not depend on $d$.

The profile is the point of the statement. Before $t_0$ the bound is flat, and after $t_0$ it grows
exactly like $g$, the growth of the primary wave. So a correction is never larger, relative to the
primary, than its force was.

A prescribed endpoint is reduced to this case. To have $\xi(t_0) = \xi_T$ instead of zero, write
$\xi = \xi_0 + t \, \xi_T / t_0$; then $\xi_0$ vanishes at both ends and solves the same problem
with the force $f - 2 F_t R_\perp \xi_T / t_0$. With $f = 0$ this is the history of the primary $v$.

In Lean there are three sets of bounds, one for each use: a forced coefficient with $t_0 > 0$, a
forced coefficient with $t_0 = 0$, and the primary with its prescribed endpoint. Each has six
estimates, for $A$, $A_t$, $\pi$, $\nabla_y \pi$, $C_A$ and $C_{A,t}$, each with an explicit
amplitude. For $t_0 > 0$ a force of shift $d$ gives the first three at shift $d + 3$ and the last
three at shift $d + 4$. The primary has the same shifts, counted from its terminal datum. For
$t_0 = 0$, from a force and an initial datum of shift $d$, the shifts are $d + 1$ and $d + 2$.
As for the mean inverse, the Lean proof first removes the Hessian from the form: by the Jacobi
equation and one integration by parts it equals
$\int_0^{t_0} ( F R_\perp \xi_t \cdot \zeta_t - F_t R_\perp \xi_t \cdot \zeta ) \, dt$.

**Lean.** For $t_0 > 0$:
[`Euler.TransversePacketJoin.Budget.velocity_bound`](../../../Euler/Transverse.lean#L187),
[`Euler.TransversePacketJoin.Budget.derivative_bound`](../../../Euler/Transverse.lean#L201),
[`Euler.TransversePacketJoin.Budget.pressure_bound`](../../../Euler/Transverse.lean#L272),
[`Euler.TransversePacketJoin.Budget.pressure_gradient_bound`](../../../Euler/Transverse.lean#L292),
[`Euler.TransversePacketJoin.Budget.corrector_bound`](../../../Euler/Transverse.lean#L303),
[`Euler.TransversePacketJoin.Budget.corrector_time_bound`](../../../Euler/Transverse.lean#L320),
the six estimates of Lemma 3.2(b). For $t_0 = 0$ and for the primary, the first of the six:
[`Euler.TransversePacketForward.Budget.velocity_bound`](../../../Euler/Transverse/Packets/Forward/FullBounds.lean#L125),
[`Euler.TransversePacketPrimary.Budget.velocity_bound`](../../../Euler/Transverse/Packets/Primary/Bounds/FullBounds.lean#L79).
The construction:
[`Euler.TransverseFixedSpaceInverse.fixedFrameOperator_coercive`](../../../Euler/Transverse/Fixed/SpaceInverse.lean#L150),
coercivity of (3.27);
[`Euler.TransverseFixedSpaceInverse.fixedFrameSolver`](../../../Euler/Transverse/Fixed/SpaceInverse.lean#L171),
its inverse;
[`Euler.TransverseFixedSpaceInverse.fixedFrameOperator_eq_momentum`](../../../Euler/Transverse/Fixed/SpaceInverse.lean#L121),
the form without the Hessian;
[`Euler.TransverseStrongEquation.exists_strong_of_weak_momentum`](../../../Euler/Transverse/Strong/Equation.lean#L229),
the strong equation (3.28);
[`Euler.TransverseNormalResidual.physical_velocity_balance`](../../../Euler/Transverse/Strong/NormalResidual.lean#L80),
the residual parallel to $m$ and the pressure;
[`Euler.TransverseForwardInverse.generator`](../../../Euler/Transverse/Forward/Inverse.lean#L49),
the forward equation (3.30);
[`Euler.TransversePacketJoin.equation`](../../../Euler/Transverse/Packets/Joined/Fields/Equation.lean#L56),
the equation (3.29) on $[0, S]$ across $t_0$;
[`Euler.TransversePacketJoin.vector_tangent`](../../../Euler/Transverse/Packets/Joined/Provider.lean#L46),
$m \cdot A = 0$;
[`Euler.TransversePacketJoin.velocityPath_supported`](../../../Euler/Transverse/Packets/Joined/Support.lean#L100)
and
[`Euler.TransversePacketJoin.velocityPath_mean_zero`](../../../Euler/Transverse/Packets/Joined/Support.lean#L107),
support and zero mean;
[`Euler.TransversePacketEndpoint.velocityPath`](../../../Euler/Transverse/Packets/Matching/Endpoint.lean#L65),
the velocity for a prescribed endpoint.

**Code.** [`Euler/Transverse/`](../../../Euler/Transverse),
[`Euler/Transverse.lean`](../../../Euler/Transverse.lean).

**Paper.** [§3.4, pp. 16–19](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=16);
[Lemma 3.2, p. 17](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=17).
