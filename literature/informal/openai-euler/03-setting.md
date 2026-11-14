# The setting: a packet over a parent flow

This section fixes the coordinates and the norms in which one packet is built, and states what is
assumed of the parent. Nothing is proved here beyond bookkeeping, but every later estimate is
phrased in this language.

## Particle coordinates

Let $u$ be a smooth odd Euler velocity on $[0, S] \times \mathbb{R}^3$, with $0 < S \le 1$, and $p$ its
pressure. The particle map $X(t, a)$ solves $X_t = u(t, X)$, $X(0, a) = a$. It preserves volume, and
it fixes the origin because $u$ is odd. Fix a localization length $0 < \ell \le 1$, write a label as
$a = \ell y$, and put

$$
F = \nabla_a X, \qquad M = (\nabla u)(t, X), \qquad H = (\nabla^2 p)(t, X),
$$

all evaluated at the label $\ell y$. Differentiating the particle equation, and then Euler's
equation in the form $X_{tt} = -\nabla p(t, X)$, gives
[(3.6), p. 11](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=11)

$$
\det F = 1, \qquad F(0) = I, \qquad F_t = M F, \qquad F_{tt} = -H F .
$$

The last identity is the Jacobi equation of the flow: the pressure Hessian is the curvature that
accelerates the deformation. The pressure of the parent enters the two linear problems of the
construction only through this identity, which is why a bound on $H$ from above is enough for
their solvability and, in the Lean proof, also for their bounds ([§](04-mean.md)).

## The packet in lifted variables

The increment of the velocity is written $\ell \, W(t, y, \theta)$ at the point $x = X(t, \ell y)$,
and the increment of the pressure $\ell^2 q(t, y, \theta)$. The angle $\theta \in \mathbb{T} =
\mathbb{R} / 2\pi\mathbb{Z}$ is at first an independent variable. The physical fields are obtained
at the end by setting $\theta = k \, m_0 \cdot y$, for a fixed unit vector $m_0$ and a frequency $k > 0$;
we call this the restriction to the phase graph. With

$$
m = F^{-T} m_0, \qquad D_m = |m|^2, \qquad d_i = \sum_j (F^{-1})_{ji} \, \partial_{y_j}, \qquad
\tilde d = d + k \, m \, \partial_\theta, \qquad \kappa = k^{-1},
$$

the derivative with respect to $x / \ell$ of a restricted function is the restriction of $\tilde d$
applied to it, and the sum
of the parent and the increment solves Euler's equations as soon as
[(3.8), p. 12](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=12)

$$
W_t + M W + W \cdot \tilde d \, W + \tilde d q = 0, \qquad \tilde d \cdot W = 0
\qquad \text{on } \mathbb{R}^3 \times \mathbb{T} .
$$

So the whole construction happens on the cylinder $\mathbb{R}^3_y \times \mathbb{T}_\theta$. The
reason for lifting is that on the cylinder a derivative costs nothing, while on the phase graph it
costs a factor $k$.

The leading coefficient of $W$ is $\kappa A_1$ with $A_1 = \alpha \chi_1 v f_\delta$. Here
$\chi_1(y)$ is a fixed even cutoff, equal to one at the origin and supported in $|y| < 1/2$;
$f_\delta(\theta)$ is a fixed odd periodic profile of mean zero with
$f_\delta'(0) = \delta^{-1}$ and $-C \le f_\delta' \le \delta^{-1}$
[(3.4), p. 11](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=11);
and $v(t, y)$ is the *primary* transverse velocity. After an activation time $t_0 \in [0, S)$ it
solves the amplitude equation of Section 2,

$$
v_t = -M v + 2 m \, \frac{m \cdot M v}{D_m}, \qquad m \cdot v = 0 .
$$

Before $t_0$, when $t_0 > 0$, it comes from a displacement: $v = F R_\perp \xi_t$, where $R_\perp$ is
a $3 \times 2$ matrix whose columns are an orthonormal basis of $m_0^\perp$ and $\xi(t, y) \in
\mathbb{R}^2$ makes the action $\int_0^{t_0} (|\eta_t|^2 - H \eta \cdot \eta) \, dt$ of $\eta = F R_\perp \xi$
stationary, with $\xi(0) = 0$ and a prescribed constant endpoint $\xi(t_0) = \xi_T$,
$|\xi_T| \le P^{c_0}$. The interval $[0, t_0]$ is called the *history* of the packet. When $t_0 = 0$
there is no history, and $v(0)$ is prescribed as a constant unit vector in $m_0^\perp$. Prescribing the endpoint of the displacement is
what will make the packet small at time zero and growing after $t_0$.

## Factorial norms

All estimates use the Sobolev order $s = 6$ and count derivatives by ordered words $I$ in the
coordinate derivatives of $y$ and $\theta$:

$$
|f|_n = \sum_{|I| = n} \|\partial^I f\|_{H^s} .
$$

A bound of the form $|f|_n \le C R^n (n!)^2$ for all $n$ is a Gevrey bound of order two. Order two
is the right class because it contains compactly supported cutoffs and is closed under products and
under the linear inverses of the next two sections. To keep one growth constant $R$ through the
whole expansion, losses of derivatives are recorded as a *shift*: $f$ has shift $d$ with profile
$h(t) > 0$ when
[(3.1), p. 10](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=10)

$$
\sum_{|I| = n} \sup_t \, h(t)^{-1} \|\partial^I f(t)\|_{H^s} \le R^{n + d} \, ((n + d)!)^2 \qquad (n \ge 0).
$$

A derivative raises the shift by one, a product adds shifts and multiplies profiles, and a linear
inverse costs a fixed number of shifts. Since $(n + d)! \le 2^{n + d} \, n! \, d!$, a bound with shift
$d$ is a Gevrey bound with a constant that grows like $(d!)^2$; that growth is what limits the
number of orders of the expansion to a small power of $k$.

In Lean the right side is the function `majorant R d n`, and a statement "$f$ has shift $d$ with
amplitude $A$" is an inequality `block … n a ≤ A * majorant R d n` for all $n$, where `block` sums
the $H^q$ norms of the derivatives along words of length $n$.

## What is assumed of the parent

The packet estimates hold for every parent that satisfies three groups of hypotheses, with one
number $P \ge 2$ that bounds all the data and a fixed exponent $c_0$
([§3.2, pp. 12–13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=12)).

1. *Coefficient bounds.* The matrices $F$, $F^{-1}$, $F_t$, $F_{tt}$, $M$, $H$ have Gevrey bounds
   $P^{c_0} (P^{c_0})^n (n!)^2$ in $W^{s, \infty}$, the Gram matrices $F^T F$ and $R_\perp^T F^T F R_\perp$
   and the scalar $D_m$ are bounded below by $P^{-c_0}$, and $S^{-1}$, $\ell^{-1}$, $\delta^{-1}$ and,
   when $t_0 > 0$, $t_0^{-1}$ are at most $P^{c_0}$.
2. *One-sided bounds and coercivity.* For nonnegative numbers $K_+, B_e, B_c$: $H \le K_+ I$; the
   symmetric part of the initial gradient $M(0)$ is at least $-B_e I$ outside the ball
   $|\ell y| < r$ and at least $-B_c I$ inside it, with $0 < r < 1/4$; and
   $$
   \frac{K_+ S^2}{2} + B_e S + C_2 B_c r^3 S \le \frac12, \qquad L \ge C_1 B_c , \qquad 0 \le L \le P^{c_0} ,
   $$
   for a boundary coefficient $L$ and two dimensional constants $C_1, C_2$
   [(3.11), p. 12](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=12).
   The ball of radius $r$ is where earlier packets have made the initial gradient very negative; its
   small volume $r^3$ pays for the larger constant $B_c$.
3. *Propagation.* For $|y| \le 1/2$, the solution map of the amplitude equation from time $s'$ to
   time $t$, in the coordinates $A = F R_\perp a$, has norm at most $P^{c_0} g(t)/g(s')$ for a positive
   function $g$ on $[t_0, S]$ with $g(t_0) = 1$, and $\alpha$ and $\sup \alpha g$ are at most $P^{c_0}$.
   The function $g$ will be the growth of the wave; the hypothesis says that nothing grows faster.

The first two groups are properties of the parent alone. The third is what
[amplification](09-amplification.md) proves.

In Lean a parent is the record `Parent`: the displacement $X - \mathrm{id}$ on $[0, T]$ with two time
derivatives, the length $\ell$, and $\det \nabla X = 1$. The Gevrey bounds are derived from one
bound on the particle map, the *label bound*. The paper states it as
[(3.15), p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13):
for every $n \ge 0$,

$$
\sum_{|I| = n} \, \sup_{0 \le t \le S} \| \partial_a^I ( X - \mathrm{id}, \, X_t, \, X_{tt} ) \|_{H^s} \le K_h^{n + 1} (n!)^2 .
$$

The record `LabelData`, whose constant `K` plays the part of $K_h$, states less. It bounds the sum
over the words at each time, and each of the three fields $f = X - \mathrm{id}, X_t, X_{tt}$ by
itself:

$$
\sum_{|I| = n} \| \partial_a^I f(t) \|_{H^6} \le K^{n + 1} (n!)^2 \qquad (0 \le t \le S, \ n \ge 0),
$$

where the $H^6$ norm of a field is the sum of the $L^2$ norms of its derivative words of length at
most six. From here on, *the label bound with constant $K$* means this second form: it is what the
Lean proof assumes of a parent and what it proves of a child. The two forms are related as follows,
when both are read with the same norm of $H^6$. The form of the paper implies the second one with
$K = K_h$, because the norm of one field is at most that of the three together, and a supremum
of sums is at most the sum of the suprema. In the other direction a
factor is lost. There are $3^n$ words of length $n$ and three fields, and for nonnegative
$a_I(t)$

$$
\sup_t \sum_{|I| = n} a_I(t) \ \le \ \sum_{|I| = n} \sup_t a_I(t) \ \le \ 3^n \, \sup_t \sum_{|I| = n} a_I(t) ,
$$

so the second form gives (3.15) with $3 K$ in place of $K_h$; with $K$ itself it need not hold. This
conversion is a deduction on paper; no Lean theorem states it, and none is needed, because every
stage uses the bound in the second form on both sides.

The one-sided bounds are the record `LowBounds`, and its field `small` is the displayed
coercivity inequality. Lean asks no upper bound of $L$: the coefficient is a parameter of the
growth constant of the mean inverse. The record `Parent` is kinematic. It holds no velocity and
no pressure, and $M$ and $H$ are defined as $F_t F^{-1}$ and $-F_{tt} F^{-1}$.

**Lean.** [`Euler.ParentPacketFrames.Parent`](../../../Euler/Packets/Parent/Data/Frames.lean#L49),
the parent;
[`Euler.ParentPacketFrames.LabelData`](../../../Euler/Packets/Parent/Data/LabelData.lean#L43),
the label bound of a parent, in the second form above, with
[`Euler.PacketParentLabelBounds.HasLabelBound`](../../../Euler/Packets/Parent/Label/Budgets.lean#L42),
the bound for one field at one time;
[`Euler.ParentPacketFrames.LowBounds`](../../../Euler/Packets/Parent/Data/SourceData.lean#L46),
the one-sided bounds and (3.11);
[`Euler.Gevrey.majorant`](../../../Euler/Analysis/Gevrey/Basic.lean#L135),
the right side of (3.1);
[`Euler.SpatialCutoffs.innerCutoff`](../../../Euler/Analysis/Cutoffs/Spatial.lean#L174),
the cutoff $\chi_1$;
[`Euler.PeriodicProfile.profile`](../../../Euler/Analysis/Gevrey/PeriodicProfile.lean#L50),
the profile $f_\delta$;
[`Euler.PacketPrimaryFactorization.canonicalVelocity`](../../../Euler/Packets/Primary/Construction/Factorization.lean#L199),
the localized primary $\chi_1 v$.

**Code.** [`Euler/Packets/Parent/`](../../../Euler/Packets/Parent),
[`Euler/Packets/Coefficients/`](../../../Euler/Packets/Coefficients),
[`Euler/Packets/Cylinder/`](../../../Euler/Packets/Cylinder),
[`Euler/Packets/Grades/`](../../../Euler/Packets/Grades),
[`Euler/Packets/Time/`](../../../Euler/Packets/Time),
[`Euler/Packets/Scales/`](../../../Euler/Packets/Scales),
[`Euler/Packets/Terminal/`](../../../Euler/Packets/Terminal),
[`Euler/Packets/Primary/`](../../../Euler/Packets/Primary).

**Paper.** [§2.4, pp. 6–9](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=6);
[§3.1 and §3.2, pp. 10–13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=10).
