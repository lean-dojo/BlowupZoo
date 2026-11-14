# The expansion in inverse powers of the frequency

## What it does and why it is needed

The two inverses are now used to build an approximate solution of the lifted equation of Section 3
whose error is smaller than every power of $1/k$. A polynomially small error would not be enough:
the last correction of [the next section](07-correction.md) costs a factor that is exponential in
a power of the data bound $P$, and the frequency is only assumed to dominate powers of $P$. So the
expansion must run to an order that grows with $k$, and its bounds must be uniform in the order.
This is the reason for the factorial norms.

## The construction

Put $N_k = \lfloor k^{\vartheta} \rfloor$ with $\vartheta = 10^{-6}$ and $\kappa = 1/k$. For
$1 \le p \le N_k$ we look for transverse coefficients $A_p$ of mean zero in $\theta$ and
angle-independent coefficients $B_p$ with $d \cdot B_p = 0$, each $A_p$ with its potential $Q_p$ and
its curl correction $C_p = d \times Q_p$ as in Section 5, and set
[(3.34), p. 20](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=20)

$$
W^a = \sum_{p=1}^{N_k} \big( \kappa^p (A_p + B_p) + \kappa^{p+1} C_p \big), \qquad
q^a = \sum_{p=1}^{N_k} \big( \kappa^p \bar q_p + \kappa^{p+1} \pi_p \big) .
$$

By the identity $\kappa^p A_p + \kappa^{p+1} C_p = \kappa^{p+1} \tilde d \times Q_p$ the velocity $W^a$
is exactly divergence free, whatever the coefficients. The first order is the wave itself:
$B_1 = 0$, $\bar q_1 = 0$, $A_1 = \alpha \chi_1 v f_\delta$, and
$\pi_1 = -2 \, \partial_\theta^{-1} ( (m \cdot M A_1) / D_m )$. No force is needed at this order. The
wave solves the transverse problem of Section 5 with $f = 0$ on all of $[0, S]$, that is
$A_{1, t} + M A_1 + m \, \partial_\theta \pi_1 = 0$ and $m \cdot A_1 = 0$, so the coefficient of
$\kappa$ in the lifted equation vanishes.

The recursion starts at $p = 2$. Collect the velocity terms that multiply $\kappa^p$ in
$V_p = A_p + B_p + C_{p-1}$, with the conventions $C_0 = 0$, so that $V_1 = A_1$;
$V_{N_k + 1} = C_{N_k}$; and $V_p = 0$ for $p \le 0$ and for $p \ge N_k + 2$. Substituting into the
lifted equation and collecting the coefficient of $\kappa^p$ gives, for $2 \le p \le N_k$, the force
that $A_p + B_p$ must cancel
[(3.35), p. 20](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=20):

$$
f_p = - C_{p-1, t} - M C_{p-1} - d \pi_{p-1} - \sum_{\substack{i + j = p \\ i, j \ge 1}} V_i \cdot d V_j - \sum_{\substack{i + j = p + 1 \\ i, j \ge 1}} (V_i \cdot m) \, \partial_\theta V_j .
$$

Both sums run over indices $i, j \ge 1$. In the first one both indices are at most $p - 1$. In the
second one the index $p$ occurs only in the pairs $(1, p)$ and $(p, 1)$, and the pair $(1, p)$
contributes nothing because $V_1 \cdot m = A_1 \cdot m = 0$. So almost every term involves only lower
orders. The one exception is $-(B_p \cdot m) \, \partial_\theta A_1$,
which contains the mean coefficient of the current order and has mean zero. This dictates the order
of operations. First average the known part of $f_p$ over $\theta$ and solve the mean problem of
Section 4 for $B_p$. Then, with $B_p$ known, solve the transverse problem of Section 5 for $A_p$,
with the force $f_p$ minus its mean. On a history interval the displacement of each forced $A_p$
vanishes at both ends; when $t_0 = 0$ its initial value is zero.

Three properties come for free. All oscillating coefficients are supported in $|y| \le 1/2$,
because every term of the transverse force contains a factor supported there and the transverse
inverse keeps supports. The coefficients are smooth across $t_0$, because the history and forward
pieces solve the same first-order equation. And the parity of the parent is inherited: under
$(y, \theta) \mapsto (-y, -\theta)$ the velocities $A_p, B_p, C_p$ are odd and the pressures even,
by uniqueness of the two inverses.

## The key estimates

The bounds are proved by induction on $p$ with one growth constant $R = P^c$. With

$$
\gamma(t) = \begin{cases} \alpha, & t \le t_0, \\ \alpha \, g(t), & t \ge t_0, \end{cases}
\qquad H_0 = \max (1, \alpha, \sup \alpha g) ,
$$

the oscillating fields of order $p \ge 1$ have shift $a_p = 100 p - 80$ and profile
$\gamma \, H_0^{2p - 2}$, and the mean fields of order $p \ge 2$ have shift $b_p = 100 p - 140$ and
the constant profile $H_0^{2p - 2}$
[(3.39), p. 21](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=21).
At $p = 1$ there is no mean field to bound, since $B_1 = 0$ and $\bar q_1 = 0$; the formula for
$b_p$ would be negative there.
The induction step is a count: each product of two lower coefficients has a shift at most the sum
of theirs plus two, each inverse costs ten, and the numbers $100 p$ leave room. Two features of
the profile are worth noticing. Every oscillating coefficient carries the factor $\gamma$, hence
the small amplitude $\alpha$ at time zero; this will make the initial increment small. And the
hypothesis $\sup \alpha g \le P^{c_0}$ keeps $H_0$ polynomial, so the powers $H_0^{2p - 2}$ are
harmless against $\kappa^p$.

Since a shift $d \le 110 (p + 1)$ costs a factor $(d!)^2 \le (C N_k)^{220 (p + 1)}$, the coefficient
of order $p$ is bounded by $\big[ P^c (C N_k)^{300} \big]^{p + 1}$ times a Gevrey factor in the number
of derivatives. The choice of $\vartheta$ makes $300 \vartheta < 0.01$, and the frequency
condition

$$
P^Q \le k^{\vartheta / 100}
$$

[(3.12), p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13)
then gives $P^c (C N_k)^{300} \le k^{0.01}$. So each order gains a factor $k^{-0.99}$, and the
series is summable with room to spare. Summing derivative orders with the weights of the norm

$$
\| f \|_\rho = \sum_{n \ge 0} \frac{\rho^n}{(n!)^2} \, |f|_n , \qquad \rho = P^{-c} ,
$$

one obtains for the lifted velocity $z^a = \kappa^{-1} F^{-1} W^a$ and the transport coefficient
$b^a = (\kappa z^a, m_0 \cdot z^a)$ the bounds
[(3.44), p. 23](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=23)

$$
\| z^a \|_\rho + \| z^a_t \|_\rho + \| \nabla_{y, \theta} z^a \|_\rho \le P^c, \qquad \| b^a \|_\rho \le k^{-1} P^c + O(k^{-1.9}) .
$$

In these sums the first two orders are bounded separately, with shifts that do not depend on
$N_k$, and the orders $p \ge 3$ add up to $O(k^{-1.9})$. The second bound says that on the cylinder
the packet transports itself very slowly: the leading coefficient is transverse, $m_0 \cdot F^{-1} A_1 = m \cdot A_1 = 0$, so it does not move the angle at all.
Finally the orders $1, \dots, N_k$ of the residual cancel, the first by the amplitude equation and
the orders $2, \dots, N_k$ by the recursion, and what is left consists of the orders
$N_k + 1, \dots, 2 N_k + 2$. The normalized residual $r^a$ therefore satisfies
[(3.45), p. 23](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=23)

$$
\| r^a \|_\rho \le P^c \sum_{p = N_k + 1}^{2 N_k + 2} k^{1 - p + 0.01 (p + 1)} \le \exp ( -0.7 \, k^{\vartheta} \log k ) =: R_k .
$$

In Lean the coefficients are one recursive definition, and the cancellation of the orders up to
$N_k$ is a theorem about that recursion. The shifts of the coefficients are those of the paper,
$100 p - 80$ and $100 p - 140$. The two inverses spend only two to four of the ten shifts of an
order, and a spare shift absorbs their explicit amplitudes, which the budget bounds by the growth
constant $R$.

**Lean.** [`Euler.PacketProfileRecursion.profiles`](../../../Euler/Packets/Profile/Recursion/Basic.lean#L233),
the coefficients $A_p, B_p, C_p, \pi_p, \bar q_p$;
[`Euler.PacketSourceFrequency.truncation`](../../../Euler/Packets/Source/Scales/Frequency.lean#L56),
the length $N_k$;
[`Euler.PacketProfileRecursion.recursiveGrade_eq_zero`](../../../Euler/Packets/Residual/Cancellation.lean#L213),
the orders $2$ to $N_k$ of the residual vanish;
[`Euler.PacketProfileRecursion.recursive_residual_tail`](../../../Euler/Packets/Residual/Recursive.lean#L41),
the residual is the sum of the orders $N_k + 1$ to $2 N_k + 2$;
[`Euler.PacketCylinderField.ProfileBudget.exists_grade_forcings`](../../../Euler/Packets/Profile/Step/Budget.lean#L119),
the two forces of order $p$ with their bounds;
[`Euler.PacketCylinderField.ProfileBudget.step`](../../../Euler/Packets/Profile/Step/Budget.lean#L186),
the induction step of the bounds;
[`Euler.TransversePacketJoin.Budget.gradeBudget`](../../../Euler/Packets/Joined/GradeBounds.lean#L143),
the transverse bounds at each order;
[`Euler.PacketCylinderField.sourcePacket_normalized_bound`](../../../Euler/Packets/Source/PacketBounds.lean#L83)
and
[`Euler.PacketCylinderField.sourcePacket_normal_bound`](../../../Euler/Packets/Source/PacketBounds.lean#L95),
the bounds (3.44);
[`Euler.PacketCylinderField.sourceResidual_normalized_bound`](../../../Euler/Packets/Source/PacketBounds.lean#L114),
the residual bound (3.45).

**Code.** [`Euler/Packets/Profile/`](../../../Euler/Packets/Profile),
[`Euler/Packets/Known/`](../../../Euler/Packets/Known),
[`Euler/Packets/Potential/`](../../../Euler/Packets/Potential),
[`Euler/Packets/Pressure/`](../../../Euler/Packets/Pressure),
[`Euler/Packets/Residual/`](../../../Euler/Packets/Residual),
[`Euler/Packets/Finite/`](../../../Euler/Packets/Finite),
[`Euler/Packets/Tail/`](../../../Euler/Packets/Tail),
[`Euler/Packets/Field/`](../../../Euler/Packets/Field),
[`Euler/Packets/Joined/`](../../../Euler/Packets/Joined),
[`Euler/Packets/Source/`](../../../Euler/Packets/Source).

**Paper.** [§3.5, pp. 20–23](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=20).
