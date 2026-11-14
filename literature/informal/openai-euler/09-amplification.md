# Amplification and the next frame

## What it does and why it is needed

The packet construction assumed a growing wave: a primary velocity $v$ with a growth profile $g$
that dominates every other solution of the amplitude equation. This section supplies it, for a
parent whose gradient at the origin has a strong shear. It also proves the three geometric facts
that let the construction repeat: the pressure sign $m \cdot M v > 0$, the exponential separation
between the size of the wave at its start and at its target, and the form of the new frame at the
target. This is Proposition 4.1
([Proposition 4.1, p. 35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=35)),
[§](lemmas.json#proposition-4-1).

## The hypotheses

Two notions of Section 2 are used here for a general matrix function $B(t)$. A *ray* of $B$ is a
nonzero solution of $\dot m = -B^T m$. A *transverse velocity* of $B$ along a ray $m$ is a solution
of
[(4.1), p. 34](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=34)

$$
\dot v = -B v + 2 m \, \frac{m \cdot B v}{|m|^2}, \qquad m \cdot v = 0 .
$$

Three flows are in play at a stage: the *older* solution, the *parent*, which is the older solution
plus one packet, and the child to be built. The parent is a smooth odd Euler flow on $[0, S]$,
$0 < S \le 1$, with the particle map $X$ and the matrices $F, M, H$ of Section 3, a localization
length $\ell$ and an activation time $t_0 \in [0, S)$. The proposition assumes four things of it
([§4.1, pp. 34–35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=34)),
and it holds for every parent that satisfies them.

1. *The shear and its frame.* Let $B(t)$ be the gradient of the older solution at the origin, with
   $\| B \| \le C G_*$ and $\| \dot B \| \le C G_*^2$ for a number $G_* \ge 1$. Let
   $m_{\mathrm{old}}$ and $v_{\mathrm{old}}$ be a ray and a transverse velocity of $B$, and put
   $p = m_{\mathrm{old}} / |m_{\mathrm{old}}|$, $q = v_{\mathrm{old}} / |v_{\mathrm{old}}|$ and
   $n = p \times q$. This orthonormal frame moves with the older flow. On $[t_0, S]$ the gradient of
   the parent at the origin is
   [(4.3), p. 34](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=34)
   $$
   M(t, 0) = B(t) + h(t) \, q(t) \, p(t)^T + E(t), \qquad \| E \| \le E_*, \qquad h(t_0) = h_* , \qquad
   \frac{\dot h}{h} = - B_{pp} - B_{qq} ,
   $$
   where $B_{ij} = i \cdot B j$. The last identity is a hypothesis, not a normalization. It says that
   $h = c \, |m_{\mathrm{old}}| \, |v_{\mathrm{old}}|$ for a constant $c$, because
   $\tfrac{d}{dt} \log |m_{\mathrm{old}}| = - B_{pp}$ and $\tfrac{d}{dt} \log |v_{\mathrm{old}}| = - B_{qq}$:
   the shear is the leading gradient of the previous packet, whose size is the product of the
   lengths of its ray and its velocity. This ties the shear to the frame. With $\| B \| \le C G_*$ it
   keeps $h$ within a factor $1 + O(\varepsilon \Theta G_*)$ of $h_*$ on the whole interval below. A
   large $h$ with $h(t_0) = h_*$ and a small $E$ would not be enough: $h$ could leave the scale
   $h_*$ at once, and the frozen system of Step 3 would not describe the parent.
2. *The particle map.* A number $K_h \ge 2$ bounds $X - \mathrm{id}$, $X_t$ and $X_{tt}$ as in
   (3.15) of Section 3. This gives bounds $K_h^c$ for $F$, $F^{-1}$, $F_t$, $F_{tt}$, $M$, $H$
   and their first derivatives in the label. The hypothesis serves to compare the labels of the
   packet with the central one: at the label $\ell y$ with $|y| \le 1/2$ the gradient of the
   parent differs from $B + h \, q p^T$ by at most $E_* + \ell K_h^c$.
3. *The scales.* Two numbers of the older gradient are frozen at the activation time
   [(4.4), p. 35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=35):
   $$
   a = B_{pq}(t_0) \in [\tfrac12, 2], \qquad \beta = \frac{B_{nq}(t_0)}{a}, \qquad \varepsilon = \sqrt{a / h_*}, \qquad
   \tau = \frac{a (t - t_0)}{\varepsilon}, \qquad x = \sqrt{\beta} \, \tau .
   $$
   The tilt is positive and small, $0 < \beta \le \beta_0$ for an absolute constant $\beta_0$, and
   it is comparable to $x_{\mathrm{prev}}^{-2}$ for a comparison parameter,
   $\tfrac12 \le \beta x_{\mathrm{prev}}^2 \le 2$; in the iteration $x_{\mathrm{prev}}$ is the scale of
   the previous stage. The parameter $\varepsilon$ is small because the shear is large. The target is
   $x = x_{\mathrm{tar}} \ge 2$, at the physical time
   $t_{\mathrm{tar}} = t_0 + \varepsilon x_{\mathrm{tar}} / (a \sqrt\beta)$. The scaled time runs over
   $0 \le \tau \le \Theta$ with $\Theta \ge 2 + \beta^{-1/2} + x_{\mathrm{tar}} / \sqrt\beta$, and
   $$
   t_{\mathrm{tar}} \le S \le t_{\mathrm{tar}} + (\varepsilon / a) \, \Theta^{-60} ,
   $$
   so the interval reaches the target and goes at most $\Theta^{-60}$ units of $\tau$ beyond it. All
   errors are collected in one number
   [(4.5), p. 35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=35)
   $$
   e_* = C \Big( \varepsilon \Theta G_*^2 + E_* + \frac{\ell K_h^c}{\varepsilon} \Big), \qquad e_* \Theta^{60} \le x_{\mathrm{prev}}^{-10} ,
   $$
   whose three terms are the variation of the older gradient and of the frame over the interval,
   the error $E$, and the difference between the central label and the other labels of the packet
   after the rescaling by $\varepsilon$.
4. *History and activation, when $t_0 > 0$.* On $[0, t_0]$ the pressure Hessian satisfies
   $H \le K_+ I$ at all labels, with the coercivity condition of Section 3, and
   [(4.6), p. 35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=35)
   $$
   \| M \|_\infty \le C_M h_*, \qquad \| H \|_\infty \le C_H h_* h_{\mathrm{old}}, \qquad
   1 \le h_{\mathrm{old}} \le h_*, \qquad t_0^{-1} \le h_* .
   $$
   At activation, let $\bar B = B(t_0) + E(t_0)$ be the gradient of the parent at the origin without
   its shear. Then
   [(4.7), p. 35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=35)
   $$
   \bar B_{pp} < 0, \qquad \| \bar B \| \le \zeta h_* ,
   $$
   for a fixed $\zeta > 0$ that is small in terms of $C_M$ and $C_H$. Finally $t_0^{-1} \le K_h^c$.

The phase normal of the new packet is
$m_0 = F(t_0, 0)^T n(t_0) / |F(t_0, 0)^T n(t_0)|$. Then the ray $m = F^{-T} m_0$ of the parent
satisfies $m(t_0, 0) = s_0 \, n(t_0)$ for a number $s_0 > 0$, the *ray scale*, with
$s_0 + s_0^{-1} \le K_h^c$. So at activation and at the origin the normal of the new wave is the
third vector of the old frame, and its velocity lies in the plane of $p(t_0)$ and $q(t_0)$.

## The idea

The proof has five steps: the velocity at activation; the equations of the ray and the velocity
in the moving frame; the ray; the scalar equation for the velocity and its growth; and the
comparison of the exact velocity with the ideal one.

*Step 1: the velocity at activation.* For $t_0 = 0$ take $v(t_0) = q$. For $t_0 > 0$ the activation
velocity is the terminal velocity of a stationary history displacement (Section 3), and what can
be chosen is the endpoint of the displacement. All coefficients are taken at the central label.
Let $\Pi = n(t_0)^\perp$ be the *terminal plane*, the plane perpendicular to the ray at activation;
$p(t_0)$ and $q(t_0)$ are an orthonormal basis of it. For an endpoint $Y \in \Pi$ consider the paths
$\eta$ on $[0, t_0]$ with $m(t) \cdot \eta(t) = 0$, $\eta(0) = 0$ and $\eta(t_0) = Y$, and the action
$\mathcal{E}(\eta) = \int_0^{t_0} ( |\eta_t|^2 - H \eta \cdot \eta ) \, dt$. By the coercivity of Section 5,
$\mathcal{E}(\eta) \ge \tfrac12 \int_0^{t_0} |\eta_t|^2$ for paths that start at zero. So there is exactly
one stationary path $\eta^Y$, and it minimizes the action among the paths with its endpoints. The
*endpoint map* is the linear operator on the terminal plane

$$
\Lambda : \Pi \to \Pi, \qquad \Lambda Y = \operatorname{proj}_\Pi \, \eta^Y_t(t_0) .
$$

It acts on the two-dimensional space $\Pi$, not on $\mathbb{R}^3$, and the three facts used below are
facts about this operator. A stationary path has $\eta_{tt} + H \eta$ parallel to $m$, so an
integration by parts gives

$$
Y \cdot \Lambda Z = \int_0^{t_0} ( \eta^Y_t \cdot \eta^Z_t - H \eta^Y \cdot \eta^Z ) \, dt = Z \cdot \Lambda Y \qquad (Y, Z \in \Pi) .
$$

Hence $\Lambda$ is symmetric, and $Y \cdot \Lambda Y = \mathcal{E}(\eta^Y) \ge 0$. For an upper bound put

$$
L_0 = t_0^{-1} + \| M \|_\infty + \| H \|_\infty^{1/2} + 1 ,
$$

and compare with the path that is zero until $t_0 - L_0^{-1}$ and then equals
$L_0 \, (t - t_0 + L_0^{-1}) \operatorname{proj}_{m(t)^\perp} Y$. It is admissible because
$L_0^{-1} \le t_0$, and its action is at most
$C ( L_0 + \| M \|_\infty^2 / L_0 + \| H \|_\infty / L_0 ) \, |Y|^2$. By (4.6) each of the four terms of
$L_0$ is at most a multiple of $h_*$. For the first term this is the hypothesis $t_0^{-1} \le h_*$,
that is $h_* t_0 \ge 1$: the history must be long in the units of the shear. Minimality then gives

$$
0 \le \Lambda \le C_0 h_* \qquad \text{on } \Pi ,
$$

with a constant $C_0$ that depends on $C_M$ and $C_H$ only. Now let
$w = \eta_t - M \eta = F R_\perp \xi_t$ be the velocity of the displacement, before its normalization.
At $t_0$ it lies in $\Pi$, and since $M(t_0, 0) = \bar B + h_* \, q p^T$ its components in the basis
$(p, q)$ are

$$
w_p = ( \Lambda_{pp} - \bar B_{pp} ) \, Y_p + ( \Lambda_{pq} - \bar B_{pq} ) \, Y_q, \qquad
w_q = ( \Lambda_{pq} - h_* - \bar B_{qp} ) \, Y_p + ( \Lambda_{qq} - \bar B_{qq} ) \, Y_q .
$$

Put $u = \Lambda_{pp} - \bar B_{pp}$. It is positive, by $\Lambda \ge 0$ and the activation
condition $\bar B_{pp} < 0$. If $\Lambda_{pq} \le h_*/2$, take $Y = -p$: then $w_p = -u \le 0$ and
$w_q = h_* + \bar B_{qp} - \Lambda_{pq} \ge h_* / 3$. If $\Lambda_{pq} > h_*/2$, positivity of
$\Lambda$ gives $\Lambda_{pp} \ge \Lambda_{pq}^2 / \Lambda_{qq} \ge h_* / (4 C_0)$; take
$Y = q - ( \Lambda_{pq} - \bar B_{pq} ) \, p / u$, for which $w_p = 0$, and $w_q \ge c h_*$ once $\zeta$
is small against $C_0$, by $\| \bar B \| \le \zeta h_*$. Dividing $\eta$, $Y$ and $w$ by
$w_q(t_0) > 0$ gives the velocity $v$ with
[(4.8), p. 35](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=35)

$$
v_q(t_0, 0) = 1, \qquad -C \le v_p(t_0, 0) \le 0 ,
$$

and an endpoint with $|Y| \le C / h_*$. In the coordinates of Section 3 the endpoint is
$\xi_T = R_\perp^T F(t_0, 0)^{-1} Y$, so that $\eta(t_0, 0) = Y$. The same coordinate endpoint
$\xi_T$ is used at the other labels of the packet, where the history velocity and its variation between labels are bounded by
powers of $K_h$. The sign of $v_p$ is what starts the growth in the right direction.

*Step 2: the moving frame and the scaled variables.* From activation on, write the ray and the
velocity of the parent, at a label of the packet, in the frame $(p, q, n)$ of the older flow:
[(4.16), p. 38](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=38)

$$
m = s_0 \, ( P \, p + \varepsilon Q \, q + N \, n ), \qquad v = \varepsilon U \, p + V \, q + \varepsilon W \, n .
$$

The six components are functions of the scaled time $\tau$ and of the label, and from here on a
prime is the derivative $d / d\tau$. In this section the letter $P$ without an exponent is the
first component of the ray; the data bound of Section 3 occurs only as a power $P^c$. Transversality $m \cdot v = 0$ reads $P U + Q V + N W = 0$. At
$\tau = 0$ and the central label, $(P, Q, N) = (0, 0, 1)$ by the choice of $m_0$, and
$(U, V) = (-\lambda, 1)$ with $\lambda = - v_p(t_0, 0) / \varepsilon$, so $0 \le \lambda \le C / \varepsilon$ by
Step 1. At the other labels the five numbers differ from these by at most
$\ell K_h^c / \varepsilon$. Two more quantities carry the conclusions:

$$
D_a = \frac{|m|^2}{s_0^2} = P^2 + \varepsilon^2 Q^2 + N^2, \qquad J = \frac{m \cdot M v}{s_0 \, a} .
$$

The pressure sign of the proposition is the sign of $J$. In the frame the large shear $h \, q p^T$
occupies one matrix entry, and the scaling $h_* \varepsilon^2 = a$ normalizes it to one. Because
the frame moves, the equations also contain its rotation, whose entries are entries of $B$.

*Step 3: the ray.* Up to an error of size $C e_*$ in each coefficient, the ray solves the frozen
system $P' = -Q$, $Q' = -2 \beta N$, $N' = 0$, whose solution from $(0, 0, 1)$ is
[(4.17), p. 39](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=39)

$$
P_0 = \beta \tau^2 = x^2, \qquad Q_0 = -2 \beta \tau, \qquad N_0 = 1 :
$$

the normal turns from $n$ towards $p$, slowly, on the time scale $\beta^{-1/2}$. Each hypothesis
pays for one part of the error. The scaled shear is $\varepsilon^2 h / a = 1 + O(\varepsilon \Theta G_*)$,
by the identity for $\dot h / h$ and the bound on $B$. The frozen coefficients $B_{pq}$ and
$B_{nq}$ move by $O(\varepsilon \Theta G_*^2)$ over the interval, by the bound on $\dot B$ and the
rotation of the frame. The error $E$ and the distance to the central label give the other two
terms of $e_*$. The frozen propagator is triangular with norm at most $C \Theta^2$, and Duhamel's
formula, with $e_* \Theta^3$ small, gives
[(4.18), p. 39](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=39)

$$
| P - P_0 | + | Q - Q_0 | + | N - 1 | \le C e_* \Theta^5, \qquad N \ge \tfrac12 .
$$

Since $N \ge 1/2$, transversality can be solved for $W = -(P U + Q V) / N$, and only $U$ and $V$
remain.

*Step 4: the scalar equation and its growth.* With the ray known, the equations for $(U, V)$ are a
linear system whose coefficient matrix differs by at most $C e_* \Theta^{12}$ from that of the ideal
system
[(4.20), p. 40](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=40)

$$
U' = -2 V + \frac{2 P_0 \, [ (P_0 + \beta) V + Q_0 U ]}{1 + P_0^2}, \qquad V' = -U ,
$$

in which $(P_0 + \beta) V + Q_0 U$ is the leading part of $J$. Eliminating $U$, with
$D = 1 + P_0^2$, leaves one scalar equation
[(4.21), p. 40](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=40):

$$
( D V' )' = 2 (1 - \beta P_0) V, \qquad U = -V' .
$$

Let $V_\lambda$ be its solution with $V_\lambda(0) = 1$ and $V_\lambda'(0) = \lambda \ge 0$, and put
$U_\lambda = -V_\lambda'$. For $x \le 1$ the right side is at least $V$ and $D \le 2$, so $V_\lambda$
grows at least like $\cosh(\tau / \sqrt2)$. The interval $x \le 1$ lasts a scaled time
$\beta^{-1/2}$, which is long. Hence, for an absolute constant $b_0 > 0$,
[(4.22), p. 40](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=40)

$$
V_\lambda (x = 1) \ge \exp ( b_0 / \sqrt{\beta} ) .
$$

This is the amplification: a small tilt $\beta$ of the older frame gives a long time of exponential
growth. Since $\beta x_{\mathrm{prev}}^2 \le 2$, the factor is at least $e^{b x_{\mathrm{prev}}}$
with $b = b_0 / \sqrt2$; this is where the absolute constant $b > 0$ of the conclusions below comes from. Beyond $x = 1$ the proof needs only that $x V_\lambda$ is increasing, so that
at most a factor $x_{\mathrm{tar}}$ is lost, and that the ratio $U_\lambda / V_\lambda$ settles to an
explicit function of $x$
[(4.24), p. 41](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=41).

*Step 5: stability relative to the growing solution.* The exact pair $(U, V)$ has to be compared
with $(U_\lambda, V_\lambda)$. The coefficient error $C e_* \Theta^{12}$ acts during the whole
interval of exponential growth, so a comparison in absolute size would lose an exponential. The
remedy is to measure everything relative to $V_0$, the solution with zero initial slope. By
reduction of order, $( D V_0^2 (Y / V_0)' )' = 0$ for every solution $Y$ of the scalar equation,
which gives the ideal propagator the bound $C \Theta^8 \, V_0(t) / V_0(s)$. A Duhamel argument in
these units transfers the bound to the exact propagator, with twice the constant, and gives
[(4.28), p. 42](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=42)

$$
| U - U_\lambda | + | V - V_\lambda | \le C e_* \Theta^{29} (1 + \lambda) V_0 .
$$

The same identity gives $V_\lambda \ge c \, (1 + \lambda) V_0$ for $\tau \ge 1$. So from $\tau = 1$ on the
estimate is a relative one: $V > 0$, $V / V_\lambda = 1 + O(e_* \Theta^{29})$ and
$U / V = U_\lambda / V_\lambda + O(e_* \Theta^{29})$. Only powers of $\Theta$ are lost, and the
smallness $e_* \Theta^{60} \le x_{\mathrm{prev}}^{-10}$ pays for them.

## The conclusions

1. *Pressure sign.* On every label of the packet, $m \cdot M v > 0$ for $\tau \ge 1$. In the scaled
   variables $m \cdot M v = s_0 \, a \, J$, and by Steps 3 and 5
   $J / V = P_0 + \beta + Q_0 \, U_\lambda / V_\lambda + O(e_* \Theta^{33})$. The leading part is at
   least $\beta$ for $x \le 1$, where $Q_0$ and $U_\lambda / V_\lambda$ are both nonpositive, and at
   least $x^2 - \beta$ for $x \ge 1$. The error is smaller than half of these bounds, by the
   smallness condition and $\beta x_{\mathrm{prev}}^2 \ge \tfrac12$.
2. *The next frame.* At the target put $p_2 = m / |m|$, $q_2 = v / |v|$, $n_2 = p_2 \times q_2$,
   $a_2 = p_2 \cdot M q_2$ and $\beta_2 = (n_2 \cdot M q_2) / a_2$. Then
   [(4.10), p. 36](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=36)
   $$
   \frac{a_2}{a} = 1 + O \Big( x_{\mathrm{tar}}^{-4} + \frac{\beta}{x_{\mathrm{tar}}^{2}} + \frac{\sqrt\beta}{x_{\mathrm{tar}}^{3}} + e_* \Theta^{40} \Big), \qquad
   \beta_2 \, x_{\mathrm{tar}}^2 = 1 + O \big( \sqrt\beta + x_{\mathrm{tar}}^{-4} + e_* \Theta^{40} \big) ,
   $$
   and the parent compresses along the new normal:
   $p_2 \cdot M p_2 \le - c \sqrt{h_*} / ( x_{\mathrm{prev}} x_{\mathrm{tar}} ) + C (G_* + E_*)$. So the new
   frame has the same form as the old one, with $x_{\mathrm{tar}}$ in the role of
   $x_{\mathrm{prev}}$: the coupling stays near $a$, the new tilt is $\beta_2 \approx x_{\mathrm{tar}}^{-2}$,
   and the compression gives, once the scales are chosen, the sign $\bar B_{pp} < 0$ needed at the next
   activation.
3. *Sizes.* With $A_{\mathrm{tar}} = |m| |v|$ at the target and the origin, $|m| |v| \le C A_{\mathrm{tar}}$
   on the support of the packet for $\tau \ge 1$, while on the history and for $\tau < 1$
   [(4.12), p. 36](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=36)
   $$
   \frac{|m| |v|}{A_{\mathrm{tar}}} \le K_h^c \, \Theta^c \, \varepsilon^{-c} \, e^{- b \, x_{\mathrm{prev}}} .
   $$
4. *Propagator and amplitude.* With $g(t) = V_\lambda ( a (t - t_0) / \varepsilon )$, every transverse
   solution is propagated from $s$ to $t$ with norm at most $P^c g(t) / g(s)$. The amplitude
   $\alpha = \delta \, h_{\mathrm{child}} / A_{\mathrm{tar}}$ makes the leading gradient of the packet at
   the target equal to $h_{\mathrm{child}} \, q_2 p_2^T$, and it satisfies
   $\alpha \le P^c e^{- b x_{\mathrm{prev}}}$ and $\sup \alpha g \le P^c$
   [(4.13), p. 36](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=36).

Conclusion 4 is hypothesis 3 of Section 3. Conclusion 3 with the bound on $\alpha$ is the
exponential smallness that the initial data need.

## The Lean route

The hypotheses are one record, `PhysicalGeometryData`, indexed by the labels of the packet support,
and the conclusions one record, `PhysicalGeometryConclusion`. The theorem holds for every such
record. Its fields are hypotheses 1 and 3, in the following form.

- The shear is by definition $h = c \, |m_{\mathrm{old}}| \, |v_{\mathrm{old}}|$, for a constant $c$ and
  a ray and a transverse velocity of $B$ that are fields of the record. So the identity for
  $\dot h / h$ is built into the shear form and is not a separate field.
- The bounds are $\| B \| \le G$ and $\| \dot B \| \le G^2$ with $G \ge 1$, and $\| E \| \le d$ at
  every label.
- The frozen coefficients are $B_{pq}(t_0) = a \ge \tfrac12$, with no upper bound on $a$,
  $B_{nq}(t_0) = a \sigma^2$ with $0 < \sigma \le \tfrac14$, so that $0 < \beta = \sigma^2 \le \tfrac1{16}$,
  and $h(t_0) = a / \varepsilon^2$.
- The target is $x_{\mathrm{tar}} = 1 / y$ with $0 < y \le \tfrac12$. The scaled interval is
  $[0, \tau_{\max}]$, where $\tau_{\max}$ is the field `H` of the record, not the pressure Hessian,
  with $x_{\mathrm{tar}} / \sigma \le \tau_{\max} \le \Theta$ and
  $\tau_{\max} - x_{\mathrm{tar}} / \sigma \le 1$: it may go one unit of $\tau$ past the target, where
  the paper allows $\Theta^{-60}$.
- The smallness condition is $10^6 K e \, \Theta^{40} \le 1$ for an explicit constant $K$ and the
  stage error $e = 16 ( \varepsilon \Theta (4 G)^2 + d )$. The comparison scale $x_{\mathrm{prev}}$
  does not appear, and bounds are stated through $\sigma = \sqrt\beta$ with $b_0 = 1/4$.

Hypothesis 2 is not a field. The record has a gradient, a ray and a velocity for every label, and
its bound $d$ and its conditions at $\tau = 0$ hold at every label; that is the consequence which
the paper draws from the bounds on the particle map. Hypothesis 4 is not a field either. The
record assumes its consequence, the activation data of Step 1, in scaled form and uniformly over
the labels: at $\tau = 0$ the scaled ray of every label is within $e$ of $(0, 0, 1)$ and its scaled
velocity within $e$ of $(-\lambda, 1)$, with $\lambda \ge 0$. A separate theorem,
`exists_activated_primary`, produces these data at the central label from the history
conditions. Its analytic hypotheses are $h_* t_0 \ge 1$; $\| M \| \le C_M h_*$ on $[0, t_0]$;
$\| H \| \le C_H h_*^2$, which follows from (4.6) because $h_{\mathrm{old}} \le h_*$;
$\| M(t_0, 0) - h_* \, q p^T \| \le \zeta h_*$ with $16 (K_0 + 1) \zeta \le 1$ for
$K_0 = 4 + 64 C_M^2 + 2 C_H$; and $p \cdot M(t_0, 0) \, p < 0$. It also takes the record of the
history, which holds the coercivity of hypothesis 4, $H \le K_+ I$ on $[0, t_0]$ with
$K_+ t_0^2 / 2 \le 1/2$; the symmetry of $H$ at the central label; and the choice of $m_0$ made
above. The endpoint map of Step 1 is the
operator `dirichletToNeumann` on the plane, with the bound $\Lambda \le K_0 h_*$, and the
conclusion is the scaled ray $(0, 0, 1)$ and a velocity with $(U, V) = (-\lambda, 1)$ and
$0 \le \lambda \le 8 (K_0 + 1) / \varepsilon$. The stages obtain the conditions at the other labels
when they build the record. All constants are explicit.

For the scalar equation the Lean proof takes one route in place of the three arguments of the
paper (growth up to $x = 1$, the reciprocal variable beyond it, and the reduction-of-order
integral). The Liouville substitution $w = D^{1/4} V$, with the clock
$\theta(\tau) = \int_0^\tau D^{-1/2}$, turns (4.21) into

$$
w_{\theta\theta} = \kappa \, w, \qquad 2 \le \kappa \le 2 + \beta / 2 ,
$$

on the whole half line, and the clock is bounded. Growth, the direction ratio and the relative
propagator are then instances of Sturm comparison with the constant-coefficient equations of rates
$\sqrt2$ and $\sqrt{2 + \beta/2}$, which LeanPDE proves once. One numerical constant enters: the
bound $V_\lambda \ge 0.6257391613 \, (1 + \lambda) V_0$ after scaled time one rests on the certified
inequality $0.6257391613 < \tfrac{256}{257} \tanh(\sqrt2) / \sqrt2$, proved by interval arithmetic.

**Lean.** [`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`](../../../Euler/Amplification.lean#L379),
Proposition 4.1 for one stage;
[`Euler.PacketMovingFrame.PhysicalGeometryConclusion.next_frame`](../../../Euler/Amplification.lean#L327),
the frame transfer (4.10);
[`Euler.PacketActivationHistory.exists_activated_primary`](../../../Euler/Amplification/Activation.lean#L79),
the activation data (4.8);
[`Euler.TransverseEndpointEnergy.dirichletToNeumann`](../../../Euler/Transverse/Endpoint/Energy.lean#L149),
the endpoint map $\Lambda$ on the terminal plane, with
[`Euler.TransverseEndpointEnergy.dirichletToNeumann_positive`](../../../Euler/Transverse/Endpoint/Energy.lean#L217),
it is symmetric and nonnegative,
[`Euler.TransverseEndpointVelocity.dirichletToNeumann_eq_terminal_velocity`](../../../Euler/Transverse/Endpoint/Velocity.lean#L186),
it is the projection of the terminal velocity, and
[`Euler.TransverseActivationTrial.activation_endpoint_norm`](../../../Euler/Transverse/Activation/Trial.lean#L178),
its bound by a multiple of $h_*$ when $h_* t_0 \ge 1$;
[`Euler.TransverseActivationSelection.exists_activation_endpoint`](../../../Euler/Transverse/Activation/Selection.lean#L106),
the choice of the endpoint;
[`Euler.PacketMovingFrame.physical_scaled_system`](../../../Euler/Amplification/Frame.lean#L229),
the scaled equations in the moving frame;
[`Euler.PacketMovingFrame.physical_family_amplification_and_size`](../../../Euler/Amplification/Stability/Family.lean#L63),
the ray estimate (4.18) and the relative estimate (4.28) at all labels;
[`Euler.PacketMovingFrame.physical_pressure_positive`](../../../Euler/Amplification/Stability.lean#L158),
the pressure sign (4.9);
[`Euler.PacketMovingFrame.physical_frame_renewal`](../../../Euler/Amplification/NextFrame/PhysicalVectors.lean#L54),
the computation of $a_2$ and $\beta_2$;
[`Euler.PacketMovingFrame.physical_target_compression`](../../../Euler/Amplification/NextFrame/Compression.lean#L108),
the compression (4.11);
[`Euler.PacketMovingFrame.physical_target_exponential_lower`](../../../Euler/Amplification/Growth.lean#L71),
the growth (4.22) at the target;
[`Euler.PacketMovingFrame.physical_horizon_size_bound`](../../../Euler/Amplification/NextFrame/Sizes/HorizonSize.lean#L118)
and
[`Euler.PacketMovingFrame.early_physical_size_suppression`](../../../Euler/Amplification/Stability/EarlyPhysical.lean#L83),
the sizes of conclusion 3 after activation;
[`Euler.PacketMovingFrame.physical_tangent_propagator`](../../../Euler/Amplification/NextFrame/Propagator.lean#L268),
the propagator bound;
[`Euler.PacketMovingFrame.primaryAmplitude_profile_bound`](../../../Euler/Amplification/Statement.lean#L103),
$\sup \alpha g \le P^c$;
[`Euler.PacketGrowth.solves_normalForm`](../../../Euler/Amplification/Growth/NormalForm.lean#L318),
the normal form of (4.21);
[`Euler.PacketGrowth.scalarODE_exp_le`](../../../Euler/Amplification/Growth/NormalForm.lean#L444),
the amplification (4.22);
[`Euler.PacketGrowth.scalarODE_direction`](../../../Euler/Amplification/Growth/NormalForm.lean#L533),
the direction estimate (4.24);
[`Euler.PacketGrowth.scalarODE_relative_propagator`](../../../Euler/Amplification/Growth/NormalForm.lean#L995),
the relative propagator;
[`Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational`](../../../Euler/Amplification/Growth/NormalForm.lean#L775),
the bound (4.26), with the certified constant
[`Core.CertifiedBounds.euler_reduction_integral_lower`](../../../Core/Numerics/CertifiedBounds.lean#L35).

**Code.** [`Euler/Amplification/`](../../../Euler/Amplification),
[`Euler/Amplification.lean`](../../../Euler/Amplification.lean).

**Paper.** [§4, pp. 34–44](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=34),
with [Figure 2, p. 39](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=39).
