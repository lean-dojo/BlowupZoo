# The mean inverse

## What it does and why it is needed

A product of two oscillations of mean zero in $\theta$ need not have mean zero. So at each order
of the expansion the nonlinear term leaves a force that does not depend on $\theta$, and it must
be cancelled by a velocity that does not depend on $\theta$ either: a *mean* correction. The
problem is linear. Given an angle-independent force $f(t, y)$ on $[0, S]$, find an
angle-independent velocity $B$ and pressure $\bar q$ with
[(3.19), p. 13](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13)

$$
B_t + M B + d \bar q = f, \qquad d \cdot B = 0, \qquad \operatorname{supp} B(0) \subset \{ |\ell y| \le 2 \} .
$$

The third condition is the delicate one. The value $B(0)$ is added to the initial datum, and all
initial data of the construction must be supported in one fixed ball. But the pressure is nonlocal,
so a mean velocity cannot be kept compactly supported for all times. The way out is to ask for
compact support at time zero only, and to let $B$ spread afterwards. The problem is not solved
forward from time zero. It is posed as a boundary value problem in time, with one condition at the
final time $S$ and one at time zero that builds in the support. Its estimates are those of a
coercive form: they are polynomial in the bound $P$ on the data and contain no exponential of the
gradient of the parent.

## The idea: a displacement that vanishes at the end

Write the velocity as the time derivative of a displacement,

$$
B = F z_t, \qquad \operatorname{div}_y z = 0, \qquad z(S) = 0 .
$$

Since $F_t = M F$, the field $\eta = F z$ satisfies $\eta_t - M \eta = F z_t = B$, and
$d \cdot B = \operatorname{div}_y z_t = 0$. The equation for $B$ becomes a second-order equation in
time for $z$, with one condition at $t = S$ and one free condition at $t = 0$. That freedom is
used to impose

$$
z_t(0) = L \, \mathcal{A} z(0), \qquad \mathcal{A} = \operatorname{curl}_y \, \chi \, \mathcal{N} \, \chi \, \operatorname{curl}_y ,
$$

where $\mathcal{N} = (-\Delta_y)^{-1}$ is the Newton operator, $\chi(y) = \chi_o(\ell y)$ is a cutoff
equal to one on $|\ell y| \le 1$ and supported in $|\ell y| \le 2$, and $L \ge 0$ is the boundary
coefficient of Section 3. The outer curl makes $\mathcal{A} z$ divergence free, and the outer cutoff
makes it vanish outside $|\ell y| \le 2$. So $B(0) = z_t(0) = L \mathcal{A} z(0)$ has the required
support. The operator is also nonnegative, $\langle \mathcal{A} v, v \rangle = \| \mathcal{N}^{1/2} \chi
\operatorname{curl} v \|^2$, and this is what makes it usable as a boundary term.

The weak form of the problem is: find $z$ in the Hilbert space $V$ of paths in $H^1((0, S);
L^2_\sigma)$ with $z(S) = 0$, normed by $\| z_t \|_{L^2_t L^2_y}$, such that for all $b \in V$
[(3.21), p. 14](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=14)

$$
\int_0^S \!\! \int \big( (F z)_t \cdot (F b)_t - H F z \cdot F b \big) \, dy \, dt
+ \langle M(0) z(0), b(0) \rangle + L \langle \mathcal{A} z(0), b(0) \rangle
= - \int_0^S \langle f, F b \rangle \, dt .
$$

Here $L^2_\sigma$ is the space of square integrable divergence-free fields.

## The key estimate: coercivity

Put $E = \int_0^S \| (F z)_t \|^2 \, dt$. Because $z(S) = 0$, the fundamental theorem of calculus and
the Cauchy–Schwarz inequality give $\int_0^S \| F z \|^2 \le \tfrac{S^2}{2} E$ and
$\| z(0) \|^2 \le S E$. The upper bound $H \le K_+ I$ then controls the Hessian term by
$\tfrac12 K_+ S^2 E$. The boundary term with $M(0)$ can be negative. Outside the ball $|\ell y| < r$ it
costs at most $B_e S E$. Inside, where $M(0)$ may be very negative, we use the *local mass
estimate*
[(3.23), p. 15](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=15)

$$
\| z(0) \|^2_{L^2(|\ell y| < r)} \le C_1 \, \langle \mathcal{A} z(0), z(0) \rangle + C_2 \, r^3 \, \| z(0) \|^2 .
$$

Its proof is a small piece of potential theory. Let $w = \mathcal{N} \operatorname{curl} (\chi
\operatorname{curl} z(0))$; its $L^2$ norm is at most $\langle \mathcal{A} z(0), z(0) \rangle^{1/2}$.
Since $z(0)$ is divergence free and $\chi = 1$ on $|y| \le \ell^{-1}$, the difference $z(0) - w$ is
harmonic there, and the interior estimate for harmonic functions bounds its supremum on the half
ball by its $L^2$ norm on the ball times $\ell^{3/2}$. Integrating over the small ball of radius
$r / \ell$ gives the factor $r^3$. Altogether

$$
a(z, z) \ge \Big( 1 - \frac{K_+ S^2}{2} - B_e S - C_2 B_c r^3 S \Big) E + (L - C_1 B_c) \, \langle \mathcal{A} z(0), z(0) \rangle
\ge \tfrac12 E ,
$$

by the coercivity hypothesis (3.11) of Section 3. The Lax–Milgram theorem gives a unique
solution $z$. Integrating by parts in the weak form, with $F_{tt} = -H F$, gives the strong equation
$P_\sigma (F^T F z_{tt}) = P_\sigma (F^T f - 2 F^T F_t z_t)$, where $P_\sigma$ is the projection onto
divergence-free fields, and the boundary condition $z_t(0) = L \mathcal{A} z(0)$. One then sets
$B = F z_t$ and $d \bar q = f - B_t - M B$.

## The derivative bounds

The expansion needs more than existence: each order feeds the next, so the inverse must not lose
control of high derivatives. Differentiating the weak problem in $y$ by difference quotients keeps
the divergence-free constraint and the terminal condition, and puts every commutator on a
coefficient. The resulting triangular system of inequalities is closed by induction on the number
of derivatives, with the growth constant $R = P^c$ chosen once
[(3.3), p. 10](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=10).
The outcome is [§](lemmas.json#lemma-3-2a): a force of shift $d - 10$ with a constant
profile gives $B$, $B_t$ and $d \bar q$ of shift $d$ with the same profile, for every $d \ge 10$,
with $R$ independent of $d$.

In Lean the inverse loses fewer shifts and keeps explicit constants: a force of shift $d$ with
amplitude $A$ gives $B$ of shift $d + 2$ and $B_t$, $d \bar q$ of shift $d + 3$, with amplitudes
$A$ times three fixed numbers of the budget. The Lean proof also rewrites the form before
differentiating it. By $F_{tt} = -HF$ and one integration by parts in time the form equals

$$
\int_0^S \big( F z_t \cdot (F b)_t - F_t z_t \cdot F b \big) \, dt + L \langle \mathcal{A} z(0), b(0) \rangle ,
$$

in which the boundary term of the integration has cancelled the term of $M(0)$. No Hessian is left,
so the derivative bounds need Gevrey bounds for $F$ and $F_t$ only.
[The differences](15-differences.md) returns to this.

**Lean.** [`Euler.MeanPacketProvider.SobolevData.path_envelope_bounds`](../../../Euler/Mean.lean#L171),
Lemma 3.2(a);
[`Euler.MeanPacketProvider.Budget.grade_profile_bounds`](../../../Euler/Mean.lean#L389),
the bounds for the force of order $p$ of the expansion, with all three fields at shift $d + 3$
and the gradient of $\bar q$ in $y$ in place of $d \bar q$;
[`EulerMeanBoundary.boundaryOperator`](../../../Euler/Mean/Boundary/Operator.lean#L223),
the operator $\mathcal{A}$, with
[`EulerMeanBoundary.boundaryOperator_positive`](../../../Euler/Mean/Boundary/Operator.lean#L233),
[`EulerMeanBoundary.boundaryOperator_solenoidal`](../../../Euler/Mean/Boundary/Operator.lean#L260)
and
[`EulerMeanBoundary.boundaryOperator_supported`](../../../Euler/Mean/Boundary/Operator.lean#L311);
[`EulerMeanCutoffCurl.cutoff_curl_bound`](../../../Euler/Mean/Localization/Cutoff/CurlBound.lean#L202),
the pairing estimate (3.22) behind the boundedness of $\mathcal{A}$;
[`EulerMeanHarmonic.localL2Energy_ball_le`](../../../Euler/Mean/Boundary/Regularity/Localization.lean#L77),
the local mass estimate (3.23);
[`Euler.MeanSourceInverse.sourceMeanSolver`](../../../Euler/Mean/Source/VariationalInverse.lean#L201),
the Lax–Milgram inverse of (3.21);
[`Euler.MeanVariationalInverse.meanWeakSolution_strong`](../../../Euler/Mean/Strong/Equation.lean#L134)
and
[`Euler.MeanSourceInverse.sourceMeanSolver_strong`](../../../Euler/Mean/Source/Strong/Inverse.lean#L107),
the strong equation (3.24) and the boundary condition (3.25);
[`Euler.MeanPacketProvider.Forcing.equation`](../../../Euler/Mean/Packets/Data/Provider.lean#L129),
the equation (3.19);
[`Euler.MeanPacketProvider.meanSolve_initial_support`](../../../Euler/Mean/Packets/Data/Contract.lean#L61),
the support of $B(0)$;
[`Euler.MeanPacketProvider.meanSolve_zero_initial`](../../../Euler/Mean/Packets/Symmetry/InitialZero.lean#L62),
$B(0) = 0$ when $L = 0$;
[`Euler.MeanPacketProvider.Data.sourceForm_eq_momentum`](../../../Euler/Mean/Packets/Data/Basic.lean#L200),
the form without the Hessian.

**Code.** [`Euler/Mean/`](../../../Euler/Mean), [`Euler/Mean.lean`](../../../Euler/Mean.lean).

**Paper.** [§3.3, pp. 13–16](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=13);
[Lemma 3.2, p. 17](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=17),
with its proof and the table [(3.32), p. 19](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=19).
