# Local theory and the two statements at the blowup time

## What it does and why it is needed

Three facts about smooth Euler solutions were used without proof: a smooth divergence-free datum
has a solution for a short time, two solutions with the same datum agree, and two solutions with
close data stay close. In the paper the first gives $T_* > 0$ and the base flow, and the last is
the stability step of Section 11. In the Lean proof the base flow comes from the correction of
Section 7, applied to small data and rescaled in time, and $T_* > 0$ comes from the limit of the
stage solutions (Section 11); local existence is used once, to continue a solution past the end
of a closed interval. This section also proves the two conclusions of the theorem at the blowup
time. These hold for every solution with a finite maximal lifespan, and have nothing to do with the
construction.

## The local theory

For smooth divergence-free data in every Sobolev space the projected Euler equation has a unique
smooth solution on an interval whose length is bounded below in terms of the $H^3$ norm of the
datum, and for every integer $m \ge 3$
[(5.2), p. 44](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=44)

$$
\frac{d}{dt} \| u(t) \|_{H^m} \le C_m \, \| \nabla u(t) \|_{L^\infty} \, \| u(t) \|_{H^m} .
$$

The estimate is the usual one: the transport term cancels in the energy identity because $u$ is
divergence free, the pressure drops out for the same reason, and the commutators are bounded by
interpolation between $\nabla u \in L^\infty$ and $\nabla^m u \in L^2$. What matters is that it is
*tame*: linear in the top norm, with only $\| \nabla u \|_\infty$ as a coefficient. The paper
constructs the solution by truncating to frequencies $|\xi| \le N$. The Lean proof regularizes with
smoothing operators that preserve divergence-free fields instead, shows that the regularized solutions live on a common interval
$[0, \tau(A)]$ with $\tau(A)$ a function of the third-order energy of the datum $A$, and that they
are Cauchy in $C([0, \tau], L^2)$. Uniqueness and stability come from energy estimates for the
difference of two solutions, in $L^2$ and in $H^3$.

In Lean an *evolution* on $[0, T]$ consists of a velocity and a pressure force, each a path of
smooth fields with all derivatives in $L^2$ that is continuous in time in every Sobolev norm. The
velocity is divergence free, the pressure force is a gradient, and
$\partial_t u = -(u \cdot \nabla) u - \nabla p$ holds at every point for $0 < t < T$. The predicate `HasEulerEvolution A T` says that one exists from the datum
$A$ on $[0, T]$ with $T > 0$, and `HasScalarEulerEvolution A T` that one exists with a scalar
pressure; the two are equivalent.

## The gradient is unbounded at the lifespan

Let $T = T_*(u_0) < \infty$ and suppose $B = \sup_{t < T} \| \nabla u(t) \|_\infty$ were finite. By the
tame estimate with $m = 3$ the $H^3$ norm is bounded on $[0, T)$ by $\| u_0 \|_{H^3} e^{C_3 B T}$. The
local theory then gives a time $\delta > 0$, depending only on that bound, such that the solution
restarted from $u(s)$ exists on $[s, s + \delta]$ for every $s < T$, with every higher Sobolev norm
finite, again by the tame estimate. Taking $s > T - \delta / 2$ and using uniqueness, this extends
$u$ past $T$, against maximality. So the gradient is unbounded on $[0, T)$. It is bounded on
every $[0, T']$ with $T' < T$, hence

$$
\limsup_{t \uparrow T_*} \| \nabla u(t) \|_{L^\infty} = \infty .
$$

The Lean proof reaches the end time first. From a bound on $\int_0^t \| \nabla u \|_\infty$ it builds
an evolution on the closed interval $[0, T_*]$, as the limit of the rescaled solutions
$c \, u(c t, x)$ for $c \uparrow 1$, and only then continues it past $T_*$, by local existence at the
time $T_*$.

## The vorticity integral diverges

This is the criterion of Beale, Kato and Majda, and the one new ingredient is a logarithmic
bound for the gradient by the vorticity $\omega = \operatorname{curl} u$
[(6.7), p. 56](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=56):

$$
\| \nabla u \|_{L^\infty} \le C \big[ 1 + \| u_0 \|_{L^2} + \| \omega \|_{L^\infty} \, \log ( e + \| u \|_{H^3} ) \big] .
$$

The gradient is a singular integral of the vorticity, which is not bounded on $L^\infty$, but it
fails to be only logarithmically, and the $H^3$ norm pays for the logarithm. With
$Z(t) = \log ( e + \| u(t) \|_{H^3} )$ the tame estimate reads $Z' \le C \| \nabla u \|_\infty$, so

$$
Z' \le C ( 1 + \| u_0 \|_{L^2} ) + C \, \| \omega \|_{L^\infty} \, Z .
$$

If $\int_0^{T_*} \| \omega(t) \|_\infty \, dt$ were finite, Gronwall's inequality would bound $Z$, hence
the $H^3$ norm, hence the gradient, and the previous paragraph would extend the solution. So

$$
\int_0^{T_*} \| \operatorname{curl} u(t) \|_{L^\infty} \, dt = \infty .
$$

The paper proves the logarithmic bound from the Biot–Savart law, splitting the kernel into the
regions $|z| < d$, $d < |z| < 2$ and a far region, and choosing $d$ as a negative power of
$e + \| u \|_{H^3}$. The Lean proof splits in the time of the heat semigroup instead. Each coordinate
$A$ of the velocity satisfies $\Delta A = \partial_a G - \partial_b J$ with $G, J$ coordinates of the
vorticity; writing a derivative of $A$ through the heat flow, the heat times below $\epsilon$ cost
$\epsilon^{1/4} \| \nabla^3 A \|_{L^2}$, those between $\epsilon$ and $1$ cost
$\| \omega \|_\infty \log(1 / \epsilon)$, and the average at time one costs $\| A \|_{L^2}$. The
choice $\epsilon = ( e + H )^{-4}$ replaces the choice of $d$. No Calderón–Zygmund kernel is
needed.

These two results, with [the finite lifespan](11-limit.md), are Theorem 1.1 for the constructed
datum: [§](lemmas.json#theorem-1-1) and [§](lemmas.json#continuation).

**Lean.** [`EulerOrdinarySobolev.Evolution`](../../../Euler/LocalTheory/Evolution/Difference.lean#L49),
an evolution;
[`EulerOrdinarySobolev.localEvolution`](../../../Euler/LocalTheory/Evolution/LocalExistence.lean#L206),
local existence, with
[`EulerOrdinarySobolev.regularizedSolution_cauchy`](../../../Euler/LocalTheory/Evolution/LocalExistence.lean#L189);
[`EulerOrdinarySobolev.Evolution.velocity_eq_of_initial`](../../../Euler/LocalTheory/Evolution/Uniqueness.lean#L50),
uniqueness;
[`EulerOrdinarySobolev.exists_smooth_endpoint`](../../../Euler/LocalTheory/Continuation/Endpoint.lean#L79)
and
[`EulerOrdinarySobolev.FiniteLifespan.endpoint_of_bounded_gradient`](../../../Euler/LocalTheory/Continuation/Lifespan.lean#L141),
an evolution on the closed interval $[0, T_*]$ from a bound on the gradient integral;
[`EulerOrdinarySobolev.Evolution.h3_stability`](../../../Euler/LocalTheory/Energy/H3/Envelope.lean#L204)
and
[`EulerOrdinarySobolev.Evolution.no_gradient_escape_of_initial_tendsto_varying`](../../../Euler/LocalTheory/Stability/VaryingHorizon.lean#L148),
the $H^3$ stability behind (6.5);
[`EulerOrdinarySobolev.Evolution.h3_energy_gradientIntegral`](../../../Euler/LocalTheory/Continuation/GradientControl.lean#L108),
the tame estimate (5.2) at order three, integrated;
[`EulerOrdinarySobolev.Evolution.exists_extension`](../../../Euler/LocalTheory/Continuation/Basic.lean#L57),
the restart step;
[`EulerOrdinarySobolev.FiniteLifespan.no_endpoint`](../../../Euler/LocalTheory/Continuation/Basic.lean#L86),
no evolution on $[0, T_*]$;
[`EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded_near_endpoint`](../../../Euler/LocalTheory/Continuation/Basic.lean#L116)
and
[`EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup`](../../../Euler/Breakdown/C1Limsup.lean#L71),
the gradient at $T_*$;
[`Euler.WholeSpaceGaussian.elliptic_derivative_split`](../../../Euler/LocalTheory/WholeSpace/Gaussian/Elliptic.lean#L186)
and
[`Euler.WholeSpaceGaussian.elliptic_derivative_logarithmic`](../../../Euler/LocalTheory/Continuation/BKM/Basic.lean#L128),
the split in heat time and the scalar logarithmic bound;
[`EulerOrdinarySobolev.logarithmic_gradient_bound`](../../../Euler/LocalTheory/Continuation/BKM/Basic.lean#L180),
the bound (6.7);
[`EulerOrdinarySobolev.Evolution.gradientIntegral_of_vorticity_bound`](../../../Euler/LocalTheory/Continuation/BKM/Basic.lean#L250),
the Gronwall step;
[`EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top`](../../../Euler/LocalTheory/Continuation/BKM/Basic.lean#L311),
the vorticity integral;
[`EulerOrdinarySobolev.FiniteLifespan.hasScalarEulerEvolution_iff`](../../../Euler/LocalTheory/Continuation/Existence.lean#L94),
a solution with scalar pressure exists on $[0, T]$ exactly when $0 < T < T_*$;
[`EulerOrdinarySobolev.FiniteLifespan.initial_nonzero`](../../../Euler/LocalTheory/Continuation/Nontriviality.lean#L59),
a datum with a finite lifespan is not zero.

**Code.** [`Euler/LocalTheory/`](../../../Euler/LocalTheory).

**Paper.** [§5.1, pp. 44–45](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=44);
[§6.3, pp. 55–56](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=55).
