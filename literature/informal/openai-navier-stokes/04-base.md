# The base flow

## What it does and why it is needed

The leading field solves only the leading equations. It ignores the radial momentum equation
beyond the pressure balance, axial viscosity, and all terms that are smaller by powers of $q^{2h}$.
Before any wave is added, these are removed to every order. The result is the *base flow*
$(u_B, p_B)$: smooth, axisymmetric, exactly divergence free, with
[(5.41), p. 60](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=60)

$$
\mathcal{R}(u_B, p_B) = - (\partial_r + 2/r) \, T_{\mathrm{phys}, \theta} \, e_\theta - (\partial_r + 1/r) \, T_{\mathrm{phys}, z} \, e_z + E_B ,
$$

where the stress $T_{\mathrm{phys}}$ is supported in the annulus $X_a \le X \le X_b$ and has the leading
stress of Section 3 as its main term, and the error $E_B$ is flat: each of its derivatives is
$O(q^M)$ for every $M$, uniformly on bounded ranges of $X$. This is Proposition 5.5
([Proposition 5.5, p. 60](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=60)),
[§](lemmas.json#proposition-5-5). After this step the only obstruction to a smooth force is one
explicit stress in the annulus, which is what the waves are for.

## The idea

*An expansion in $q^{2h}$.* Write the field as a formal series whose $n$-th term carries the factor
$q^{2nh}$, with the leading profile as the term $n = 0$. Substituting into the equations gives, at
each order, a linear system for the new profiles whose sources come from the lower orders. Near
the axis this system has a unique solution with zero values on the axis, analytic in $\eta$
([Lemma 5.1, p. 47](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=47)).

*Moments.* Each order is then extended to all radii. As for the leading profile, its tangential
residual is the radial divergence of a stress, and for that stress to vanish outside the annulus
the total radial integrals of the residual must vanish. Five radial moments of the new profiles
control this, and they are set to zero by a finite correction supported in the first of the two
reserved intervals
([Lemma 5.2, p. 50](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=50)).
By induction every finite truncation is divergence free, and its residual beyond the stress
divergence gains a factor $q^{2h}$ with each order, while each derivative costs a power of $q$
that does not grow with the order
([Proposition 5.3, p. 55](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=55)).

*Summation.* The series has no reason to converge. It is summed in the manner of Borel's lemma:
the $n$-th term is multiplied by a cutoff $\chi(c_n q)$, equal to one near $q = 0$, with $c_n \to
\infty$ so fast that the sum of the cut terms and of all their derivatives converges. To keep the
divergence zero the cutoffs are applied to the stream functions and the curl is taken afterwards
([Lemma 5.4, p. 57](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=57)).
Near $q = 0$ all cutoffs up to any given order equal one, so the error is smaller than every
power of $q$. The loss of derivatives that is independent of the order is what makes one sequence
$c_n$ work for all derivatives.

## What the later steps use

- *The stress.* With $\hat T = q^{A + 1/2} T_{\mathrm{phys}}$, the difference $\hat T - T_0$ and its
  derivatives are bounded by $q^{h} \zeta \, \delta^{-N}$ in the annulus, with the weight $\zeta$ and the
  edge distance $\delta$ of Section 3
  ([(5.43), p. 60](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=60)).
  So the waves can be chosen from $T_0$ alone, and the rest is a correction.
- *The exterior.* The corrections vanish for large $X$, so beyond an exterior radius the base is
  still the exact heat swirl and its residual is identically zero.
- *The blowup.* The speed of the base flow is unbounded as $t \uparrow 1$.
- *The mean patch.* On the second reserved interval the base equals the leading power law, which
  Section 7 uses.

## In Lean

The base flow is a pair of definitions, `velocity` and `pressure`, that take the certificate and
the modulation of the profile of Section 3, a radius for the range of $X$ and a lower bound for the
first cutoff scale. The identity (5.41) defines the error as the difference, so its content is the
bound on the error. The blowup is read at a different place than in the paper. The paper follows
the swirl along a ray at fixed $X$. In Lean the axial velocity at the origin is computed exactly,

$$
u_B(t, 0) = (1 - t)^{-(1/2 + h)} \, j \, e_z \qquad (t < 1) ,
$$

with the positive axis bias $j$ of the profile, because the leading axial profile on the axis is
$4 \eta + j$ and every higher order vanishes on the axis. Since every later correction vanishes near
the axis, this is also the velocity of the final field at the origin for $t$ close to one.

**Lean.** [`NavierStokes.AnnularSlowBase.velocity`](../../../NavierStokes/Base.lean#L416)
and [`NavierStokes.AnnularSlowBase.pressure`](../../../NavierStokes/Base.lean#L420),
the base flow;
[`NavierStokes.AnnularSlowBase.divergence_zero`](../../../NavierStokes/Base.lean#L471),
$\operatorname{div} u_B = 0$;
[`NavierStokes.AnnularSlowBase.residual_identity`](../../../NavierStokes/Base.lean#L479),
the identity (5.41);
[`NavierStokes.AnnularSlowBase.error_jetRate`](../../../NavierStokes/Base.lean#L487),
the error is flat;
[`NavierStokes.AnnularSlowBase.weighted_jets`](../../../NavierStokes/Base.lean#L532),
the comparison (5.43);
[`NavierStokes.AnnularSlowBase.normalizedStress_zero_outside`](../../../NavierStokes/Base.lean#L560),
the stress vanishes outside the annulus;
[`NavierStokes.AnnularSlowBase.exterior_fields_eq_heat`](../../../NavierStokes/Base.lean#L637)
and
[`NavierStokes.AnnularSlowBase.exterior_residual_zero`](../../../NavierStokes/Base.lean#L652),
the exterior;
[`NavierStokes.AnnularSlowBase.axis_tendsto`](../../../NavierStokes/Base.lean#L519),
the speed at the origin tends to infinity;
[`NavierStokes.PositiveAxisExistence.positiveSolution_profiles_system`](../../../NavierStokes/Base/Axis/Existence.lean#L648),
the higher orders near the axis (Lemma 5.1);
[`NavierStokes.PositiveOrderMoments.exists_parameterized_exact_repair`](../../../NavierStokes/Base/Moments/PositiveOrder.lean#L478),
the five moments of one order (Lemma 5.2);
[`NavierStokes.SlowResidualMatching.navierStokesResidual_eq_stress_add_truncation`](../../../NavierStokes/Base/Slow/Residual/Matching.lean#L451),
a finite residual as stress divergence plus tails;
[`NavierStokes.ZerothStressIdentity.raw_stresses_eq`](../../../NavierStokes/Base/Construction/ZerothIdentity.lean#L252),
the stress of order zero is $T_0$;
[`NavierStokes.ConstructedSlowBase.repaired_finiteIdentities`](../../../NavierStokes/Base/Construction/ConstructedSlowBase.lean#L73),
the finite residual identities (Proposition 5.3);
[`NavierStokes.SlowBorelBase.exists_admissibleScales`](../../../NavierStokes/Base/Slow/Base/Borel.lean#L383),
the cutoff scales (Lemma 5.4);
[`NavierStokes.BaseResidual.baseResidual_jetRate_axis`](../../../NavierStokes/Base/Bounds/Residual.lean#L937),
the flat residual of the sum;
[`NavierStokes.SlowBaseEndpoint.final_fields_awayExtensions`](../../../NavierStokes/Base/Slow/Base/Endpoint.lean#L410),
the extension across $t = 1$ away from the origin.

**Code.** [`NavierStokes/Base/`](../../../NavierStokes/Base),
[`NavierStokes/Base.lean`](../../../NavierStokes/Base.lean), and
[`NavierStokes/Actual/Base/`](../../../NavierStokes/Actual/Base), the base flow read in the charts
of Section 5.

**Paper.** [§5, pp. 45–62](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=45).
