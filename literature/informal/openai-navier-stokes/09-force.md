# The force and the energy

## What it does and why it is needed

The local field lives near the singular point and for times close to one. Theorem 1.1 asks for a
flow on all of $\mathbb{R}^3$ that starts from rest, stays in one compact set, and solves the
equations with a force that is smooth and compactly supported in $\mathbb{R}^3 \times (0, \infty)$. The
force is defined as the residual for $t < 1$, so three things have to be done: cut the field off
without losing zero divergence, show that the residual of the cut field extends smoothly through
$t = 1$, and bound the energy. The second is the point of the whole construction. It is where the
flatness of the residual is used.

## Localization

By Section 8 the local velocity is $\operatorname{curl} A + B \, e_\theta$ with a vector potential $A$
and an azimuthal field $B \, e_\theta$, both smooth across the axis, and $A = 0$ in the exterior where
the field is the heat swirl. Choose an axisymmetric cutoff $\chi_x$ in space and a cutoff $\chi_t$ in
time, both equal to one near the singular point, with $\chi_t = 0$ for small $t$, and put
$c = \chi_x \chi_t$ and
[(10.4), p. 118](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=118)

$$
u = \operatorname{curl} ( c A ) + c B \, e_\theta, \qquad p = c \, p_{\mathrm{loc}} .
$$

The cutoff is applied to the potential, so $\operatorname{div} u = 0$ exactly. Since
$q \le C_0 ( \tau + |z|^{1/D} )$, a small enough cutoff keeps its support inside the domain of the local
field. The fields vanish for small $t$, are supported in the compact set
$K = \operatorname{supp} \chi_x$, and agree with the local field near the singular point
([Proposition 10.1, p. 117](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=117)).
For $0 \le t < 1$ the force is defined to be the residual, $f = \mathcal{R}(u, p)$, with all the terms
that the cutoffs produce.

## The limits at time one

**Lemma 10.2** ([Lemma 10.2, p. 118](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=118)).
For all $\alpha$ and $j$ the derivative $\partial_x^\alpha \partial_t^j f$ converges uniformly on
$\mathbb{R}^3$ as $t \uparrow 1$, to a smooth function supported in $K$ whose derivatives all vanish at
the origin.

The proof looks at three regions of the slice $t = 1$.

- *Away from the origin, $z \ne 0$.* There $q \ge |z|^{1/D} > 0$. The sums of Sections 4 and 8 are
  locally finite where $q$ is bounded below, and every derivative of $A$, $B$ and $p_{\mathrm{loc}}$ is
  bounded up to $t = 1$. A function whose time derivative is bounded has a limit.
- *Away from the origin, $z = 0$ and $r > 0$.* For $t$ close to one such a point is in the exterior
  $X \ge X_{\mathrm{ext}}$, where the field is the explicit heat swirl. Its derivatives are bounded
  for $r$ bounded below
  ([(10.8), p. 119](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=119)),
  and its residual before the cutoff is zero.
- *Near the origin.* There the cutoffs equal one and $f$ is the residual of the local field, which
  is flat:
  [(10.9), p. 119](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=119)

$$
| \partial_x^\alpha \partial_t^j f(x, t) | \le C_{\alpha, j, N} \, ( \tau + |z|^{1/D} )^N \qquad \text{for every } N .
$$

  So each derivative is small in a small ball for late times, and the limit at the origin is zero.

The velocity itself has no limit at the origin. The force does, because it is the sum of terms
that diverge separately and cancel to every order.

## The extension, and the energy

Given the limits $F_j = \lim_{t \uparrow 1} \partial_t^j f$, one continues $f$ to $t \ge 1$ by a Borel
sum of the Taylor series $\sum_j F_j(x) (t - 1)^j / j!$, in which each term is multiplied by a cutoff
in time that vanishes one unit of time after $t = 1$. All derivatives match at $t = 1$, so the
result is smooth, and it is supported in $K \times [0, 2]$ and vanishes near $t = 0$
([Lemma 10.3, p. 120](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=120)).
Nothing is claimed about the flow for $t \ge 1$. The force after time one is there only to make
the force smooth.

For the energy, multiply the equation by $u$ and integrate. The transport and pressure terms
vanish because $u$ is divergence free and compactly supported, and with $u(0) = 0$
[(10.13), p. 121](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121)

$$
\| u(t) \|_2^2 + 2 \int_0^t \| \nabla u(s) \|_2^2 \, ds \le \Big( \int_0^t \| f(s) \|_2 \, ds \Big)^2 \qquad (0 \le t < 1) ,
$$

and the right side is bounded because $f$ is bounded with compact support
([Lemma 10.4, p. 121](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121)).
The speed is unbounded as $t \uparrow 1$ because the cut field agrees with the local field near the
singular point. Together these are the properties of the flow in Theorem 1.1 at viscosity one,
[§](lemmas.json#candidate).

## In Lean

The Lean proof makes the same cuts and reaches the same properties, by a slightly different path.

- *The cutoffs are fixed.* The cutoff in space equals one for $r^2 \le 1/32$, $|z| \le 1/8$ and
  vanishes outside the cylinder $r \le 1/4$, $|z| \le 1/4$, which is the set $K$. The cutoff in time
  vanishes for $|t| \le 3/8$ and equals one for $t \ge 3/4$. They need not be small: in Lean every
  term of the sum of Section 8 is cut, the base flow included, so the summed fields are smooth
  for all $t < 1$ and not only near the singular point. The potential that is cut also holds the
  swirl of the base flow, where the paper keeps it in $B$, so the two cut velocities agree where
  the cutoff in space is constant and can differ elsewhere.
- *A periodic model.* The cut fields are first made periodic in space, with period one. The
  limits of Lemma 10.2, locally uniform in $x$, and the extension of Lemma 10.3 are proved for
  this periodic model. The fields on $\mathbb{R}^3$ are then the cut fields extended by zero, with
  the periodic force times a spatial cutoff equal to one on the cylinder. They agree with the
  periodic ones near every point of a cube around the cylinder, and since derivatives are local
  they satisfy the same equation.
- *What is a clause and what is a step.* That the cut fields agree with the local field near the
  singular point, and that the limits of the force are flat at the origin, are used inside the
  proofs. They are not clauses of the Lean theorem, whose fields are given by an existence
  statement.
- *The time support of the force.* The flow is at rest for $t \le 3/8$. The force is multiplied by
  a second cutoff in time, equal to one on $[3/8, 1]$ and supported in $[1/16, 21/16]$. This does
  not change the equation before time one, and puts the support of the force in
  $[1/16, 21/16]$ times the dilation of $K$ by two, a compact subset of positive time. The paper
  has $K \times [0, 2]$.
- *The blowup.* The cut velocity at the origin is the base velocity of Section 4 for $t$ close to
  one, so $|u(t, 0)| \to \infty$.
- *The energy.* The clause of the theorem is a uniform bound, and it is proved from the energy
  inequality with an integrating factor. The sharper bound (10.13) with the dissipation is a
  separate theorem,
  [`NavierStokesR3.CompactEnergy.candidate_energy_estimates`](../../../NavierStokes/R3/Energy/IntegratedDissipation.lean#L257 "outside"),
  which the main theorems do not use.

**Lean.** [`NavierStokes.SpatialLocalization.spatialCutoff`](../../../NavierStokes/Iteration/Localization/Spacetime/Spatial.lean#L78)
and
[`NavierStokes.TimeLocalization.activatedVelocity`](../../../NavierStokes/Iteration/Localization/Spacetime/Time.lean#L52),
the cutoffs of Proposition 10.1;
[`NavierStokes.SpatialLocalization.supportCylinder`](../../../NavierStokes/Iteration/Localization/Spacetime/Spatial.lean#L86),
the compact set $K$;
[`NavierStokes.MixedPeriodicAssembly.periodicVelocity_divergence_free`](../../../NavierStokes/Iteration/Mixed/PeriodicAssembly.lean#L138)
and
[`NavierStokes.MixedPeriodicAssembly.periodicVelocity_speed_unbounded`](../../../NavierStokes/Iteration/Mixed/PeriodicAssembly.lean#L302),
the periodic model is divergence free and its speed is unbounded;
[`NavierStokes.JointResidualLimits.boundaryLimits_joint`](../../../NavierStokes/Iteration/Endpoint/JointResidualLimits.lean#L172),
the limits of Lemma 10.2;
[`NavierStokes.SpacetimeGluing.smoothExtension`](../../../NavierStokes/Iteration/Endpoint/SpacetimeGluing.lean#L65),
the Borel extension past $t = 1$;
[`NavierStokes.CandidateFromLimits.force`](../../../NavierStokes/Iteration/Candidate/FromLimits.lean#L107),
[`NavierStokes.CandidateFromLimits.force_smooth`](../../../NavierStokes/Iteration/Candidate/FromLimits.lean#L112),
[`NavierStokes.CandidateFromLimits.force_eq_activated_residual`](../../../NavierStokes/Iteration/Candidate/FromLimits.lean#L135)
and
[`NavierStokes.CandidateFromLimits.force_time_support`](../../../NavierStokes/Iteration/Candidate/FromLimits.lean#L148),
the force of Lemma 10.3;
[`NavierStokes.CandidateFromLimits.candidate_properties`](../../../NavierStokes/Iteration/Candidate/FromLimits.lean#L164),
the properties of the periodic model;
[`NavierStokes.R3CompactCandidate.of_periodic_local_model`](../../../NavierStokes/R3/Candidate/Compact.lean#L214)
and
[`NavierStokes.R3CompactCandidate.of_localized_fields`](../../../NavierStokes/R3/Candidate/Compact.lean#L270),
the fields on $\mathbb{R}^3$ inherit the equation;
[`NavierStokesR3.PositiveTimeForce.timeCutoff`](../../../NavierStokes/R3/Candidate/PositiveTimeForce.lean#L53)
and
[`NavierStokesR3.PositiveTimeForce.force_compactPositiveTimeSupport`](../../../NavierStokes/R3/Candidate/PositiveTimeForce.lean#L98),
the support of the force in positive time;
[`NavierStokesR3.CompactEnergy.uniform_finite_energy`](../../../NavierStokes/R3/Energy/Compact.lean#L276),
the bounded energy;
[`NavierStokesR3.SelectedCandidate.of_localized_fields`](../../../NavierStokes/R3.lean#L185),
the properties on $\mathbb{R}^3$ from those of the periodic model;
[`NavierStokesR3.SelectedCandidate.selected_candidate_one_with_initial_rest`](../../../NavierStokes/R3.lean#L240 "alone"),
the flow of Theorem 1.1 at viscosity one, at rest for $|t| \le 3/8$.

**Code.** [`NavierStokes/Iteration/Localization/Spacetime/`](../../../NavierStokes/Iteration/Localization/Spacetime),
[`NavierStokes/Iteration/Endpoint/`](../../../NavierStokes/Iteration/Endpoint),
[`NavierStokes/Iteration/Candidate/`](../../../NavierStokes/Iteration/Candidate),
[`NavierStokes/R3/Candidate/`](../../../NavierStokes/R3/Candidate),
[`NavierStokes/R3/Energy/`](../../../NavierStokes/R3/Energy),
[`NavierStokes/R3.lean`](../../../NavierStokes/R3.lean).

**Paper.** [§10.1 and §10.2, pp. 117–120](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=117);
[Lemma 10.4, p. 121](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121).
