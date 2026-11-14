# Every viscosity, and the torus

## What it does and why it is needed

Sections 3 to 10 work at viscosity one. The theorem is for every viscosity $\nu > 0$, and the
problem statement of the Clay Mathematics Institute has a second alternative, on the torus
$\mathbb{T}^3 = \mathbb{R}^3 / \mathbb{Z}^3$. Both follow from the flow at viscosity one by changes of
scale, because the Navier–Stokes equations have a scaling symmetry and the flow has compact
support. No new estimate is needed, except a uniqueness statement on the torus, which is much
easier than Lemma 10.5.

## The rescaling to viscosity $\nu$

Let $(u, p, f)$ be the flow and the force at viscosity one, and put
[(10.22), p. 124](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124)

$$
u_\nu(x, t) = \sqrt{\nu} \, u ( x / \sqrt{\nu}, t ), \qquad
p_\nu(x, t) = \nu \, p ( x / \sqrt{\nu}, t ), \qquad
f_\nu(x, t) = \sqrt{\nu} \, f ( x / \sqrt{\nu}, t ) .
$$

Lengths and velocities are multiplied by $\sqrt{\nu}$, and time is not changed. With $y = x / \sqrt{\nu}$,
each term of the momentum equation at viscosity $\nu$ for $(u_\nu, p_\nu)$ at the point $(x, t)$ is
$\sqrt{\nu}$ times the corresponding term at viscosity one for $(u, p)$ at $(y, t)$. For the viscous
term, for instance, $\nu \, \Delta_x u_\nu = \nu \cdot \sqrt{\nu} \cdot \nu^{-1} \, \Delta_y u = \sqrt{\nu} \, \Delta_y u$. So

$$
\partial_t u_\nu + (u_\nu \cdot \nabla) u_\nu - \nu \Delta u_\nu + \nabla p_\nu = f_\nu, \qquad \nabla \cdot u_\nu = 0 .
$$

Since time is not rescaled, the datum is still zero, the singular time is still one, and the
force is still supported in a compact set of positive times. The spatial support becomes
$K_\nu = \sqrt{\nu} K$. The speed is multiplied by $\sqrt{\nu}$, so it is still unbounded as $t \uparrow 1$,
and the energy by a constant
[(10.23), p. 124](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124):

$$
\| u_\nu(t) \|_2^2 = \nu^{5/2} \, \| u(t) \|_2^2 ,
$$

one power of $\nu$ from the squared amplitude and $\nu^{3/2}$ from the volume.

The same change of scale, read backwards, carries competitors. If $(v_\nu, P_\nu)$ is a smooth
solution on $[0, \infty)$ at viscosity $\nu$ with the force $f_\nu$, zero initial velocity and bounded
energy, then $v(y, t) = \nu^{-1/2} v_\nu ( \sqrt{\nu} y, t )$ and $P(y, t) = \nu^{-1} P_\nu ( \sqrt{\nu} y, t )$ form
such a solution at viscosity one with the force $f$. Section 10 excludes it. This proves
Theorem 1.1.

One more fact is carried along, for the torus. The flow of Section 9 is at rest for
$|t| \le 3/8$, and so is the rescaled one, because the rescaled fields at time $t$ are multiples
of the original fields at time $t$.

## The torus

**Corollary 10.6** ([Corollary 10.6, p. 125](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=125)).
For every $\nu > 0$ there is a smooth force on $\mathbb{T}^3 \times [0, \infty)$, compactly supported in
time, for which the solution $(U, P_{\mathrm{per}})$ of the periodic equations with viscosity $\nu$ and
zero initial velocity is smooth on $[0, 1)$ and satisfies
$\limsup_{t \uparrow 1} \| U(t) \|_{L^\infty(\mathbb{T}^3)} = \infty$. Before time one its velocity and
pressure are supported in a fixed compact subset of the open cube $Q_0 = (-1/2, 1/2)^3$. There is
no global smooth periodic solution for the same datum and force.

The proof has four moves.

*Compression.* The set $K_\nu$ holds the velocity and the pressure before time one. The force is
compactly supported in space and time, and its support in space need not lie in $K_\nu$: the
properties of Theorem 1.1 do not say so, and in the Lean construction it lies in the dilation of
$K_\nu$ by two. So let $K_\nu' \supseteq K_\nu$ be a compact set that contains the support in space
of the force as well. It need not fit into the cube. Take $\lambda > 1$, put
$t_0 = 1 - \lambda^{-2}$, and define for $t \ge t_0$

$$
\tilde u(x, t) = \lambda \, u_\nu ( \lambda x, \lambda^2 (t - t_0) ), \qquad
\tilde p(x, t) = \lambda^2 \, p_\nu ( \lambda x, \lambda^2 (t - t_0) ), \qquad
\tilde f(x, t) = \lambda^3 \, f_\nu ( \lambda x, \lambda^2 (t - t_0) ) ,
$$

and zero for $t < t_0$. This is the parabolic scaling: space shrinks by $\lambda$ and time runs
$\lambda^2$ times faster. Each term of the equation is multiplied by $\lambda^3$, so the viscosity
remains $\nu$. The new clock $\lambda^2 (t - t_0) = \lambda^2 (t - 1) + 1$ fixes the time one, so the
singular time is unchanged, and the old initial time becomes $t_0 \in (0, 1)$. The fields are
smooth across $t = t_0$ because the flow is at rest for a while after its start and the force
vanishes there. The velocity and the pressure before time one are now supported in
$\lambda^{-1} K_\nu$ and the force in $\lambda^{-1} K_\nu'$, and $\lambda$ is chosen so large that the
larger set $\lambda^{-1} K_\nu'$ lies inside $Q_0$, away from its boundary.

*The lattice sum.* Put

$$
U(x, t) = \sum_{k \in \mathbb{Z}^3} \tilde u(x + k, t), \qquad
P_{\mathrm{per}}(x, t) = \sum_{k \in \mathbb{Z}^3} \tilde p(x + k, t), \qquad
F_{\mathrm{per}}(x, t) = \sum_{k \in \mathbb{Z}^3} \tilde f(x + k, t) .
$$

Different translates have disjoint supports, with a gap between them. Near every point at most
one term is nonzero, so the sums are smooth, and they satisfy the same equations, the nonlinear
term included: a product of two different translates vanishes. The force is smooth, periodic,
and zero outside a bounded interval of times.

*The blowup.* Near the singular point only the term $k = 0$ is nonzero, so the speed of $U$ is
unbounded as $t \uparrow 1$.

*No global periodic solution.* Two smooth solutions with the same force and the same datum, each
with a periodic velocity and a periodic pressure, agree on every $[0, T]$, $T < 1$. On the torus
this is the classical energy argument, with no cutoff and no pressure recovery, since integration
over a period removes the transport and the pressure terms. The pressure term integrates to zero
because the pressure is periodic, which is why a periodic solution is asked to have a periodic
pressure. The difference $w$ satisfies

$$
\frac12 \frac{d}{dt} \| w \|_{L^2(\mathbb{T}^3)}^2 + \nu \, \| \nabla w \|_{L^2(\mathbb{T}^3)}^2 \le \| \nabla U \|_\infty \, \| w \|_{L^2(\mathbb{T}^3)}^2 ,
$$

and Gronwall's inequality gives $w = 0$. A global smooth periodic solution would therefore agree
with $U$ before time one. It is continuous and periodic, hence bounded up to time one, and $U$ is
not. Note that no energy bound is asked of the competitor here: on the torus a continuous field
is bounded.

## In Lean

The general change of scale is the map $g \mapsto a \, g(t, b x)$, and one identity says that
multiplying lengths and velocities by $a$ multiplies the viscosity by $a^2$. Theorem 1.1 is
assembled in four steps from the flow at viscosity one, this identity, and Section 10, as the
theorem `theorem_1_1_with_initial_rest` of [§](01-theorem.md). The following points differ in
form from the paper.

- *The compressed flow is again a flow of Theorem 1.1.* The Lean proof shows that the compressed
  fields have all the properties of the theorem at the same viscosity, with $K$ replaced by
  $\lambda^{-1} K$, and then forgets where they came from. Lean writes `l` for $\lambda$ and the clock
  as $l^2 (t - 1) + 1$. The factor is chosen so that $\lambda^{-1} K$ lies in the open cube and the
  compressed velocity, pressure and force vanish outside the cube $|x_i| \le 1/4$. The force has
  its own clause because the properties of the theorem do not place its support in $K$.
- *After time one.* The properties of the theorem say nothing about the fields after time one.
  Before the sum, the velocity and the pressure are set to zero from time one on, so that the
  support bounds hold at all times and the lattice sums are locally finite.
- *Periodic fields are functions on $\mathbb{R}^3$ with unit periods.* A nonzero periodic function has
  no compact support in $\mathbb{R}^3$, so the support clauses are about the part of the support in
  the closed cube $[-1/2, 1/2]^3$, which lies in a compact subset $K$ of the open cube.
- *Uniqueness is proved at viscosity one.* The energy argument is carried out once, at viscosity
  one, and moved to viscosity $\nu$ by the change of time and amplitude
  $u \mapsto \nu^{-1} u ( \nu^{-1} t, x )$, which keeps the spatial periods. The paper runs the estimate
  at viscosity $\nu$.
- *The exclusion on the torus stands alone.* The exclusion of Theorem 1.1 is about competitors of
  finite energy on $\mathbb{R}^3$ and is not used here. The periodic competitor is excluded directly,
  by the uniqueness above.

[§](lemmas.json#corollary-10-6) has the three steps of the proof as Lean states them. The
statement of the corollary itself is read against Lean on the statement sheet of level 7.

**Lean.** [`NavierStokesR3.ViscosityScaling.rescale_residual`](../../../NavierStokes/R3/Scaling/Viscosity.lean#L186),
the residual under a change of scale;
[`NavierStokesR3.ProblemStatement.UniformFiniteEnergy.spatial_smul`](../../../NavierStokes/R3/Scaling/Viscosity.lean#L55),
a uniform bound of the energy is kept under a change of scale; the factor of (10.23) is computed
in its proof;
[`NavierStokesR3.ViscosityScaling.candidate_at_viscosity`](../../../NavierStokes/R3/Scaling/Viscosity.lean#L278),
the flow at viscosity $\nu$;
[`NavierStokesR3.ViscosityScaling.normalizedGlobalSolution`](../../../NavierStokes/R3/Scaling/Viscosity.lean#L288),
a competitor at viscosity $\nu$ gives one at viscosity one;
[`NavierStokes.PeriodicPaper.exists_compression_scale`](../../../NavierStokes/Periodic/Paper/ScalingSupport.lean#L97),
the choice of $\lambda$;
[`NavierStokesR3.ParabolicScaling.compressedCandidate`](../../../NavierStokes/Periodic/Periodize/Parabolic.lean#L169),
the compressed flow has the properties of Theorem 1.1;
[`NavierStokes.PeriodicLocalization.navier_stokes_periodize`](../../../NavierStokes/Periodic/Periodize/PDE.lean#L124),
the lattice sums satisfy the equation;
[`NavierStokes.PeriodicPaper.of_compact_candidate`](../../../NavierStokes/Periodic/Paper/Theorem.lean#L244),
the lattice sums have the properties of Corollary 10.6;
[`NavierStokes.PeriodicUniqueness.energy_balance`](../../../NavierStokes/Analysis/Periodic/Uniqueness.lean#L397)
and
[`NavierStokes.PeriodicUniqueness.classical_uniqueness_on_Icc`](../../../NavierStokes/Analysis/Periodic/Uniqueness.lean#L472),
the energy identity of the difference and uniqueness on the torus at viscosity one;
[`NavierStokes.PeriodicViscosityUniqueness.classical_uniqueness_on_Icc`](../../../NavierStokes/Periodic/Viscosity/Uniqueness.lean#L90),
uniqueness on the torus at every viscosity;
[`NavierStokes.MaximalLifespan.unbounded_excludes_continuous_extension`](../../../NavierStokes/Iteration/Candidate/MaximalLifespan.lean#L159),
a continuous periodic field cannot agree with an unbounded one up to time one;
[`NavierStokes.PeriodicPaper.CandidateProperties.no_global_solution`](../../../NavierStokes/Periodic/Paper/Theorem.lean#L202),
no global smooth periodic solution;
[`NavierStokes.PeriodicPaper.periodic_corollary`](../../../NavierStokes/Periodic/Paper/Theorem.lean#L307),
Corollary 10.6.

**Code.** [`NavierStokes/R3/Scaling/`](../../../NavierStokes/R3/Scaling),
[`NavierStokes/Periodic/`](../../../NavierStokes/Periodic),
[`NavierStokes/Outline.lean`](../../../NavierStokes/Outline.lean),
[`NavierStokes/R3/Theorem.lean`](../../../NavierStokes/R3/Theorem.lean).

**Paper.** [the proof of Theorem 1.1 in §10.4, p. 124](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124);
[§10.5, pp. 125–126](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=125).
