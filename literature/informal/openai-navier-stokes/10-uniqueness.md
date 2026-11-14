# Uniqueness

## What it does and why it is needed

So far there is one flow that becomes unbounded at time one. The theorem says more: for the same
force and the same zero datum there is *no* smooth solution on $[0, \infty)$ with bounded energy. A
flow that blows up does not exclude another one that does not, unless solutions are unique. So the
last analytic step is a uniqueness statement, and it has to hold in the class of the competitor,
which is wide. A competitor is smooth and its energy is bounded. Nothing is assumed about the decay
of its derivatives at infinity, and nothing about its pressure except that it is smooth. The
constructed flow, by contrast, has compact support. The difficulty is the pressure of the
competitor.

## The statement

**Lemma 10.5** ([Lemma 10.5, p. 121](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121)).
Fix $T < 1$. Let $(v, P)$ be a smooth solution of the equations at viscosity one on
$\mathbb{R}^3 \times [0, T]$, with the force $f$ of Section 9 and zero initial velocity, such that
$\sup_{0 \le t \le T} \| v(t) \|_{L^2} < \infty$. Then $v = u$ on $[0, T]$, where $u$ is the flow of
Section 9.

## The idea

Write $w = v - u$ for the difference, $\pi = P - p$ for the difference of the pressures, and
$g_{ij} = v_i v_j - u_i u_j$. The common force cancels, and
[(10.15), p. 121](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121)

$$
\partial_t w + (v \cdot \nabla) w + (w \cdot \nabla) u = \Delta w - \nabla \pi, \qquad \operatorname{div} w = 0 .
$$

On a bounded domain one would multiply by $w$ and integrate. Here $w$ is only in $L^2$, so the
equation is multiplied by $\chi_R \, w$ with a cutoff $\chi_R$ that equals one on the ball of radius
$R$, and $R$ is sent to infinity at the end. The cutoff produces boundary terms that contain
derivatives of $\chi_R$, of size $1/R$ or smaller. The one with $|w|^2$ is bounded by the energy,
and the one with $|w|^3$ by the Sobolev inequality. The one with the pressure,
$\int \pi \, w \cdot \nabla \chi_R$, cannot be bounded as long as $\pi$ is unknown. So the proof first
recovers the pressure from the velocities.

*The pressure gradient.* Taking the divergence of the equation gives
$\Delta \pi = - \sum_{i,j} \partial_i \partial_j g_{ij}$. The natural solution is
[(10.16), p. 121](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121)

$$
\pi_* = \sum_{i, j = 1}^{3} R_i R_j \, g_{ij} ,
$$

where $R_i$ is the Riesz transform, with Fourier multiplier $i \xi_i / |\xi|$. Since $g_{ij}(t)$ is
integrable, uniformly in $t$, this is a distribution, bounded in a Sobolev space of negative order.
The claim is $\nabla \pi = \nabla \pi_*$. The two have the same Laplacian, so their difference is
harmonic, and a harmonic function need not vanish: it could be a polynomial. What excludes this
is the equation itself. Averaged in time against a test function $a(t)$, the equation expresses
$\int a \, \nabla \pi \, dt$ by $w$ and $g$, which shows that $H_a = \int a \, ( \nabla \pi - \nabla \pi_* ) \, dt$
lies in $H^{-3}(\mathbb{R}^3)$. A harmonic distribution in $H^{-3}$ has a Fourier transform that is a
function, square integrable with a weight, and supported at the origin. So it is zero.

*The pressure flux.* Let $\varphi_R(x) = \varphi(x / R)$ for a fixed bump $\varphi$ that equals one on
the unit ball, and $\chi_R = \varphi_R^8$. Three quantities measure $w$ on the ball: the energy
$E_R = \int \chi_R |w|^2$, the dissipation $A_R = ( \int \chi_R |\nabla w|^2 )^{1/2}$, and
$B_R = \| \varphi_R^4 w \|_{L^6}$. By the Sobolev inequality
[(10.17), p. 122](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=122)

$$
B_R \le C \, ( A_R + R^{-1} \| w \|_2 ) .
$$

To estimate $\int \pi_* \, w \cdot \nabla \chi_R$ the cutoff is moved inside the Riesz transforms
[(10.18), p. 122](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=122):

$$
\varphi_R^4 \, \pi_* = \sum_{i,j} R_i R_j ( \varphi_R^4 g_{ij} ) + \sum_{i,j} [ \varphi_R^4, R_i R_j ] \, g_{ij} .
$$

The first sum is a Riesz transform of a localized function and is bounded through $B_R$. The second
is a commutator. The kernel of $R_i R_j$ is bounded by $C |x - y|^{-3}$, and the commutator gains the
factor $\min ( |x - y| / R, 1 )$ from the difference of the cutoff at the two points, so its kernel
is in $L^{4/3}$ with norm at most $C R^{-3/4}$. Together
[(10.19), p. 123](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=123)

$$
\Big| \int \pi \, w \cdot \nabla \chi_R \Big| \le C_T \, R^{-1} \, \big[ ( B_R + 1 ) \, B_R^{1/2} + R^{-3/4} B_R^{3/4} \big] .
$$

*The energy.* Pairing the equation with $\chi_R w$ gives

$$
\tfrac12 E_R' + A_R^2 = - \int \chi_R \, (w \cdot \nabla) u \cdot w + \tfrac12 \int |w|^2 \Delta \chi_R + \tfrac12 \int |w|^2 \, v \cdot \nabla \chi_R + \int \pi \, w \cdot \nabla \chi_R .
$$

Take $R$ so large that $\chi_R = 1$ near the support of $u$. Then $v = w$ where $\nabla \chi_R \ne 0$,
and the transport flux is at most $C_T R^{-1} B_R^{3/2}$. This uses the compact support of the
constructed flow, and so do the bounds of $u$ and of $\nabla u$ on all of $\mathbb{R}^3$. The term
with $\Delta \chi_R$ is at most $C_T R^{-2}$. After (10.17) every
flux is bounded by $R^{-1}$ times a power of $A_R$ that is at most $3/2$. Since $3/2 < 2$, Young's
inequality absorbs these powers into the dissipation on the left, and

$$
\tfrac12 E_R' + \tfrac12 A_R^2 \le \| \nabla u \|_\infty \, E_R + \frac{C_T}{R} .
$$

The gradient of $u$ is bounded on $[0, T]$ because $T < 1$, and $E_R(0) = 0$. Gronwall's inequality
gives $E_R(t) \le C_T' / R$, and $R \to \infty$ gives $w = 0$.

## From uniqueness to non-existence

Suppose $(v, P)$ is a smooth solution on $\mathbb{R}^3 \times [0, \infty)$ at viscosity one, with the
force $f$, zero initial velocity, and bounded energy. By the lemma on each $[0, T]$, $v = u$ on
$[0, 1)$. But $v$ is continuous on the compact set $[0, 1] \times K$, so it is bounded there, while
$u$ vanishes outside $K$ and is unbounded as $t \uparrow 1$. So there is no such solution
([the proof of Theorem 1.1 in §10.4, p. 124](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124)).

## In Lean

The lemma is proved for two solutions on a slab $\mathbb{R}^3 \times [0, T]$, $T > 0$, one of which has
its spatial supports in a compact set. That the force is the same is expressed by the equality of
the two residuals, so no force appears. The initial values need only agree. So the Lean lemma is
about any compactly supported smooth solution, and the constructed flow enters only when it is
applied. [§](lemmas.json#lemma-10-5) has the statement. Three points of the proof are done in
another way than in the paper.

- *The distribution $\pi_*$ is not formed.* The operator $R_i R_j$ is defined on Schwartz functions
  $\psi$ by its Fourier multiplier $- \xi_i \xi_j / |\xi|^2$, and $\pi_*$ enters only through the pairings
  $\int g_{ij} \, R_i R_j \psi$. It and the functional $H_a$ occur only as linear functionals on
  Schwartz functions, given by integrals. The identification of the gradients reads
  $\int \partial_k \pi \, \psi = - \operatorname{Re} \sum_{i,j} \int g_{ij} \, R_i R_j \partial_k \psi$ for every smooth
  compactly supported $\psi$ and every time in $(0, T)$. It is proved for time averages, as in the
  paper, and then for each time, since both sides are continuous in time.
- *No $L^p$ theory of singular integrals.* The paper bounds the first sum of (10.18) in $L^{3/2}$ by
  the boundedness of Riesz transforms on $L^p$. The Lean proof moves $R_i R_j$ to the test function:
  the localized tensor, in $L^{6/5}$, is paired with $R_i R_j$ of the test, in $L^6$, and the latter is
  bounded by the Sobolev inequality and the $L^2$ bound of $R_i R_j$, which is Plancherel's theorem.
  The cutoff that is commuted is $\varphi_R^2$ and not $\varphi_R^4$: since $\chi_R = \varphi_R^8$, one has
  $w \cdot \nabla \chi_R = \varphi_R^2 \cdot 8 \varphi_R^5 \, w \cdot \nabla \varphi_R$, the localized tensor is
  $\varphi_R^2 g_{ij}$, and the test is $8 \varphi_R^5 \, w \cdot \nabla \varphi_R$.
- *The kernel bound is derived.* The operator $R_i R_j$ is written as the integral over all positive
  times of second derivatives of the heat semigroup, and the Hessian of the heat kernel, integrated
  in time, is at most $C |z|^{-3}$. The commutator is this kernel times the difference of the cutoff.

With these changes the bound on the pressure flux has another form than (10.19): the flux is at
most a constant times $( B_R^{1/2} + 1 ) ( A_R / R + R^{-2} ) + R^{-7/4} B_R^{3/4}$. After (10.17) every
power of $A_R$ in it is still at most $3/2$, which is all that the last step uses.

**Lean.** [`NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`](../../../NavierStokes/R3/Comparison/FiniteEnergyComparison.lean#L48),
Lemma 10.5 for a compactly supported smooth solution;
[`NavierStokesR3.ConservativeDifference.conservative_difference_equation`](../../../NavierStokes/R3/Comparison/Difference/ConservativeDifference.lean#L100),
the equation (10.15) in divergence form, at each point;
[`NavierStokesR3.ConservativeDifference.weak_pressure_gradient_on_slab`](../../../NavierStokes/R3/Comparison/Difference/ConservativeDifference.lean#L136),
the same equation against a test function, with the derivatives moved to the test;
[`NavierStokesR3.ConservativeDifference.weak_pressure_poisson`](../../../NavierStokes/R3/Comparison/Difference/ConservativeDifference.lean#L291),
the equation $\Delta \pi = - \sum \partial_i \partial_j g_{ij}$ against a test function;
[`NavierStokesR3.Comparison.rieszTest_eq_integral_heatSecondTest`](../../../NavierStokes/R3/Riesz/HeatRepresentation.lean#L127),
$R_i R_j$ as an integral of the heat semigroup;
[`NavierStokesR3.HarmonicTestFunctionals.eq_zero_of_compact_harmonic`](../../../NavierStokes/R3/Fourier/HarmonicTestFunctionals.lean#L118),
a harmonic functional bounded in $H^{-3}$ is zero;
[`NavierStokesR3.PressureRecovery.averaged_value_zero`](../../../NavierStokes/R3/Pressure/Recovery/Theorem.lean#L270),
the functional $H_a$ vanishes;
[`NavierStokesR3.PressureRecovery.gradient_recovery`](../../../NavierStokes/R3/Pressure/Recovery/Theorem.lean#L390),
$\nabla \pi = \nabla \pi_*$ at every interior time;
[`NavierStokesR3.SelectedPressureFlux.pressure_flux_eq_canonical`](../../../NavierStokes/R3/Pressure/Flux/Selected.lean#L50),
the pressure flux in terms of the pairings;
[`NavierStokesR3.WeightedSobolev.cutoffL6_le`](../../../NavierStokes/R3/Sobolev/Weighted/Basic.lean#L184),
the Sobolev inequality (10.17);
[`NavierStokesR3.PressureFlux.pressurePair_decomposition`](../../../NavierStokes/R3/Pressure/Flux/Canonical.lean#L185),
the splitting (10.18);
[`NavierStokesR3.RieszTestOperators.lpNorm_six_rieszTest_le`](../../../NavierStokes/R3/Riesz/TestOperators.lean#L152),
the $L^6$ bound of $R_i R_j \psi$;
[`NavierStokesR3.Comparison.heatKernelSecond_integral_abs_le`](../../../NavierStokes/R3/HeatKernel/TimeBound.lean#L142),
the kernel bound $C |z|^{-3}$;
[`NavierStokesR3.Comparison.riesz_commutator_eq_heatKernel`](../../../NavierStokes/R3/HeatKernel/Commutator.lean#L75)
and
[`NavierStokesR3.Comparison.riesz_commutator_pair_bound`](../../../NavierStokes/R3/HeatKernel/Commutator.lean#L112),
the commutator and its bound by $R^{-3/4}$;
[`NavierStokesR3.PressureFlux.exists_uniform_pressure_flux_bound`](../../../NavierStokes/R3/Pressure/Flux/Canonical.lean#L411),
the bound on the pressure flux, uniform in the time and the radius;
[`NavierStokesR3.LocalizedDifferenceEnergy.difference_energy_balance`](../../../NavierStokes/R3/Energy/Localized/Difference.lean#L84),
the energy balance with the cutoff;
[`NavierStokesR3.LocalizedFluxEstimates.transport_flux_bound`](../../../NavierStokes/R3/Energy/Localized/Boundary/FluxEstimates.lean#L73)
and
[`NavierStokesR3.LocalizedFluxEstimates.weight_laplacian_flux_bound`](../../../NavierStokes/R3/Energy/Localized/Boundary/FluxEstimates.lean#L172),
the transport flux and the term with $\Delta \chi_R$;
[`NavierStokesR3.ComparisonRateBound.exists_uniform_rate_bound`](../../../NavierStokes/R3/Comparison/Bounds/RateBound.lean#L139),
Young's inequality, with one constant for all radii;
[`NavierStokesR3.ComparisonGronwall.le_div_radius_of_deriv_le`](../../../NavierStokes/R3/Comparison/Gronwall.lean#L80),
Gronwall's inequality with the error $C / R$;
[`NavierStokesR3.WholeSpaceEnergyLimit.eq_zero_of_weighted_rate_bound`](../../../NavierStokes/R3/Energy/Localized/Limit/WholeSpaceLimit.lean#L84),
the limit $R \to \infty$;
[`NavierStokesR3.WholeSpaceComparisonClosure.eq_of_pressure_flux_bound`](../../../NavierStokes/R3/Comparison/WholeSpaceClosure.lean#L56),
equality of the two solutions from the bound on the pressure flux;
[`NavierStokesR3.WholeSpaceUniqueness.candidate_global_agrees_before_one`](../../../NavierStokes/R3/Comparison/FiniteEnergyComparison.lean#L123),
a global solution of bounded energy agrees with the flow before time one;
[`NavierStokes.ProblemStatement.SpeedUnboundedAtOne.not_agree_of_compact`](../../../NavierStokes/ProblemStatement.lean#L129),
a field smooth up to time one cannot agree with an unbounded field of compact support;
[`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution_one`](../../../NavierStokes/R3/Candidate/Breakdown.lean#L46),
no global solution of bounded energy at viscosity one.

**Code.** [`NavierStokes/R3/Comparison/`](../../../NavierStokes/R3/Comparison),
[`NavierStokes/R3/Pressure/`](../../../NavierStokes/R3/Pressure),
[`NavierStokes/R3/Riesz/`](../../../NavierStokes/R3/Riesz),
[`NavierStokes/R3/Fourier/`](../../../NavierStokes/R3/Fourier),
[`NavierStokes/R3/HeatKernel/`](../../../NavierStokes/R3/HeatKernel),
[`NavierStokes/R3/Sobolev/`](../../../NavierStokes/R3/Sobolev),
[`NavierStokes/R3/Energy/Localized/`](../../../NavierStokes/R3/Energy/Localized),
[`NavierStokes/R3/Integration/`](../../../NavierStokes/R3/Integration),
[`NavierStokes/R3/Candidate/Breakdown.lean`](../../../NavierStokes/R3/Candidate/Breakdown.lean).

**Paper.** [§10.3, pp. 121–123](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=121);
[the proof of Theorem 1.1 in §10.4, p. 124](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124).
