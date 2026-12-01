# The thought experiments about the forced blowup, checked

This folder changes one thing at a time in the forced blowup of level 7. The proof graph of level 7 on the site poses these changes as a set of thought experiments about the flow of

$$
\partial_tu+(u\cdot\nabla)u-\nu\Delta u+\nabla p=f,\qquad\mathrm{div}\thinspace u=0,
$$

constructed in `NavierStokesR3.breakdown`: what a finite arithmetic precision keeps, what a truncation of the construction needs, whether the force can be analytic or absent, what a change of the force does, how deep the first pulse band is, and how small the force can be. In this folder we prove the statements behind these experiments, on top of the libraries `NavierStokes`, `NavierStokesRobustness`, `NavierStokesQuantitative`, `NavierStokesRelax`, `NavierStokesLeiRen`, `NavierStokesRegularity` and `NavierStokesForceCurl`.

The rounding laws, the band conditions, the cycle counts and the scaling laws have their parameters as variables (the precision, the band, the exponent $h$, the cycle count, the viscosity, the singular time), and the numbers of the experiments are corollaries that the kernel checks. The other results are about the fields that they name. Other effects of the experiments remain model calculations, conditional claims or unresolved questions. None of the theorems is a stability statement for the blowup, and none removes the force. Most of them are elementary once the definitions of the library are in place, and no statement of this folder is claimed to be new mathematics.

The thought experiments quote numbers, and here many of them become theorems with their parameters as variables. The twelve band thresholds that the experiment on depth quotes for three of its conditions are confirmed, for instance, and the 811 bits of the experiment on precision become a statement about one rounded addition. The folder's headline theorems are tagged `answers` (see [`Questions.Answers`](../../Questions/Answers.lean)), and of the questions in [`Questions.NavierStokes`](../../Questions/NavierStokes.lean) the folder answers `perturbation`, `force`, `analytic`, `truncation`, `zoom`, `precision` and `unforced`.

## What we prove

The statements are about a few classes of flows. A flow of Theorem 1.1 at viscosity $\nu$ is a tuple $(u,p,f,K)$ with `NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K`: velocity and pressure are smooth for $0\leq t<1$ with spatial supports in the compact set $K$, the velocity is divergence free, starts from rest, has bounded energy and unbounded speed as $t\uparrow1$, and the smooth force $f$ of compact support in positive time is the residual of the equations for $0<t<1$.

`NavierStokesR3.BlowupAt ν T` is the same with the singular time $T$. `NavierStokesR3.RefinedProperties` adds the properties of the flows of `NavierStokesR3.breakdown_refined`: rest until late, a force that is flat at the singular point, and the exact velocity at the origin. The base velocity is the velocity of Proposition 5.5 of the paper without waves and corrections, at viscosity one, and it is not a flow of Theorem 1.1.

The gapped fields are the stage fields of the proof summed with a cutoff schedule $a$ that has `GappedFlow.Flow` for some force (the summed fields have the properties of Theorem 1.1 at viscosity one, with a force that is flat at the singular point), and that satisfies the lower bounds $2^{NJ}\leq a_J$ and the ratio condition $\gamma a_J\leq a_{J+1}$ of `Gaps.exists_quantitative_of_gaps`, rescaled to a viscosity $\nu>0$. The two numerical conditions alone do not give such a flow, and the schedule that the proof of `NavierStokesR3.breakdown` selects is not shown to satisfy them.

The properties of Theorem 1.1 fix the force only before the singular time, and the pressure is one of the fields. So some results fix both velocity and pressure and hold for every admissible force, others hold for every pressure, and others construct a particular example; each statement says which.

- **Precision.** In radix $2$, next to one, a margin strictly between $2^{-(k+1)}$ and $2^{-k}$ is lost in a rounded sum exactly in the precisions $p\leq k$ (`Margins.round_one_add_eq_iff_le`). So the loss exponent $\kappa_s=10^{-5}$ is lost exactly for $p\leq16$ (`kappa_lost_iff`), the slack of the slope bound for $p\leq12$ (`slopeSlack_lost_iff`), the slack of the certified debt bound for $p\leq43$ (`debtSlack_lost_iff`) and the spacing $1/17503776$ of the slot centres for $p\leq24$ (`spacing_lost_iff`). Rounded directly, the slot centres stay strictly ordered for every $p\geq13$ (`centres_separate`), and two of them collide at $p=12$ (`centres_collide`). For the orders of the expansion, a term $\varepsilon^\alpha$ with constant one is kept at band $n$ only while $\alpha hn<p$ (`Orders.monomial_lost_iff`). At the pulse bands of the construction, which are all at least $5708\times10^{66}$ (`band_ge`), the order $\varepsilon^{1/2}S^{1/4}$ of the wave amplitude is lost for $p\leq810$ (`selected_wave_lost`), the order of the residual of stage $j$ for $p\leq1296+185j$ (`selected_stage_lost_of_le`), the order of the mean corrections for $p\leq1667$ (`selected_mean_lost`), and the model factor $\varepsilon^{2m}$ of the order $m$ of the base expansion for $p+1<3707.6m$ (`selected_baseOrder_lost`). For every flow with `NavierStokesR3.RefinedProperties`, every time $t<1$ at which the flow is not at rest rounds to $1$ in radix $2$ for every $p\leq5\times10^{69}-1$ (`time_rounds_to_one_binary`).
- **Depth.** For five explicit smallness conditions of the construction, with every unnamed constant set to one, `Thresholds` proves the band from which each holds, with $h$ and the band as variables (`Thresholds.weighted_threshold`), and the numbers of the experiment, for instance at $h=1/1000$ (`iff_1000`). Every band with the conditions of the Lean construction has $8\leq hn$ (`eight_le_of_largeBand`) and is at least the threshold of (EPS) at every $h'$ with $h\leq h'<2$ (`le_of_largeBand`).
- **Keep $N$ pulse bands.** A field that agrees with the base velocity near the singular point needs, with every pressure with differentiable space slices, a residual whose angular component is at least $c\thinspace q^{-(3/2+h)}$ at a point of every small circle around the axis (`BandCut.exists_residual_ge`). So no force continuous at the singular point fits it, at any viscosity (`force_not_continuousAt_at_viscosity`), and it is not the velocity of a flow of Theorem 1.1 (`not_candidate_at_viscosity`). Two cuts of a flow toward the base flow, in time and below a similarity scale, meet this hypothesis (`selected_cutField_stop`, `selected_scaleCut_force_not_continuousAt`), and their speed at the origin still tends to infinity (`selected_cutField_axis_tendsto`, `selected_scaleCut_axis_tendsto`). These cut the whole difference to the base flow; they are not a truncation that keeps finitely many pulse bands and rebuilds their corrections. Their residual has infinite moments of order $a\geq(5/2-h)/(3/2+h)$, a threshold below $5/3$ (`selected_lintegral_residual_eq_top`, `selected_scaleCut_lintegral_eq_top`), and infinite mixed norms on the critical line (`selected_lintegral_rpow_residual_critical_eq_top`). For the base velocity this holds with every $C^1$ pressure, because the mean of the angular component of the residual on a circle is the same for all of them (`Circulation.integral_angular_residual_eq`, `Circulation.exists_slice_ge`, `lintegral_residual_eq_top`). Between two times with $1-t_2=(1-t_1)/2^N$ the speed at the origin grows by $2^{N(1/2+h)}$ (`speed_halvings`).
- **Keep $N$ correction cycles.** One cycle raises the exponent of the bound for the stage residual by $h/10$. At $h=1/1000$ the losses per time and per space derivative that the paper states, and the library does not prove, need $10015$ and $5005$ further cycles (`Cycles.timeLoss_iff`, `spaceLoss_iff`), and a positive exponent for the derivatives of order $m$ needs $J\geq25014+10000m(m+2)+20m$ cycles (`jet_count_le`), that is $25014$, $55034$ and $105054$ for $m=0,1,2$. The condition on the moments is `moment_iff`.
- **A real-analytic force.** The cut functions of the construction, the step of the profile and the leading stress pair are not real-analytic at their ends (`NotAnalytic.selected_stress_not_analyticAt`, `edge_div_pow_not_analyticAt`, `scaledCutoff_not_analyticOnNhd`). A real-analytic function with compact support is zero (`eq_zero_of_hasCompactSupport`), so the force of every flow of Theorem 1.1 fails to be real-analytic in space at some time before the singular time (`exists_force_slice_not_analyticOnNhd`). For the gapped fields at every viscosity, no admissible force is real-analytic at the singular point or of a Gevrey class near it (`Gaps.exists_quantitative_of_gaps`).
- **Remove the force.** The zooms $u_l(t,x)=l\thinspace u(1+l^2(t-1),lx)$ at the singular point solve the equations with a residual below every power of $l$ on the unit cylinder before the singular time (`Zoom.exists_residual_zoom_le`), while their speed at the origin tends to infinity as $l\to0$ (`exists_zoom_origin`), so the blowup is faster than the self-similar rate. At positive viscosity, without a force the fluid stays at rest (`Shift.rest_unique`), and a flow with blowup is at rest until its force starts (`rest_of_force`). A flow read from a later time is again a flow with blowup exactly under the conditions of `blowupAt_advance_iff`, with instances at every $d<1-2^{-5\times10^{69}}$ (`exists_later`). Every global solution for a force that agrees with $f$ until $1-Q$ has the velocity of the flow until then (`velocity_eq_of_scale`); the statement does not say that one exists.
- **Perturb the force.** With zero datum, a flow inherits the rotation symmetry of its force (`Axisymmetry.candidate_rotate`, `equivariant_on_Icc`, `axisymmetric_of_angularAverage`). Next to a flow that is smooth before time one, a second blowup can be placed in a disjoint ball at a cost below any $\varepsilon$ in the mixed norms above the critical line (`Superposition.FlowBeforeOne.add_candidate`, `exists_blowup_in_ball`, `exists_global_force_near`). A flat force can be cut off near the singular point at a cost below every power of the radius in every $C^k$ seminorm (`FlatCut.exists_sub_cut_le`, `exists_cutForce_close`). The angular average of a flat force differs from it by a function that is flat at the singular point (`FlatAverage.flatAt_angularAverage`, `sub_angularAverage_of_refined`), which for the flows whose force oscillates in the angle is not zero near the singular point (`exists_le_norm_sub_angularAverage`) and of no Gevrey class (`sub_angularAverage_not_gevrey`). A flat change decides nothing by itself: the force also differs by a flat field from the zero force, which has the rest solution, and from every rotated force, which has none (`flat_change_not_decisive`). And two flows with compact support in space satisfy

  $$
  \lVert(v-u)(t)\rVert_2\leq\Big(\lVert(v-u)(0)\rVert_2+\int_0^t\lVert g(s)-f(s)\rVert_2\thinspace ds\Big)\exp\Big(\int_0^t\sup\lVert\nabla u(s)\rVert\thinspace ds\Big)
  $$

  on a slab (`Dependence.CompactFlow.l2Norm_sub_le_gradientSup`, with the dissipation of the difference in `CompactFlow.sqrt_energy_sub_le`). For a flow with blowup and a competitor from rest this holds on every slab before the singular time (`Dependence.l2Norm_sub_le_of_blowupAt`), and the factor exceeds every bound as the slab approaches the singular time (`gradient_unbounded`).
- **How small the force can be.** The infimum of the norm of $L^p_tL^q_x$ of the force over all flows with `BlowupAt ν T` obeys an exact law in $\nu$ and $T$ (`ViscosityLaw.thresholdAt_eq`, `thresholdAt_two_two`), equals zero above the critical line (`threshold_supercritical`), and for $L^2_tL^2_x$ it is positive: it is $\nu^{5/4}T^{-1/4}$ times a constant $c$ with $1/\sqrt6\leq c<\infty$ (`InfimumBound.thresholdAt_Ioo_two_two_mem`, `le_thresholdAt_two_two`, `lt_mixedNorm_mul`). `NormBridge` translates between the mixed norms and the real integrals in which `NavierStokes/Regularity` states its bounds (`NormBridge.mixedNorm_two_two_Ioo`).

The band thresholds of `Thresholds`, each an exact statement that the condition holds from the band on and fails at the band before:

| $h$ | (T1) | (T3) | (EPS) | (CAR) | (T6) |
|---|---|---|---|---|---|
| $1/1000$ | 1,000 | 29,719 | 63,850 | 136,466 | 3,713,257,603 |
| $1/100$ | 100 | 2,224 | 4,904 | 10,710 | 332,146,316 |
| $1/400$ | 400 | 10,710 | 23,204 | 49,946 | 1,423,039,263 |
| $e^{-11}$ | 59,875 | 2,548,382 | 5,353,222 | 11,217,670 | 263,753,870,758 |

The twelve thresholds that the experiment quotes for (T1), (T3) and (CAR) are confirmed, and its three-digit values for (T6) agree with the table.

## Comparison with the original result

The thought experiments are those of the proof graph of level 7 on the site, about the construction of OpenAI, *Finite time blowup for Navier–Stokes*, [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf). Each experiment states its effect in words and with numbers, often with every unnamed constant of the paper set to one. Here we prove these statements as theorems where we can, and the docstring of each theorem states it, says why it matters and how it is proved.

Generic stability or instability of the constructed blowup is not proved. There are specific results for changed forces. Time advances give unbounded velocity differences before the advanced singular time (`Shift.exists_later_close`). A second blowup can be placed next to a flow at a small cost in the mixed norms above the critical line (`Superposition.exists_blowup_in_ball`, `exists_global_force_near`).

At positive viscosity, every global smooth solution from rest with uniformly bounded energy for a changed force has the velocity of the flow until the change, but no such solution is supplied for a cut force. And two existing flows with compact support in space stay close in $L^2$ on a slab that ends before the singular time when their forces and data are close, with a factor that is not bounded uniformly up to the singular time (`Dependence.l2Norm_sub_le_of_blowupAt`).

Nothing is proved about the force of the flow that the proof of `NavierStokesR3.breakdown` selects, beyond what holds for every flow with the properties of Theorem 1.1 and `NavierStokesR3.RefinedProperties`. The oscillation bounds are for the gapped stage fields with the pressure of the construction. The circulation bounds are for the base velocity, and for velocities with its germ at the singular point, with an arbitrary pressure whose space slices are $C^1$.

The precision results are about one rounded addition. `Orders` gives the exact law for the monomial $\varepsilon^\alpha$ with constant one at a given band, and sufficient loss bounds for the monomials at the pulse bands of the construction, added to one, with an unbounded exponent range. The sufficient bounds are not shown to be sharp, and none of these statements is a precision requirement for a computation. `Margins` gives exact scalar tests and results for the direct rounding of the coordinates of the slot centres: separation for every precision $p\geq13$ and one collision at $p=12$. Nothing is proved for a smaller precision, and no rounding error is propagated through the construction.

The band thresholds are for the displayed inequalities with every unnamed constant of the paper set to one. From the conditions on a pulse band, the proved lower bounds are $n\geq8/h$ and the threshold of (EPS) at an exponent $h'$ with $h\leq h'<2$. A lower bound by the threshold of (CAR) is not proved. The cycle counts are statements about exponents of upper bounds, and nothing says that a bound is attained.

The infimum of the norm of the force is positive and finite in $L^2_tL^2_x$ for $\nu,T>0$ (`InfimumBound`, from the estimate of [`Regularity/`](../Regularity/README.md)). Its value is not computed, and it is not shown whether the constant $1/\sqrt6$ of the lower bound is optimal. For the other exponents on or below the critical line it is not shown to be positive, and attainment is not proved. Finally, the regularity theorems that the experiments cite for an analytic force, an axisymmetric force or a force with rotation invariant curl are not formalized.

## Where the numbers come from

Most of the numbers come from three simple mechanisms. The first is rounding next to a power of the radix. Just above $\beta^e$ the numbers of a format with $p$ digits are $\beta^{e+1-p}$ apart, so a round-to-nearest rule sends $\beta^e+x$ back to $\beta^e$ exactly when $x$ is below half a step:

$$
\mathrm{round}(\beta^e+x)=\beta^e\iff x<\frac{\beta^{e+1-p}}{2}\qquad(x\geq0,\ x\neq\beta^{e+1-p}/2)
$$

(`Margins.round_bpow_add_eq_iff`). In radix $2$ next to one, half a step is $2^{-p}$, and each number of the experiment on precision is one comparison of an explicit number with two consecutive powers of two. At band $n$ the small parameter is $\varepsilon=2^{-hn}$, so the monomial $\varepsilon^\alpha$ is kept exactly while $\alpha hn<p$. The 811 bits of the wave amplitude come from the same comparison: at the pulse bands of the Lean construction the monomial $\varepsilon^{1/2}S^{1/4}$ is bounded by $2^{-811.035}$ (`Orders.order_le`, `bound_firstBand_le`), so with the constant of the wave class taken as one it is lost next to one for $p\leq810$.

The second is the arithmetic of the exponents of upper bounds. After $J$ correction cycles the stage residual is at most a constant times $q^e(1+\lvert\log q\rvert)^k$ near the singular point, with

$$
e=\frac{hJ}{10}-\Big(\frac32+\frac{13h}{10}\Big),
$$

so one cycle gains $h/10$, and $e>0$ exactly when $J>15/h+13$. For $h\leq1/1000$ this needs more than $15013$ cycles. The counts of `Cycles` are of this kind, and they bound the exponents of upper bounds, not the residuals themselves.

The third is scaling. The parabolic dilation of a flow with blowup at time $T$ is a flow with blowup at time $T/l^2$. So the infimum $I_{\nu,T}(p,q)$ of the norm of $L^p_tL^q_x$ of the force over all flows with blowup at viscosity $\nu$ and singular time $T$ (`thresholdAt ν T p q`, for the norms over all times) obeys

$$
I_{\nu,T}(p,q)=\nu^{1/2+3/(2q)}\thinspace T^{-(3-2/p-3/q)/2}\thinspace I_{1,1}(p,q)
$$

(`ViscosityLaw.thresholdAt_eq`). On the critical line $2/p+3/q=3$ the dependence on $T$ disappears, and above it the infimum is zero (`threshold_supercritical`). For $L^2_tL^2_x$ the a priori estimate of `Regularity` gives $1/\sqrt6\leq I_{1,1}(2,2)$, so the infimum is positive at every viscosity and singular time. A lower bound $c\nu^{5/4}T^{-1/4}$ for all $\nu,T>0$ holds for some $c>0$ if and only if that one number is positive (`exists_le_thresholdAt_two_two_iff`).

## How the proof is organized

The folder has no single entry file. Each module answers one experiment or a few, and the table below gives the experiment of each. The names are in the namespace `NavierStokes.Experiments`; the statements of `BaseGerm` are in the namespace `BandCut`, and those of `CircleMean` in the namespace `Circulation`.

[`Relations.lean`](Relations.lean) states as theorems relations that were only sentences of docstrings. For every flow with `BlowupAt ν T` at $\nu>0$, the velocity and the pressure vanish at the times of $[0,T_0)$ if and only if the force vanishes at the times of $(0,T_0)$ (`Relations.rest_iff_force_eq_zero`). There is $c>0$ such that the force of every flow with `BlowupAt ν T` has norm at least $c\thinspace\nu^{5/4}T^{-1/4}$ in $L^2_tL^2_x$, over all times (`exists_le_thresholdAt_two_two`) and over $(0,T)$ (`exists_le_thresholdAt_Ioo_two_two`). Above the critical line no lower bound of this scaling form holds (`not_exists_le_thresholdAt_of_supercritical`). And for $h\leq1/1000$ every band with the conditions of the construction has $63850\leq n$ (`le_of_largeBand_1000`).

Every theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Certified computation

Integer inequalities with large numbers are checked by kernel evaluation (`decide +kernel`). Inequalities between real numbers with `exp`, `log` and square roots are checked by the tactics `cega` and `interval` of the libraries [SymLean](https://github.com/lean-dojo/SymLean) and [FloatLib](https://github.com/lean-dojo/FloatLib), which produce proofs that the kernel checks. No `native_decide` is used. For the rational exponents the thresholds of (T3), (EPS) and (CAR) reduce to inequalities between natural numbers. The thresholds of (T6), and all thresholds for $h=e^{-11}$, reduce to closed inequalities in $\exp$, $\log$ and $\sqrt{\cdot}$, checked by `interval` with 128 fractional bits. At the band below the threshold of (T6) for $h=e^{-11}$ the two sides are about $30$ and differ by about $10^{-11}$.

## Understanding the constants

The numbers of the forced blowup depend on each other. The exponent $h$ of the selected profile fixes the number of correction cycles after which the bound for the stage residual has a positive exponent, the Lebesgue class of the residual of the base flow, and the mixed norms in which its force diverges. The radius of the slots fixes the common bound $M$ of the prepared geometry, which fixes the first pulse band and the time at which the waves start. A better value of one of these numbers gives better values of the others.

[`Numbers.lean`](Numbers.lean) registers them in our [web of constants](../../Constants/README.md), and `propagate_constants` of the library `Constants` proves the best values that follow, with numerical checks by `cert_close` of SymLean evaluated by the kernel.

| Constant | Meaning | Value in Lean |
|---|---|---|
| `forced.h` | the exponent $h$ of the selected profile, from above | $h\leq1/1000$ |
| `forced.hlow` | the same exponent, from below | $h\geq0$ |
| `forced.cycles` | cycles needed for a positive exponent of the bound for the stage residual | more than $15013$ |
| `forced.threshold` | the Lebesgue class of the residual of the base flow near the singular point | $L^p$ for $p<2499/1501$ |
| `forced.line` | the line $2/a+3/b=s$ of mixed norms, at and below which the force of the base flow diverges near the singular point | $s=3$ |
| `forced.radius` | the radius of the slots of the pulses, from above | $9/(17503776\thinspace(16-8\sqrt2))$ |
| `forced.M` | the common bound $M$ of the prepared geometry | $M\geq455709981/100$ |
| `forced.band` | the first pulse band | at least $571094148\times10^{61}$ |
| `forced.start` | the binary digits of the start of the waves | at least $571094148\times10^{61}$ |

The values of `forced.M` and `forced.band` are rounded outward to nine digits, and `forced.start` has the value of `forced.band`. No positive lower bound of $h$ is evaluated, so `forced.enough`, the number of cycles that suffices, has no value and `forced.line` stays at the critical line $3$. The command `#constants_whatif forced.hlow := v` shows what a value $v>0$ would give. `forced.cycles` is a necessary count, for the exponent of an upper bound. No upper bound of the first band is proved.

## Navigating the formalization

The last column says what kind of statements a module holds: (b) known mathematics, formalized; (c) elementary once the definitions are in place.

| Module | Experiment | Content | Main theorems | Kind |
|---|---|---|---|---|
| [`Margins`](Margins.lean) | precision | Explicit margins of the construction next to a power of the radix | `Margins.round_one_add_eq_iff_le`, `kappa_lost_iff`, `slopeSlack_lost_iff`, `debtSlack_lost_iff`, `spacing_lost_iff`, `centres_collide`, `centres_separate` | (b), (c) |
| [`Orders`](Orders.lean) | precision | Orders of the expansion next to $1$ in $p$ digits | `Orders.monomial_lost_iff`, `eventually_lost`, `band_ge`, `selected_wave_lost`, `selected_stage_lost_of_le`, `selected_mean_lost`, `selected_baseOrder_lost`, `time_rounds_to_one_binary` | (c) |
| [`Thresholds`](Thresholds.lean) | depth | Band thresholds of five explicit smallness conditions | `Thresholds.weighted_threshold`, `iff_1000`, `le_of_largeBand`, `eight_le_of_largeBand` | (c) |
| [`BaseGerm`](BaseGerm.lean) | truncate | Fields that are the base velocity near the singular point: unbounded residual for every pressure | `BandCut.exists_residual_ge`, `force_not_continuousAt_at_viscosity`, `not_candidate_at_viscosity` | (c) |
| [`BandCut`](BandCut.lean) | truncate | Two cuts of a flow toward the base flow: the force, its moments and the speed at the origin | `BandCut.selected_lintegral_rpow_residual_critical_eq_top`, `selected_lintegral_residual_eq_top`, `selected_scaleCut_lintegral_eq_top`, `selected_scaleCut_force_not_continuousAt`, `selected_scaleCut_axis_tendsto`, `selected_cutField_stop`, `speed_halvings` | (c) |
| [`Cycles`](Cycles.lean) | truncate-cycles | The counts of the experiment "keep $N$ correction cycles" | `Cycles.jet_count_le`, `timeLoss_iff`, `moment_iff` | (c) |
| [`Numbers`](Numbers.lean) | truncate-cycles, depth, force-size | The numbers of the forced blowup in the web of constants | `Numbers.cycles_lt`, `enough_lt`, `threshold_lt`, `line_le`, `M_ge`, `band_ge`, `start_le`, `cycles_gt` | (c) |
| [`NotAnalytic`](NotAnalytic.lean) | analytic-force | The cut functions of the construction and the force are not real-analytic | `NotAnalytic.selected_stress_not_analyticAt`, `edge_div_pow_not_analyticAt`, `eq_zero_of_hasCompactSupport`, `scaledCutoff_not_analyticOnNhd`, `exists_force_slice_not_analyticOnNhd` | (c) |
| [`Gaps`](Gaps.lean) | analytic-force, no-force | Schedules with gaps at every positive viscosity | `Gaps.exists_quantitative_of_gaps` | (c) |
| [`Zoom`](Zoom.lean) | no-force | The parabolic zoom at the singular point: the residual is below every power of the scale | `Zoom.exists_residual_zoom_le` | (c) |
| [`Shift`](Shift.lean) | no-force, perturb | Time shifts of a forced blowup, the rest state, and agreement before a change of the force | `Shift.rest_unique`, `rest_of_force`, `blowupAt_advance_iff`, `exists_later`, `exists_later_close`, `velocity_eq_of_scale` | (c) |
| [`ViscosityLaw`](ViscosityLaw.lean) | relax, force-size | The laws of the viscosity and of the singular time for the infimum of the norm of a blowup force | `ViscosityLaw.thresholdAt_eq`, `thresholdAt_two_two`, `exists_le_thresholdAt_two_two_iff`, `threshold_critical`, `threshold_supercritical` | (c) |
| [`Axisymmetry`](Axisymmetry.lean) | perturb | A flow inherits the rotation symmetry of its force | `Axisymmetry.residual_rotate`, `candidate_rotate`, `equivariant_on_Icc`, `axisymmetric_of_angularAverage` | (b), (c) |
| [`Superposition`](Superposition.lean) | perturb | A second blowup next to a flow, at a small cost in the norms above the critical line | `Superposition.FlowBeforeOne.add_candidate`, `exists_blowup_in_ball`, `exists_global_force_near` | (c), (b) |
| [`FlatCut`](FlatCut.lean) | perturb | A flat force cut off near the singular point | `FlatCut.exists_sub_cut_le`, `exists_cutForce_close`, `velocity_eq_of_cut`, `exists_cutForce_ne` | (b), (c) |
| [`CircleMean`](CircleMean.lean) | truncate | The mean of the angular component on a circle: lower bounds for every $C^1$ pressure | `Circulation.integral_angular_residual_eq` | (b) |
| [`Circulation`](Circulation.lean) | truncate | The residual of the base velocity with every $C^1$ pressure: divergent moments above a threshold | `Circulation.exists_slice_ge`, `lintegral_residual_eq_top` | (b) |
| [`FlatAverage`](FlatAverage.lean) | perturb | The angular average of a force that is flat at the singular point | `FlatAverage.flatAt_angularAverage`, `sub_angularAverage_of_refined`, `flat_change_not_decisive`, `exists_le_norm_sub_angularAverage`, `sub_angularAverage_not_gevrey` | (b), (c) |
| [`Dependence`](Dependence.lean) | perturb | How far a change of the force moves the flow before the singular time | `Dependence.l2Norm_sub_le_of_blowupAt`, `CompactFlow.sqrt_energy_sub_le`, `eq_of_residual_eq`, `gradient_unbounded`, `exists_later_estimate` | (b), (c) |
| [`NormBridge`](NormBridge.lean) | force-size | The norms of $L^2_tL^2_x$ and $L^1_tL^2_x$ of a force over $(0,T)$ as real integrals | `NormBridge.mixedNorm_two_two_Ioo`, `le_thresholdAt_Ioo_two_two_iff`, `lt_mixedNorm_mul_iff_of_blowupAt` | (c) |
| [`InfimumBound`](InfimumBound.lean) | force-size | The infimum of the norm of $L^2_tL^2_x$ of the force over the flows with blowup is positive | `InfimumBound.thresholdAt_Ioo_two_two_mem`, `le_thresholdAt_two_two`, `lt_mixedNorm_mul` | (c) |
| [`Relations`](Relations.lean) | no-force, force-size, depth | How the statements of this folder relate to each other | `Relations.rest_iff_force_eq_zero`, `exists_le_thresholdAt_two_two`, `exists_le_thresholdAt_Ioo_two_two`, `not_exists_le_thresholdAt_of_supercritical`, `le_of_largeBand_1000` | (c) |

To build this part of the library:

`lake build NavierStokesExperiments`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [The proof graph of level 7, with its thought experiments](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html)
- [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html), the questions about the blowup and the theorems that answer them
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-experiments)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [Regularity](../Regularity/README.md), with the a priori estimate behind the infimum, and [Precision](../Precision/README.md), which continues the experiment on precision
