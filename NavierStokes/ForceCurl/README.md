# The curl of the force, for every pressure

Can another pressure remove the force of the level 7 blowup near the singular point, and could that force be real-analytic there? A force of level 7 is the residual of a velocity and a pressure,

$$
f=\partial_tu+(u\cdot\nabla)u-\nu\Delta u+\nabla p\qquad(0<t<1),
$$

so another pressure changes it by a gradient. The curl of a gradient vanishes. So before the singular time the curl of the force does not depend on the pressure at all: the velocity fixes it, and a lower bound for it holds for every pressure.

What we do here is bound the spatial curl of the force from below near the singular point, at times before the singular time. This is done for the flows of the construction behind Theorem 1.1 with a cutoff schedule that has gaps, and for the stage sums cut after finitely many correction cycles, for every schedule. The bounds hold for every pressure that meets their hypotheses. For a flow of Theorem 1.1 this means every pressure with which the velocity has those properties, and for the cut sums every pressure whose spatial slices at the times $0<t<1$ are $C^2$.

One lower bound then settles two questions at once. A curl that is flat at the singular point and still at least $e^{-Cn^2}$ at a point of every band $n$ is of no Gevrey class, so the force is not real-analytic there, for any pressure. And since the points of the bands enter every backward parabolic cylinder below the singular point, no pressure makes the velocity an unforced local singularity. In the terms of [`Questions.NavierStokes`](../../Questions/NavierStokes.lean), the folder answers parts of the questions `force`, `analytic` and `truncation`, and its headline theorems carry the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean).

## What we prove

The velocity is named. For a schedule $a$ of cutoff scales, `NavierStokes.StageWindow.velocity B N0 hN a` is the compact velocity of Proposition 10.1 for the stages of the proof of Theorem 1.1, summed with the cutoffs of $a$. A schedule has gaps if there is one ratio $\gamma>2$ with $\gamma a_J\leq a_{J+1}$ and each $a_J$ lies above a threshold of its stage. The thresholds depend on $\gamma$ and are not evaluated (`NavierStokes.GappedFlow`). Such schedules exist. The gap hypotheses have not been established for the schedule that the proof of `NavierStokesR3.breakdown` selects, so nothing is proved here for its fields.

The main result is [`NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`](Viscosity.lean). Fix the budget `B` and a threshold `N0` above the geometric threshold. There is a constant $C\geq1$ with the following property. Take a schedule $a$ that admits `GappedFlow.Flow B N0 hN a f` for some force $f$ (the fields of the schedule have the properties of Theorem 1.1 at viscosity one, with a force that is flat at $(1,0)$), with a fixed ratio $\gamma>2$ and the stage thresholds. Take a viscosity $\nu>0$, and every pressure $p'$, force $f'$ and compact set $K'$ that give the velocity, rescaled to the viscosity $\nu$, the properties of Theorem 1.1. Then:

- **A lower bound in every band.** In every band $n$ with $3a_0<2^{n+1}$ there is a point of the plane $z=0$ with $0<t<1$, at the scale of the band, where

  $$
  \lVert\mathrm{curl}\thinspace f'\rVert\geq Q_n^{-(2+2h)}e^{-Cn^2},\qquad Q_n=2^{-n},
  $$

  the curl taken in space (`CurlLowerAt`).
- **Flatness.** The spatial curl of $f'$ is flat at the singular point $(1,0)$.
- **No Gevrey class.** The spatial curl of $f'$, and $f'$ itself, are of no Gevrey class near $(1,0)$ and not real-analytic there, as functions of $(t,x)$. Quantitatively, for every $A>C$ and every radius $\rho>0$, every uniform bound for the derivatives of order $m$ of the curl on the ball of radius $\rho$ around $(1,0)$ is at least

  $$
  m!\thinspace C_0^{-m}\exp(\kappa m^2-A/4),\qquad C_0=\sqrt{2\nu X_b+1}\thinspace2^{1/2-h},\qquad\kappa=\frac{((1/2-h)\log2)^2}{4A},
  $$

  for all sufficiently large $m$ (`GappedFlow.DerivativeGrowth`). A Gevrey bound $CR^m(m!)^s$ grows more slowly.
- **No unforced solution near the singular point.** For every radius $r>0$ and every pressure $q$ whose spatial slices are $C^2$ at the points of the backward parabolic cylinder of radius $r$ below $(1,0)$, in particular every pressure smooth on it, there is a point of the cylinder where the Navier–Stokes residual at viscosity $\nu$ of the rescaled velocity with the pressure $q$ is not zero. So with no such pressure does the rescaled velocity solve the unforced equations there, and no admissible force vanishes on such a cylinder (`exists_force_ne_zero_of_gaps`).
- **No unforced local singularity.** Hence with any pressure and any radius the rescaled velocity is not an unforced local singularity at viscosity $\nu$ on a backward parabolic cylinder below $(1,0)$, in the sense of `NavierStokesR3.Reduction.LocalSingularity`.

The class of admissible $(p',f',K')$ is large: it contains $p-\psi$, $f-\nabla\psi$ for every smooth $\psi$ with compact support in positive time (`CandidateProperties.gauge`). The force of another pressure need not be flat at $(1,0)$; only its curl is. Schedules with all these properties exist (`exists_flow_curl`), and for the budget and the threshold of the construction behind Theorem 1.1 one schedule has them at every viscosity together with the conclusions of `NavierStokesR3.breakdown_quantitative` for the pressure of the construction (`selected_exists_flow_curl`). It is not claimed to be the schedule that either theorem asserts.

**The cut sums** ([`Truncated.lean`](Truncated.lean)). The stage sum cut after $J$ correction cycles (`NavierStokes.TruncatedFlow`) has no later stages, so no gap in the schedule is needed. For every schedule, every $J$, every viscosity $\nu>0$ and every pressure $q$ whose spatial slices at the times $0<t<1$ are $C^2$, the Navier–Stokes residual of the rescaled cut velocity with the pressure $q$ has spatial curl at least $Q_n^{-(2+2h)}e^{-Cn^2}$ at a point with $0<t<1$ of every band $n\geq N(J)$ with $4a_J\leq2^n$, with one $C$ for all $J$ (`exists_curl_ge_truncated_viscosity`).

For every positive radius and every pressure whose spatial slices are $C^2$ on the backward parabolic cylinder of that radius below $(1,0)$, there is a point of the cylinder where the residual of the rescaled cut velocity with that pressure is not zero. So with no such pressure does the cut velocity solve the unforced equations there (`exists_residual_ne_zero_truncated_viscosity`, and in the terms of `NavierStokesR3.Reduction.LocalSingularity`, `not_localSingularity_truncated_viscosity`).

This covers the cut sums of a schedule for which the gap hypotheses are not established. It says nothing about the full stage sum of such a schedule, and the cut flows are not shown to be flows of Theorem 1.1. The cut is in the number of correction cycles, in every band: every band is kept, so this is not a statement about finitely many scales. The earlier statement for the cut flow, that the radial component of its force oscillates in the angle (`TruncatedFlow.exists_oscillates_of_band`), is not invariant under a change of the pressure; the bound for the curl is.

## Comparison with the original result

The construction is that of OpenAI, *Finite time blowup for Navier–Stokes*, [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf): Theorem 1.1, the compact fields of Proposition 10.1 and the rescaling (10.22) to the viscosity $\nu$. Four works on paper bear on the regularity of such a force at the singular point:

- P. Constantin, M. Ignatova, V. Vicol, *Regularity of asymptotically axisymmetric solutions to the 3D Navier–Stokes equations with analytic forcing*, [arXiv:2609.20803](https://arxiv.org/abs/2609.20803).
- B. Ingimarson, I. Kukavica, Q. Xu, *Regularity of asymptotically axisymmetric Navier–Stokes flows with rotationally invariant curl of the force*, [arXiv:2610.25531](https://arxiv.org/abs/2610.25531).
- D. Giménez, *A quasianalytic obstruction for flat forcing at the singular point of the OpenAI Navier–Stokes construction*, Zenodo, [doi:10.5281/zenodo.22925482](https://doi.org/10.5281/zenodo.22925482) (Remark 5.3).
- D. Giménez, *Rotation invariance of the curl of the force replaces analyticity in the regularity theorem of Constantin, Ignatova and Vicol*, Zenodo, [doi:10.5281/zenodo.23021281](https://doi.org/10.5281/zenodo.23021281) (Corollaries 3 and 4).

For flows that satisfy their hypotheses, these regularity theorems give that the force is not real-analytic (Theorem 1.1 of Constantin, Ignatova and Vicol, by contraposition) and that its curl vanishes on no cylinder at the singular point (Giménez, and Ingimarson, Kukavica and Xu). Whether those hypotheses hold for this velocity is not checked. Of the two structural properties of Constantin, Ignatova and Vicol, the anisotropic bounds for the angular mean are not a Lean theorem for this velocity. An axisymmetric core is (`GappedFlow.Flow.exists_core`), and its agreement with the hypothesis of that paper is not checked. Here these clauses are corollaries of the lower bound in the bands, and they use neither paper.

The criterion that a flat function with lower bounds $e^{-Cl^2}$ on the bands is of no Gevrey class is Remark 5.3 of Giménez, which leaves the lower bound open. We prove that lower bound for the curl and, from it, the exclusion of every Gevrey class for every pressure. The estimate is one derivative above the bound of `NavierStokes.GappedFlow` for the pressure of the construction, and the statements for the cut sums read the same bound below the last cutoff.

What is not covered is worth keeping explicit. Nothing is proved for the fields of `NavierStokesR3.breakdown`, whose recorded bound $2a_J\leq a_{J+1}$ does not ensure an open interval between the cutoffs, for the full stage sum of a schedule for which the gap hypotheses are not established, or for another construction. The cut flows are not shown to be flows of Theorem 1.1, since their force is the residual before time one, and nothing is said about Gevrey classes for them. For the full stage sum the window between two cutoffs is used. Where two cutoffs overlap, the force also contains the commutator of the cutoff with the equations, and no lower bound is proved there.

The lower bound holds at one unspecified point of each covered band, on the plane $z=0$. The covered bands have $n>5\times10^{69}$: for the full sum by `GappedFlow.Schedule.lt_band` (bands with $3a_0<2^{n+1}$), and for the cut sums by arithmetic from `GappedFlow.Schedule.two_zpow_lt` and $4a_J\leq2^n$, which is not a Lean statement. For every fixed exponent $k$, $e^{-Cn^2}/Q_n^k$ tends to zero as $n$ grows. The factor $Q_n^{-(2+2h)}$ is the factor between the curl in the chart of band $n$ and the curl in space, not growth.

The constant $C$, the thresholds and the schedules of the existence forms come from existence statements and are not evaluated. No power-type lower bound is proved, and nothing about Gevrey classes or analyticity in $x$ alone at a fixed time. The cited regularity theorems are not formalized. At every viscosity the statements are for the rescaled velocity $\sqrt\nu\thinspace u(t,x/\sqrt\nu)$, not for one velocity at all viscosities.

## From one pulse to every pressure

The construction sums its stages with cutoffs. The cutoff of stage $j$ is one where $a_jq<1/2$ and zero where $a_jq>1$, with $q$ the similarity scale. So between two consecutive cutoffs, where $a_Jq<1/2$ and $1<a_{J+1}q$, the stages up to $J$ are present, the later ones are absent, and the force is the Navier–Stokes residual of the uncut stage-$J$ field. A schedule with gaps leaves such a window in every band beyond the first cutoff. The cut sums have it below their last cutoff, with no condition on a next one.

We bound the curl of that residual from below at good points of every large band. Near an active carrier point of a label, the part of the residual that depends on the angle is the error that switches on the pulse of the label, $\mathrm{Re}(Ee^{iK\Phi})$, plus a remainder. Here $E$ is the switch-on coefficient, $K$ the frequency and $\Phi$ the phase. By the product rule,

$$
\mathrm{curl}\thinspace\mathrm{Re}\big(Ee^{iK\Phi}\big)=\mathrm{Re}\Big(\big(\mathrm{curl}\thinspace E+iK\thinspace n_\Phi\times E\big)e^{iK\Phi}\Big),
$$

with $n_\Phi$ the phase normal: the derivative of the fast phase gains the factor $K$. The coefficient $E$ is tangent to the phase, $n_\Phi\cdot E=0$, so one component of $iK\thinspace n_\Phi\times E$ has modulus at least $\lvert K\rvert\thinspace\lVert n_\Phi\rVert\thinspace\lVert E(0)\rVert/2$, and two angles realize twice the modulus of a coefficient of the carrier. At good points the slow curl of $E$ and the curl of the remainder are absorbed, and the chart curl of the residual differs between two angles by at least $e^{-Cn^2}$, with $C$ independent of the stage. The chart of band $n$ rescales by powers of $Q_n$, and the chart curl is $Q_n^{2+2h}$ times the rotated spatial curl, which gives the bound in space.

Then the pressure drops out. Before the singular time the curl of the force of every admissible pressure is the curl of this residual. The rescaling to a viscosity $\nu$, $u_\nu(t,x)=\sqrt\nu\thinspace u(t,x/\sqrt\nu)$, multiplies a field by $\sqrt\nu$ and dilates space by $\sqrt\nu$, and the two cancel in the curl. So no power of $\nu$ multiplies the lower bound, and one schedule, one constant and the same thresholds serve every viscosity.

Finally the bound becomes a statement at the singular point. The force of the construction is flat at $(1,0)$, so its curl is flat there, and so is the curl of the force of every pressure. A function that is flat at a point and at least $e^{-Cl^2}$ at points of the bands $l$, which tend to the point, is of no Gevrey class near it and is not real-analytic there. A Gevrey class or analyticity of the force would pass to its curl, so the force has neither.

The points of the bands also enter every backward parabolic cylinder below the singular point. If a pressure made the rescaled velocity solve the unforced equations on such a cylinder, the curl of the residual with the pressure of the construction would vanish there.

## How the proof is organized

The main entry point is [`Viscosity.lean`](Viscosity.lean), where `exists_not_gevreyAt_of_gaps` is assembled. The cut sums are in [`Truncated.lean`](Truncated.lean).

| Step | Main result |
|---|---|
| The switch-on coefficient at good points | `normalDot_switchOn`, `exists_fullNormal_ge`, `exists_norm_switchOn_le` |
| The chart curl of the switch-on error | `chartCurl_gaussianBlock_character` |
| The chart curl oscillates at good points | `exists_goodPoint_curl_oscillation_ge` |
| From the chart to space-time | `chartCurl_point`, `exists_curl_ge_near` |
| The window between two cutoffs, under gaps | `spatialCurl_eq_residual`, `exists_curl_ge_of_gaps` |
| The curl does not depend on the pressure | `spatialCurl_residual_congr`, `spatialCurl_eq_of_candidate` |
| No Gevrey class from the bands | `not_gevreyAt_of_curl_band_lower` |
| Every pressure and every viscosity | `exists_not_gevreyAt_of_gaps` |
| The cut sums of every schedule | `exists_curl_ge_truncated_viscosity` |

[`Relations.lean`](Relations.lean) proves how the statements relate. Lower bounds in the bands give nonzero curl at a point of every backward cylinder below the singular point (`exists_curl_ne_zero_of_curlLowerAt`), and so a point where the field itself is not zero (`exists_ne_zero_of_curlLowerAt`). With this, the main theorem gives `exists_force_ne_zero_of_gaps`: for no pressure does a force of the velocity vanish on a backward cylinder below the singular point. The statement of `not_localSingularity_of_curlLowerAt` is proved again from `not_localSingularity_of_curl_ne_zero` with the command `recovers` of `Questions.Answers`, and an `example` checks that `exists_curl_ge_truncated` is the case of the cut pressure of `exists_curl_ge_truncated_pressure`.

The folder extends earlier results of the library. The bound of `NavierStokes.GappedFlow` for the pressure of the construction says that the radial component of the force oscillates in the angle (`NavierStokes.GappedFlow.exists_oscillation_of_gaps`). The radial component changes with the pressure; the curl does not. The stage thresholds of the two statements come from two existence statements and need not agree, so neither is a case of the other, and `selected_exists_flow_curl` takes a schedule above both sets of thresholds. `NavierStokesR3.QuantitativeProperties.force_derivative_ge` has the growth of the derivatives for the force itself, with the pressure of the construction; here it is for the curl of the force, for every pressure.

Later, [`AnalyticForce/`](../AnalyticForce/README.md) extends the clause that the force is not real-analytic to every smooth pressure and force of the velocity (`NavierStokes.AnalyticForce.not_analyticAt_of_gaps`).

Every theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Navigating the formalization

The theorems are in the namespace `NavierStokes.ForceCurl`.

| File | Contents | Main theorems |
|---|---|---|
| [`Viscosity.lean`](Viscosity.lean) | The curl of the force of a flow with gaps: every pressure, every viscosity (rescaled velocity) | `exists_not_gevreyAt_of_gaps`, `exists_not_gevreyAt_of_gaps_one`, `exists_flow_curl`, `selected_exists_flow_curl`, `spatialCurl_rescale`, `spatialCurl_scaledVelocity`, `CurlLowerAt.at_viscosity`, `exists_residual_ne_zero_of_residual_curlLowerAt`, `not_localSingularity_of_residual_curlLowerAt`, `not_localSingularity_of_curlLowerAt` |
| [`Truncated.lean`](Truncated.lean) | The stage sum cut after $J$ cycles: the curl of the residual, for every schedule | `spatialCurl_truncated_eq_residual`, `exists_curl_ge_truncated_viscosity`, `exists_curl_ge_truncated_pressure`, `exists_curl_ge_truncated`, `exists_residual_ne_zero_truncated_viscosity`, `exists_residual_ne_zero_truncated`, `not_localSingularity_truncated_viscosity`, `not_localSingularity_truncated` |
| [`Force.lean`](Force.lean) | The curl of the force of a flow with gaps: the lower bound in the bands | `spatialCurl_eq_residual`, `CurlLowerAt`, `CurlLowerAt.congr`, `CurlLowerAt.lowerAt`, `CurlLowerAt.frequently`, `CurlLowerAt.derivativeGrowth`, `exists_curl_ge_of_gaps` |
| [`Gauge.lean`](Gauge.lean) | The curl of the force does not depend on the pressure | `spatialCurl_residual_congr`, `spatialCurl_eq_of_candidate`, `flatAt_spatialCurl_of_candidate`, `flatAt_spatialCurl`, `gevreyAt_spatialCurl`, `analyticAt_spatialCurl`, `not_gevreyAt_of_curl_band_lower`, `spatialCurl_pressureGradient`, `spatialCurl_residual_eq_zero_of_unforced`, `exists_residual_ne_zero_of_residual_curl_ne_zero`, `not_localSingularity_of_residual_curl_ne_zero`, `not_localSingularity_of_curl_ne_zero`, `exists_mem_cylinder_of_band` |
| [`Physical.lean`](Physical.lean) | The curl of the residual of every stage at space-time points | `chartCurl_point`, `exists_curl_ge_near`, `stageResidual_graphMap` |
| [`GoodPoint.lean`](GoodPoint.lean) | The switch-on coefficient at good points | `switchOn`, `normalDot_switchOn`, `exists_fullNormal_ge`, `exists_norm_switchOn_le`, `exists_fderiv_switchOn_le` |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to each other | `exists_curl_ne_zero_of_curlLowerAt`, `exists_ne_zero_of_curlLowerAt`, `exists_force_ne_zero_of_gaps` |
| [`Chart.lean`](Chart.lean) | The chart curl of the residual of every stage oscillates at good points | `exists_goodPoint_curl_oscillation_ge` |
| [`ChartCurl.lean`](ChartCurl.lean) | The chart curl and the curl of the error that switches on a pulse | `chartCurl` |

To build this part of the library:

`lake build NavierStokesForceCurl`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup: the force](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#force)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-forcecurl)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [Quantitative](../Quantitative/README.md), with the schedules with gaps and the cut flows, and [AnalyticForce](../AnalyticForce/README.md), which builds on this folder
