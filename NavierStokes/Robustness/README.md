# Further theorems about the forced Navier–Stokes blowup

Two things about [level 7](../README.md) deserve a closer look: how regular its force can be, and what the constructed flow looks like up close. Level 7 gives, for every viscosity $\nu>0$, a flow with the properties of Theorem 1.1: it starts at rest, solves the forced Navier–Stokes equations with a smooth force of compact support, and its speed is unbounded at time one. This folder, the Lake library `NavierStokesRobustness`, adds theorems about such flows and about the construction behind them. It changes no module of the default library of level 7.

The main result is about the force near the singular point. For the stage fields of the construction, summed with a cutoff schedule that waits between stages, every admissible force is flat at the singular point, but not too small near it. So it is in no Gevrey class there and not real-analytic. The other theorems look at the constructed flow more closely, bound the force of the base flow and of the stages from below, and ask what the force does when the flow is changed. None of the theorems is a stability statement for the blowup.

The headline theorems carry the attribute `answers` of [`Questions/Answers.lean`](../../Questions/Answers.lean), with a scope word that says how much each covers. With them the folder answers parts of six questions of [`Questions/NavierStokes.lean`](../../Questions/NavierStokes.lean) (`perturbation`, `force`, `analytic`, `truncation`, `zoom` and `precision`), and the site page [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html) goes through them one at a time.

## What we prove

### The force between two stages

The main result is [`NavierStokesR3.exists_gapped_flow_force_not_gevrey`](StageWindow.lean#L756). Take the stage fields of the proof of Theorem 1.1, with the pressure of the construction. For every viscosity $\nu>0$ there is a cutoff schedule such that the fields summed with it and rescaled by (10.22) have the properties of Theorem 1.1, for some force, and there is $C\ge1$ such that every force for which they do has the following properties, as a function of $(t,x)$:

- **Flat at the singular point.** All its derivatives vanish at $(1,0)$.
- **Not too small near it.** In infinitely many bands $n$ it has norm at least $\sqrt{\nu}\thinspace e^{-Cn^2}$ at a point of the plane $z=0$ with $t<1$.
- **In no Gevrey class.** It is of Gevrey class $s$ near $(1,0)$ for no real $s$.
- **Not analytic.** It is not real-analytic at $(1,0)$.

Two such forces agree at all times $0<t<1$ ([`force_eq_of_candidate`](StageWindow.lean#L296)), so "every force" only removes the choice of the force after time one. For these named fields, then, no admissible force is real-analytic at $(1,0)$.

The statement records only that the schedule is positive and at least doubles. That it waits between stages is how the proof finds it: it is chosen after the band thresholds of the stage bounds, which are not computed. In this folder nothing is proved for a given schedule with gaps or for every admissible schedule. The folder [`Quantitative/`](../Quantitative/README.md) treats every admissible schedule with one ratio $\gamma>2$ ($\gamma a_J\le a_{J+1}$ for all $J$) that lies above stage thresholds, which depend on $\gamma$ and are not computed (`NavierStokes.GappedFlow.exists_oscillation_of_gaps`). It is not claimed that these fields are the witness that the proof of `breakdown` takes. The two schedules come from existence statements and are not compared.

### The constructed flow, more closely

[`NavierStokesR3.breakdown_refined`](Theorem.lean#L545) gives, for every viscosity $\nu>0$, fields with the properties of Theorem 1.1 and with five more, recorded as [`NavierStokesR3.RefinedProperties`](Theorem.lean#L193):

- **A late start.** The velocity and the pressure vanish for every time $t\le1-2^{-5\times10^{69}}$.
- **No force before it.** The force vanishes for every time $t<1-2^{-5\times10^{69}}$.
- **A flat force.** All derivatives of the force, of every order in space and time, vanish at the singular point $(t,x)=(1,0)$.
- **An axisymmetric core.** For $t$ close to $1$ the velocity commutes with every rotation about the vertical axis on the ball $\lVert x\rVert<c\sqrt{1-t}$.
- **The speed at the origin.** For $t$ close to $1$ the velocity at the origin is exactly $j(1-t)^{-(1/2+h)}e_z$, with $0<h\le1/1000$ and $j>0$.

Along the way, `NavierStokesR3.RefinedProperties.residual_origin_le_temporalDerivative` shows that at the origin the residual $\partial_tu+(u\cdot\nabla)u-\nu\Delta u+\nabla p$ is at most $(1-t)^m$ times its own first term $\partial_tu$, for every $m$ and $t$ close to $1$: the four terms cancel to every order.

The number $5\times10^{69}$ comes from [`FirstBand.lean`](FirstBand.lean): the first pulse band of this proof is at least $5\times10^{69}$ (`NavierStokes.FirstBand.firstBand_lower`), because the common radius of a slot system is below $1.1\times10^{-7}$ ([`SlotRadius.lean`](SlotRadius.lean)). Near the origin the flow is the base flow, and the base flow is axisymmetric ([`AxisymmetricCore.lean`](AxisymmetricCore.lean)).

Two more statements hold for every flow with the properties of Theorem 1.1. For all $0<T_1<T_2<1$ there is a smooth force that equals the force until $T_1$, is built from the flow after $T_1$, and has a global smooth solution, at rest from $T_2$ on. For $\nu>0$ every global smooth solution of bounded energy for it has the same velocity (`NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped`). And for every $\nu>0$, the equations at viscosity $\nu$ with the force of such a flow have no global smooth solution of bounded energy from rest (`NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution`). The default library has this at viscosity one.

### Lower bounds for the force of the stages and of the base flow

At viscosity one, for every stage $J$ of the iteration and every large band $n$ (how large depends on $J$), the radial component of the residual of the uncut stage-$J$ field differs by at least $Q_n^{-(3/2+2h)}e^{-Cn^2}$ between two angles, at one time and one radius on the plane $z=0$. Here $Q_n=2^{-n}$, and $C$ is the same for all stages (`NavierStokes.StageOscillation.selected_physical_oscillation_ge`). Behind it are lower bounds for the normalized primary pulses and for the term that their time cutoff leaves in the pulse equation, as formulas in constants that are not computed.

The residual of the base flow alone, with its own pressure, lies between two positive multiples of $q^{-(3/2+h)}$ on circles that shrink to the singular point, for small $q$ (`NavierStokes.BaseForce.exists_planePoint_residual_bounds`, `tendsto_planePoint`). The paper says in Section 2 that this residual is unbounded. For every pressure that is differentiable in space, the residual of the base velocity is at least a multiple of $q^{-(3/2+h)}$ at a point of each circle (`NavierStokes.BaseForce.exists_residual_ge_of_pressure`).

### Pulses, and fields that are changed

None of the following is a statement about the evolution of a perturbed flow, and none is a stability statement.

- **Amplification of a pulse.** For the pulse equation of the first harmonic and labels from some band on, take a seed in the cone $\lvert z_-\rvert\le z_+$, $z_+>0$ around the growing direction, at a slot time at relative distance at least $c$ before the middle of the slot. Up to the middle, its growing component $z_+$ is multiplied by at least `lowerFactor` times $e^{4c^2\lambda_sn^2}$. For every label and every nonzero harmonic, over a slot time of relative length at most $c$ before the middle, the norm of no solution grows by more than `upperFactor` times $e^{4c^2\lambda_fn^2}$ (`NavierStokes.Amplification.selected_amplification`, `selected_norm_le`). Here $\lambda_s$ and $\lambda_f$ are the rates `slowRate` and `fastRate` of the envelope.
- **A long slot.** For every label of the selected construction, the growth rate $\lambda_0$ times the length of the slot is at least $10^{126}$ (`NavierStokes.SlotScale.selected_lam_mul_length_ge`). This number is not the logarithm of the growth of the pulse: along the slot the net rate is smaller, and it vanishes in the middle.
- **Wrong amplitudes.** The averaged stress of two pulses with amplitudes $a_j(1+e_j)$ is $T+H((2e_j+e_j^2)y_j)$ (`NavierStokes.StressMargin.mulVec_perturbed`).
- **Another amplitude.** For every $\nu>0$ the constructed flow has, for every $l>1$, a compression by $l$ with the properties of Theorem 1.1 at the same viscosity, a force that is flat at the singular point, and another amplitude at the origin (`NavierStokesR3.breakdown_not_rigid`).
- **A perturbation at the singular point.** For the constructed flow $(u,p)$, a perturbation $\delta$ of class $C^2$ that does not vanish at the singular point and a pressure perturbation $\varpi$ of class $C^1$, the norm of the momentum residual of $(u+\delta,p+\varpi)$ at $(t,0)$ tends to infinity as $t$ increases to $1$ (`NavierStokesR3.breakdown_order_zero`).
- **A multiple of the flow.** With any pressure that is smooth on a cylinder $(T,1)\times B(0,\rho)$ before the singular time, a multiple $c(t)u$ that solves the equations there with the same force, with a factor that is differentiable on $(T,1)$ and has a nonzero limit at the singular time, has $c=1$ near the singular time. A multiple with a factor that is smooth and not zero at the singular time, whose force is smooth at the singular point, has $c-1$ flat there (`NavierStokesR3.breakdown_scalar_curl`).
- **A line of flows.** At viscosity one, let $(u,p)$ be regular for $0<t<1$ with a residual that is bounded at the points with $0<t<1$ near $(1,0)$, as every flow with the properties of Theorem 1.1 at viscosity one is, and let $u_B$ be the base velocity of the selected profile. Then for at most one $s\ne1$ does some pressure that is differentiable in space for $0<t<1$ give $u_B+s(u-u_B)$ a residual that is bounded at those points (`NavierStokesR3.ResidualLine.selected_at_most_one`).

### Flat functions, and rounding

The folder also has general theorems on flat functions and Gevrey classes, with a toy example. Separately, it has statements about one rounded addition next to $1$ in FloatLib's formats, for every precision, applied to numbers of the construction. They are not statements about the flow.

## Comparison with the paper

Three of the five further properties of the constructed flow are in OpenAI's paper in qualitative form. The fields vanish on an initial time interval $[0,1-\tau_0]$ (Section 3.5; Proposition 10.1, (10.2)). The derivative limits of the force at $t=1$ vanish at the origin (Lemma 10.2, (10.6)). The corrections vanish between the axis and the active cone (Proposition 9.9, Step 5), and the velocity at the origin is that of the base flow. The core, as a ball on which the velocity is the base velocity, is Claim A.1 of P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions to the 3D Navier–Stokes equations with analytic forcing*, [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2), who derive it from the description of the construction. What we add is the number and the Lean proofs of the five statements for the fields of the three-dimensional theorem. The paper says in Section 2 that the residual of the base flow is unbounded, and here it is bounded from both sides on circles.

### What the statements do not cover

These items are about the statements of this folder. The folders [`Quantitative/`](../Quantitative/README.md) and [`ForceCurl/`](../ForceCurl/README.md) prove more for the schedules with gaps and for the curl of the force.

- The statement about Gevrey classes is for the stages of the construction summed with a cutoff schedule that has gaps. No lower bound is proved for the force of the witness of `breakdown`, whose schedule is only known to at least double. It does not say that every blowup of this kind needs a force outside the Gevrey classes. Of the five further properties of `breakdown_refined`, only the flatness of the force is stated for the flow with the gaps, and that the speed blows up at $(1,0)$ is not part of the statement.
- Gevrey class and analyticity are meant in $(t,x)$ together, on balls of $\mathbb{R}\times\mathbb{R}^3$ around $(1,0)$. These balls contain times after one, while the lower bounds are at times before one, and a one-sided form is not proved. Nothing is proved about the force as a function of $x$ at a fixed time, about bounds for the space derivatives that are uniform in time, or away from $(1,0)$. The growth of the derivatives in the statement on flat functions (`FlatAt.le_iteratedFDeriv_bound`, in [`Gevrey.lean`](Gevrey.lean)) needs lower bounds in every large band. For the force they are proved in one band per stage, so that growth is not proved for it.
- In the Gevrey results the pressure is the pressure of the construction. For the same velocity with another pressure the force changes by a gradient, and no Gevrey conclusion is proved for it, nor a lower bound for the curl of that force. The statements on the base force with every pressure and on the curl at the origin keep their own scope.
- The lower bounds $e^{-Cn^2}$ are for the uncut stage fields at viscosity one: the partial sums of the construction without the cutoffs of the stage sum. They are for the radial component, at one time and one radius per band on the plane $z=0$, and for large $n$ they are smaller than every power of $Q_n$. The band from which they hold may depend on the stage. For the force they are used in one band per stage.
- The statements about the base flow are about the base flow without waves, at viscosity one. The two-sided rate is for the base velocity with the base pressure. For another pressure only the lower bound at one point of each circle is proved. They do not show that waves are the only way to remove the unbounded part, and they say nothing about the force of Theorem 1.1.
- The number $5\times10^{69}$ is a lower bound that the explicit constants of this proof force, in the normalization of the theorem. It is not the time at which the flow starts. It depends on choices of this library that the paper leaves open: the $2250$ colours and the slot centres, the constant $M$, and the polynomials of `BasePhaseGeometry.LargeBand`.
- The force of a stopped flow is built from the flow. It is not a cutoff of the force, and what a solution does when the force itself is cut off is not addressed.
- The statements about rounding are about one rounded addition of an exact real number to $1$ in FloatLib's rounding model. They are not statements about a simulation or about the flow.
- The constants $c$, $T$, $h$, $j$, $C$, $N$, $X$, $q_0$, the schedule $b$, the bands and the rates of the envelope come from existence statements and are not numerically computed. The letters $c$ and $C$ stand for different constants in different statements.
- The statements about pulses (`Amplification`, `SlotScale`, `ReducedPulse`) are about the amplitude equation (7.5) of one harmonic of one label at one slow point, and about its reference envelope. They are not statements about the solution operator of the linearized Navier–Stokes equations, nor about a perturbed flow. The equation is linear: it amplifies the pulse and a perturbation of its seed by the same envelope.
- The statements about the stress (`StressMargin`) are identities for the averaged products of one pulse pair. They do not say that a wrong amplitude cannot be corrected, and nothing in them concerns a fixed force.
- The rigidity statements of `Rescaling`, `ResidualLine`, `OriginStrain`, `AxisCurl` and `CoreCurl` are about the residual or the force of a prescribed changed field. `ScalarRigidity` is about the regularity of the velocity difference $(c(t)-1)u$ and makes no claim about a force. The fields of `Rescaling` have another force. `OriginStrain` is for pressure perturbations of class $C^1$. `AxisCurl` and `CoreCurl` are for multiples $c(t)u$ only, with a factor that has a nonzero limit at the singular time. None of them says what a solution does when the force is kept and the initial datum is changed, and none is a stability or instability statement for the blowup.
- The value $\kappa=4+\Lambda j^2/(j^2+\sigma^2)$ that the axis data of the paper give is not proved, because the record of the natural profile does not keep the normalization of the angular factor on the axis. Only the lower bound `AxisSwirl.exponent_gt` is proved.

## Between two cutoffs

Why should a flat force be far from analytic? Flatness alone says nothing, since the zero function is flat. We need a lower bound for the force near the singular point, and for that we need a region where we know the force.

The flow is a sum of stages, each cut off at its own scale $a_j$ of the similarity scale $q$ (Proposition 9.9; this library cuts the term $j=0$ too):

$$
\sum_{j\ge0}\chi(a_jq)A_j.
$$

Where $a_Jq<1/2$ and $1<a_{J+1}q$, the cutoffs of the stages up to $J$ are one and the later ones are zero, so near such a point the sum is the uncut partial sum $A_0+\dots+A_J$. There the force is the Navier–Stokes residual of that partial sum. The schedule of the proof of Theorem 1.1 is only known to satisfy $2a_j\le a_{j+1}$, so the region between two cutoffs can be a single level set of $q$. [`StageGaps.lean`](StageGaps.lean) makes room. For every sequence $g$ it inserts $g_J$ zero stages after stage $J$, which gives a schedule $b$ with

$$
2^{g_J+1}b_J\le b_{J+1}
$$

whose fields still have the properties of Theorem 1.1 at viscosity one. The stage estimates survive, and each inserted stage doubles the scale once more.

Next, the residual of every stage oscillates in the angle, by at least $Q_n^{-(3/2+2h)}e^{-Cn^2}$ in every large band, with one constant $C$ for all stages. The bound comes from the terms that the time cutoff of the pulses leaves in the residual. If the gaps are taken beyond the band thresholds of the stages, whole bands lie between two consecutive cutoff scales, and the force is bounded below in one band for every stage. The fields fix the force before time one, so this holds for every force of the fields.

The last step is a statement about flat functions. A function has Gevrey bounds of order $s$ near a point when

$$
\lVert D^mf(y)\rVert\le C\thinspace R^m(m!)^s
$$

for every order $m$, and for $s=1$ these are the bounds of a real-analytic function. At a flat point Taylor's inequality has no polynomial part. So at distance $d$ from the point a function with these bounds satisfies

$$
\lVert f(y)\rVert\le C'(Rd)^m(m!)^{s-1}
$$

for every order $m$, with another constant $C'$. The points of band $l$ approach the singular point geometrically, within a constant times $2^{-(1/2-h)l}$. With $m$ a large multiple of $l$, the right-hand side is smaller than $e^{-Kl^2}$ for large $l$. So lower bounds $e^{-Kl^2}$ in infinitely many bands exclude every Gevrey class. For analyticity we need even less: a flat function that is real-analytic at the point vanishes near it, so nonzero values in infinitely many bands exclude analyticity.

Is there a smooth function that satisfies these hypotheses at all? [`FlatExample.lean`](FlatExample.lean) gives one, the band sum $\sum_l e^{-l^2}\psi(8(2^lx-1))$ on the line with a fixed bump $\psi$, so the two criteria are not empty.

## How the proof is organized

The main result is assembled in [`StageWindow.lean`](StageWindow.lean) from the following steps.

| Step | Main result |
|---|---|
| The reference envelope of a pulse has Gaussian bounds in the band index | `NavierStokes.PulseSeed.le_envelope`, `envelope_le` |
| The primary pulse, and the term that its time cutoff leaves in the pulse equation, are bounded below | `NavierStokes.SeedLowerBound.radialPrimary_ge_envelope`, `family_exists_cutoffError_ge` |
| The Gaussian cutoff error of stage zero is bounded below, in native coordinates | `NavierStokes.GaussianError.norm_nativeGaussian_zero_ge` |
| The chart residual oscillates at good points, and good chart points lie over space-time points | `NavierStokes.ResidualOscillation.exists_goodPoint_oscillation_ge_of_majorant`, `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near` |
| The residual of every stage oscillates in the angle | `NavierStokes.StageOscillation.selected_physical_oscillation_ge` |
| A schedule with prescribed gaps, and the force between two cutoffs | `NavierStokes.StageWindow.exists_gapped_candidate`, `NavierStokes.StageWindow.force_eq_residual` |
| Lower bounds in the bands exclude every Gevrey class | `NavierStokes.FlatAt.not_gevreyAt`, `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` |
| The force at viscosity one, then at every viscosity by (10.22) | `NavierStokes.StageWindow.exists_schedule_force_lower`, `NavierStokesR3.exists_gapped_flow_force_not_gevrey` |

## Navigating the formalization

| Module | Content | Main theorems |
|---|---|---|
| [`StageWindow.lean`](StageWindow.lean) | The force of a blowup flow between two stages | `NavierStokesR3.exists_gapped_flow_force_not_gevrey`, `NavierStokes.StageWindow.exists_schedule_force_lower`, `NavierStokes.StageWindow.force_eq_of_candidate`, `NavierStokesR3.breakdown_force_not_gevrey`, `NavierStokes.StageWindow.exists_force_band_lower_at`, `NavierStokes.StageWindow.not_gevreyAt_of_point_lower`, `NavierStokes.StageWindow.exists_stage_schedule`, `NavierStokes.StageWindow.exists_force_oscillation_at` |
| [`StageGaps.lean`](StageGaps.lean) | A schedule of cutoff scales with prescribed gaps | `NavierStokes.StageWindow.exists_gapped_candidate` |
| [`Theorem.lean`](Theorem.lean) | Theorem 1.1 with further properties of the flow | `NavierStokesR3.breakdown_refined`, `NavierStokesR3.RefinedProperties.residual_origin_le_temporalDerivative` |
| [`FirstBand.lean`](FirstBand.lean) | The first pulse band is at least $5\times10^{69}$ | `NavierStokes.FirstBand.firstBand_lower`, `sqrt_epsilon_mul_le` |
| [`SlotRadius.lean`](SlotRadius.lean) | The common radius of a slot system is below $1.1\times10^{-7}$ | `NavierStokes.SlotRadius.radius_lt`, `radius_lt_numeral` |
| [`AxisymmetricCore.lean`](AxisymmetricCore.lean) | Near the origin the flow is the base flow, and the base flow is axisymmetric | `NavierStokes.AxisymmetricCore.exists_core`, `annularVelocity_frame` |
| [`LateRest.lean`](LateRest.lean) | Cut sums before the first scale, and the force at the singular point | `NavierStokes.LateRest.potentialSum_early`, `potentialSum_eventually_zero`, `boundaryLimits_zero`, `flatAt_compactForce`, `flatAt_rescale`, `NavierStokesR3.ProblemStatement.CandidateProperties.force_eq_zero_of_rest` |
| [`Truncation.lean`](Truncation.lean) | Stopping a flow of Theorem 1.1 before the singular time | `NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped` |
| [`Gevrey.lean`](Gevrey.lean) | Flat points and Gevrey bounds | `NavierStokes.FlatAt.not_gevreyAt`, `le_iteratedFDeriv_bound` |
| [`ForceGevrey.lean`](ForceGevrey.lean) | Flat functions near the singular point: the bands | `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` |
| [`FlatExample.lean`](FlatExample.lean) | A smooth flat function in no Gevrey class | `NavierStokes.FlatExample.bandSum_contDiff`, `bandSum_flatAt`, `bandSum_not_gevreyAt`, `timeBand_not_gevreyAt` |
| [`PulseSeed.lean`](PulseSeed.lean) | The reference envelope of a pulse: Gaussian bounds in the band index | `NavierStokes.PulseSeed.le_envelope`, `envelope_le` |
| [`SeedLowerBound.lean`](SeedLowerBound.lean) | Lower bounds for the primary pulse and for the term its time cutoff leaves | `NavierStokes.SeedLowerBound.radialPrimary_ge_envelope`, `cutPrimary_hasDerivAt`, `family_exists_cutoffError_ge` |
| [`GaussianError.lean`](GaussianError.lean) | A lower bound for the Gaussian cutoff error of stage zero, in native coordinates | `NavierStokes.GaussianError.norm_nativeGaussian_zero_ge` |
| [`StageOscillation.lean`](StageOscillation.lean) | The residual of every stage oscillates in the angle | `NavierStokes.StageOscillation.exists_chart_oscillation_ge`, `exists_physical_oscillation_ge`, `selected_physical_oscillation_ge`, `gaussianIncrement_wave` |
| [`ResidualOscillation.lean`](ResidualOscillation.lean) | The angular oscillation of the chart residual | `NavierStokes.ResidualOscillation.fullResidual_sub`, `fullResidual_sub_label`, `exists_goodPoint_oscillation_ge_of_majorant` |
| [`PhysicalOscillation.lean`](PhysicalOscillation.lean) | Space-time points and good chart points | `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near`, `exists_goodPoint_graph` |
| [`BaseForce.lean`](BaseForce.lean) | The residual of the base flow alone is unbounded | `NavierStokes.BaseForce.exists_planePoint_residual_bounds`, `tendsto_planePoint`, `force_unbounded`, `selected_exists_planePoint_residual_bounds`, `exists_residual_ge_of_pressure`, `residual_unbounded_of_pressure`, `force_unbounded_of_pressure`, `selected_force_unbounded_of_pressure` |
| [`StressForce.lean`](StressForce.lean) | The stress force of the base flow alone on shrinking circles | `NavierStokes.BaseForce.stressForce_planePoint_ge`, `stressForce_planePoint_le`, `exists_leadingDivergence_ne_zero` |
| [`StressComparison.lean`](StressComparison.lean) | The comparison (5.43), uniformly up to the edges of the active annulus | `NavierStokes.StressComparison.exists_stress_sub_le` |
| [`Rounding.lean`](Rounding.lean) | Rounding next to a grid point | `NavierStokes.Rounding.round_eq_of_abs_sub_lt`, `round_flx_bpow_add`, `le_round_flx_bpow_add`, `round_flt_eq_zero` |
| [`Precision.lean`](Precision.lean) | The precision law: what one rounded addition next to $1$ keeps of the envelope of a band | `NavierStokes.PrecisionLaw.lost`, `kept`, `lastVisible_le`, `sqrt_sub_one_lt_lastVisible`, `selected_epsilon_lost_binary` |
| [`Amplification.lean`](Amplification.lean) | Gaussian bounds in the band index for the growth of a seed of the pulse equation | `NavierStokes.Amplification.selected_amplification`, `exists_band_amplification`, `selected_norm_le`, `selected_seed_ratio`, `family_amplification`, `family_norm_le`, `family_primary_cone`, `cone_growth`, `norm_le_envelope_integral` |
| [`SlotScale.lean`](SlotScale.lean) | The length of a pulse slot in units of the growth time | `NavierStokes.SlotScale.selected_lam_mul_length_ge`, `selected_envelope_le` |
| [`ReducedPulse.lean`](ReducedPulse.lean) | The reference pulse equation in closed form, with certified gains at $u=1$ | `NavierStokes.ReducedPulse.referenceP_eq_exp`, `sheared_peak_eq`, `gain_one_zero_mem`, `shearGain_one_window`, `sq_amplitudeRatio_one_window_le`, `lt_sq_amplitudeRatio_one_window` |
| [`StressMargin.lean`](StressMargin.lean) | The stress of two pulses with wrong amplitudes, and the margin of the cone | `NavierStokes.StressMargin.mulVec_perturbed`, `strictCone_stress_iff`, `stress_eq_iff`, `strictCone_remainder_iff`, `NavierStokes.PrimaryCovarianceBounds.ZeroOrderBounds.strictCone_add` |
| [`Breakdown.lean`](Breakdown.lean) | No global solution, at every positive viscosity | `NavierStokesR3.ProblemStatement.CandidateProperties.no_global_solution` |
| [`Rescaling.lean`](Rescaling.lean) | Flows with the properties of Theorem 1.1 and another amplitude: the parabolic rescaling | `NavierStokesR3.breakdown_not_rigid`, `breakdown_two_flows` |
| [`ResidualLine.lean`](ResidualLine.lean) | The residual on a line of flows, and multiples of the difference from the base flow | `NavierStokesR3.ResidualLine.residual_line`, `at_most_one`, `selected_unboundedForEveryPressure`, `selected_not_both_bounded`, `selected_at_most_one` |
| [`ScalarRigidity.lean`](ScalarRigidity.lean) | A multiple of the flow of Theorem 1.1 with the same singular part | `NavierStokes.ScalarRigidity.iteratedDeriv_factor_eq_zero`, `NavierStokesR3.breakdown_scalar_rigid` |
| [`OriginStrain.lean`](OriginStrain.lean) | The strain of the flow at the singular point, and perturbations that do not vanish there | `NavierStokesR3.breakdown_coreIsBase`, `breakdown_axisStrain`, `breakdown_order_zero` |
| [`AxisSwirl.lean`](AxisSwirl.lean) | The angular velocity of the base flow on the axis | `NavierStokes.AxisSwirl.angularVelocity_eq`, `angularVelocity_zero_pos`, `spatialDerivative_axis`, `advection_identity`, `exponent_eq`, `exponent_gt` |
| [`AxisCurl.lean`](AxisCurl.lean) | A multiple of a flow with a vortex at the singular point: the curl of the force at the origin | `NavierStokesR3.AxisCurl.curlZ_residual_cut`, `curlZ_advection_axis`, `OriginCurl`, `eq_one_of_same_force`, `sub_one_flat_of_smooth_force` |
| [`CoreCurl.lean`](CoreCurl.lean) | A multiple of the constructed flow of Theorem 1.1: the curl of its force at the origin | `NavierStokes.CoreCurl.curlZ_velocity`, `curlZ_advection`, `NavierStokesR3.CoreIsBase.originCurl`, `NavierStokesR3.breakdown_scalar_curl` |

To build this part of the library:

`lake build NavierStokesRobustness`

Every public theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Further reading

- [The blowup of level 7, which these theorems are about](../README.md)
- [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html): the questions, with the statements that answer them
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-robustness)
- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [Quantitative theorems for schedules with gaps](../Quantitative/README.md) and [the curl of the force](../ForceCurl/README.md)
