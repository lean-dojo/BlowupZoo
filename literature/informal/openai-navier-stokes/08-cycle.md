# The correction cycle and the local field

## What it does and why it is needed

Sections 4 to 7 give a base flow, a first family of waves whose stress cancels the leading stress
of the base, and operators that correct oscillating and mean residuals. After one application of
everything the residual is smaller by a fixed power of $\varepsilon = Q^h$. A flat residual needs
every power. This step is the induction that repeats the corrections, each time gaining
$\varepsilon^{1/10}$, and then the summation of the infinitely many corrections into one field. The
result is the *local field* $(u_{\mathrm{loc}}, p_{\mathrm{loc}})$ of Theorem 3.1
([Theorem 3.1, p. 15](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=15)):
smooth and divergence free for $t < 1$ near the singular point, with a residual all of whose
derivatives are $O(q^N)$ for every $N$, and with unbounded speed.

The induction closes for a structural reason. The base flow, the first waves, the supports and all
the inverse operators are fixed once. So each operator loses the same fixed amount at every stage,
and it is enough to check once that the gains exceed the losses.

## The state

A *state at stage $j$* is a pair of fields of the form of Section 7,
$u = (b + \beta, V + v, G + \gamma) + w$, with pressure $p_B + p_m + p_w$, where the waves $w$ are curls of
supported potentials with the fixed phases, and the mean correction is the curl of an azimuthal
potential plus an azimuthal field. So the velocity is exactly divergence free at every stage. What
is asked of a state is this
([Definition 9.4, p. 106](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=106)).

- *The residual.* Apart from a flat remainder, the residual consists of oscillating harmonics in
  $W_{B_j}$, of the two mean tangential parts $E_\theta, E_z \in M_{C_j^*}$, and of the radial part
  $- \rho \, \mathcal{P}$, and the three defects $(\mathcal{P}, \mathcal{J}_\theta, \mathcal{J}_z)$ are in $S_{C_j^*}$, with
  [(9.8), p. 106](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=106)

$$
B_j = \tfrac12 + \sigma_j, \qquad C_j^* = 1 + \sigma_j, \qquad \sigma_j = \tfrac15 + \tfrac{j}{10} .
$$

- *The total corrections* stay of the size of the first ones: $w \in W_{1/2}$,
  $w - w_0^{\mathrm{tan}} \in W_{0.68}$, $v, \gamma, p_m \in M_{0.9}$ and $\beta \in M_{1.9}$. Here
  $w_0^{\mathrm{tan}}$ is the *primary transverse amplitude*: the field
  $W_0 = \sqrt{\varepsilon} \sum_\sigma a_\sigma b_\sigma$ of Section 6, assembled over the labels,
  before the curl correction that makes it divergence free. The first waves themselves are
  $w_0^{\mathrm{tan}}$ plus that correction, which is in $W_{1 - \kappa_s}$. The distinction matters
  in the cycle, where an identity that is exact for the amplitudes holds for the waves only up to
  remainders. These bounds are what controls the products of old fields with new increments.
- *The two moments* (8.2) vanish exactly.

The flat remainder collects three things that are never corrected because they are already
smaller than every power of $q$: the error $E_B$ of the base flow, the Gaussian tails left by the
time cutoffs of the pulses, and the remainders of the radial cutoffs of Section 7
([Proposition 9.3, p. 103](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=103)).
The orders of waves and means differ by $1/2$ because a wave of size $\varepsilon^{B}$ against the
first waves of size $\varepsilon^{1/2}$ gives a stress of size $\varepsilon^{B + 1/2}$.

## Stage zero

Start from the base flow, add the curls of the potentials of the first waves, apply the inverse
of the fast time derivative to the part of the mean with zero torus average, and then solve the
five equations for the three defects, reconstructing the pressure each time. The result is a
state with $B_0 = 0.7$ and $C_0^* = 1.2$
([Proposition 9.5, p. 106](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=106)).
The numbers come out as follows. The first waves have exponent $1/2$. Their linear residual
beyond the pulse equation has exponent $1 - 3 \kappa_s$ and their products $1 - \kappa_s$, both above
$0.7$. In the mean, the stress of the first waves cancels the leading stress of the base exactly,
including the derivatives of the partition, because the squared cutoffs add up to one. What
remains of the averaged tangential residual contains a curl correction, an axial derivative or
the higher orders of the stress of the base, and is in $M_{1.49}$
([(9.11), p. 107](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=107)).

## One cycle

A cycle takes a state at stage $j$ to one at stage $j + 1$ by four corrections in a fixed order,
with the pressure reconstructed after each
([Proposition 9.6, p. 107](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=107)), [§](lemmas.json#proposition-9-6).
Write $B = B_j$ and $C^* = C_j^* = B + 1/2$.

1. *Oscillating part.* Solve the pulse equation with each harmonic of the residual as source,
   with zero data, and add the curl of the resulting potential. The new waves are in $W_B$. They
   cancel the principal part of the oscillating residual. The new oscillating errors are the terms
   that the pulse equation leaves out, with exponent $B + 1/2 - 3 \kappa_s$
   ([Proposition 9.1, p. 101](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=101)),
   and the products with the old waves, with themselves and with the mean correction, with exponents
   $B + 1/2 - \kappa_s$, $2 B - \kappa_s$ and $B + 0.4$
   ([Lemma 9.2, p. 102](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=102)).
2. *Averaged tangential part.* Subtract from the torus average of $E_\theta, E_z$ a bump times its
   weighted integral, apply the radial inverse, and hand the resulting compactly supported stress
   $\Sigma \in M_{C^* - \kappa_s}$ to the operator $\mathcal{L}$ of Section 6. The result is a
   transverse amplitude $t_s = \mathcal{L} \Sigma \in W_{B - \kappa_s}$. What is added to the waves
   is the *signed increment* $s = t_s + r_s$, the curl of the potential of $t_s$, with a curl
   remainder $r_s \in W_{B + 1/2 - 2 \kappa_s}$. The exact identity of Section 6 is about the two
   transverse amplitudes, not about the two waves. Write
   $\mathcal{B}(a, b) = \langle \langle a \otimes b + b \otimes a \rangle_\theta \rangle_Y$ for the
   averaged symmetric product. The averaged stress of the waves changes by
   [(9.13), p. 109](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=109)
   $$
   \langle \Delta W \rangle_Y = \mathcal{B} ( w_0^{\mathrm{tan}}, t_s ) + \mathcal{B} ( w - w_0^{\mathrm{tan}}, t_s )
   + \mathcal{B} ( w, r_s ) + \langle \langle s \otimes s \rangle_\theta \rangle_Y ,
   $$
   and the two components $r\theta$ and $rz$ of the first term are exactly $\Sigma$. The divergence
   of $\Sigma$ cancels the averaged residual up to the bump term that was subtracted. That term
   has order $C^* + 1 - \kappa_s$, because the weighted integrals of the averaged residuals gain
   one order, by the integrated identities of Section 7 and the two preserved moments
   ([(9.12), p. 108](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=108)).
   The other three terms of (9.13) stay in the residual, together with the axial fluxes and the
   change of the pressure, which gain one order. The three terms
   are the product of $t_s$ with the remainder of the old waves, of order
   $C^* + 0.18 - \kappa_s$; the product of the curl remainder with the old waves, of order
   $C^* + 1/2 - 2 \kappa_s$; and the self-interaction of the increment, of order
   $2 B - 2 \kappa_s = C^* + \sigma_j - 2 \kappa_s$. The smallest gain, $0.18 - \kappa_s$, is the gap
   between $w - w_0^{\mathrm{tan}} \in W_{0.68}$ and $w_0^{\mathrm{tan}} \in W_{1/2}$, and the radial
   divergence costs one more $\kappa_s$. So after this step the torus averages of $E_\theta$ and
   $E_z$ are in $M_{C^* + 0.17}$, while $E_\theta$, $E_z$ themselves and the three defects are still
   only of order $H = C^* - 2 \kappa_s$
   ([(9.14), p. 110](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=110)).
3. *Mean part with zero torus average.* Put $E_a^\circ = E_a - \langle E_a \rangle_Y$ for
   $a = \theta, z$, and apply the inverse of the fast time derivative $N$ of Section 7: the angular
   increment is $\Delta v = - c_i^{-1} N^{-1} E_\theta^\circ$, and the axial one is obtained in the
   same way from $E_z^\circ$, through a stream potential. The fast time derivative of the increments cancels
   $E_a^\circ$, up to a flat remainder in the axial component. The increments are in $M_H$ and the
   radial velocity that they induce is in $M_{H + 1}$. Every other term that they create, the slow
   time derivative, the radial and axial fluxes and the viscosity, has order at least
   $H + 1 - 2 \kappa_s$. Their products with the waves give an oscillating error in $W_H$.
4. *The defects.* Solve the five equations with the current defects, of order $H$, as targets.
   The increments are again in $M_H$, with radial part in $M_{H + 1}$. They cancel the linear part
   of the change of the defects, and what remains has order at least $H + 0.9 - 2 \kappa_s$. A slow
   correction has no fast time term, so the bounds of step 3 for the tangential residuals and for
   the waves are not affected.

The orders at the end of the cycle are these, with $H = C^* - 2 \kappa_s$
([Proposition 9.6, pp. 107–111](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=107)).

| Quantity | Class after the cycle | Gain over the old order |
|:------------------------------------------|:------------------------------------------|:------------------------|
| Oscillating errors of steps 1 and 2 | $W_{B + 0.4 - \kappa_s}$ | $0.4 - \kappa_s$ |
| Oscillating error of the mean updates | $W_H$ | $H - B = 1/2 - 2 \kappa_s$ |
| Tangential mean residuals $E_\theta$, $E_z$ | $M_{\min ( C^* + 0.17, \; H + 1 - 2 \kappa_s )} = M_{C^* + 0.17}$ | $0.17$ |
| Defects $(\mathcal{P}, \mathcal{J}_\theta, \mathcal{J}_z)$ | $S_{H + 0.9 - 2 \kappa_s} = S_{C^* + 0.9 - 4 \kappa_s}$ | $0.9 - 4 \kappa_s$ |

Every gain exceeds $1/10$, and the gains do not depend on the stage; the constants of the classes
do. The losses are multiples of $\kappa_s = 10^{-5}$, and the stage enters only through
$B \ge 0.7$, that is $\sigma_j \ge 1/5$. This is used in three places: for the oscillating errors
of the two wave increments with themselves, of orders $2 B - \kappa_s$ and $2 B - 3 \kappa_s$; for
the stress of the signed increment with itself, where $\sigma_j - 3 \kappa_s > 0.17$ is needed; and
for the order $B - \kappa_s > 0.68$ of the new waves in the bounds on the total corrections. So

$$
B_{j+1} = B_j + \tfrac{1}{10}, \qquad C_{j+1}^* = C_j^* + \tfrac{1}{10} ,
$$

and the two moments are preserved. So are the bounds on the total corrections: the new waves have
order at least $B - \kappa_s > 0.68$, the new mean increments and pressures order $H > 0.9$, and
their radial parts order $H + 1 > 1.9$.

## The sum

All stages live on one domain $0 < q < q_{\mathrm{big}}$
([Lemma 9.7, p. 111](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=111)).
In physical variables the $j$-th increment $\Delta u_j$ and each of its derivatives of order $m$ are
bounded by
[(9.17), p. 113](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=113)

$$
C_{j, m} \, q^{\, g_j - \ell_m} \, (1 + |\log q|)^{P_{j, m}}, \qquad g_j = \tfrac{h}{10} \, j \to \infty ,
$$

where the loss $\ell_m$ does not depend on the stage, and the residual of the $j$-th partial sum
is bounded in the same way with $h \sigma_j$ in place of $g_j$
([Lemma 9.8, p. 113](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=113)).
The constants depend on the stage, so the series need not converge. As for the base flow in
Section 4, the potential of the $j$-th increment is multiplied by a cutoff $\chi(a_j q)$ with
$a_j \to \infty$ fast, and the curl is taken afterwards. The sum is smooth for $t < 1$, exactly
divergence free, and its residual is flat, because near $q = 0$ it agrees with a partial sum of
any prescribed length up to terms of high order
([Proposition 9.9, p. 114](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=114)), [§](lemmas.json#proposition-9-9).
Away from the singular point the sum is locally finite. Near a point with $z \ne 0$ at time one
only finitely many summands are not cut off, and near a point with $z = 0$ and $r > 0$ no
correction is present, because the supports of the corrections shrink to the axis. Local finiteness does
not by itself give limits as $t \uparrow 1$. It has to be joined with a property of the summands:
each one that survives near the point has derivatives of every order that are bounded up to
$t = 1$ there. One more time derivative and the
fundamental theorem of calculus then give a limit of each derivative, and the limits of
consecutive derivatives are compatible. The summands have this property because every object of
the construction is defined and bounded on the closed range $1 - t \ge 0$: the profiles of the base
flow, the labels with their rectangles and frequencies, the pulse equation along its paths, and
the two mean inverses
([§9.5, pp. 114–116](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=114)).
So all derivatives of the sum have limits as $t \uparrow 1$ at points other than the origin.
Beyond an exterior radius nothing was added, and
the field is the heat swirl with zero residual. Near the axis nothing was added either, so the
blowup of the base flow is still there.

## In Lean

The cycle is proved once in general form. The theorem takes a state with its invariant at an order
$\sigma \ge 1/5$, the fixed geometry, and estimates and identities for the two wave increments of
the cycle, and returns the invariant at $\sigma + 1/10$; the loss is a parameter
$\kappa \le 1/200$. Among the hypotheses is the identity for the cross stress, in the exact form
of step 2: from some band on, the components $r\theta$ and $rz$ of
$\mathcal{B}(w_0^{\mathrm{tan}}, t_s)$ are the requested stress. The change of the averaged stress
is split as in (9.13) into this cross term and a remainder, and the remainder is bounded in the
class of order $C^* + 0.17 + \kappa$ before its divergence is taken. A second layer,
the folder `NavierStokes/Actual`, fixes the data once (the base flow, the first waves on one window
of bands, the gauge, the mean patch) and proves those estimates for the waves that the cycle
builds. Its invariant carries two more facts, which the definition in the paper leaves implicit:
the formulas of neighbouring bands agree on overlaps, and the stored coefficients are periodic on
the torus. The scales $a_j$ are natural numbers chosen from the stage estimates.

The theorem that sums the stages is also general. Its hypotheses are the stage estimates, the
shrinking supports, the vanishing of the potential increments near the axis, and a one-sided
extension of every summand at every point of the local domain with $z \ne 0$. In Lean the
property of the summands has the form of an extension across the final time: a one-sided
extension at a point $x$ is a function that is smooth on an open neighbourhood of $(1, x)$ in
space and time and agrees with the summand there for $t < 1$. The extensions are hypotheses of
the general theorem, not conclusions; the second layer proves them for the chosen data.

The local field is used through one existence statement, which already contains the next step:
the summed fields, cut off in space and time as in Section 9 and made periodic in space with
period one, satisfy the equations with a smooth force, and their $H^3$ norm tends to infinity
as $t \uparrow 1$. The blowup is read at the origin, where the summed velocity equals the base
velocity for $t$ close to $1$. The conclusions of Theorem 3.1, with the growth of the swirl along
a ray, are also proved for one choice of fields,
[`NavierStokes.LocalPaper.local_theorem`](../../../NavierStokes/Local.lean#L288 "outside"),
with the exterior stated through the heat swirl of the library. The main theorems do not use
it.

**Lean.** [`NavierStokes.CorrectionStep.CycleAnalyticInvariant`](../../../NavierStokes/Iteration/Correction/Construction.lean#L559),
a state of Definition 9.4 at order $\sigma$;
[`NavierStokes.ExponentLedger.stageParameter`](../../../NavierStokes/Iteration/Cycle/ExponentLedger.lean#L63),
$\sigma_j = 1/5 + j/10$;
[`NavierStokes.CorrectionState.ExcludedErrors`](../../../NavierStokes/Iteration/Correction/State.lean#L79),
the flat remainder kept apart;
[`NavierStokes.LocalizedWaveBounds.InputBounds.remainder_class`](../../../NavierStokes/Iteration/Localization/Bounds.lean#L745),
the linear error of a wave (Proposition 9.1);
[`NavierStokes.LocalizedMeanInteraction.local_mean_advects_wave`](../../../NavierStokes/Iteration/Localization/MeanInteraction.lean#L118)
and
[`NavierStokes.LocalizedMeanInteraction.local_wave_advects_mean`](../../../NavierStokes/Iteration/Localization/MeanInteraction.lean#L139),
products of means and waves (Lemma 9.2);
[`NavierStokes.CorrectionAnalyticStep.step`](../../../NavierStokes/Iteration/Correction/Analytic.lean#L632),
one cycle in general form (Proposition 9.6);
[`NavierStokes.SignedMeanGain.incrementTensor_split`](../../../NavierStokes/Mean/Gauge/Balance/MeanGain.lean#L390)
and
[`NavierStokes.SignedMeanGain.signed_tensor_bounds`](../../../NavierStokes/Mean/Gauge/Balance/MeanGain.lean#L434),
the splitting (9.13) of the change of the averaged stress, and the orders of its two parts;
[`NavierStokes.SelectedCyclePreservation.initial_runInvariant`](../../../NavierStokes/Actual.lean#L545),
stage zero (Proposition 9.5);
[`NavierStokes.SelectedCyclePreservation.next_runInvariant`](../../../NavierStokes/Actual.lean#L563),
one cycle for the chosen data;
[`NavierStokes.SelectedCyclePreservation.state_runInvariant`](../../../NavierStokes/Actual.lean#L580),
every stage is a state of order $\sigma_j$;
[`NavierStokes.CyclePhysicalPrefixes.velocity_prefix`](../../../NavierStokes/Iteration/Cycle/PhysicalPrefixes.lean#L235),
the partial sums are the velocities of the iterates;
[`NavierStokes.SelectedCandidateConstruction.qbig`](../../../NavierStokes/Actual/Iteration/Candidate/Construction.lean#L113),
the common domain (Lemma 9.7);
[`NavierStokes.GluedStageEstimates.gluedStageEstimates`](../../../NavierStokes/Actual/Iteration/Candidate/GluedStageEstimates.lean#L684),
the stage estimates (Lemma 9.8);
[`NavierStokes.MixedCandidateAssembly.StageEstimates.exists_schedule`](../../../NavierStokes/Iteration/Mixed/CandidateAssembly.lean#L96),
the scales $a_j$;
[`NavierStokes.DiagonalResidual.residual_jetRate_of_stages`](../../../NavierStokes/Iteration/Diagonal/Residual.lean#L217),
the residual of the sum is flat;
[`NavierStokes.MixedDiagonalExtensions.diagonal_awayExtensions_local`](../../../NavierStokes/Iteration/Mixed/Diagonal/Extensions.lean#L224),
the limits at $t = 1$ away from the origin;
[`NavierStokes.GermCandidateAssembly.origin_eventually_base`](../../../NavierStokes/Iteration.lean#L272)
and
[`NavierStokes.GermCandidateAssembly.origin_blowup`](../../../NavierStokes/Iteration.lean#L312),
the velocity at the origin is that of the base flow, and its speed tends to infinity;
[`NavierStokes.GermCandidateAssembly.exists_candidate_witness_of_finite_stages`](../../../NavierStokes/Iteration.lean#L333),
the local field with its force, from data on the finite stages (Proposition 9.9);
[`NavierStokes.SelectedCandidateAssembly.selected_witness`](../../../NavierStokes/Actual/Iteration/Candidate/Assembly.lean#L1041),
the same for the chosen data, with no hypothesis left.

**Code.** [`NavierStokes/Iteration/`](../../../NavierStokes/Iteration),
[`NavierStokes/Iteration.lean`](../../../NavierStokes/Iteration.lean),
[`NavierStokes/Actual/`](../../../NavierStokes/Actual),
[`NavierStokes/Actual.lean`](../../../NavierStokes/Actual.lean).

**Paper.** [§9, pp. 100–116](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=100);
[Theorem 3.1, p. 15](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=15).
