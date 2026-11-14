# The waves

## What it does and why it is needed

The base flow leaves the stress $T_{\mathrm{phys}}$ in the annulus. This step produces the waves
whose averaged products equal its leading part $q^{-A - 1/2} \, T_0$, so that the divergence of
the wave product cancels the residual of the base to leading order. It also provides two linear
solution operators. Everything that the later sections do with oscillating terms is an
application of one of them: the first removes an oscillating residual, the second changes the
averaged stress by a prescribed amount of either sign.

## The pulse equation

Fix a label and work in its rescaled variables, with the coordinate $v \in [0, L_s]$ along its
rectangle, $L_s \asymp S_*$, which is rescaled time. A wave is a sum of harmonics
$t_m \, e^{i k m \Phi}$, $m \ne 0$, with the large frequency $k = \lceil \varepsilon^{-1/2} \rceil$ and a phase
[(7.3), p. 74](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=74)

$$
\Phi = p \, \theta + p_z Z / \varepsilon + x_0 R - v \, ( p F + p_z G ) ,
$$

where $F$ and $G$ are the angular and axial velocities of the base flow and $p, p_z, x_0$ are
constants of the label. The phase is carried by the base flow up to an error of order
$\varepsilon$. Its gradient $n_\Phi$ changes along the pulse: the radial shear of the base tilts the
wave vector, so the ratio $s(v)$ of its radial to its tangential part grows linearly in $v$, from
$u_* / 2$ to $3 u_* / 2$ in absolute value, where $u_* > 0$ is a constant fixed by the cone margin.

To leading order incompressibility says $n_\Phi \cdot t_m = 0$, and the momentum equation becomes
an ordinary differential equation along the pulse
[(7.5), p. 75](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=75):

$$
t_m' + \mathcal{K} \, t_m + m^2 d \, t_m + i k m \, n_\Phi \, \pi_m = - f_m, \qquad d = \varepsilon k^2 |n_\Phi|^2 .
$$

The matrix $\mathcal{K}$ contains the swirl and the shear of the base flow, $d$ is the viscous
damping, $\pi_m$ a pressure coefficient and $f_m$ a source. The frequency $k$ was chosen so that
$\varepsilon k^2$ is of order one: viscosity is a leading term here. In a suitable basis of the
plane orthogonal to $n_\Phi$ the equation is diagonal up to errors $O(1 / S_*)$, with the rates
[(7.10), p. 75](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=75)

$$
\lambda(v) - m^2 d \quad \text{and} \quad - \lambda(v) - m^2 d, \qquad \lambda(v) = \frac{\lambda_0}{\sqrt{1 + s(v)^2}}, \qquad d \approx d_{\mathrm{ref}} = \varepsilon k^2 B_s^2 \, (1 + s(v)^2) .
$$

So there is one growing mode, fed by the shear. Its rate satisfies $\lambda_0^2 = 2 a F_0^2 (1 - 2 / v_s)$
in the notation of Section 3, and this is where the condition $v_s > 2$ of the admissible cone is
used: without it the shear does not amplify. As $|s|$ grows, the growth rate falls and the damping
rises. The constant $B_s$ is chosen so that the two are equal at the middle of the pulse. The
*envelope*
[(7.12), p. 77](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=77)

$$
P(v) = \exp \int_{L_s / 2}^{v} ( \lambda - d_{\mathrm{ref}} ) \, dw
\qquad \text{satisfies} \qquad
e^{- C (v - L_s / 2)^2 / L_s} \le P(v) \le e^{- c (v - L_s / 2)^2 / L_s}
$$

([(7.16), p. 78](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=78)).
It is a Gaussian of width $\sqrt{L_s}$ centered in the pulse interval. Near the two ends it is at
most $e^{-c S_*} = e^{-c \ell^2}$, which is smaller than every power of $Q = 2^{-\ell}$. This is the
reason for the choice $S_* = \ell^2$: a pulse can be cut off in time near its ends at a cost that
is flat.

## The two solutions of the pulse equation

*With a source and zero data.* If the source $f_m$ is supported in the supports of the label and
each of its derivatives is bounded by $\varepsilon^\alpha S_*^{b} \sqrt{\zeta} \, \delta^{-a} P(v)$, then the
solution with $t_m(0) = 0$ has the same bounds, with other constants and other powers of $S_*$, and
its pressure coefficient gains $\varepsilon^{1/2}$
([Proposition 7.2, p. 77](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=77),
with the bounds
[(7.14), p. 78](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=78)).
The proof is Duhamel's formula: the propagator from $w$ to $v$ is bounded by a constant times
$P(v) / P(w)$, because the errors $O(1 / S_*)$ integrate to $O(1)$ over an interval of length
$O(S_*)$, and the higher harmonics are damped more. So a source with the envelope has a response with the
envelope. The threshold on $q$ does not depend on the harmonic, the exponent or the stage, which
is what allows the operator to be used infinitely often.

*Without a source.* Starting the growing mode at $v = 0$ with the value $P(0)$ gives a real
solution $t^h_\sigma$, the *pulse*, for each of the two signs $\sigma$ of the label. Written as
$x \, (e_r - s_a K_a) + y \, N_a$ in a frame adapted to the wave vector, it satisfies
[(7.21), p. 80](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=80)

$$
c \, P(v) \le x(v) \le C \, P(v), \qquad \frac{y(v)}{x(v)} = c_0 \sqrt{1 + s(v)^2} + O(S_*^{-1})
$$

([Lemma 7.4, p. 80](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=80)), [§](lemmas.json#lemma-7-4).
The radial component $x$ never vanishes, and the direction of the pulse is known up to a small
error. Both facts are needed in order to compute its stress.

## The stress of two pulses

The average of $w_r \, w_{\mathrm{tan}}$ over the angle and over the torus, for the pulse of sign
$\sigma$ with its cutoffs, is a two-vector $H_\sigma$
([(7.27), p. 82](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=82)).
The two signs tilt in opposite senses, so $H_+$ and $H_-$ are linearly independent, and the
target $T_{0,*} = (Q / q)^{A + 1/2} \, T_0$ lies strictly inside the cone that they span. This is
what the last two inequalities of the admissible cone provide, once $u_*$ is chosen by the margin
([(7.1), p. 74](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=74)). So $y = H^{-1} T_{0,*}$ has positive components, and one may put
[(7.24), p. 82](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=82)

$$
a_\sigma = \sqrt{y_\sigma}, \qquad W_0 = \sqrt{\varepsilon} \sum_{\sigma = \pm} a_\sigma \, b_\sigma ,
\qquad \text{with} \qquad \mathcal{C}(W_0) = \varepsilon \, T_{0,*} ,
$$

where $b_\sigma$ is the pulse of sign $\sigma$ as a wave and $\mathcal{C}$ is the averaged product
([Proposition 7.5, p. 82](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=82)), [§](lemmas.json#proposition-7-5).
The two pulses sit in disjoint rectangles, so there is no cross term. The amplitudes inherit the
flat edge weight: $y_\sigma \ge c \sqrt{S_*} \, \zeta$, with derivatives bounded by $\zeta$ times powers
of $S_*$ and of $\delta^{-1}$
([(7.25), p. 82](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=82)),
so $a_\sigma$ is bounded by $\sqrt{\zeta}$ in the same sense and extends smoothly by zero at the edges. Multiplying by the slow cutoff $\eta_\beta$ of the box multiplies the
stress by $\eta_\beta^2$. In physical units, by Lemma 6.1 and $\sum_\beta \eta_\beta^2 = 1$,
[(7.30), p. 84](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=84)

$$
\sum_{\beta} Q^{-2A} \, \eta_\beta^2 \, \varepsilon \, T_{0,*} = q^{-A - 1/2} \, T_0 ,
$$

which is the leading stress of the base flow. The waves have the exponent $1/2$: they are smaller
than the base flow by $\sqrt{\varepsilon}$, and their stress by $\varepsilon$.

*Stress of either sign.* Later residuals have no sign. They are met by varying the amplitudes to
first order about the fixed positive ones
[(7.31), p. 84](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=84):

$$
\mathcal{L} \Sigma = \sqrt{\varepsilon} \sum_{\sigma = \pm} \delta a_\sigma \, b_\sigma, \qquad \delta a_\sigma = \frac{( H^{-1} \Sigma / \varepsilon )_\sigma}{2 a_\sigma} ,
$$

so that the cross term of $W_0$ and $\mathcal{L} \Sigma$ in the averaged product is exactly $\Sigma$.
For $\Sigma \in M_\alpha$ the wave $\mathcal{L} \Sigma$ is in $W_{\alpha - 1/2}$, and its own stress is in
$M_{2 \alpha - 1}$
([Proposition 7.6, p. 84](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=84)).
The division by $a_\sigma \sim \sqrt{\zeta}$ is harmless because $\Sigma$ carries the full weight $\zeta$.

## Exact incompressibility

The amplitudes are orthogonal to the phase gradient, which gives zero divergence only to leading
order. Each wave is therefore replaced by the curl of a vector potential whose leading term it
is. The extra velocity $r_m$ carries the factor $1 / (k m)$, which gains $\varepsilon^{1/2}$, and
loses the $\varepsilon^{-\kappa_s}$ of one radial derivative
([Lemma 7.7, p. 86](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=86)).
The stress of a corrected wave is then the requested one plus three remainders with better
exponents
([Corollary 7.8, p. 87](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=87)),
and the time cutoff near the ends of the pulse leaves terms that are flat by the Gaussian bound.

## In Lean

The pulse equation is treated as an ordinary differential equation with parameters, in the two
coordinates of the moving frame, and the estimates above are theorems about that equation with
the constants explicit. For instance the lower and upper constants of Lemma 7.4 are
$e^{-(D + 2C) L} / 2$ and $3 e^{(D + 2C) L} / 2$, where $C / S_*$ bounds the four entries of the error
matrix, $D / S_*$ the error of the damping and $L S_*$ the length of the interval. The stress
computation is exact: for a target in the strict cone of the matrix $H$, the averages of the two
waves of a label add up to $\varepsilon \, \eta^2 \, T$ times the square of the physical factor.

**Lean.** [`NavierStokes.PhaseEstimates.phaseNormal_estimates`](../../../NavierStokes/Waves/Phase/Estimates.lean#L690),
the phase gradient and its reference value (7.9);
[`NavierStokes.MovingFrameODE.modal_equations_iff`](../../../NavierStokes/Waves/Phase/MovingFrame.lean#L664)
and
[`NavierStokes.MovingFrameODE.modal_errors_le`](../../../NavierStokes/Waves/Phase/MovingFrame.lean#L689),
the diagonal form (7.10);
[`NavierStokes.GaussianEnvelope.reference_gaussian_bounds`](../../../NavierStokes/Profiles/Pulse/Envelope.lean#L252),
the Gaussian bounds (7.16);
[`NavierStokes.PrimaryODE.solution_hasDerivAt`](../../../NavierStokes/Waves/Primary/Dynamics/ODE.lean#L240),
the solution of the frame equation;
[`NavierStokes.PrimaryODE.FrameData.energy_bound`](../../../NavierStokes/Waves/Primary/Dynamics/ODE.lean#L390),
the energy inequality for every harmonic;
[`NavierStokes.ParticularWaveBounds.copySolve_jet_bound_from_modal`](../../../NavierStokes/Waves/Particular/Wave/Copy.lean#L307),
the bounds (7.14) of Proposition 7.2;
[`NavierStokes.SelectedParticularControl.scaled_selected_copy_energy`](../../../NavierStokes/Waves/Particular/Scaled/Control.lean#L752),
one bound for all harmonics (Corollary 7.3);
[`NavierStokes.PrimaryODE.primary_bounds`](../../../NavierStokes/Waves/Primary/Dynamics/ODE.lean#L431),
Lemma 7.4;
[`NavierStokes.TorusAverages.primary_covariance_average`](../../../NavierStokes/Torus/Averages.lean#L482)
and
[`NavierStokes.PartitionedCovariance.Pulse.wave_covariance`](../../../NavierStokes/Waves.lean#L353),
the stress (7.27) of one pulse;
[`NavierStokes.PrimaryTargetBounds.compact_model_data`](../../../NavierStokes/Waves/Primary/Bounds/TargetBounds.lean#L128),
the model matrix of the two pulses on a compact set of parameters;
[`NavierStokes.PrimaryTargetBounds.exists_constructed_bounds`](../../../NavierStokes/Waves/Primary/Bounds/TargetBounds.lean#L913),
the bounds of order zero for the constructed pulses and the leading target, with the lower bound
of (7.25) for the weights;
[`NavierStokes.CorrectionInitialization.SelectedPrimary.sourcePair_strictCone`](../../../NavierStokes/Iteration/Correction/Initialization/CommonWindow.lean#L975),
the target is strictly inside the cone of the two pulses;
[`NavierStokes.SmoothCovariance.reconstruct_amplitudes`](../../../NavierStokes/Analysis/Smooth/Covariance.lean#L128),
the squared amplitudes solve $H y = T$;
[`NavierStokes.PartitionedCovariance.PairData.diagonal_covariance`](../../../NavierStokes/Waves.lean#L793)
and
[`NavierStokes.PartitionedCovariance.PairData.diagonal_pair_reconstruct`](../../../NavierStokes/Waves.lean#L812),
the identity (7.26) with the slow cutoff;
[`NavierStokes.PartitionedCovariance.physical_mask_tail_sum_sq`](../../../NavierStokes/Waves.lean#L866),
the squared cutoffs add up to one;
[`NavierStokes.SignedCovariance.cross_reconstruct`](../../../NavierStokes/Waves/Signed/Mean/Covariance.lean#L78),
the cross term of the signed increment is the request;
[`NavierStokes.SignedCopyBounds.NativeCovariance.increment_jets`](../../../NavierStokes/Waves/Signed/CopyBounds.lean#L488),
the increments keep the weight $\sqrt{\zeta}$;
[`NavierStokes.LocalSignedRequest.normalizedRequest_class`](../../../NavierStokes/Waves/Signed/Request.lean#L624),
the class of the request of Proposition 7.6;
[`NavierStokes.CurlClassBounds.cylindricalCurl_vectorPotential`](../../../NavierStokes/Waves/Curl/ClassBounds.lean#L477)
and
[`NavierStokes.CurlClassBounds.divergence_curl_zero`](../../../NavierStokes/Waves/Curl/ClassBounds.lean#L359),
the curl of the potential and its zero divergence (Lemma 7.7);
[`NavierStokes.CurlClassBounds.harmonic_inverse_bandBound`](../../../NavierStokes/Waves/Curl/ClassBounds.lean#L212),
the gain of $1 / (k m)$;
[`NavierStokes.GaussianTailFlat.gaussian_beats_Q_power`](../../../NavierStokes/Waves/Gaussian/TailFlat.lean#L156),
Gaussian tails are smaller than every power of $Q$;
[`NavierStokes.LabelSumBounds.signedRemainder_exact`](../../../NavierStokes/Waves/Physical/LabelSums.lean#L532)
and
[`NavierStokes.LabelSumBounds.SignedFamily.remainder_sum_mem`](../../../NavierStokes/Waves/Physical/LabelSums.lean#L700),
the expansion and the remainders of Corollary 7.8.

**Code.** [`NavierStokes/Waves/`](../../../NavierStokes/Waves),
[`NavierStokes/Waves.lean`](../../../NavierStokes/Waves.lean), and for the data chosen in
Section 8 the first waves
[`NavierStokes/Actual/Primary/`](../../../NavierStokes/Actual/Primary),
the waves of the first solution operator
[`NavierStokes/Actual/Particular/`](../../../NavierStokes/Actual/Particular),
those of the second
[`NavierStokes/Actual/Signed/`](../../../NavierStokes/Actual/Signed),
and their smoothness and supports
[`NavierStokes/Actual/Waves/`](../../../NavierStokes/Actual/Waves).

**Paper.** [§7, pp. 73–88](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=73).
