# The mean corrections

## What it does and why it is needed

The operators of Section 6 act on terms that oscillate in the angle. What they leave is the
angular mean of the residual. It is not zero: products of waves have a mean, the stress of the
base is only matched to leading order, and the mean may still depend on the torus variable $Y$.
This step corrects the mean by changing the axisymmetric part of the flow and the pressure, with
support inside the annulus, so that the axis and the exterior are never touched. Compact support
is the difficulty. A radial equation has a compactly supported solution only if an integral of its
right side vanishes, and there are three such integrals that do not vanish by themselves.

## The mean equations

Write the field in a chart as
[(8.1), p. 88](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=88)

$$
u = ( b + \beta, \; V + v, \; G + \gamma ) + w, \qquad \langle w \rangle_\theta = 0, \qquad W_{ab} = \langle w_a w_b \rangle_\theta ,
$$

with the base $(b, V, G)$ in the order radial, angular, axial, its axisymmetric correction
$(\beta, v, \gamma)$, and the waves $w$. The angular mean of the residual is then a radial part
$D_r p_m - g_r$, where $p_m$ is the mean pressure correction, and two tangential parts $E_\theta$,
$E_z$, and all three are in divergence form
([Proposition 8.1, p. 89](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=89)).
For example

$$
E_\theta = \mathsf{t}_* v + (D_r + 2/R) ( b v + \beta V + \beta v + W_{r\theta} ) + D_z ( G v + V \gamma + \gamma v + W_{z\theta} ) - \varepsilon ( \Delta_0 - R^{-2} ) v - (D_r + 2/R) \Sigma_\theta ,
$$

where $\mathsf{t}_*$ is the rescaled time derivative and $\Sigma$ the rescaled stress of the base. The
wave stress $W_{r\theta}$ enters next to $\Sigma_\theta$ with the opposite sign, which is the cancellation
of Section 6. Two integrals of the correction are kept equal to zero throughout
[(8.2), p. 88](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=88):

$$
\int_0^\infty R^2 \langle v \rangle_Y \, dR = 0, \qquad \int_0^\infty R \, \langle \gamma \rangle_Y \, dR = 0 ,
$$

the angular momentum and the axial flux of the correction, averaged over the torus.

## Two inverses

*In the radius.* For $e \in \{0, 1, 2\}$ the equation $(D_r + e / R) \varphi = f$ is solved by
integrating $R^e f$ from the axis, following on the torus the path of the radial phase, and
subtracting a fixed cutoff times the full integral, so that the result has compact support
[(8.4), p. 90](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=90).
This operator $T_e$ maps $M_\alpha$ to itself and satisfies $D_e T_e f = f - A_e f$ with a remainder
$A_e f$ where the cutoff varies. If $\int R^e \langle f \rangle_Y \, dR = 0$, the remainder has zero
average over the torus and is flat: it gains $\varepsilon^{p \kappa_s}$ for every $p$
([Lemma 8.2, p. 90](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=90)).
The reason is the irrational direction $v_r$: along the path the dependence on $Y$ oscillates fast,
and one may integrate by parts as often as one likes, using the small-divisor bound of Section 5.

*In the fast time.* The part of the mean with zero average over the torus is removed by inverting
the fast time derivative $N = v_t \cdot \partial_Y$. For smooth $F$ of zero average, $N \varphi = F$ has
a unique smooth solution of zero average, given by the Fourier series with the divisors
$2 \pi i \, v_t \cdot k$, and it costs four derivatives in $Y$
([Lemma 8.6, p. 95](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=95)).
Since the fast time factor is $c_i \asymp S_*^{-1}$, this inverse costs a power of $S_*$ and no power of
$\varepsilon$.

## Pressure, and a divergence-free axial increment

The radial part of the mean is removed by the pressure. Its source $g_r$ has a radial integral
$\mathcal{P} = \int \langle g_r \rangle_Y \, dR$, the first obstruction. Fix a bump $\rho$ of integral one in
the *mean patch*, the second reserved interval of the annulus, and put
[(8.12), p. 93](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=93)

$$
p_m = T_0 ( g_r - \rho \, \mathcal{P} ) .
$$

Then $D_r p_m - g_r$ is $- \rho \, \mathcal{P}$ up to a flat remainder. An axial increment $\gamma_d$ of
the mean velocity is realized as the curl of an azimuthal vector potential built with $T_1$, so
the increment is exactly divergence free, at the price of a small radial component
([Proposition 8.3, p. 92](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=92)).

## The three defects

Integrating $E_\theta$ against $R^2$ and $E_z$ against $R$ removes the radial divergences, and the
radial viscous terms integrate to zero. The two moments (8.2) remove the time derivative and the
axial viscous term. What survives is an axial derivative
[(8.16), p. 94](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=94):

$$
\int R^2 \langle E_\theta \rangle_Y \, dR = \varepsilon \, \partial_Z \mathcal{J}_\theta, \qquad
\int R \, \langle E_z \rangle_Y \, dR = \varepsilon \, \partial_Z ( \mathcal{J}_z + c_\rho \mathcal{P} ) ,
$$

with the two *flux defects*
[(8.15), p. 94](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=94)

$$
\mathcal{J}_\theta = \int R^2 \langle G v + V \gamma + \gamma v + W_{z\theta} \rangle_Y \, dR, \qquad
\mathcal{J}_z = \int R \, \langle 2 G \gamma + \gamma^2 + W_{zz} \rangle_Y \, dR - \tfrac12 \int R^2 \langle g_r \rangle_Y \, dR
$$

([Proposition 8.4, p. 94](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=94)).
So if the three numbers $\mathcal{P}, \mathcal{J}_\theta, \mathcal{J}_z$ vanish at every $(Z, T)$, the averaged
tangential residuals have zero weighted integrals, and $- T_2 \langle E_\theta \rangle_Y$ and
$- T_1 \langle E_z \rangle_Y$ are compactly supported stresses whose radial divergences cancel them.
These stresses are the requests $\Sigma$ handed to the operator $\mathcal{L}$ of Section 6
([Corollary 8.5, p. 95](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=95)).

## The five equations

It remains to make the three defects vanish. This is done by a change $(\Delta v, \gamma_d)$ of the
mean velocity supported in the mean patch. It must not disturb the two moments, and it must change
the three defects by prescribed amounts. To first order in the change that is five linear
equations
[(8.25), p. 97](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=97):

$$
\begin{gathered}
\int R^2 \Delta v \, dR = 0, \qquad \int R \, \gamma_d \, dR = 0, \qquad
\int \frac{2 V}{R} \, \Delta v \, dR = - \mathcal{P}, \\
\int R^2 ( G \, \Delta v + V \gamma_d ) \, dR = - \mathcal{J}_\theta, \qquad
\int ( 2 R G \gamma_d - R V \Delta v ) \, dR = - \mathcal{J}_z .
\end{gathered}
$$

On the mean patch the base flow is the exact power law $V = a \, x^{-1 - 2 \lambda}$, $G = 0$, with
$\lambda > 0$ and $a \ne 0$
([(8.24), p. 97](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=97)).
That is why the patch was reserved in the profile. The five equations become moments against
powers of the radius: $\Delta v$ against $R^2$, $R^{-2 - 2\lambda}$ and $R^{-2\lambda}$, and
$\gamma_d$ against $R$ and $R^{1 - 2\lambda}$. The powers are distinct because $\lambda > 0$, so three
fixed bumps for $\Delta v$ and two for $\gamma_d$ solve the system for every right side, linearly
([Lemma 8.7, p. 97](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=97)),
[§](lemmas.json#lemma-8-7).

The defects are not linear in the mean velocity, so after the update they are not zero. They are
equal to explicit remainders, quadratic in the corrections or carrying the small radial velocity
[(8.27), p. 99](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=99),
and if the old defects were in $S_\alpha$ with $\alpha \ge 0.9$ the new ones are in
$S_{\alpha + 0.9 - 2 \kappa_s}$
([Lemma 8.8, p. 98](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=98)).
Each application gains almost a full power of $\varepsilon$. The cycle of Section 8 repeats it.

## In Lean

Lemma 8.7 is proved on a normalized patch $(a, b)$ for the background $C R^{-1 - 2\lambda}$ with
explicit increments, and then transported to physical units by scaling. The identities (8.16) are
proved for the *state* of the correction, a record that holds the mean velocity, the waves and the
pressure of one stage, and the pressure is reconstructed in a gauge that moves with the scale $q$.

**Lean.** [`NavierStokes.LiftedMeanResidual.MeanHypotheses.avg_nonlinearField`](../../../NavierStokes/Mean/Local/LiftedResidual.lean#L1146),
the mean of the nonlinear terms in divergence form (Proposition 8.1);
[`NavierStokes.TransportPrimitive.transport_compactIntegral`](../../../NavierStokes/Profiles/Radial/Primitives/Transport.lean#L332),
the identity (8.7) for the compact primitive;
[`NavierStokes.GaugeAliasDecay.meanClass_compactAlias_superflat`](../../../NavierStokes/Mean/Gauge/Bounds/AliasDecay.lean#L470),
the cutoff remainder is flat (8.8);
[`NavierStokes.PressureStream.meanPressure_bar_hasDerivAt`](../../../NavierStokes/Mean/Pressure/Stream.lean#L653),
the averaged pressure equation (8.13);
[`NavierStokes.PressureStream.stream_divergence_zero`](../../../NavierStokes/Mean/Pressure/Stream.lean#L366)
and
[`NavierStokes.PressureStream.streamGamma_bar_eq_desired`](../../../NavierStokes/Mean/Pressure/Stream.lean#L755),
the increment of the potential is divergence free and has the prescribed axial average (8.14);
[`NavierStokes.StateMomentBalances.integrated_angular_along`](../../../NavierStokes/Mean/Moments/StateMomentBalances.lean#L555)
and
[`NavierStokes.StateMomentBalances.integrated_axial_along`](../../../NavierStokes/Mean/Moments/StateMomentBalances.lean#L591),
the two tangential equations integrated against $R^2$ and $R$;
[`NavierStokes.GaugeMomentBalances.state_angular_moment`](../../../NavierStokes/Mean/Gauge/Balance/MomentBalances.lean#L573)
and
[`NavierStokes.GaugeMomentBalances.reconstructed_state_axial_moment`](../../../NavierStokes/Mean/Gauge/Balance/MomentBalances.lean#L594),
the identities (8.16);
[`NavierStokes.LocalSignedRequest.requestedStress`](../../../NavierStokes/Waves/Signed/Request.lean#L609),
the stresses of Corollary 8.5;
[`NavierStokes.TemporalMeanUpdate.temporalInverse_solves`](../../../NavierStokes/Mean/Updates/TemporalMeanUpdate.lean#L495),
the inverse of the fast time derivative (Lemma 8.6);
[`NavierStokes.TemporalMeanUpdate.desiredIncrement_zeroMean`](../../../NavierStokes/Mean/Updates/TemporalMeanUpdate.lean#L552),
its increments have zero average;
[`NavierStokes.FiveRowRank.five_rows`](../../../NavierStokes/Mean.lean#L371),
Lemma 8.7 on the normalized patch;
[`NavierStokes.MeanRankUpdate.physical_five_rows`](../../../NavierStokes/Mean/Updates/RankScaling.lean#L149),
the five equations in physical units;
[`NavierStokes.MeanRankUpdate.meanClass_chartAngular_chartAxial`](../../../NavierStokes/Mean/Updates/RankUpdate.lean#L326),
targets in $S_\alpha$ give increments in $M_\alpha$;
[`NavierStokes.LocalRankDefect.defects_after_solved_rows_on`](../../../NavierStokes/Mean/Local/RankDefect.lean#L352)
and
[`NavierStokes.LocalRankDefect.RankGeometry.debt_eq_remainders`](../../../NavierStokes/Mean/Local/RankDefect.lean#L831),
the new defects are the remainders (8.27) (Lemma 8.8);
[`NavierStokes.MeanChartCompatibility.stateDebt_eq_sourceDebt`](../../../NavierStokes/Mean/Stage/ChartCompatibility.lean#L598),
the defects of a state in terms of its sources.

**Code.** [`NavierStokes/Mean/`](../../../NavierStokes/Mean),
[`NavierStokes/Mean.lean`](../../../NavierStokes/Mean.lean), and
[`NavierStokes/Actual/Mean/`](../../../NavierStokes/Actual/Mean), the mean fields for the data
chosen in Section 8.

**Paper.** [§8, pp. 88–100](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=88).
