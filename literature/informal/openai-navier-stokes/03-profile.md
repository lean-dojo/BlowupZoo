# The leading profile

## What it does and why it is needed

Everything later is built on one choice: the profiles $E(X, \eta)$, $U(X, \eta)$, $\Pi(X, \eta)$ of the
leading vortex. They must do several things at once. The field must be smooth at the axis. It
must solve the leading equations near the axis and be an exact heat flow far away. The stress it
leaves in between must be something that waves can produce. And the edges of the annulus must be
gentle enough that the waves can be switched on and off smoothly. Theorem 4.6 says that such
profiles exist
([Theorem 4.6, pp. 32–34](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=32)).
This is the longest step of the paper. The profiles are assembled from several pieces, with a
chain of parameters chosen in order, and the proof takes the rest of its Section 4 and the three
appendices.

## The stress of a profile

In the similarity variables the leading tangential residual, with radial viscosity kept and
axial viscosity left for later, is exactly a radial divergence. Its stress is $q^{-A - 1/2} \, T_0$
with
[(4.11), p. 27](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=27)

$$
T_0 = F \, ( p_s - s ), \qquad s = (a, -b_s) , \qquad
a = - \frac{2 X F_X}{F} = 1 - 2 X \, \partial_X \log E, \qquad b_s = \frac{2 X \, U_X}{E} ,
$$

where $F = E / \sqrt{2X} > 0$. The vector $s$ is the radial shear of the leading field in its own
units: to leading order
$( \partial_r u_\theta - u_\theta / r, \ \partial_r u_z ) = - q^{-A - 1/2} F s$ with $A = 1/2 + h$, so
$a$ is the shear of the swirl and $b_s$ that of the axial velocity. The vector
$p_s = (p_{s,1}, p_{s,2})$ is the contribution of time derivative, transport and pressure,
integrated in the radius from the axis. So $-F s$ is what radial viscosity contributes and
$F p_s$ what the inviscid terms contribute. The stress vanishes where the two balance, and that is
the system of equations which the inner profile solves
([(4.13), p. 27](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=27)).

The vector $p_s$ at a radius depends on the profile at all smaller radii, but only through five
cumulative integrals
[(4.15), p. 28](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=28),
with the angular momentum $H = \sqrt{2X} E$:

$$
M = \int_0^X U, \qquad I = \int_0^X H, \qquad J = \int_0^X U H, \qquad
S = \int_0^X \big( U^2 - \tfrac12 E^2 \big), \qquad C_p = \int_0^X \frac{E^2}{2x} \, dx ,
$$

the last being the pressure increment from the axis, $\Pi = \Pi(0, \eta) + C_p$. This is the fact that makes a construction in pieces possible: two
profiles that agree beyond some radius, and have the same five integrals and the same axis
pressure there, have the same stress beyond it
([Lemma 4.4, p. 28](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=28)).

## The cone

The waves of Section 6 carry momentum flux in two directions, with positive weights. In terms of
the profile, with $t_s = -b_s / a$, $v_s = a (1 + t_s^2)$, $P_c = p_{s,1} + t_s p_{s,2}$ and
$J_c = p_{s,2} - t_s p_{s,1}$, the stress can be produced exactly when
[(4.22), p. 31](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=31)

$$
v_s > 2, \qquad P_c > v_s, \qquad (v_s - 2) \, J_c^2 < 2 \, (P_c - v_s)^2 .
$$

This is the *admissible stress cone*. The last two inequalities say that the stress, resolved
along the shear and across it, lies in a cone around the shear direction: by (4.23) of the paper
$T_0$ has the component $F (P_c - v_s)$ along $(1, t_s)$ and $F J_c$ across it. The first inequality
is required by the viscous waves. The conditions are homogeneous in $T_0$, so the stress can tend
to zero at the edges of the annulus while its direction stays strictly inside the cone, and this
is how the edges are made.

## The statement

Theorem 4.6 fixes $h \in (0, 1/100)$, $\lambda > 0$, $0 < X_a < X_b$ and profiles on $X \ge 0$,
$-1 \le \eta \le 1$ with these properties.

1. The field is smooth across the axis, and analytic in $\eta$ near the axis.
2. The stress $T_0$ is zero for $X \le X_a$ and for $X \ge X_b$ and nonzero in between, and for
   $X \le X_a$ the profiles solve the leading equations.
3. On the closed annulus $[X_a, X_b] \times [-1, 1]$ the functions $F$, $a$ and $v_s - 2$ have
   positive lower bounds. The direction $n = T_0 / |T_0|$ extends smoothly to the two edges, and
   there is a margin $\kappa \in (0, 2)$ with
   [(4.26), p. 33](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=33)
   $$
   n_\theta + t_s n_z \ge \kappa, \qquad (v_s - 2)(n_z - t_s n_\theta)^2 \le (2 - \kappa)(n_\theta + t_s n_z)^2
   $$
   on the closed annulus. This is the cone (4.22) for the direction of the stress, with a margin
   that is uniform up to the edges, where the stress itself vanishes. At the inner edge the
   direction is that of the shear, $n(X_a, \eta)$ parallel to $(a, -b_s)$, and at the outer edge
   $n = (1, 0)$ and $b_s = 0$.
4. There is a weight $\zeta(X)$, positive inside the annulus and flat at its edges. With the
   *edge distance*
   $$
   \delta = \min \{ 1, \ \log (X / X_a), \ \log (X_b / X) \} ,
   $$
   there are $c > 0$ and, for every mixed derivative $\partial^\alpha$ in $X$ and $\eta$, constants
   $C_\alpha$ and $m_\alpha$ with $|T_0| \ge c \, \zeta$ and
   $|\partial^\alpha T_0| \le C_\alpha \, \zeta \, \delta^{-m_\alpha}$ inside the annulus
   ([(4.27), p. 33](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=33)).
   The weight $\zeta$ and the edge distance $\delta$ come back in Sections 4 to 6: the later bounds
   in the annulus carry the weight $\zeta$ for mean quantities and stresses, and $\sqrt{\zeta}$ for
   wave amplitudes, times a power of $\delta^{-1}$.
5. The three moments $M$, $J$, $S$ have the limit zero as $X \to \infty$, and
   $\int_0^\infty ( H - H_{\mathrm{pow}} ) \, dX = 0$ for the exterior power
   $H_{\mathrm{pow}} = \sqrt{2X} \, c_\infty X^{-1/2 - h}$
   ([(4.28), p. 33](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=33)).
   For $X \ge X_b$ the axial and radial velocities vanish and the swirl is an exact solution of
   the radial heat equation, decaying like $X^{-1/2 - h}$
   ([(4.29), p. 33](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=33));
   the axial and radial velocities vanish already from a radius $X_v < X_b$ on.
6. Two intervals of the annulus are reserved, where the profile is an explicit power law, for
   the corrections of Sections 4 and 7.

## The idea of the construction

*From outside.* Start with a swirl that is a pure power $c_\infty X^{-1/2 - h}$ far out, and build
inwards a profile with an axial pulse whose total moments at infinity vanish; those moment
identities are what make the stress vanish beyond $X_b$ and not merely decay. Replacing the power
tail by the exact heat solution changes three moments, the pressure integral among them, and
three small bumps restore them.
This fixes the pressure on the axis, which the inner solution needs as a datum. Near the outer
edge the stress factors as a flat function times a direction, and the direction is checked to lie
in the cone.

*From inside.* With that axis pressure, solve the leading equations near the axis by a fixed
point in a space of coefficients analytic in $\eta$; the solution is regular at the axis and has
zero stress. Continue it outwards past $X_a$, where the stress is switched on in a controlled
direction. Then join it to the outer profile over a transition interval, and correct the five
cumulative integrals so that they agree with those of the outer profile at the joining radius.
The correction is a finite problem: five bumps, two for $U$ and three for $E$, whose moment
matrix is invertible, and a quadratic remainder, which is small. It is solved by a fixed point. By the fact about the five integrals, the stress beyond the joining radius is then
the one of the outer profile.

*The middle.* After the join the inner and outer ends of the annulus are in the admissible cone,
but in the middle only a relaxed form holds, without $v_s > 2$. The remedy is an oscillation of
the shear. At each point the shear $(a, -b_s)$ is written as the mean of a closed loop of shears
that all lie in the admissible cone for the same $p_s$
([Lemma 4.11, p. 38](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=38)).
The profile is then modulated radially with the phase $N \log X$ for a large integer $N$, so that
the shear runs around the loop. A modulation of amplitude $1/N$ in the profile changes the radial
derivative, the shear, by an amount of order one, and changes $p_s$ and the five integrals only by
$O(1/N)$. A last finite correction restores the five integrals exactly.

## In Lean

Theorem 4.6 is the statement that a record `ProfileData` exists. The record holds three profiles:
the outer profile; the *joined* profile, with a certificate of its cone conditions; and the *final*
profile, which is the joined one after the modulation along the loop. Its last field says that the
final profile lies in the admissible cone (4.22) at every point of the open annulus. Later sections
use one record, fixed by choice. The Lean parameters are smaller than the paper's: $h$ and the
axis bias are at most $1/1000$. The loop is built from the Poisson kernel, where the paper uses
an exponential weight whose variance is solved for; [§](14-differences.md) has the details.

No theorem states the six properties together, and not all of them are Lean theorems about the
final profile. [§](lemmas.json#theorem-4-6) goes through them clause by clause. In summary there
are three kinds of statement.

- *Theorems about the final profile.* Of property 1: $F$, $U$ and $\Pi$ are smooth on an open set
  that contains the closed half-strip $X \ge 0$, $|\eta| \le 1$; this is part of what a profile
  is in Lean. Property 2: the stress vanishes for $X \le X_a$ and for
  $X \ge X_b$, and it does not vanish in between. Property 4: the weighted bounds (4.27). Of
  property 3: $a > 0$ and $v_s > 2$ at every point of the closed annulus and $F > 0$ for $X > 0$;
  the cone (4.22), with strict inequalities, at every point of the open annulus; and on a collar at
  each edge a factorization of the stress as a positive flat function of the distance to the edge
  times a smooth factor that does not vanish at the edge, with positive margins $\varepsilon$ for
  $v_s - 2$, for $1 + t_s t$ and for $2 (1 + t_s t)^2 - (v_s - 2)(t - t_s)^2$, where
  $t = T_{0, z} / T_{0, \theta}$ is the tilt of the stress.
- *Theorems about a step of the construction.* Of property 1, the analyticity in $\eta$ near the
  axis and the positivity of $F$ on the axis are stated for the inner profile, and the smoothness
  of the velocity across the axis in Cartesian coordinates is stated for the base flow of
  Section 4, whose order zero is this profile. The four moment identities, the vanishing of $U$
  beyond $X_v$ and the formula (4.25) for the pressure are stated for the joined profile. The heat
  formula of property 5 and the power law of property 6 are stated for the outer profile. The two
  edge directions of property 3 are stated for the model stresses of the two collars.
- *Deductions on paper.* The passage from those steps to the final profile, and the single margin
  $\kappa$ of (4.26) on the closed annulus. No public Lean theorem states these for the final
  profile in the form of Theorem 4.6. Lemmas that are private to their files state parts of the
  passage, for instance the power law of the final profile on the interval reserved for Section 7,
  and Lean proves a uniform margin of its own, in the form that the waves use.

The two deductions are short, and we give them, with one exception: the two edge directions. The
final stress is the model stress on each collar by lemmas private to their file, and the theorems
about the final profile keep the margins of the collars and not the two directions.

*From the steps to the final profile.* Let $(X_0, X_1)$ be the interval on which the
modulation and its correction act. It lies inside the annulus, after $X_a$ and before the reserved
intervals. Three Lean statements connect the final profile to the joined one: outside
$(X_0, X_1)$ they have the same $F$ and $U$ (`fields_outside`); they have the same pressure on the
axis (`pressure0`); and for $X \ge X_1$ they have the same four integrals $M, I, J, S$ and the
same pressure, which is the fifth integral $C_p$ plus the pressure on the axis (`restored`). Two
more connect the joined profile to the other two. Up to a radius $X_a e^{w}$, for a width
$w > 0$, the joined profile has the fields of the inner profile (`seed_agreement`,
`seed_activation`). Beyond the radius where the two were joined, which is smaller than $X_1$, it
has the fields and the pressure of the outer profile with its heat exterior (`heat_agreement`).

The assertions about the axis follow at once. On $0 \le X \le \min(X_0, X_a e^{w})$, a strip
that reaches past $X_a$, the final profile has the fields and the pressure of the inner profile,
hence its analyticity in $\eta$ and the positivity of $F$ on the axis. So do the assertions about
the exterior. For $X \ge X_1$ the final profile has the fields of the joined profile, and these
are the fields of the outer one; hence the power law on the reserved intervals, the vanishing of
$U$ beyond $X_v$ and the heat formula beyond $X_b$. And $V_0$, which incompressibility determines
from $U$ and from $M = \int_0^X U$, vanishes where they do. The moments follow by splitting at
$X_1$. For instance

$$
\int_0^\infty U \, dX = M(X_1, \eta) + \int_{X_1}^\infty U \, dX ,
$$

where the first term is one of the five integrals at $X_1$ and the second has the same integrand
for both profiles. So the moment of the final profile is that of the joined one, which is zero.
The other three identities of (4.28) are proved in the same way from $I$, $J$ and $S$. For the
pressure, the formula (4.25) holds for the final profile on $X \ge X_1$, where its pressure and
its swirl are those of the joined profile, and it extends to $X < X_1$ because
$\Pi_X = E^2 / (2X)$.

*One margin on the closed annulus.* Let $n = T_0 / |T_0|$ and put

$$
g_1 = n_\theta + t_s n_z, \qquad g_2 = 2 g_1^2 - (v_s - 2)(n_z - t_s n_\theta)^2 .
$$

The inequalities (4.26) with the margin $\kappa$ say that $g_1 \ge \kappa$ and
$g_2 \ge \kappa \, g_1^2$. By (4.23), the cone (4.22) at a point says that $g_1 > 0$ and
$g_2 > 0$ there. So Lean gives the two strict inequalities at every point of the open annulus,
and (4.26) asks for them with one margin, up to the edges. Take collars $0 < \log(X / X_a) \le \varepsilon_a$ and
$0 < \log(X_b / X) \le \varepsilon_b$ on which the Lean margins hold. On a collar the stress is a
positive multiple of the smooth factor, so $n$ is the direction of the factor and extends
smoothly to the edge. The angular component of the factor is positive at the edge. So, after
shrinking the collar, $n_\theta \ge c > 0$ on the closed collar, by continuity and compactness, and since
$g_1 = n_\theta (1 + t_s t)$ and $g_2 = n_\theta^2 \, ( 2 (1 + t_s t)^2 - (v_s - 2)(t - t_s)^2 )$,
the Lean margins give $g_1 \ge c \, \varepsilon$ and $g_2 \ge c^2 \varepsilon$ on the collar, first
inside the annulus and then at the edge too, because $n$, $t_s$ and $v_s$ are continuous on the
closed collar, where $a > 0$. What is left is the rectangle $[X_a e^{\varepsilon_a}, X_b e^{-\varepsilon_b}] \times [-1, 1]$. It is compact and
lies in the open annulus, where $T_0 \ne 0$ and $a > 0$. So $n$, $t_s$ and $v_s$ are continuous on
it, $g_1$ and $g_2$ are continuous and positive, and each has a positive minimum. Finally
$g_1^2 \le 1 + t_s^2$, which is bounded on the closed annulus because $a$ has a positive lower
bound there. The least of the three lower bounds of $g_1$, and the least of the three lower bounds
of $g_2$ divided by the bound of $g_1^2$, give one margin for the whole closed annulus; and since
(4.26) with one margin implies it with every smaller one, the margin may be taken in $(0, 2)$.

What Lean lacks, then, is the form (4.26), not uniformity. The waves of Section 6 take a
continuous unit direction on the closed annulus that satisfies the cone condition at each point
([`exists_reference_direction`](../../../NavierStokes/Base/Construction/AlignedSpectralCone.lean#L555)),
and a compactness argument of the same kind gives one margin and one bound of the slope for the
cone (7.1) of Section 6
([`compact_mixed_target_margin`](../../../NavierStokes/Waves/Primary/Assembly/Representatives.lean#L582),
used in
[`modulated_representative_bounds`](../../../NavierStokes/Base/Construction/AlignedSpectralCone.lean#L593)).

**Lean.** [`NavierStokes.AnnularSlowBase.nonempty_profileData`](../../../NavierStokes/Profiles.lean#L264),
Theorem 4.6;
[`NavierStokes.SimilarityCoordinates.exists_positive_solution`](../../../NavierStokes/Profiles/Similarity/Coordinates.lean#L74),
the scale $q$ of (3.2);
[`NavierStokes.LeadingStress.radialDivergence_pullback`](../../../NavierStokes/Profiles/Residual/Leading/Stress.lean#L189),
the radial divergence in similarity variables, for Proposition 4.2;
[`NavierStokes.ProfileHistories.Profiles.angularLag_integrated`](../../../NavierStokes/Profiles/Histories/Basic.lean#L637),
the formula (4.16) for the angular part of $p_s$;
[`NavierStokes.ActivationStocks.profiles_stocks_congr`](../../../NavierStokes/Profiles/Activation/Stocks.lean#L722),
equal fields and integrals give equal $p_s$ (Lemma 4.4);
[`NavierStokes.ConeAlgebra.true_cone_iff`](../../../NavierStokes/Profiles/Cone/Algebra.lean#L65),
the test (4.22) of Lemma 4.5;
[`NavierStokes.FiveProfileMoments.exists_normalized_repair`](../../../NavierStokes/Profiles/Moments/ProfileMoments.lean#L223),
the five-moment correction;
[`NavierStokes.PreparedOutgoing.exists_prepared`](../../../NavierStokes/Profiles/Outgoing/PreparedOutgoing.lean#L46),
the outer profile;
[`NavierStokes.RadialHeatProfile.forward_radial_heat_equation`](../../../NavierStokes/Profiles/Radial/HeatProfile.lean#L530),
the heat exterior;
[`NavierStokes.TerminalCone.profile_cone_margin`](../../../NavierStokes/Profiles/Terminal/Cone.lean#L381),
the cone margin up to $X_b$;
[`NavierStokes.AxisContraction.exists_controlled_profiles`](../../../NavierStokes/Profiles/Axis/Natural/Bounds/Contraction.lean#L623),
the analytic solution near the axis;
[`NavierStokes.NaturalEntrance.exists_entranceProfile`](../../../NavierStokes/Profiles/Natural/Entrance.lean#L1109),
its bounds at the inner edge (Proposition B.3);
[`NavierStokes.ActivationContinuation.exists_continuation`](../../../NavierStokes/Profiles/Activation/Continuation.lean#L955),
the continuation with nonzero stress;
[`NavierStokes.MatchingDebtBounds.exists_ordered_matching_continuation`](../../../NavierStokes/Profiles/Matching/DebtBounds.lean#L767),
the matching of the five integrals;
[`NavierStokes.NominalConeAssembly.exists_nominal_cone`](../../../NavierStokes/Profiles/Cone/NominalAssembly.lean#L1401),
the joined profile with its cone certificate;
[`NavierStokes.TrueConeLoop.exists_family_choices`](../../../NavierStokes/Profiles/Cone/TrueLoop.lean#L446)
and
[`NavierStokes.TrueConeLoop.family_pointwise_properties`](../../../NavierStokes/Profiles/Cone/TrueLoop.lean#L609),
the loop of Lemma 4.11;
[`NavierStokes.ModulatedCone.Repaired.exists_with_moment_repair`](../../../NavierStokes/Profiles/Modulated/Cone.lean#L1119),
the modulation with the cone and the five integrals restored;
[`NavierStokes.LeadingStressWeights.stress_zero_before`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L1044),
[`NavierStokes.LeadingStressWeights.stress_zero_after`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L498)
and
[`NavierStokes.LeadingStressWeights.stress_ne_zero`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L530),
property 2;
[`NavierStokes.LeadingStressWeights.closed_shear_positive`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L817),
[`NavierStokes.LeadingStressWeights.inner_direction_positive`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L918)
and
[`NavierStokes.LeadingStressWeights.outer_direction_positive`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L939),
the parts of property 3 that are stated for the final profile: the positivity on the closed
annulus and the margins on the two collars;
[`NavierStokes.ModulatedProfileAssembly.Witness.fields_outside`](../../../NavierStokes/Profiles/Modulated/ProfileAssembly.lean#L694),
the final profile has the fields of the joined one outside the modulated interval;
[`NavierStokes.NominalProfile.Witness.five_moments`](../../../NavierStokes/Profiles/Assembly/Nominal.lean#L803)
and
[`NavierStokes.NominalProfile.Witness.pressure_canonical`](../../../NavierStokes/Profiles/Assembly/Nominal.lean#L812),
the moments (4.28) and the pressure (4.25) of the joined profile;
[`NavierStokes.NominalProfile.Witness.heat_agreement`](../../../NavierStokes/Profiles/Assembly/Nominal.lean#L836),
the joined profile is the outer one beyond the joining radius;
[`NavierStokes.NominalProfile.Witness.seed_agreement`](../../../NavierStokes/Profiles/Assembly/Nominal.lean#L828)
and
[`NavierStokes.NominalProfile.Controls.seed_activation`](../../../NavierStokes/Profiles/Assembly/NominalSplice.lean#L689),
the joined profile is the inner one up to a radius beyond $X_a$;
[`NavierStokes.LeadingStressWeights.weighted_bounds`](../../../NavierStokes/Profiles/Residual/Leading/StressWeights.lean#L588),
property 4.

**Code.** [`NavierStokes/Profiles/`](../../../NavierStokes/Profiles),
[`NavierStokes/Profiles.lean`](../../../NavierStokes/Profiles.lean).

**Paper.** [§4, pp. 24–45](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=24);
[Appendix A, pp. 126–144](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=126),
[Appendix B, pp. 144–157](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=144)
and
[Appendix C, pp. 157–165](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=157).
