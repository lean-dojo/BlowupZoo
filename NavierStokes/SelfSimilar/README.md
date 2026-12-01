# Self-similar forms of the forced blowup

Is the forced blowup of level 7 self-similar near its singular point $(t,x)=(1,0)$, and in which sense? For the Navier–Stokes equations the natural candidate is a form

$$
u(t,x)=(1-t)^{-\alpha}\thinspace U\big((1-t)^{-\beta}x\big),
$$

and the scaling of the equations gives Leray's exponents $\alpha=\beta=1/2$. In this folder we answer the question for the flow of the construction behind `NavierStokesR3.breakdown`. The answer has two halves, both about the named velocities of the construction: there is no exact power-law form, and there is a zoom limit of the velocity away from the annulus where the waves live.

The modules import the modules of `NavierStokes`, `NavierStokesRobustness`, `NavierStokesQuantitative` and `NavierStokesLeiRen` and change none of them. None of the theorems is a stability statement, the proof of `NavierStokesR3.breakdown` does not use this folder, and no statement claims new mathematics: each one is a known scaling or argument, formalized, or elementary once the definitions and the exact laws of the library are in place.

The answer is a mixed one, and the reason for it is visible in a single matrix. At the singular point the flow strains at the rate that the scaling of the Navier–Stokes equations gives, but it rotates faster, so no single power law fits it. Pieces of the flow are exactly self-similar all the same, with two different length exponents.

The question here is `zoom`, Hou's fifth, and the folder answers it. Its headline theorems carry the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean), for which the modules import [`Questions.NavierStokes`](../../Questions/NavierStokes.lean), and one statement of `Residual.lean` on the residual of an exactly self-similar pair, `residual_eq_zero_iff`, also carries `unforced`. In the tags the scope word `family` covers both the statements that this file calls family and those that it calls construction, and the tag `construction` is used for `breakdown_not_selfSimilar`, whose schedule is an existential witness.

## What we prove

$h$ is the exponent of the profile ($0<h\leq1/1000$), $j>0$ its axis amplitude, $q$ the similarity scale, $X=r^2/(2q)$ the radial similarity variable, $[X_a,X_b]$ the active annulus, $K=e^{1/5}X_b$ (`AnalyticCore.swirlThreshold`) and $\tau=1-t$. "Construction" means the named velocity `NavierStokesR3.scheduleVelocity ν a`, for every strictly increasing schedule $a$ of cutoff scales with $a_0>0$ and every viscosity $\nu>0$ (at viscosity one, `NavierStokes.StageWindow.velocity B N0 hN a`). `breakdown_not_selfSimilar` selects, for every lower bound and gap function, one such schedule whose named fields have the properties of Theorem 1.1 at every $\nu>0$; for the other schedules these properties are not established here.

"Family" means every base flow of Section 5 of the paper, or every flow with `NavierStokesR3.CoreIsBase ν`, $\nu>0$, which equals the rescaled base flow of the selected construction on balls $\lVert x\rVert<c\sqrt{1-t}$ at late times.

- **The gradient at the singular point.** For every flow with `CoreIsBase ν`, and so for the named velocity, the velocity gradient at the origin is, for $t$ close to $1$,

  $$
  D_xu(t,0)=\tau^{-1}\thinspace\mathrm{diag}(-2,-2,4)+\omega_0\thinspace\tau^{-(1+h)}R,\qquad\omega_0>0,
  $$

  where $R$ is the rotation of the horizontal plane by a right angle ([`gradient_of_coreIsBase`](OriginGradient.lean), `scheduleVelocity_gradient`).
- **No exact power-law form.** On no cylinder $T<t<1$, $\lVert x\rVert<\rho$ does the velocity have a form $u(t,x)=\lambda(t)\bullet U(\sigma(t)x)$ with a scalar amplitude $\lambda(t)$ and invertible linear rescalings $\sigma(t)$ that keep the line of $e_x$ (`scheduleVelocity_not_modulatedOn`). In particular it has no power law in time, Leray's form included (`scheduleVelocity_not_selfSimilarOn`). A separate argument, with the same two entries of the gradient, shows that it is not discretely self-similar either (`scheduleVelocity_not_discreteOn`). The obstruction is already in the base flow (`coreIsBase_scaledBase`). Not excluded are rescalings that mix $e_x$ with other directions, and a form with one amplitude for each cylindrical component, the scaling of Section 2.1 of the paper; the leading part of the flow has the latter.
- **Theorem 1.1 with these properties.** For every lower bound and gap function there is a schedule whose named fields have the conclusions of `NavierStokesR3.breakdown_quantitative` at every viscosity $\nu>0$ and no power-law or discrete self-similar form on any cylinder around the singular point ([`breakdown_not_selfSimilar`](Theorem.lean)).
- **Two exactly self-similar pieces.** Near the singular point the heat exterior is exactly self-similar with length exponent $1/2$ (`fields_exterior_selfSimilarOn`), and the axis with length exponent $1/2-h$ (`fields_axis_selfSimilarOn`), both with the speed exponent $1/2+h$.
- **A zoom limit off the annulus.** At the length $\sqrt{1-t}$ and the speed $(1-t)^{-(1/2+h)}$ the velocity is within $C(1-t)^h$ of a fixed columnar profile, uniformly on bounded sets in the core that the active annulus encloses ($Y<X_a$) and on bounded sets at a positive distance outside the annulus ($Y\geq\kappa>X_b$) ([`exists_norm_zoom_sub_zoomLimit_le`](ZoomLimit.lean)). Here $Y=(y_0^2+y_1^2)/2$ at viscosity one; at a viscosity $\nu>0$ the region and the limit are taken at $y/\sqrt\nu$ (`exists_norm_zoom_scheduleVelocity_sub_le`). The rate $(1-t)^h$ is attained at the points of the axis other than the origin, at viscosity one (`tendsto_zoom_sub_zoomLimit_slope`).
- **Two lengths.** With the two lengths $\sqrt{1-t}$ and $(1-t)^{1/2-h}$ the base flow converges to a profile that depends on the height. The error of its axial velocity is at most $C(1-t)^{2h}$, and that of $r$ times its swirl at most $C(r^2/2)(1-t)^{2h}$ ([`AnisotropicZoom.exists_norm_dilate_sub_le`](AnisotropicZoom.lean)). These are upper bounds, and no lower bound is proved for the two-length zoom.

In the active annulus, where the waves are, nothing is proved, and only the velocity is treated: no derivative, no pressure, no vorticity.

The folder also records what the unforced momentum equation allows. It computes the residual of an exactly self-similar pair (`residual_field`) and, at Leray's exponents, the momentum equation of Leray's profile system, with incompressibility not imposed (`residual_leray_eq_zero_iff`). For $\nu>0$, a positive speed exponent $\alpha$ and every pair of exponents other than Leray's, a $C^2$ velocity profile that tends to zero at infinity vanishes if the pair, with the pressure at the exponents $(2\alpha,\beta)$, has zero momentum residual at the times $T<t<1$ ([`SelfSimilarOn.profile_eq_zero`](OffCritical.lean)). The hypothesis at infinity cannot be dropped. The affine field

$$
j\thinspace(1-t)^{-(1/2+h)}e_z+(1-t)^{-1}(-2x_0,-2x_1,4x_2),
$$

which has the form of the value and of the strain of the flow at its singular point, is an exact divergence-free solution with the exponents $1/2+h$, $1/2-h$ ([`Strain.lean`](Strain.lean)). None of this is a statement about the force of the construction: the residual identity is not a lower bound for that force, and nothing here shows that the force can or cannot be removed.

## Comparison with the original result

The construction is that of OpenAI, *Finite time blowup for Navier–Stokes*: the scales of the core in Section 2.1, the similarity variables (3.2) and (4.1), Theorem 4.6, the heat exterior (4.29), Section 5 and (B.1). The heat exterior as an exact similarity solution is stated by Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*, [arXiv:2609.35406](https://arxiv.org/abs/2609.35406).

The self-similar form and its exponents go back to J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934), 193–248. Nonexistence theorems for Leray's self-similar solutions, each under its own hypotheses, are due to J. Nečas, M. Růžička and V. Šverák, *On Leray's self-similar solutions of the Navier–Stokes equations*, Acta Math. 176 (1996), 283–294, and T.-P. Tsai, *On Leray's self-similar solutions of the Navier–Stokes equations satisfying local energy estimates*, Arch. Rational Mech. Anal. 143 (1998), 29–51, erratum 147 (1999), 363.

The first thing to keep in mind is the active annulus. We make no statement about the zoom of the velocity where $X_a\leq(y_0^2+y_1^2)/2\leq X_b$. There the velocity contains the waves, and the library has no bound for the waves relative to $q^{-(1/2+h)}$ in physical variables, so no decay of the waves in the zoom is proved. "Locally the flow is self-similar" is therefore proved as a limit of the velocity off the annulus only, and outside the annulus only on sets at a positive distance from it.

The negative statements are for one scalar amplitude and rescalings that keep the line of $e_x$. A form with one amplitude for each cylindrical component (radial speed $\tau^{-1/2}$, swirl and axial speed $\tau^{-(1/2+h)}$, lengths $\tau^{1/2}$ and $\tau^{1/2-h}$) is not excluded. The leading part of the base flow has it, and whether the flow has it exactly off the axis is not decided. Asymptotic self-similarity is not excluded either; the zoom limit is a statement of that kind.

The statements are about specific flows. The schedule statements are about the named velocity `NavierStokesR3.scheduleVelocity ν a` for `StrictMono a`, $a_0>0$ and $\nu>0$, whether or not the properties of Theorem 1.1 are established for that schedule, and some statements about the stage fields `NavierStokes.StageWindow.velocity B N0 hN a` are at viscosity one only. The `_of_coreIsBase` statements are about flows with `CoreIsBase ν`, $\nu>0$. The residual, Liouville and affine statements are about their own general classes. There is no classification of arbitrary fields with `CandidateProperties` (the properties of Theorem 1.1), and nothing for every blowup of the forced equations.

At Leray's exponents, $\alpha=\beta=1/2$, `Residual.lean` has the momentum equation of Leray's profile system only. Nonexistence of nonzero solutions of the full incompressible Leray system, under the hypotheses of Nečas, Růžička and Šverák or of Tsai, is not formalized, and those theorems do not apply to the momentum equation alone. On paper, and not formalized, for a nonzero smooth compactly supported $\varphi$ the profiles $U=\nabla\varphi$ and $P=\nu\Delta\varphi-\lvert U\rvert^2/2-(y\cdot U)/2$ solve it, and $U$ is nonzero, smooth, compactly supported and not divergence free. `Strain.lean` has unbounded solutions, divergence free when the trace of $A$ is zero.

The statements on exact solutions without force assume that the pressure is self-similar too, with the exponents $2\alpha$, $\beta$, and a self-similar velocity with another pressure is not treated. They are statements about the momentum equation, and the divergence does not appear in them. The exact solutions of `Strain.lean` contain the jet and the strain of the flow at its singular point, not its rotation. Nothing is proved about a linear field with the rotation rate $\omega_0(1-t)^{-(1+h)}$.

On rates and constants: the rate $\tau^h$ of the zoom is shown to be attained on the axis only, pointwise at each point other than the origin. For the two-length zoom no lower bound is proved, so its vector rate $\tau^h$ is not shown to be optimal. No derivative of the zoom is shown to converge on a set. At the origin alone the gradient formula gives the gradient of the zoom, $\tau^h$ times the strain plus the rotation $\omega_0$, but this consequence is not stated as a theorem.

Nothing is said about the pressure or the vorticity of the zoom, and no equation for the limit profile is proved. The estimate constants $C$ and the late-time thresholds $\tau_0$, $T$, $\varepsilon$ are existential where stated, so the bounds give a limit and an exponent, not a usable size of the error. The negative similarity statements quantify over every $T<1$ and every $\rho>0$. $R$ and $\kappa$ are parameters; $h$, $j$ and $\omega_0$ are named data of the construction, and no numerical value of them is computed. The divergence of the parabolic zoom is proved at the origin only.

The bounded version of the Liouville theorem asks for $\beta\geq0$, the decay version holds for every real $\beta$, and weak solutions are not treated: profiles are $C^2$.

We add no statement about the force. The statements about the named velocity use no property of a force: they hold for every strictly increasing schedule with $a_0>0$, whether or not the summation of the stages accepts it. `breakdown_not_selfSimilar` repeats the conclusions about the force of `breakdown_quantitative`.

The residual identity `residual_field` is for an exactly self-similar pair; it is not a lower bound for the force of the construction and is not joined to one by a theorem. The off-critical statements do not show that the force of the construction, whose flow is not exactly self-similar, cannot be removed, and the flatness of the force at the singular point (a property of the refined flows of the library) does not show that it can.

## Strain and rotation at two rates

The negative half comes from the gradient at the origin. Near the origin the flow is the base flow of Section 5 of the paper, whose derivative in space at the origin is known entry by entry. Its symmetric part, the strain, grows like $\tau^{-1}$, the rate of the scaling of the equations, while the rotation rate of the vortex grows faster, by the factor $\tau^{-h}$. A form $u(t,x)=\lambda(t)U(\sigma(t)x)$ makes the gradients at two times proportional along every direction that the rescalings keep. The first column of the gradient is

$$
\big(-2\tau^{-1},\ \omega_0\tau^{-(1+h)},\ 0\big),
$$

and its two entries are not proportional in time. So no such form has invertible rescalings that keep the line of $e_x$, and the same two entries exclude a discrete self-similarity. In the scales of Section 2.1 of the paper the three entries read: radial speed $\tau^{-1/2}$ over the radial length $\tau^{1/2}$, azimuthal speed $\tau^{-(1/2+h)}$ over $\tau^{1/2}$, and axial speed $\tau^{-(1/2+h)}$ over the axial length $\tau^{1/2-h}$.

The positive half comes from two pieces that are self-similar exactly. Where $r^2/2>Kq$ the velocity is the heat swirl, which satisfies $u(t,x)=(1-t)^{-(1/2+h)}\mathcal H((1-t)^{-1/2}x)$ with $\mathcal H$ the heat swirl at time $0$. On the axis the velocity is the base velocity $q^{-(1/2+h)}(4\eta+j)e_z$, and the similarity variables are homogeneous, so it is self-similar with the length exponent $1/2-h$.

The zoom $\tau^{1/2+h}u(1-\tau,\sqrt\tau\thinspace y)$ looks at the flow at the length $\sqrt\tau$ and the speed $\tau^{-(1/2+h)}$. In the heat exterior it does not move at late times, and on the axis it reads the axial profile through a window that closes like $\tau^h$, so it tends to $j\thinspace e_z$ at exactly the rate $\tau^h$. In the core and in the collar outside the annulus, the expansions of the base flow in physical variables give the same rate, and the limit is a columnar vortex with an axial jet.

What the unforced equations allow follows from one identity. For $u=(1-t)^{-\alpha}U((1-t)^{-\beta}x)$ and $p=(1-t)^{-2\alpha}P((1-t)^{-\beta}x)$, with $y=\tau^{-\beta}x$, the residual is

$$
\tau^{-(\alpha+1)}\big(\alpha U+\beta\thinspace DU(y)\thinspace y\big)+\tau^{-(2\alpha+\beta)}\big(DU(y)\thinspace U+\nabla P\big)-\nu\thinspace\tau^{-(\alpha+2\beta)}\Delta U
$$

(`residual_field`). Different powers of $\tau$ are independent, so the residual vanishes at the zoom points only if, for each power, the vectors with that power add up to zero. Only at $\alpha=\beta=1/2$ do all three powers agree, which leaves the single momentum equation of Leray's profile system. In each other case one of the resulting equations is linear and has only the zero solution in the class of the statement: the drift-diffusion eigen-equation by the maximum principle (`Liouville.eq_zero_of_drift`), a transport equation along the scaling, or the Laplace equation.

## How the proof is organized

The negative half is assembled in [`OriginGradient.lean`](OriginGradient.lean) and [`Theorem.lean`](Theorem.lean), the positive half in [`ZoomLimit.lean`](ZoomLimit.lean).

| Step | Main result |
|---|---|
| Self-similar fields and the exponents that the data allow | `SelfSimilarOn.speed_exponent`, `SelfSimilarOn.exponent_sum` |
| Modulated and discrete forms, and the obstruction from the gradient | `ModulatedOn.eq_of_two_rates`, `DiscreteOn.eq_of_two_rates` |
| The gradient at the singular point | `gradient_of_coreIsBase` |
| No power-law and no discrete form | `scheduleVelocity_not_selfSimilarOn`, `scheduleVelocity_not_discreteOn` |
| Two length scales | `fields_not_selfSimilarOn` |
| Theorem 1.1 for such schedules | `breakdown_not_selfSimilar` |
| The exactly self-similar pieces | `fields_exterior_selfSimilarOn`, `fields_axis_selfSimilarOn` |
| The zoom limit of the base flow | `BaseZoom.tendsto_zoom` |
| The zoom with two lengths | `AnisotropicZoom.exists_norm_dilate_sub_le` |
| The zoom limit off the annulus | `exists_norm_zoom_sub_zoomLimit_le` |
| The residual of a self-similar pair | `residual_field` |
| Liouville theorems and exponents other than Leray's | `Liouville.eq_zero_of_drift`, `SelfSimilarOn.profile_eq_zero` |

[`Relations.lean`](Relations.lean) relates the statements. A field that is discretely self-similar on no cylinder, for one factor $0<\lambda<1$ and all exponents, has no self-similar form on any cylinder (`not_selfSimilarOn_of_not_discreteOn`). A self-similar form of the velocity rescaled to a viscosity $\nu>0$ gives one of the velocity itself, with the same exponents, on the cylinder of radius $\rho/\sqrt\nu$ (`SelfSimilarOn.of_scaledVelocity`), so the rescaled stage velocity is self-similar on no cylinder (`fields_not_selfSimilarOn_scaled`). And for every base flow the zoom is within $C\tau^h$ of the limit profile on bounded parts of the plane $y_2=0$ (`exists_norm_zoom_sub_le_of_plane`). The library [`LeiRen/`](../LeiRen/README.md) supplies the cylinder statement of the heat exterior that the exactly self-similar pieces and the two-length zoom use.

## Navigating the formalization

The theorems are in the namespace `NavierStokes.SelfSimilar`. The last column says what kind of statements a module holds: formalized (a known scaling or argument, formalized) or elementary (elementary once the definitions and the exact laws of the library are in place).

| File | Contents | Main theorems | Kind |
|---|---|---|---|
| [`Basic.lean`](Basic.lean) | Self-similar fields about a singular time: which exponents the data allow | `field`, `cylinder`, `SelfSimilarOn`, `zoom`, `SelfSimilarOn.speed_exponent`, `SelfSimilarOn.exponent_sum`, `SelfSimilarOn.length_exponent`, `SelfSimilarOn.zoom_eq`, `tendsto_of_norm_sub_le_rpow` | elementary |
| [`Modulated.lean`](Modulated.lean) | Modulated and discrete self-similar forms, and an obstruction from the gradient at the centre | `ModulatedOn`, `DiscreteOn`, `rate_eq_of_smul_eq`, `ModulatedOn.eq_of_two_rates`, `DiscreteOn.eq_of_two_rates`, `SelfSimilarOn.modulatedOn`, `SelfSimilarOn.discreteOn` | elementary |
| [`Atlas.lean`](Atlas.lean) | The self-similar fields of this folder and the similarity ansatz of LeanPDE | `field_eq_backwardSelfSimilarAnsatz`, `zoom_eq_dynamicPullback`, `modulatedOn_smul_id_iff`, `hasDerivAt_field` | elementary |
| [`OriginGradient.lean`](OriginGradient.lean) | The velocity gradient at the singular point: strain and rotation at two rates | `base_gradient`, `gradient_of_coreIsBase`, `coreIsBase_scheduleVelocity`, `scheduleVelocity_gradient`, `not_modulatedOn_of_coreIsBase`, `not_selfSimilarOn_of_coreIsBase`, `not_discreteOn_of_coreIsBase`, `coreIsBase_scaledBase`, `scheduleVelocity_not_modulatedOn`, `scheduleVelocity_not_selfSimilarOn`, `scheduleVelocity_not_discreteOn` | elementary; the gradient formula collects nine entries that the library had |
| [`NotSelfSimilar.lean`](NotSelfSimilar.lean) | Two length scales: what a self-similar form of the flow would have to be | `fields_exponents`, `fields_length_exponent`, `fields_not_selfSimilarOn`, `exponents_of_axisStrain` | elementary |
| [`Theorem.lean`](Theorem.lean) | Theorem 1.1 for schedules whose flows have no power-law and no discrete self-similar form | `breakdown_not_selfSimilar`, `strictMono_of_three_mul_le` | elementary |
| [`Zoom.lean`](Zoom.lean) | The exactly self-similar pieces of the flow, and its zoom at the singular point | `heatVelocity_selfSimilarOn`, `base_axis_selfSimilarOn`, `fields_exterior_selfSimilarOn`, `fields_axis_selfSimilarOn`, `scheduleVelocity_exterior_selfSimilarOn`, `scheduleVelocity_axis_selfSimilarOn`, `zoom_exterior`, `zoom_axis`, `tendsto_zoom_axis`, `tendsto_zoom_axis_slope`, `zoom_eq_parabolic`, `zoom_similarity`, `tendsto_norm_parabolic_of_tendsto_zoom`, `tendsto_norm_parabolic_origin`, `tendsto_norm_parabolic_scheduleVelocity` | formalized (the scaling of the heat exterior is stated by Lei and Ren, arXiv:2609.35406) and elementary |
| [`ProfileZoom.lean`](ProfileZoom.lean) | One physical profile near the singular point: expansion, zoom limit and axial derivative | `BaseZoom.exists_physicalProfile_expansion`, `exists_physicalProfile_zoom`, `exists_partialZ_physicalProfile_le` | elementary on the series of Section 5 of the paper; the next row applies it to the base flow |
| [`BaseZoom.lean`](BaseZoom.lean) | The zoom limit of the base flow at the singular point | `BaseZoom.exists_axial_expansion`, `exists_swirl_expansion`, `exists_radial_le`, `exists_norm_zoom_sub_le`, `tendsto_zoom`, `limitProfile`, `limitProfile_eq`, `exists_norm_sub_field_le`, `exists_norm_zoom_fields_core`, `exists_norm_zoom_fields_collar` | formalized: the expansions of Section 5 of the paper, in physical variables up to the axis |
| [`AnisotropicZoom.lean`](AnisotropicZoom.lean) | The zoom with two lengths: the base flow along the scaling of the similarity variables | `AnisotropicZoom.exists_axial_dilate`, `exists_swirl_dilate`, `exists_norm_dilate_sub_le`, `leadingField`, `leadingField_eq_limitProfile`, `exists_norm_dilate_fields_sub_le` | elementary consequence of the base expansions and similarity homogeneity |
| [`ZoomLimit.lean`](ZoomLimit.lean) | The zoom limit of the flow of the construction, off the active annulus | `exists_norm_zoom_sub_zoomLimit_le`, `tendsto_zoom_fields`, `exists_norm_zoom_scheduleVelocity_sub_le`, `zoomLimit`, `zoomLimit_axis`, `tendsto_zoom_sub_zoomLimit_slope`, `limitProfile_eq_heatProfile` | elementary on `BaseZoom.lean` and `Zoom.lean` |
| [`Residual.lean`](Residual.lean) | The Navier–Stokes residual of a self-similar pair | `residual_field`, `residual_leray_eq_zero_iff`, `residual_eq_zero_iff`, `driftDefect`, `eulerDefect`, `SelfSimilarOn.residual_eq_zero_iff` | formalized (Leray's computation, with general exponents) |
| [`Liouville.lean`](Liouville.lean) | Liouville theorems for the drift-diffusion eigen-equation | `Liouville.eq_zero_of_drift`, `eq_zero_of_drift_of_bounded`, `eq_zero_of_drift_eigen_vector`, `eq_zero_of_drift_eigen_vector_of_bounded`, `norm_profile_le`, `tendsto_profile_cocompact`, `norm_profile_le_of_rate` | formalized (maximum principle) |
| [`OffCritical.lean`](OffCritical.lean) | Exact self-similar solutions with exponents other than Leray's | `profile_eq_zero`, `SelfSimilarOn.profile_eq_zero`, `SelfSimilarOn.profile_eq_zero_of_bounded_on_sphere`, `eq_zero_of_residual_eq_zero`, `ZoomSolution` | elementary on the two rows above |
| [`Strain.lean`](Strain.lean) | Linear strain fields: instances of the self-similar statements | `residual_strain`, `leray_strain`, `residual_affine`, `axisStrain_strainField`, `strainField_selfSimilarOn`, `strainField_exponents`, `residual_strainField`, `spatialDivergence_strainField`, `zoomSolution_strainField`, `strainProfile_ne_zero`, `gradient_eq_strain_add_rotation` | elementary |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to each other | `not_selfSimilarOn_of_not_discreteOn`, `SelfSimilarOn.of_scaledVelocity`, `fields_not_selfSimilarOn_scaled`, `exists_norm_zoom_sub_le_of_plane` | elementary on the rows above |

To build this part of the library:

`lake build NavierStokesSelfSimilar`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup: a numerical zoom](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#zoom)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-selfsimilar)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [LeiRen](../LeiRen/README.md), with the blowup read in the heat exterior
