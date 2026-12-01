# Statements of Lei and Ren for the forced blowup

This folder puts actual numbers into the constants of the forced blowup of level 7. Level 7 constructs a smooth force and a smooth solution of

$$
\partial_t u+(u\cdot\nabla)u-\nu\Delta u+\nabla p=f,\qquad \mathrm{div}\thinspace u=0,
$$

whose speed is unbounded as $t$ approaches $1$. Many constants of that construction come from compactness or from existence statements, so they have no numerical value. Z. Lei and X. Ren follow the same construction in two papers and make several of its steps explicit: a linear model of the inner core with explicit margins, explicit cutoff parameters, a small-divisor constant, the cone of the complete stress of the base flow, and a reading of the blowup away from the axis.

Here we formalize their statements for the Lean objects of level 7, that is, for the libraries `NavierStokes`, `NavierStokesRobustness` and `NavierStokesQuantitative`. We do not formalize the construction of Lei and Ren. The modules import the three libraries and change none of them, and the proof of `NavierStokesR3.breakdown` does not use this folder. No statement here is a claim of new mathematics, and none is a stability statement for the blowup. Each one is a statement of Lei and Ren formalized for our objects, a sharper constant or count for a statement that the library already has, an evaluation of numbers, or a lemma that is elementary once the definitions are in place.

Together they bear on three of the questions about the blowup that came out of a discussion with Thomas Y. Hou: what a small change of the force or of the start does, what is left when the construction is cut after finitely many steps, and what a simulation that zooms into the blowup would have to resolve. For the last one the numbers are rather extreme. The parameter choices of Lei and Ren force a core scale $\Lambda\geq4.1\times10^{21}$ and a collar width below $10^{-4319}$.

## What we prove

Throughout, $h$ is the exponent of the profile, $j$ its axis amplitude, $q$ the similarity scale, $X$ the radial similarity variable and $X_a<X_b$ the ends of the active annulus. Many statements need a full true cone, the hypothesis `LeadingStressWeights.FullTrueCone` on the leading profile of a base flow. The profile that the construction selects has it. Each headline theorem carries the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean), with the question of [`Questions.NavierStokes`](../../Questions/NavierStokes.lean) it serves: `perturbation`, `truncation` or `zoom`.

**A small change of the force or of the start** (`perturbation`). These theorems measure margins, the room that a change of the profile could use. None of them is a statement about a perturbed flow.

- **The linear model of the inner core.** Lei and Ren freeze the coefficients of the profile system at the axis. The model that results has an explicit solution, built from the series $B(q)=\sum_{n\geq0}(-q)^n/(n!\thinspace(n+1)!)$. For $0<h\leq1/100$, $0<j\leq1/20$, $\Lambda\geq500$, $j^2\Lambda\geq1$, an amplitude with $0<F_0(\eta)\leq\Lambda^{-2}$ and two sign conditions on the axis pressure near the zero of $H_\ast$, its cone size at the exit radius $X=4/\Lambda$ exceeds $3$ ([`LinearModel.three_lt_coneSize_of_amplitude`](LinearModel.lean)). The hypotheses are satisfiable (`exists_model`), and on the core rectangle the model lies below the comparison profile of level 7 by at most $(33/10)F_0/\Lambda$ (`reference_sub_swirl_mem`).
- **A tolerance for the exit margin.** A profile pair that is $\theta$-close to the model at the exit point, in the relative sense, has cone size above $3((1-\theta)/(1+\theta))^2$ there ([`ExitTransfer.coneSize_gt`](ExitTransfer.lean)). For $\theta=1/25$ this is above $5/2$, the exit margin that Lei and Ren state for their nonlinear core (`five_halves_lt_coneSize`). For $\theta=1/10$ it is above $2$, the threshold of the cone (`two_lt_coneSize`).
- **Entrance profiles with margin 29/10.** The entrance profiles of level 7 at large scale have cone size above $29/10$ at the exit, where the library proves $9/4$, and the cutoff parameters can be the explicit $\sigma=j/500$ and $\delta=j/5$ ([`CoreMargin.coneSize_gt`](CoreMargin.lean), `exists_entranceProfile_explicit`, `exists_core`).
- **A stability radius for the cone.** Lei and Ren write the admissible cone as four polynomial inequalities $G_1,\dots,G_4>0$ in a state $(a,b,p_1,p_2)$ of four real numbers. Let $H\geq2$. If the coordinates of a state have absolute value at most $H-1$ and all $G_i$ are at least $g$, then every state within $\min(1,g/(512H^5))$ of it in each coordinate has all $G_i\geq g/2$ ([`ConeRadius.half_margin`](ConeRadius.lean)). For $g>0$ such a state passes the cone test (`cone_of_near`) and satisfies the relaxed cone condition of level 7 (`relaxed_of_near`).
- **The sign condition of Leibovich and Stewartson.** For the columnar vortex obtained by fixing the scale and $\eta$, at a radius where $f>0$ and $\partial_Xf<0$, the cone size is above two exactly when $V\Omega'(\Omega'\Gamma'+W'^2)<0$ ([`ColumnarVortex.criterion_neg_iff`](ColumnarVortex.lean)).
- **The complete stress and shear of the base flow.** On a full true cone the complete stress $\hat T$ of the base flow is close to the leading stress $T_0$ in the relative sense, uniformly up to both edges of the annulus, where $T_0$ vanishes: there is $C\geq0$ with

  $$
  \lVert\hat T(q,w)-T_0(w)\rVert\leq C\thinspace q^{2h}\lVert T_0(w)\rVert
  $$

  for every $q>0$ and every $w$ in the annulus ([`RelativeStress.exists_relative_sub_le`](RelativeStress.lean)), and $\hat T(q,w)\neq0$ for small $q$ (`exists_ne_zero`). For $0<q\leq1$ the complete swirl and axial velocity and their radial derivatives are within $Kq^{2h}$ of the leading ones on the closed annulus ([`CompleteShear.exists_sub_le`](CompleteShear.lean)), and for small $q$ the complete shear has a cone speed above $2$ with a margin (`exists_cone`, `exists_cone_bounds`). Together, the complete swirl, shear and stress lie in the admissible cone of Lei and Ren with a margin, and in the reference and target cones of level 7, for $0<q\leq q_0$ on the open annulus ([`CompleteCone.exists_admissible`](CompleteCone.lean), `exists_targetCone`).

**The construction cut after finitely many steps** (`truncation`).

- **The blowup read in the heat exterior.** Near the singular point the corrections vanish off the active annulus, and beyond an exterior radius the base flow is a heat swirl, an explicit rotation about the axis. So on the curves $z=0$, $r^2/2=X(1-t)$ with $X>e^{1/5}X_b$, the speed of the compact velocity is exactly

  $$
  \lvert u(t,x)\rvert=c(X)\thinspace(1-t)^{-(1/2+h)},\qquad c(X)=C\thinspace X^{-(1/2+h)}H(2/X)>0,
  $$

  for $t$ close to $1$, at viscosity one, where $H$ is the heat factor and $C>0$ a constant of the profile ([`HeatExterior.exists_eq_heat_of_curve`](HeatExterior.lean)). On a small cylinder around the singular point, the velocity and the pressure are the base fields off the annulus and the heat swirl beyond $e^{1/5}X_b$ (`exists_cylinder`). This reading uses no correction, so it survives when the construction is cut after finitely many correction cycles. `exists_scheduleVelocity_two_readings` gives both readings of the rate, at the origin and on the curves, at every viscosity, and `breakdown_quantitative_exterior` is the quantitative theorem of level 7 with this reading added.
- **The base expansion cut after finitely many orders.** Cut after the order $N$, the residual of the base flow is the force of the truncated stress plus an error. Along every approach to the singular point in a compact set, the derivatives of the error of order at most $M$ are eventually at most $Kq^{2Nh-2-M}$ ([`TruncatedBase.error_finiteJetRate`](TruncatedBase.lean)). At the origin the truncated velocity is the base velocity $(1-t)^{-(1/2+h)}j\thinspace e_z$ for every $N$, so it still blows up (`velocity_origin`). On a full true cone the truncated stress force is at least $c\thinspace q^{-(3/2+h)}$ on circles around the axis, for every $N$ (`exists_stressForce_ge`), and so is the whole residual when $(2N+1)h>1/2$ (`exists_residual_ge`).

**What a simulation that zooms in has to resolve** (`zoom`). Here existence statements of level 7 become numbers.

- **The comparison series.** $-2qB'(q)/B(q)>3$ for $19/10\leq q\leq21/10$, where the library has $2.36$ on $[99/50,2]$ ([`Bessel.three_lt_log_slope`](Bessel.lean)).
- **The cutoff of the axis data.** The cutoff works with the explicit parameters $\delta_\ast=j/5$ and $\sigma_\ast=j/500$ ([`AxisData.chi_gt_of_abs_Z_le`](AxisData.lean), `cutoff_parameters`), where the library proves that such parameters exist.
- **The slots of the pulses.** The pulse slots can have the common radius 1/1,633,522,391,424, about $6.12\times10^{-13}$ ([`ExplicitSlots.explicitSlotSystem_radius_eq`](ExplicitSlots.lean), from `common_radius`). The radii of all slot systems contain the interval up to this number and stay below $1.0973\times10^{-7}$ (`Ioc_subset_radii_subset_Ioo`).
- **The depth of the first pulse band.** For prepared data with this slot radius, every pulse band has index $n\geq4\times10^{123}$, slow scale $S\geq1.6\times10^{247}$, carrier frequency at least $10^{494}$ and $1/\varepsilon\geq10^{988}$ ([`SlotDepth.prepared_numbers`](SlotDepth.lean), `prepared_band_lower`), and such prepared data exist (`nonempty_prepared`).
- **The small divisors.** For the torus directions $v_r=(1,1-\sqrt2)$ and $v_t=(\sqrt2-1,1)$ and integers $(m,n)\neq0$,

  $$
  \Big\lvert\frac{1}{v_r\cdot(m,n)}\Big\rvert\leq\Big(\frac32+\sqrt2\Big)\max(1,\lvert n\rvert),\qquad\Big\lvert\frac{1}{v_t\cdot(m,n)}\Big\rvert\leq\Big(\frac32+\sqrt2\Big)\max(1,\lvert m\rvert)
  $$

  ([`SmallDivisor.abs_inv_radialSymbol_le_sharp`](SmallDivisor.lean), `abs_inv_timeSymbol_le_sharp`). No smaller constant works in this form (`not_forall_abs_inv_radialSymbol_le_max`, `not_forall_abs_inv_timeSymbol_le_max`). In the form of the library, with $1+\lvert(m,n)\rvert$, the constant $1+2\sqrt2$ of Lei and Ren replaces $6$ (`abs_inv_radialSymbol_le`).

The scalar constraints that Lei and Ren put on the parameters of the leading profile force the following bounds, for every record of `Scales.Choices` ([`Scales.lean`](Scales.lean)):

| Quantity | Forced bound | Lean |
|---|---|---|
| Axis shift | $j\leq1/(64032\times10^6)$ | `Choices.j_le` |
| Core scale | $\Lambda\geq4.1\times10^{21}$ | `Choices.le_scale` |
| Exit radius of the core | $0<R_a<10^{-21}$ | `Choices.exitRadius_mem` |
| Normalization constant | $C_\ast\geq1.68\times10^{43}$ | `Choices.le_normalization` |
| Reference radius | $R_{\mathrm{ref}}>10^{434}$ | `Choices.referenceRadius_gt` |
| Collar width | $0<h_b<10^{-4319}$ | `Choices.collarWidth_mem` |

The exit radius and the reference radius are radii of the leading profile in the similarity variable, and the collar width is a logarithmic length in it. So the table says how many orders of magnitude a computation that follows these choices would have to span.

One module answers none of the questions. [`TorusInverse.lean`](TorusInverse.lean) proves that the inverse of a directional derivative on the torus loses at most four derivatives of the source, the count stated in the paper of level 7, where the library proves five (`inverse_finiteJets_four`).

## Comparison with the original result

Our starting point is the two papers

Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*, [arXiv:2609.35406v3](https://arxiv.org/abs/2609.35406v3), and *Part II: Residual Correction via Oscillatory Pulses*, [arXiv:2611.06869](https://arxiv.org/abs/2611.06869).

Both follow the construction of OpenAI, *Finite time blowup for Navier–Stokes*, which level 7 formalizes, and we call that paper "the paper" below. The sign condition in `ColumnarVortex` is from S. Leibovich and K. Stewartson, *A sufficient condition for the instability of columnar vortices*, J. Fluid Mech. 126 (1983), 335–356.

The main subtlety is that we state the results of Lei and Ren for our objects, not for theirs. Each module proves its statements for the Lean objects of level 7 and under the hypotheses that its docstring names. The nonlinear core of Lei and Ren around their linear model is not constructed, so `ExitTransfer` is conditional on the closeness of a core to the model. The margin $29/10$ is for a family of entrance profiles. The construction selects its core with existential cutoff parameters, and the family is not identified with that core.

The second subtlety is which constants are numbers. No constant of the selected profile is evaluated. In the modules on the base flow (`RelativeStress`, `CompleteShear`, `CompleteCone`, `TruncatedBase`) the margins $c$, the constants $C$, $K$ and the scales $q_0$ are existential: they come from compactness and may depend on the base flow. The constants $M$, $u$, $\eta$ of the prepared data of the waves stay existential, and no upper bound for the first pulse band is proved. The numbers of `Scales` follow from scalar constraints that Lei and Ren state. These constraints are necessary for their construction and are not shown to be sufficient, and the record `Scales.sample` satisfies them but realizes no construction.

Several improvements are not fed back into the construction. The explicit slot system is not used by it, and the estimates of the library are not rerun with the explicit radius, with the sharper small-divisor constant or with one derivative less in the torus inverse. The smaller explicit radius in fact forces a larger lower bound for the bands, $n\geq4\times10^{123}$ against the bound $n\geq5\times10^{69}$ that `NavierStokesRobustness` and `NavierStokesQuantitative` prove for every slot system of the construction. This is a cost of the radius in the existing estimates, not an improvement, and it is not shown that the mechanism needs these scales.

Likewise, the statements on the complete stress and shear are about the base flow. The waves of level 7 match the leading stress and carry the difference as a remainder, and this is unchanged. The relative stress bound and the cone statements need a full true cone, and the cone statements hold for $0<q\leq q_0$ only. No scale $q_0$ that serves every profile, `upper` and `B` is proved.

A few statements are narrower than they might look. The instability theorem of Leibovich and Stewartson is not formalized, and nothing is proved about the stability or instability of the constructed flow. `HeatExterior` gives the speed at points. No upper bound for the supremum of the speed is proved, so the exponent $1/2+h$ is a lower bound for the blowup rate of the $L^\infty$ norm. The heat form of the flow is proved beyond $e^{1/5}X_b$, not from $X_b$ on, and the statement on the cylinder is at viscosity one.

`TruncatedBase` is about the base flow alone, with its own pressure. Its thresholds on the order $N$ are properties of the proved upper bounds: for $h\leq1/1000$ they need $N\geq1000+500M$ and $N\geq250$, but these are necessary and not shown to be sufficient. The library has no positive lower bound for $h$, so no fixed numerical order is verified. No lower bound for the residual is proved for an order with $(2N+1)h\leq1/2$ or for another pressure, how small $q$ must be may depend on $N$, and the lower bounds are not statements about the force of the construction.

Finally, four derivatives in the jet estimate of the torus inverse are not shown to be optimal, and the best small-divisor constant in the form of the library is not determined.

## The cone at the exit of the core

Most of the perturbation statements are about the admissible cone of the construction. The construction needs the stress of the leading profile in this cone, and near the axis this comes down to the cone size

$$
\kappa=p_1+\frac{p_2^2}{p_1}=-\frac{2X\partial_Xf}{f}+\frac{(\partial_XU)^2}{-f\thinspace\partial_Xf}
$$

being above $2$ at the exit of the inner core. Here $f$ is the swirl profile and $U$ the axial one, and $\kappa$ is the cone speed of Lei and Ren. Level 7 proves $\kappa>9/4$ at the exit, the bound (B.19) of the paper with $c_{\mathrm{ex}}=1/4$. The paper itself has $p_1>2.3$ and $c_{\mathrm{ex}}=0.2$, and Lei and Ren state $5/2$ for their core.

The linear model makes this margin explicit. Freezing the coefficients of the profile system at the axis gives the solution

$$
f^m(X,\eta)=F_0(\eta)\thinspace B\Big(\frac X2\big(\Lambda\chi(\eta)+\beta(\eta)\big)\Big),\qquad U^m(X,\eta)=4\eta+j-\frac{Z_\ast(\eta)\thinspace X}{2L(\eta)},
$$

with the cutoff $\chi$ for $\sigma=j/500$ and the coefficient $\beta=(3-h+j\eta)/L$. At the exit radius $X=4/\Lambda$ one of the two terms of $\kappa$ exceeds $3$. Where $\chi\geq99/100$, the argument of $B$ is close to $2$, and the angular term $p_1$ is the logarithmic slope of the series there. Two partial sums with five terms bound $3B+2qB'$ by a quartic polynomial that stays below $-1/50$ on $[19/10,21/10]$, and $B>1/4$ there, so $-2qB'/B>3$.

Where $\chi<99/100$, the point lies in the short interval $(-j/4,-j/5)$ around the zero of $H_\ast$. There the slope of the axial velocity is bounded below by a multiple of $j$, while the swirl is small because its amplitude is at most $\Lambda^{-2}$, so the axial term exceeds $3$ once $\Lambda\geq j^{-2}$.

The nonlinear core of Lei and Ren is not the model but a profile near it. Suppose that at the exit point the swirl of a pair $(f,U)$ and its radial derivative are within a relative tolerance $0\leq\theta<1$ of those of the model, and, where $\chi<99/100$, the radial derivative of the axial profile too. Then the angular term loses at most the factor $(1-\theta)/(1+\theta)$ and the axial term its square, so

$$
\kappa(f,U)>3\Big(\frac{1-\theta}{1+\theta}\Big)^2.
$$

The classical reading of $\kappa>2$ comes from fixing the scale $q$ and $\eta$. With an amplitude $c>0$ the profile is then a columnar vortex in the physical radius $r$, with $X=r^2/(2q)$, azimuthal velocity $V$, rotation rate $\Omega$, circulation $\Gamma$ and axial velocity $W$, and the quantity of Leibovich and Stewartson becomes

$$
V\Omega'(\Omega'\Gamma'+W'^2)=\Big(\frac{c^2r^2}{q^2}\Big)^2f\thinspace\partial_Xf\Big(\partial_Xf\thinspace(2f+2X\partial_Xf)+(\partial_XU)^2\Big).
$$

Where $f>0$ and $\partial_Xf<0$ the factor in front of the last bracket is negative, and the bracket divided by $-f\thinspace\partial_Xf$ is $\kappa-2$. So the sign condition says exactly that $\kappa>2$. The linear model satisfies it at its exit radius (`ColumnarVortex.model_criterion_neg`).

The stability radius of the cone is a perturbation argument of the same kind, with explicit constants. On the box of size $H\geq2$ each of the four cone functions changes by at most $148H^5\rho$ when every coordinate changes by at most $\rho$, and this is at most $g/2$ for $\rho\leq g/(512H^5)$. The constants $148$ and $512$ are not claimed to be the best ones.

## How the proof is organized

The folder has no single entry file. Its statements are largely independent of each other, and the docstring at the head of each module names the question it serves, its hypotheses and what stays open. A few chains run through it:

| Step | Main result |
|---|---|
| Polynomial bounds for the series $B$ | `Bessel.three_lt_log_slope` |
| Explicit cutoff parameters | `AxisData.chi_gt_of_abs_Z_le` |
| Exit margin of the linear model | `LinearModel.three_lt_coneSize_of_amplitude` |
| Tolerance for profiles near the model | `ExitTransfer.coneSize_gt` |
| Sign condition at the exit of the model | `ColumnarVortex.model_criterion_neg` |
| Margin of the entrance profiles | `CoreMargin.exists_entranceProfile_explicit` |
| Relative bound for the complete stress | `RelativeStress.exists_relative_sub_le` |
| Cone speed of the complete shear | `CompleteShear.exists_cone` |
| Admissible cone of the complete pair | `CompleteCone.exists_admissible` |
| Explicit slot radius | `ExplicitSlots.explicitSlotSystem_radius_eq` |
| Depth of the first pulse band at this radius | `SlotDepth.prepared_band_lower` |
| Sharp small-divisor constant | `SmallDivisor.abs_inv_radialSymbol_le_sharp` |
| Torus inverse with four derivatives | `TorusInverse.inverse_finiteJets_four` |

The bounds for $B$ and the analysis of the axis data feed both the exit margin of the linear model and the margin of the entrance profiles, and the linear model feeds the tolerance and the sign condition. The relative stress bound and the shear give the cone of the complete pair. The slot radius gives the depth of the first band, and the small-divisor constant enters the torus inverse.

[`Relations.lean`](Relations.lean) proves the links between statements as theorems. They are short corollaries and contain no new estimate.

- For the flow of the construction cut after $J$ correction cycles (`NavierStokes.TruncatedFlow.velocity`, at viscosity one, for every schedule of `NavierStokes.GappedFlow.Schedule`), the speed on the curves of the heat exterior and the statement on the cylinder are instances of `HeatExterior.exists_eq_heat_of_curve` and `HeatExterior.exists_cylinder` (`exists_truncated_eq_heat_of_curve`, `exists_truncated_cylinder`).
- For every record of `Scales.Choices`, every $0<h\leq1/100$ and every axis pressure with the two pressure bounds of Lei and Ren, the linear model with the recorded axis shift, core scale and normalization has cone size above $3$ at the recorded exit radius (`three_lt_coneSize_of_choices`).
- The clause for the value of `NavierStokes.StressComparison.exists_stress_sub_le`, the bound $Kq^h$ on the closed annulus, follows from `RelativeStress.exists_coefficient_sub_le` (`exists_stress_value_sub_le`).
- An unnamed `example` derives the statement of `NavierStokesR3.breakdown_quantitative` from `HeatExterior.breakdown_quantitative_exterior`.

The library [`SelfSimilar/`](../SelfSimilar/README.md) uses the cylinder statement of `HeatExterior` for its self-similar forms. Every public theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Navigating the formalization

The names in the third column are relative to the namespace `NavierStokes.LeiRen` and the name of the file. The last column says which of the four kinds of the opening a module holds: a statement of Lei and Ren formalized for our objects (formalized), a sharper constant or count (sharper), an evaluation of numbers (numbers) or an elementary lemma (elementary).

| File | Contents | Main theorems | Kind |
|---|---|---|---|
| [`Bessel.lean`](Bessel.lean) | The comparison series $B(q)=\sum(-q)^n/(n!\thinspace(n+1)!)$ on $[0,21/10]$ | `three_lt_log_slope` | sharper |
| [`AxisData.lean`](AxisData.lean) | Explicit cutoff parameters for the axis data | `chi_gt_of_abs_Z_le`, `cutoff_parameters` | sharper |
| [`LinearModel.lean`](LinearModel.lean) | The linear model of the inner core, with explicit constants | `three_lt_coneSize_of_amplitude`, `exists_model`, `reference_sub_swirl_mem` | formalized |
| [`ExitTransfer.lean`](ExitTransfer.lean) | From the linear model to nearby profiles: an explicit tolerance for the exit margin | `coneSize_gt`, `five_halves_lt_coneSize`, `two_lt_coneSize` | elementary |
| [`CoreMargin.lean`](CoreMargin.lean) | An exit margin $29/10$ for entrance profiles at large scale, with explicit cutoff parameters | `coneSize_gt`, `exists_entranceProfile_explicit`, `exists_core` | sharper |
| [`Scales.lean`](Scales.lean) | Bounds forced by the parameter formulas and constraints of Lei and Ren for the leading profile | `Choices.j_le`, `Choices.le_scale`, `Choices.exitRadius_mem`, `Choices.le_normalization`, `Choices.referenceRadius_gt`, `Choices.collarWidth_mem` | numbers |
| [`ConeRadius.lean`](ConeRadius.lean) | An explicit stability radius for the admissible stress cone | `half_margin`, `cone_of_near`, `relaxed_of_near` | formalized |
| [`ColumnarVortex.lean`](ColumnarVortex.lean) | The cone speed above two and the sign condition of Leibovich and Stewartson | `criterion_neg_iff` | formalized |
| [`HeatExterior.lean`](HeatExterior.lean) | The blowup read in the heat exterior | `breakdown_quantitative_exterior`, `exists_scheduleVelocity_two_readings`, `exists_cylinder`, `exists_eq_heat_of_curve` | formalized |
| [`RelativeStress.lean`](RelativeStress.lean) | The complete stress of the base flow relative to the leading stress | `exists_relative_sub_le`, `exists_ne_zero` | formalized |
| [`CompleteShear.lean`](CompleteShear.lean) | The shear of the complete base flow on the closed annulus | `exists_sub_le`, `exists_cone`, `exists_cone_bounds` | formalized |
| [`CompleteCone.lean`](CompleteCone.lean) | The admissible cone for the complete stress and the complete shear of the base flow | `exists_admissible`, `exists_targetCone` | formalized |
| [`TruncatedBase.lean`](TruncatedBase.lean) | The base expansion truncated after finitely many orders | `error_finiteJetRate`, `velocity_origin`, `exists_stressForce_ge`, `exists_residual_ge` | formalized |
| [`ExplicitSlots.lean`](ExplicitSlots.lean) | An explicit radius for the pulse slots | `common_radius`, `explicitSlotSystem_radius_eq`, `Ioc_subset_radii_subset_Ioo` | sharper |
| [`SlotDepth.lean`](SlotDepth.lean) | The first pulse band for the explicit slot radius | `prepared_numbers`, `prepared_band_lower`, `nonempty_prepared` | numbers |
| [`SmallDivisor.lean`](SmallDivisor.lean) | The small-divisor bound with the constants $3/2+\sqrt2$ and $1+2\sqrt2$ | `abs_inv_radialSymbol_le_sharp`, `abs_inv_timeSymbol_le_sharp`, `not_forall_abs_inv_radialSymbol_le_max`, `not_forall_abs_inv_timeSymbol_le_max`, `abs_inv_radialSymbol_le` | sharper |
| [`TorusInverse.lean`](TorusInverse.lean) | The torus inverse loses at most four derivatives | `inverse_finiteJets_four`, `summable_weight_rpow_inv_iff` | sharper |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to each other and to earlier ones | `exists_truncated_eq_heat_of_curve`, `exists_truncated_cylinder`, `three_lt_coneSize_of_choices`, `exists_stress_value_sub_le` | elementary |

To build this part of the library:

`lake build NavierStokesLeiRen`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html), the questions about the blowup and the theorems that answer them
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-leiren)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [Robustness](../Robustness/README.md) and [Quantitative](../Quantitative/README.md), the libraries whose objects these statements use
