# A priori estimates and lower bounds for the force

How large does a force have to be to make a flow from rest blow up? Level 7 builds a smooth force for which the Navier–Stokes equations

$$
\partial_t u+(u\cdot\nabla)u-\nu\Delta u+\nabla p=f,\qquad \mathrm{div}\thinspace u=0,\qquad u(0,\cdot)=0,
$$

have a solution whose speed is unbounded as $t$ approaches $1$. A small force cannot do this. Classical a priori estimates keep the speed of a smooth flow from rest bounded when its force is small, and read backwards they say how large the force of a blowup must be.

In this folder we prove such estimates for smooth solutions of the forced equations on $\mathbb{R}^3$ whose velocity slices are supported in one compact set, and deduce lower bounds that the force of every flow with the properties of Theorem 1.1 (`NavierStokesR3.ProblemStatement.CandidateProperties`) satisfies. Nothing here uses the construction of level 7. The statements hold for every such flow and every admissible force of its velocity, the constructed one included.

This is known mathematics, formalized: Leray's argument for the Dirichlet energy of the unforced equations, here with a force. The interesting bit is the form of the answer. The bound is on a product of two norms of the force, and this product does not change under the parabolic scaling of the equations. Each norm alone can be made small by a parabolic rescaling of a blowup, but the product cannot.

## What we prove

Write

$$
F_1=\int_0^1\lVert f(t)\rVert_2\thinspace dt,\qquad F_2^2=\int_0^1\lVert f(t)\rVert_2^2\thinspace dt,
$$

with norms in $L^2(\mathbb{R}^3)$. Only the times $0\leq t\leq1$ enter. The main result, [`NavierStokesR3.Regularity.candidate_force_product_gt`](ForceBound.lean), says that every flow $(u,p,f,K)$ with the properties of Theorem 1.1 at a viscosity $\nu>0$ has

$$
\nu^5<36F_1^2F_2^2,\qquad\text{that is}\qquad\lVert f\rVert_{L^1(0,1;L^2)}\thinspace\lVert f\rVert_{L^2(0,1;L^2)}>\frac{\nu^{5/2}}{6}.
$$

The headline theorems carry the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean). They answer the question `force` of [`Questions.NavierStokes`](../../Questions/NavierStokes.lean): where the blowup needs the force, and how large the force must be. The statements on the Dirichlet energy answer the question `zoom`, and `force_product_dilate` is also tagged for the question `unforced`.

- **The constant of the proof.** The estimates give $864\nu^{10}\leq823543(F_1F_2)^4$ (`candidate_force_product_ge`). The number $1/6$ is a convenient strict weakening, using $6^4>823543/864$.
- **Every pressure gauge.** For every smooth $\psi$ with compact support in positive time, the strict bound holds for $f-\nabla\psi$ in place of $f$, with both integrals taken for $f-\nabla\psi$ (`candidate_force_product_gt_gauge`). The product itself is not gauge invariant.
- **The second factor alone.** $F_2^2>\nu^{5/2}/6$ (`candidate_forceL2Sq_gt`), because $F_1\leq F_2$ on a time interval of length one.
- **Every singular time.** Let $(u,p,f,K)$ have the properties of Theorem 1.1 with the singular time $T$ in place of one (`NavierStokesR3.BlowupAt ν T u p f K` of [`Relax/Scaling.lean`](../Relax/Scaling.lean), for every $T>0$), at a viscosity $\nu>0$. Then

  $$
  \nu^5<36\Big(\int_0^T\lVert f\rVert_2\Big)^2\int_0^T\lVert f\rVert_2^2,\qquad\nu^5<36\thinspace T\Big(\int_0^T\lVert f\rVert_2^2\Big)^2,
  $$

  and the second inequality says that $\lVert f\rVert_{L^2(0,T;L^2)}>\nu^{5/4}T^{-1/4}/\sqrt6$ ([`blowupAt_force_product_gt`](Lifetime.lean), `blowupAt_forceL2Sq_gt`). With the norm over all positive times this is a lower bound for the singular time, $T>\nu^5/(36\lVert f\rVert^4_{L^2((0,\infty);L^2)})$ (`blowupAt_lifetime_gt`).
- **A critical quantity.** Let $f$ be a smooth compactly supported force, $T,l>0$ and $f_l(t,x)=l^3f(l^2t,lx)$. The norms of $f_l$ on $[0,T/l^2]$ and those of $f$ on $[0,T]$ satisfy

  $$
  \Big(\int_0^{T/l^2}\lVert f_l\rVert_2\Big)^2=l^{-1}\Big(\int_0^T\lVert f\rVert_2\Big)^2,\qquad\int_0^{T/l^2}\lVert f_l\rVert_2^2=l\int_0^T\lVert f\rVert_2^2
  $$

  (`cumulativeForceNorm_dilate_sq`, `integral_l2Sq_dilate`), so the product is unchanged (`force_product_dilate`). The Lean identities hold for every field and every real $T$, with totalized spatial integrals and oriented interval integrals. In this sense the product is a critical quantity: its scaling is that of a critical norm when the interval is rescaled with the lifetime, but it is not itself a norm of a critical space.
- **The Dirichlet energy blows up.** For every flow of Theorem 1.1 the Dirichlet energy $Y(t)=\sum_i\int\lVert\partial_iu(t)\rVert^2$ is unbounded (`candidate_dissipation_unbounded`) and tends to infinity as $t\uparrow1$ (`candidate_dissipation_tendsto`), with the rate

  $$
  864\nu^7\leq823543\thinspace F_1^2\thinspace(1-t)\Big(Y(t)+\frac2\nu\int_t^1\lVert f\rVert_2^2\Big)^3
  $$

  for every $0\leq t<1$ (`candidate_dissipation_rate`). This is a lower bound of Leray type for the force-corrected Dirichlet energy, with the exponent $1/3$, where Leray's bound for the unforced equations has $1/2$.
- **A priori bounds.** Read forwards, the same estimates bound the speed (`exists_norm_le_of_small`). Fix $\nu>0$ and bounds $F$, $G$, $D$ with $823543(FG)^2<864\nu^{10}$. One constant bounds the speed on $[0,1)\times\mathbb{R}^3$ of every smooth flow from rest on $[0,1)$ with all velocity slices in one compact set and a force that is smooth with compact support on space-time (`RestFlow`), for which $F_1^2\leq F$, $F_2^2\leq G$ and $\int_0^1\sum_i\int\lVert\partial_if\rVert^2\leq D$. The fluid at rest is the only instance exhibited here with the smallness premise.

Each factor alone can be made small along the dilated copies of one flow, whose singular time is $T/l^2$; the product cannot. At singular time one the second factor cannot be small, by the bound $F_2^2>\nu^{5/2}/6$ above, but the first one can, on paper. [`Relax/Scaling.lean`](../Relax/Scaling.lean) has flows of Theorem 1.1, with singular time one, whose force is small in `mixedNorm 1 2` (`exists_small_force_supercritical`). For these smooth compactly supported forces its value is the integral over all times of the spatial $L^2$ norm (`mixedNorm_one_two` of [`Experiments/NormBridge.lean`](../Experiments/NormBridge.lean)), and $F_1$ is at most that value. This comparison is not formalized here.

## Comparison with the original result

The estimates are classical, in the manner of

J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934), 193–248,

here with a force. The class of flows is that of Theorem 1.1 of OpenAI, *Finite time blowup for Navier–Stokes*, [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf), whose Lemma 10.4 is the energy and dissipation bound of a flow with compact support in space.

The differential inequality we use is not Leray's. His is cubic in $Y$ and comes from the Sobolev inequality $\lVert u\rVert_6\leq C\lVert\nabla u\rVert_2$:

$$
Y'+\nu Z\leq C\nu^{-3}Y^3+\frac2\nu\lVert f\rVert_2^2.
$$

Ours is quartic in $Y$ and carries the energy, and it and its constants are those of this proof. Neither the classical cubic inequality nor Leray's rate $(T-t)^{-1/2}$ for the Dirichlet energy is proved here. Our rate is for $Y(t)+(2/\nu)\int_t^1\lVert f\rVert_2^2$, with the exponent $1/3$, and no rate for $Y$ alone is stated.

The bound is not a lower bound for a critical norm of the force, for instance of $L^{4/3}(0,T;L^2)$. Hölder's inequality in time gives $\lVert f\rVert^2_{L^{4/3}L^2}\leq F_1F_2$ on paper, which relates the product to that norm, but a lower bound for the product gives none for the norm. The small-force theorems in the critical classes $L^{4/3}(0,T;L^2)$, $L^2(0,T;\dot H^{-1/2})$ and $L^1(0,T;\dot H^{1/2})$ are not formalized here, and a comparison with them requires the precise theorem, its hypotheses and its constants. No comparison with the constants of published small-force theorems is made.

No existence, uniqueness or continuation theorem for a class of solutions is used or proved. The estimates are for given smooth flows with velocity slices in one compact set. "A force below the bound has a global smooth solution" is not stated, and no flow is extended beyond time one. The bounds are lower bounds that a blowup force must satisfy, not a threshold: a threshold as an infimum over forces, or its attainment, is not determined. A nonzero flow from rest that satisfies the smallness premise is not exhibited in Lean. Small smooth flows with their own residual as force are such flows, and the instance given is the fluid at rest.

The numerical coefficients are explicit and not optimal. The estimates give the polynomial bound with the constants $864$ and $823543$, and the uniform speed estimates use an existential constant. At a singular time other than one only the force bounds are stated, in [`Lifetime.lean`](Lifetime.lean). The unboundedness of the Dirichlet energy, its limit and its rate are stated at singular time one.

Finally, the two force integrals of this folder are written in their own notation. The bridge to the norms `mixedNorm 1 2` and `mixedNorm 2 2` of [`Relax/`](../Relax/README.md) is not in this folder. [`Experiments/NormBridge.lean`](../Experiments/NormBridge.lean) identifies the two notations over $(0,T)$ for continuous fields of compact support (`mixedNorm_two_two_Ioo`, `mixedNorm_one_two_Ioo`), and [`Experiments/InfimumBound.lean`](../Experiments/InfimumBound.lean) states the bounds of `Lifetime.lean` in the mixed norms (`lt_mixedNorm`, `lt_mixedNorm_mul`). The scaling laws are proved in both notations and are not derived from each other.

## From a small force to bounded speed

The argument runs forwards, as an a priori estimate for smooth flows from rest, and the force bound is its contrapositive. A flow from rest has only the energy that its force gave it:

$$
\lVert u(t)\rVert_2^2+2\nu\int_0^tY\leq\Big(\int_0^t\lVert f\rVert_2\Big)^2
$$

for $0\leq t<1$ (`RestFlow.energy_dissipation_le`). So the force bounds the energy and the time integral of the Dirichlet energy $Y$. The Dirichlet energy can grow fast only while it is large, and it cannot be large for long, because its time integral is bounded.

To make this quantitative we differentiate $Y$ in time and insert the equation. With $E=\int\lVert u\rVert^2$ and $Z=\int\lVert\Delta u\rVert^2$, the viscous term gives $-2\nu Z$, the pressure term vanishes because $u$ is divergence free, and

$$
Y'=-2\nu Z+2\int\langle\Delta u,(u\cdot\nabla)u-f\rangle.
$$

Young's inequality bounds twice the pairing with the force by $(\nu/2)Z+(2/\nu)\lVert f\rVert_2^2$. For the advection term, Ladyzhenskaya's inequality with constant one bounds $\lVert(u\cdot\nabla)u\rVert_2^8$ by $EY^4Z^3/27$, and the weighted inequality of arithmetic and geometric means splits the product into $(\nu/2)Z$ and a multiple of $\nu^{-7}EY^4$. The viscous term absorbs the two terms $(\nu/2)Z$, and we get

$$
Y'+\nu Z\leq\frac{7^7}{2^9\cdot3^3}\thinspace\nu^{-7}EY^4+\frac2\nu\lVert f\rVert_2^2
$$

(`exists_deriv_dissipation_le`). A bootstrap then gives $Y\leq4F_2^2/\nu$ on $[0,1)$ whenever $823543(F_1F_2)^4<864\nu^{10}$ (`RestFlow.dissipation_le_of_small`). For $y'\leq Ay^4+b$ the idea is that, as long as $y\leq2C$, the quartic term is at most $A(2C)^3y$, which is linear in $y$. Integrating gives $y(t)\leq C+8AC^3\int_a^ty$, and if $\int_a^ty\leq I$ with $8AC^2I<1$, the right side is less than $2C$, so $y$ never reaches $2C$.

A bound for $Y$ bounds $\int\lVert\Delta u\rVert^2$, by the inequality of the second level and Gronwall's inequality, and then the speed, by Ladyzhenskaya's and Morrey's inequalities (`RestFlow.norm_le_of_dissipation_le`). So a flow from rest whose force satisfies the smallness condition has bounded speed before time one (`RestFlow.norm_le_of_small`). A flow of Theorem 1.1 has unbounded speed. In Lean the last step has two parts: its Dirichlet energy is unbounded (`candidate_dissipation_unbounded`), so the premise of the bootstrap fails, that is, $864\nu^{10}\leq823543(F_1F_2)^4$ (`candidate_force_product_ge`). The same bootstrap started at a time $t_0<1$ gives the rate of the Dirichlet energy.

Every singular time reduces to singular time one. The parabolic dilation $u_l(t,x)=l\thinspace u(l^2t,lx)$, $f_l(t,x)=l^3f(l^2t,lx)$ maps a flow with singular time $T$ to a flow with singular time $T/l^2$ at the same viscosity, and $l=\sqrt T$ moves the singular time to one (`NavierStokesR3.blowupAt_dilate`). The product of the two force norms does not change, and the bound for the second factor alone follows from the Cauchy–Schwarz inequality in time.

## How the proof is organized

The entry file is [`ForceBound.lean`](ForceBound.lean), which assembles the argument, and [`Lifetime.lean`](Lifetime.lean) moves its force bounds to every singular time.

The notation of the Lean statements is $E=\int\lVert u\rVert^2$, $Y=\sum_i\int\lVert\partial_iu\rVert^2$ (`dissipation u`) and $Z=\int\lVert\Delta u\rVert^2$ (`palinstrophy u`). The name `dissipation` is that of the older library: $Y$ is the squared $L^2$ norm of the gradient of the velocity, the Dirichlet energy, and carries no factor $\nu$. "Slab" means that $u$ and $p$ are smooth on $[a,b]\times\mathbb{R}^3$, the slices of $u$ are supported in one compact set, and $u$ is divergence free and solves the equation at the interior time considered. "Flow from rest" is `RestFlow ν u p f K`: the properties of Theorem 1.1 without the support of the pressure, the support of the force in positive time, the energy bound and the blowup.

| Step | Main result |
|---|---|
| Derivatives of $Y$ and $Z$ on a slab | `hasDerivAt_dissipation`, `hasDerivAt_palinstrophy` |
| Ladyzhenskaya's inequality and the advection term | `integral_norm_pow_four_sq_le`, `advection_l2_pow_four_le` |
| The balance and the quartic inequality for $Y$ | `hasDerivAt_dissipation_navierStokes`, `exists_deriv_dissipation_le` |
| The second level, for $Z$ | `exists_deriv_palinstrophy_le` |
| Bootstrap and Gronwall's inequality | `le_two_mul_of_deriv_le_pow_four`, `le_mul_exp_of_deriv_le` |
| The energy bound from rest | `RestFlow.energy_dissipation_le` |
| A small force keeps $Y$ bounded | `RestFlow.dissipation_le_of_small` |
| A bounded $Y$ keeps the speed bounded | `RestFlow.norm_le_of_dissipation_le` |
| The force bound for every flow of Theorem 1.1 | `candidate_force_product_ge` |
| The force bound at every singular time | `blowupAt_force_product_gt` |

[`Relations.lean`](Relations.lean) checks how the statements relate. It reads `RestFlow.norm_le_of_small` backwards on the class `RestFlow`: every smooth flow from rest with speed unbounded as $t\uparrow1$ has $864\nu^{10}\leq823543(F_1F_2)^4$ (`RestFlow.force_product_ge_of_speedUnbounded`). From this and the other general statements it proves the statements of `candidate_force_product_ge`, `candidate_forceL2Sq_gt` and `NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le` again, with the command `recovers` of `Questions.Answers`, and an `example` checks that `candidate_force_product_gt` is `blowupAt_force_product_gt` at $T=1$. These restate earlier results and add no estimate.

Every theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Navigating the formalization

The theorems are in the namespace `NavierStokesR3.Regularity`.

| File | Contents | Main theorems | Kind |
|---|---|---|---|
| [`ForceBound.lean`](ForceBound.lean) | Necessary force bounds for every flow of Theorem 1.1 | `candidate_force_product_ge`, `candidate_force_product_gt`, `candidate_forceL2Sq_gt`, `candidate_force_product_gt_gauge`, `candidate_dissipation_unbounded`, `candidate_dissipation_rate`, `candidate_dissipation_tendsto`, `RestFlow.energy_dissipation_le`, `RestFlow.dissipation_le_of_small`, `exists_norm_le_of_dissipation_le`, `exists_norm_le_of_small`, `RestFlow.norm_le_of_dissipation_le`, `RestFlow.norm_le_of_small` | known mathematics, formalized; the product form and the constants of the force bounds are those of this proof; the statements for flows from rest are a priori estimates, and no solution is constructed |
| [`Lifetime.lean`](Lifetime.lean) | Necessary force bounds at every singular time | `blowupAt_force_product_gt`, `blowupAt_forceL2Sq_gt`, `blowupAt_lifetime_gt`, `force_product_dilate`, `cumulativeForceNorm_dilate_sq`, `integral_l2Sq_dilate`, `l2Sq_dilate` | elementary consequences of the row above: changes of variables, the dilation of `Relax/Scaling.lean`, monotonicity |
| [`Enstrophy.lean`](Enstrophy.lean) | The balance of the Dirichlet energy, an inequality for it, and the second level | `hasDerivAt_dissipation_navierStokes`, `exists_deriv_dissipation_le`, `hasDerivAt_palinstrophy_navierStokes`, `exists_deriv_palinstrophy_le` | known; the inequality for the Dirichlet energy is the quartic variant, with the energy, of the cubic enstrophy inequality |
| [`Ladyzhenskaya.lean`](Ladyzhenskaya.lean) | Ladyzhenskaya's inequality and the advection term on $\mathbb{R}^3$ | `integral_norm_pow_four_sq_le`, `integral_norm_pow_four_sq_le_dirichlet`, `advection_l2_pow_four_le`, `exists_partialDeriv_advection_l2_le`, `exists_norm_le_of_energies_le` | PDEAtlas contains scalar forms and vector energy forms; this module gives the coordinate-product form for arbitrary real inner product spaces, with elementary consequences |
| [`Calculus.lean`](Calculus.lean) | Derivative energies of smooth compactly supported fields on a slab | `hasDerivAt_dissipation`, `hasDerivAt_palinstrophy`, `temporalDerivative_partialField`, `sum_dirichlet_partialDeriv`, `integral_inner_lapField_pressureGradient`, `sum_integral_inner_partialField_lapField_pressureGradient` | elementary |
| [`Scalar.lean`](Scalar.lean) | Scalar differential inequalities for the regularity estimates | `le_two_mul_of_deriv_le_pow_four`, `le_two_mul_of_deriv_le_pow_four_of_pos`, `le_mul_exp_of_deriv_le`, `add_integral_le_of_deriv_add_le`, `le_of_pow_succ_le`, `abs_le_of_pow_eight_le`, `le_of_pow_four_le` | elementary |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to each other and to an earlier one | `RestFlow.force_product_ge_of_speedUnbounded` | relations between the statements; no new estimate |

To build this part of the library:

`lake build NavierStokesRegularity`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup: the force](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#force)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-regularity)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [Relax](../Relax/README.md), with the flows at every singular time and the mixed norms, and [Experiments](../Experiments/README.md), with the bridge between the two notations
