# The unforced Euler blowup against a dissipation of lower order

Level 6 is the unforced blowup of the Euler equations, and level 7 is a blowup of the Navier–Stokes equations with a force. What lies between them? A natural candidate is the equation

$$
\partial_tu+(u\cdot\nabla)u+\nabla p=-\nu(-\Delta)^su,\qquad\mathrm{div}\thinspace u=0\quad\text{on }\mathbb{R}^3,\qquad0<s<1,\quad\nu>0,
$$

without force, for which we know no blowup theorem from smooth data of finite energy. Here $s$ is the exponent of the Laplacian and $2s$ the order of the dissipation. In this folder we ask what the term $-\nu(-\Delta)^su$ does to the construction of level 6, and what of the blowup survives it.

We should say right away what kind of results these are. No theorem here proves that a solution of an equation with a dissipation of positive order and $\nu>0$ blows up, and none constructs a solution of such an equation.

For the damping $-\kappa u$, the dissipation of order zero, the blowup survives when $\kappa T^\ast<1$, with $T^\ast$ the Euler lifespan of the datum. The comparison theorems carry each finite gradient level of the Euler blowup over to solutions of nearby dissipative equations, but they take those solutions as a hypothesis. And the scale statements compare numbers: the damping of the wave packets of level 6 against their growth. Every theorem is known mathematics or elementary once the definitions are fixed, and the library changes no module of the other libraries.

Put differently, we're asking, as directly as we can, how far the Euler blowup is from a viscous one. At the level of the scales the answer leans one way: in the leading model of a packet, the damping of a late packet exceeds every growth that its parent can give, under two hypotheses that we state below. Of the questions in [`Questions.NavierStokes`](../../Questions/NavierStokes.lean), the folder answers `unforced` and `perturbation`, with its headline theorems carrying the tag `answers` of [`Questions.Answers`](../../Questions/Answers.lean), and one scale statement of `ScaleBudget.lean` also bears on `zoom`.

## What we prove

A flow, or solution, is a `Flow` of [`Flow.lean`](Flow.lean): a smooth solution of the Euler equations with a source, in the class of level 6. All its derivatives are square integrable, it is continuous in time in every Sobolev norm on the closed interval, and the equation holds at every point of space for the interior times.

The pressure enters through its gradient, a field whose $L^2$ class lies in the closed span of the gradients of smooth compactly supported functions (`gradientSpace`), and a scalar pressure is not part of a `Flow`. Weak solutions are not considered. "A solution on $[0,S]$", or "given on an interval", means that such a `Flow` on the closed interval is assumed. Its existence is a hypothesis wherever the text does not say that it is constructed.

The norm $\lVert\cdot\rVert_{H^3}$ is `tensorNorm 3`, the sum of the $L^2$ norms of the derivative tensors of order at most three. A datum of the class is a smooth divergence-free field all of whose derivatives are square integrable. A finite Euler lifespan $T^\ast$ (`EulerOrdinarySobolev.FiniteLifespan`) is a time $T^\ast>0$ such that the datum has a smooth Euler solution on $[0,S]$ for every $0<S<T^\ast$ and on no $[0,S]$ with $S>T^\ast$. The datum of level 6 has one, with $T^\ast\leq1$.

- **The blowup survives a weak damping.** Let a datum have a finite Euler lifespan $T^\ast$, and let $0\leq\kappa$ with $\kappa T^\ast<1$. A change of time and of amplitude turns the Euler solutions from the datum into solutions of the damped equation $\partial_tw+(w\cdot\nabla)w+\nabla q=-\kappa w$. Their gradients exceed every bound before the time

  $$
  T_\kappa=-\frac{\log(1-\kappa T^\ast)}{\kappa}\quad(\kappa\neq0),\qquad T_0=T^\ast,
  $$

  which is `Euler.dampedTime κ T*` (`exists_damped_gradient_gt`), and no solution from the datum exists on $[0,T_\kappa]$ ([`not_exists_damped_flow`](Damped.lean)). The Euler solutions of nearby data turn into damped flows with large gradients too, and these flows exist (`exists_damped_gradient_gt_of_close_datum`).
- **Residual stability.** If a reference flow solves the equation of a solution $V$ up to a residual of size $r$ at every time, and the data differ by $\varepsilon$ in $H^3$, then $V$ stays within $(640\varepsilon+3200r)e^{3CT}$ of the reference in $H^3$ on $[0,T]$, as long as this number is at most $1/2$ (`Flow.IsDissipative.h3_le_of_residual`). Here $C$ is the stability constant of a bound for the reference.
- **Small viscosity.** For every datum with a finite Euler lifespan and every level $G$ there are $0<S<T^\ast$, a point $x$ and $\varepsilon_0>0$, and for every dissipation operator $\mathcal L$ a threshold $\nu_0>0$, such that every solution on $[0,S]$ of $\partial_tv+(v\cdot\nabla)v+\nabla p=-\nu\mathcal Lv$ with $0\leq\nu\leq\nu_0$, from a datum within $\varepsilon_0$ in $H^3$, has $\lVert\nabla v(S,x)\rVert>G$ ([`exists_gradient_gt_of_small_viscosity`](Vanishing.lean)). The same holds for the datum of level 6 (`initialDatum_gradient_gt_of_small_viscosity`), and for the fractional Laplacian with $S$, $x$, $\varepsilon_0$ common to all exponents $0<s<1$ (`initialDatum_gradient_gt_of_small_viscosity_fractional`).
- **Close to the damping.** Every finite gradient level of the damped blowup survives every dissipation in which the damped flow has a small residual (`exists_gradient_gt_of_close_to_damping`), and in particular $\kappa(1+\delta\mathcal Q)$ for small $\delta$ (`exists_gradient_gt_of_damping_add`). For $\mathcal Q=-\Delta$ and $\kappa>0$ these are the Navier–Stokes equations with the damping $\kappa$ and the viscosity $\kappa\delta$.
- **Small order.** The same holds for the fractional Laplacian of small exponent $s$, with a coefficient $\nu$ in the window $\lvert\nu-\kappa s/(2\pi)\rvert\leq\gamma_0s$ ([`exists_gradient_gt_of_small_order`](SmallOrder.lean)), and in the standard normalization with a coefficient $\mu$ of $(-\Delta)^s$ in the fixed window $\lvert\mu-\kappa\rvert\leq\gamma_1$ ([`exists_gradient_gt_of_small_order_normalized`](Normalization.lean)). More generally it holds for families of jump kernels whose far mass dominates (`exists_gradient_gt_of_farMassDominates`, `exists_gradient_gt_of_farMass_le`).
- **Nearby data without dissipation.** For every datum with a finite Euler lifespan and every level $G$ there are $0<S<T^\ast$, a point $x$ and $\varepsilon_0>0$ such that every datum of the class within $\varepsilon_0$ in $H^3$ has a smooth Euler solution on $[0,S]$ with $\lVert\nabla v(S,x)\rVert>G$ (`exists_gradient_gt_of_close_datum`, and for the datum of level 6 `initialDatum_gradient_gt_of_close_datum`). Here the existence is part of the conclusion (`hasEulerEvolution_of_close`).
- **The reduction.** If solutions from data near a datum have gradients above every bound on intervals inside $[0,T]$ (`HasStages`), no solution from the datum exists on the closed interval $[0,T]$ (`not_exists_flow_of_stages`). The premise holds for $\nu=0$ and every datum with a finite Euler lifespan (`hasStages_of_finiteLifespan`, `not_exists_flow_of_finiteLifespan`) and for the damping (`hasStages_damped`).
- **The scales.** At the wavenumbers of the packets of level 6 the damping exponent $\nu tK_j^{2s}$ of a Fourier mode outgrows the scale parameter (`tendsto_dampingExponent_div_scale`), the shear of the parent and every fixed power of the parent frequency ([`ScaleBudget.lean`](ScaleBudget.lean)). In the leading amplitude equation of a packet the damping then wins against every growth that a parent with a gradient of the size of its shear can give, when the damping rate has the lower bound that a lower bound for the transported normal would give (`eventually_amplitude_le`). Both bounds are hypotheses.

The comparison theorems (residual stability, small viscosity, close to the damping, the damping plus a small multiple, far mass dominates, small order) take the solution of the dissipative equation as a hypothesis. In the library such a solution is constructed only for $\nu=0$ and for the damping. The theorems on nearby data for $\nu=0$ and for the damping include the existence of the solution in their conclusion. The scale statements and the amplitude equation are about sequences of numbers and one ordinary differential equation, the leading model of a packet, and no theorem ties them to a solution of a dissipative equation.

## Comparison with the original result

Our starting point is the unforced blowup of level 6:

OpenAI, *Finite time blowup for the Euler equation*, [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).

We use its scales (5.3) and time widths (5.7) of Section 5.2, the bounds (3.17), (4.12) and (4.22), the localization condition (4.5), and the reduction of §6.2, which we apply to the dissipative equation. The comparison of a viscous flow with a smooth inviscid one is classical (Kato; Constantin), and so is the persistence of existence under perturbation (Kato; Majda and Bertozzi, Chapter 3).

The question of how much dissipation a cascade of layers can carry has been asked for forced layer cascades by D. Córdoba, L. Martínez-Zoroa and F. Zheng ([arXiv:2407.06776](https://arxiv.org/abs/2407.06776), Section 1.2) and by F. Santibáñez-Leal ([doi:10.5281/zenodo.24231927](https://doi.org/10.5281/zenodo.24231927), Theorem 3.1 and Remark 3.2, not refereed). That the dissipation rate of a layer must stay below its growth rate, and that a cascade whose frequencies exceed every power of its gradients carries no positive order, is stated in the first for forced layer cascades and in the second under the assumptions (A0) to (A5) of the note.

The first subtlety is existence. That solutions of the dissipative equation exist for a short time is known on paper, but the repository has no existence theory for an equation with a dissipation of positive order. For such an equation with $\nu>0$, the theorems on finite gradient levels do not say that the solution exists up to the time $S$ at which the gradient is read. For $\nu=0$ and for the damping they do (`exists_gradient_gt_of_close_datum`, `exists_damped_gradient_gt_of_close_datum`).

The second is that the theorems on gradient levels are not blowup theorems. For every $G$ they give thresholds that depend on $G$: the coefficient $\nu_0$, the exponent $s_0$, the neighbourhood $\varepsilon_0$ and the time $S$. No equation with a dissipation of positive order and a positive coefficient is shown to reach every level. The damping with $0\leq\kappa$, $\kappa T^\ast<1$ does reach every level. The thresholds are not computed.

The theorems on the Euler solutions of nearby data say nothing about the lifespans of those data beyond the time $S$. Whether the nearby data blow up is not decided, and no blowup time or rate is compared. They are the persistence of existence and the continuous dependence of the classical local theory before the blowup time.

The third is what the scale statements say. They are arithmetic on the sequences (5.3) and on one ordinary differential equation. They say that in the leading amplitude equation the damping of a late packet exceeds every growth that the gradient of its parent can give, when that gradient is at most $Gh_j$ and the transported normal is bounded below by a fixed power of the parent frequency. These are two hypotheses. In the model the damping factor of a packet whose wavenumber at time zero is $K$ is $\exp(-\nu\int_0^t(K\lvert m(r)\rvert)^{2s}\thinspace dr)$, which equals $e^{-\nu tK^{2s}}$ when $\lvert m\rvert=1$ throughout and not in general.

The statements do not say that the solution of the dissipative equation from the datum of level 6 stays regular, and they are no theorem that a dissipation of positive order excludes every adaptation of the construction. Except `order_le_of_budget` and `tendsto_mean_majorant_of_budget` they are not statements about other scales, none is about another construction, and no limit is uniform as $\nu$ or $s$ tends to zero. That the damped amplitude equation is the leading equation of a packet under $-\nu(-\Delta)^s$ is a paper computation, exact for a plane wave on a linear flow (the waves of Craik and Criminale), and it is not formalized.

The last is the fractional Laplacian itself. It is an instance of `Dissipation` as the singular integral of the kernel $\lvert z\rvert^{-(3+2s)}$, $0<s<1$, without its normalizing constant. On the smooth fields it is the Fourier multiplier with the symbol $(J/2)\lvert\xi\rvert^{2s}$, where $J$ is `gagJ 3 s e` and $J>0$ (`Dissipation.fourier_fractional`), and it is symmetric (`Dissipation.inner_ofLevyKernel_comm`). No operator $(-\Delta)^s$ is defined: the statements are about the symbol, for the fields at which the singular integral converges absolutely in $L^2$.

We prove that $J/2=(2\pi)^{2s}C_s$, with $C_s$ (`fracConstant s`) the integral $\int(1-\cos(z\cdot e))\lvert z\rvert^{-(3+2s)}\thinspace dz$ at a unit vector $e$, that $C_s>0$, and that $sC_s\to2\pi$ as $s\to0+$ ([`Normalization.lean`](Normalization.lean)). The value $C_s=\pi^{3/2}\lvert\Gamma(-s)\rvert/(4^s\Gamma(3/2+s))$ is not formalized, and neither is $(-\Delta)^s$ as an operator on its domain $H^{2s}$. The singular integral converges absolutely in $L^2$ only on a smaller space, so that needs another construction.

The theorem on small order of `SmallOrder.lean` is about the coefficient $\nu$ of the singular integral in the window $\lvert\nu-\kappa s/(2\pi)\rvert\leq\gamma_0s$, which tends to zero with $s$. `Normalization.lean` restates it with the coefficient $\mu=\nu\cdot$ `fracConstant s` of the multiplier $(2\pi\lvert\xi\rvert)^{2s}$ in a fixed window $\lvert\mu-\kappa\rvert\leq\gamma_1$. In both forms the solution is a hypothesis. The convergence of $(s/(2\pi))\mathcal L_s$ to the identity is proved in the word energies along compact families of smooth fields, not in an operator norm. For `exists_gradient_gt_of_close_to_damping`, the hypothesis on the residual is proved in Lean for the operators $1+\delta\mathcal Q$ (for $\delta=0$ the damping itself) and for the jump operators of `SmallOrder.lean`.

## Comparing with a flow that blows up

The main tool is a comparison. Two smooth solutions whose data are close stay close in $H^3$ for as long as one of them is under control, and the $H^3$ norm bounds the gradient at every point. The two solutions need not solve the same equation. The reference solves the equation of the other one up to a residual, and only the size of that residual enters; the dissipation of the difference has a sign and is dropped. So a gradient level that the reference reaches at one time and point is reached there by every solution whose datum and equation are close enough.

The reference is the Euler solution of a datum with a finite lifespan, whose gradient exceeds every bound before the blowup time. Its residual in the equation with the dissipation $\nu\mathcal L$ is $\nu\mathcal Lu$, which is small for small $\nu$. Read the other way, the same comparison bounds the gradients of all solutions near a solution that exists on a closed interval. So if solutions from nearby data have gradients above every bound, no solution from the datum exists on that interval. This is the reduction of §6.2 of the Euler paper, for the dissipative equation.

The damping is removed exactly by a change of time and of amplitude. If $u$ solves the Euler equations, then

$$
w(t)=e^{-\kappa t}u(\tau(t)),\qquad\tau(t)=\frac{1-e^{-\kappa t}}{\kappa},
$$

solves $\partial_tw+(w\cdot\nabla)w+\nabla q=-\kappa w$ from the same datum ($\tau(t)=t$ for $\kappa=0$). For $\kappa T^\ast<1$ the clock $\tau$ reaches $T^\ast$ at the finite time $T_\kappa$, and before it the factor $e^{-\kappa t}$ is at least $1-\kappa T^\ast$, so the gradient of $w$ exceeds every bound before $T_\kappa$. For $\kappa T^\ast\geq1$ the damped solution from the datum is global, since the change of time never reaches $T^\ast$; this folder states nothing there, and [`Relax/DampedEuler.lean`](../Relax/DampedEuler.lean) proves it in its own class (`Euler.EulerSingularity.damped_global`). The damped flow is then itself a reference: for the dissipation $\kappa(1+\delta\mathcal Q)$ its residual is $\kappa\delta\mathcal Qw$, which is small for small $\delta$.

Small order works in the same way. The kernel $\lvert z\rvert^{-(3+2s)}$ has the mass $2\pi/s$ on the jumps of length at least one, which grows without bound as $s\to0+$, while its second moment on the shorter jumps stays bounded. A jump operator splits into the short jumps, the mass of the long jumps times the identity, and an average of translates over the long jumps. When the far mass dominates, the first and the last part are small against the second, so the operator divided by its far mass tends to the identity along compact families of smooth fields. The hypodissipative equation with $\nu$ close to $\kappa s/(2\pi)$ is then close to the Euler equations with the damping $\kappa$.

The scales show what a dissipation of positive order is up against. In the linear equation $\partial_tu=-\nu(-\Delta)^su$ a Fourier mode of wavenumber $K>0$ is multiplied by $e^{-\nu tK^{2s}}$. The construction of level 6 uses the scales (5.3),

$$
x_j=j^2x_{j-1},\qquad\log k_j=\frac{x_{j-1}}{j^2},\qquad\log\ell_j^{-1}=\frac{x_{j-1}}{j^{7/2}},\qquad\log h_j=\frac{x_{j-1}}{j^5},
$$

and the packet of the stage $j$ oscillates at time zero with the wavenumber $K_j=k_j/\ell_j$. Its logarithm is at least the scale parameter divided by the square of the stage index, and the scale parameter grows faster than every power of the stage index. So every positive power $K_j^{2s}$ outgrows the scale parameter, the shear of the parent and every fixed power of the parent frequency, while the construction bounds the growth of the packet of stage $j$ from below by a factor that is exponential in its scale parameter.

In the amplitude equation of a packet, $v'=-Mv+2(m\cdot Mv/\lvert m\rvert^2)m-dv$ with the damping rate $d(t)=\nu(K\lvert m(t)\rvert)^{2s}$, the damping is an integrating factor, so it changes the size of the amplitude and not its direction.

## How the proof is organized

The comparison and the reduction are in [`Vanishing.lean`](Vanishing.lean), the damped reference in [`Damped.lean`](Damped.lean), small order in [`SmallOrder.lean`](SmallOrder.lean) and [`Normalization.lean`](Normalization.lean), and the scales in [`ScaleBudget.lean`](ScaleBudget.lean) and [`Amplitude.lean`](Amplitude.lean). The names below are relative to the namespace `NavierStokes.Hypo`.

| Step | Main result |
|---|---|
| Euler flows with a source, and the $H^3$ stability of their difference | `Flow.h3_stability` |
| Dissipation operators and the dissipative equation | `Dissipation`, `Flow.IsDissipative` |
| Residual stability | `Flow.IsDissipative.h3_le_of_residual` |
| Gradient levels for a small coefficient | `exists_gradient_gt_of_small_viscosity` |
| The reduction | `not_exists_flow_of_stages` |
| The damped Euler flow | `Flow.damped`, `not_exists_damped_flow` |
| Dissipations close to the damping | `exists_gradient_gt_of_close_to_damping` |
| The fractional Laplacian as a jump operator, and its symbol | `Dissipation.fractional`, `Dissipation.fourier_fractional` |
| Averages of translates | `tendsto_integral_smul_translation` |
| Small order | `exists_gradient_gt_of_small_order` |
| The constant of the fractional Laplacian | `tendsto_mul_fracConstant` |
| The scales against the damping of a Fourier mode | `tendsto_dampingExponent_div_scale` |
| The amplitude equation of a packet | `eventually_amplitude_le` |

The scale statements use the notation of level 6. $x_{j-1}$, $k_j$, $\ell_j$ and $h_j$ are the scale parameter, the frequency, the localization length and the shear of the stage $j=J+n$ of the construction (`scaleSequence`, `frequency`, `supportScale`, `shear` of [`Euler/Construction/Scales/Source/`](../../Euler/Construction/Scales/Source)), and $K_j=k_j/\ell_j$ is the wavenumber of its packet at time zero. At a later time the leading wavenumber of the packet is $K_j\lvert m(t)\rvert$, with $m$ the transported normal and $\lvert m(0)\rvert=1$. No theorem here bounds $m$.

`Flow` generalizes `EulerOrdinarySobolev.Evolution` by a source, and `Flow.h3_stability` is `EulerOrdinarySobolev.Evolution.h3_stability` with the term of the sources carried along. [`Relations.lean`](Relations.lean) proves the statement of the Euler theorem again from `Flow.h3_stability`, with the command `recovers`, which adds no declaration. That module also proves again the statement of `exists_gradient_gt_of_close_datum` from `exists_gradient_gt_of_small_viscosity` at the coefficient zero, the first scale limit from the limit with a loss at $C=0$, and the quadratic form `Dissipation.inner_fractional_eq_fourierSq` from the operator identity `fourier_levyIntegral`.

The folder sits next to other libraries in a few places. The lemmas about the difference of two flows repeat those of [`Euler/LocalTheory/Evolution/Difference.lean`](../../Euler/LocalTheory/Evolution/Difference.lean) for the larger class, and deriving the Euler lemmas from them would need an edit of that module. `Flow.damped` is the change of time of [`Relax/DampedEuler.lean`](../Relax/DampedEuler.lean) in the class of the local theory; that module works in the class of the Comparator statements and proves the exact lifespan of the damped equation there. `Dissipation.ofKernel` uses the convolution operator of the PDE library, while `Dissipation.ofLevyKernel` is built on the smooth fields, and for an even integrable kernel $k\geq0$ the two are the same operator (`Dissipation.ofKernel_eq_ofLevyKernel`).

`FourierSymbol.lean` imports `FracLaplacian.lean`, the PDE library and `Questions.NavierStokes` (for its tag) only. It uses the Gagliardo–Fourier identity of the PDE library (`gagDouble_eq_gagJ_mul_fourierSq`) and does no Fourier analysis of its own. `FourierMultiplier.lean` uses the Fourier transform of a translate of the PDE library (`fourier_translateL2`) and proves the evaluation of a Bochner integral with values in $L^p$ itself (`coeFn_integral_ae_eq`; the PDE library has the case of the convolution, `PDE.Analysis.convolutionL2CLM_ae_eq`). `Normalization.lean` uses the Fourier transform of the Gaussian of Mathlib and `integrable_polynomial_gaussian` of the PDE library. `TranslateAverage.lean` depends only on the translations of [`Euler/Analysis/Lp/Translation.lean`](../../Euler/Analysis/Lp/Translation.lean), on Mathlib and, for its tag, on `Questions.NavierStokes`.

Every theorem of the folder depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Navigating the formalization

The names are relative to the namespace `NavierStokes.Hypo`.

| File | Contents | Main theorems |
|---|---|---|
| [`ScaleBudget.lean`](ScaleBudget.lean) | The scales of the unforced Euler blowup against the linear damping of a Fourier mode | `tendsto_dampingExponent_div_scale`, `tendsto_scale_sub_dampingExponent`, `tendsto_dampingExponent_div_shear_mul_scale`, `tendsto_dampingExponent_div_scale_of_loss`, `tendsto_dampingExponent_sub_growth`, `tendsto_dampingRate_div_sqrt_shear`, `tendsto_wavenumber_mul_timeWidth_pow`, `one_le_constructionScales_stage`, `one_le_constructionScales_base`, `constructionScales_overdamped`, `tendsto_log_rpow_div_scale`, `tendsto_log_rpow_div_scale_atTop`, `order_le_of_budget`, `tendsto_mean_majorant_of_budget` |
| [`Amplitude.lean`](Amplitude.lean) | The amplitude equation of a packet with a damping | `IsDampedAmplitude.smul_exp`, `IsDampedAmplitude.of_undamped`, `IsDampedAmplitude.norm_le`, `eventually_amplitude_le` |
| [`Flow.lean`](Flow.lean) | Euler flows with a source, and the $H^3$ stability of the difference of two of them | `Flow`, `Flow.ofEvolution`, `Flow.h3_stability`, `Flow.restrict` |
| [`Dissipation.lean`](Dissipation.lean) | Dissipation operators on smooth square-integrable fields | `Dissipation`, `Dissipation.zero`, `Dissipation.id`, `Dissipation.laplacian`, `Dissipation.ofMultiplier`, `Dissipation.ofKernel`, `Dissipation.truncatedFractional`, `Dissipation.add`, `Dissipation.smul`, `Flow.IsDissipative`, `Dissipation.ext`, `Flow.IsDissipative.wordEnergy_residual` |
| [`FracLaplacian.lean`](FracLaplacian.lean) | Dissipation by jumps with a Lévy kernel, and the fractional Laplacian $(-\Delta)^s$, $0<s<1$ | `levyIntegral`, `norm_secondDifference_le`, `inner_levyIntegral`, `inner_levyIntegral_comm`, `Dissipation.ofLevyKernel`, `Dissipation.inner_ofLevyKernel`, `Dissipation.fractional`, `Dissipation.fractional_toLp`, `levyIntegral_of_integrable`, `levyIntegral_eq_smul_sub_convolution`, `Dissipation.ofLevyKernel_eq_ofKernel`, `Dissipation.ofKernel_eq_ofLevyKernel`, `Dissipation.truncatedFractional_eq_ofLevyKernel` |
| [`Vanishing.lean`](Vanishing.lean) | What of the Euler blowup survives a dissipation: finite gradient levels, and a reduction | `Flow.IsDissipative.h3_le_of_residual`, `Flow.IsDissipative.norm_fderiv_ge_of_residual`, `Flow.exists_gradient_gt_of_residual`, `Flow.IsDissipative.exists_gradient_gt_of_close`, `exists_gradient_gt_endpoint`, `exists_gradient_gt_of_small_viscosity`, `initialDatum_gradient_gt_of_small_viscosity`, `initialDatum_gradient_gt_of_small_viscosity_fractional`, `Flow.IsDissipative.norm_fderiv_le_of_close`, `HasStages`, `not_exists_flow_of_stages`, `hasStages_of_finiteLifespan`, `not_exists_flow_of_finiteLifespan`, `hasEulerEvolution_of_close`, `exists_gradient_gt_of_close_datum`, `initialDatum_gradient_gt_of_close_datum` |
| [`Damped.lean`](Damped.lean) | The damped Euler flow as a reference: dissipations close to the damping | `hasStages_damped`, `not_exists_damped_flow`, `exists_damped_gradient_gt_of_close_datum`, `Flow.damped`, `Flow.exists_damped_of_evolution`, `exists_damped_gradient_gt`, `exists_gradient_gt_of_close_to_damping`, `exists_gradient_gt_of_damping_add` |
| [`FourierMultiplier.lean`](FourierMultiplier.lean) | The singular integral of a Lévy kernel is a Fourier multiplier | `levySymbol`, `fourier_levyIntegral`, `coeFn_integral_ae_eq`, `integrable_mul_one_sub_cos`, `abs_levySymbol_le`, `levySymbol_fracKernel`, `Dissipation.fourier_ofLevyKernel`, `Dissipation.fourier_fractional`, `inner_levyIntegral_eq_sum_integral`, `Dissipation.inner_ofLevyKernel_eq_sum_integral`, `Dissipation.inner_fractional_eq_sum_integral` |
| [`FourierSymbol.lean`](FourierSymbol.lean) | The quadratic form of the fractional Laplacian on the Fourier side | `componentLp`, `lintegral_fracKernel_eq_fourierSq`, `Dissipation.ofReal_inner_ofLevyKernel`, `inner_levyIntegral_fracKernel`, `Dissipation.inner_fractional_eq_fourierSq`, `Dissipation.inner_fractional_eq_integral`, `gagJ_div_two_pos`, `integral_fracKernel_mul_one_sub_cos` |
| [`Normalization.lean`](Normalization.lean) | The constant of the fractional Laplacian, and small order in the standard normalization | `fracSymbol`, `fracConstant`, `integral_fracKernel_eq_fracConstant_mul`, `integral_fracKernel_mul_one_sub_cos_inner`, `Dissipation.fourier_fractional_eq_fracConstant_mul`, `Flow.IsDissipative.fourier_source_fractional`, `Dissipation.inner_fractional_eq_fracConstant_mul`, `eventually_sqrt_wordEnergy_fractional_normalized_le`, `integral_levySymbol_mul_gaussian`, `integral_mul_one_sub_gaussian_mem_Icc`, `tendsto_mul_fracSymbol`, `tendsto_mul_fracConstant`, `exists_gradient_gt_of_small_order_normalized`, `initialDatum_gradient_gt_of_small_order_normalized` |
| [`Relations.lean`](Relations.lean) | How the statements of this folder relate to each other and to level 6 | the four `recovers` statements above |
| [`SmallOrder.lean`](SmallOrder.lean) | Small order: jump operators whose far mass dominates, and the fractional Laplacian as $s\to0$ | `farMass`, `nearMoment`, `levyIntegral_eq_near_add_far`, `norm_smul_levyIntegral_sub_smul_le`, `FarMassDominates`, `eventually_sqrt_wordEnergy_levy_le`, `exists_gradient_gt_of_farMassDominates`, `exists_gradient_gt_of_farMass_le`, `farMass_fracKernel`, `nearMoment_fracKernel`, `farMassDominates_fracKernel`, `eventually_sqrt_wordEnergy_fractional_sub_le`, `exists_gradient_gt_of_small_order`, `initialDatum_gradient_gt_of_small_order` |
| [`TranslateAverage.lean`](TranslateAverage.lean) | Averages of translates in $L^2(\mathbb{R}^3)$ | `tendsto_inner_translation`, `norm_integral_smul_translation_sq_le`, `tendsto_integral_smul_translation`, `eventually_norm_integral_smul_translation_le` |

To build this part of the library:

`lake build NavierStokesHypo`

## Further reading

- [Level 7 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-7.html)
- [What changes the blowup: without a force](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/what-changes.html#unforced)
- [How the results of the further libraries fit together](https://lean-dojo.github.io/BlowupZoo/proofs/openai-navier-stokes/notes.html#fit-folder-hypo)
- [Comparison of the level 7 theorem with the original](https://lean-dojo.github.io/BlowupZoo/sheets/level-7.pdf)
- [Level 6: the unforced Euler blowup](../../Euler/README.md), the construction whose scales are compared here
- [Level 7: the forced Navier–Stokes equations](../README.md)
- [Relax](../Relax/README.md), with the damped Euler equation in the class of the comparator statements
