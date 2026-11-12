---
number: 11
slug: reading-off-the-blowup
title: Reading off the blowup
summary: The construction controls the amplitude of every parked layer, but the blowup theorem asks for pointwise facts about the solution at every time before T*. Comparing the gradient at two points half a wavelength apart along the growing wave turns the parked amplitudes into a lower bound, the shear of the layer below gives unbounded vorticity at the origin, and multiplying the temperature by a constant carries the result from the one buoyancy constant of the construction to every positive one.
phases: [readout]
---

::: plain
When the construction is finished there is a temperature, a flow, a smooth force and a sequence of numbers, the heights of a staircase. The theorem is a list of thirteen properties of the solution. Most of them are facts already proved about the construction. Two need a new argument: a lower bound on the temperature gradient at every moment before the blowup, and a vorticity that grows without bound.
:::

The tower of [Climbing the staircase](#/chapter/climbing-the-staircase) knows the size of every layer. Layer $m$ parks at time $t_m$, and from then on it sits near the origin as a plane wave whose gradient has an amplitude close to its flat value $A_m=|\Theta_m(t_m)|\,|\xi_m(t_m)|$, the product of its temperature amplitude and the length of its wave vector at the moment of parking. These amplitudes grow like a tower of powers. In the smallest staircase the gap law allows, $A_1$ is about $10^{23}$ and $A_2$ about $10^{124}$.

The blowup theorem [[BoussinesqBlowup.GradientBlowup]] [@fluid_lean] asks for something else. It asks for a point $x$ at which the gradient of the solution $\theta(\tau,\cdot)$ is large, at every time $\tau$ before $T^*$ and not only at the parking times. The solution at time $\tau$ is a sum of layers, and the gradient of a sum can be much smaller than the gradient of its largest term. The step from amplitudes to pointwise bounds is the {{c11.readout}}.

The readouts of this chapter are those of the planar tower. They belong to the original proof of the Boussinesq theorem, which is kept as the library `BoussinesqBlowupOriginal` in `BoussinesqBlowup/Original/` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)), and their declarations are named below with their files. The default proof takes the thirteen clauses from the affine-core theorem instead, as the last two sections of this chapter say. The statement, the staircase record and the rescaling are common to both proofs. They are in the default library, where the links of this chapter point.

It has two halves. For the gradient, the danger is a single layer, the one that grows during the current stage, whose gradient at the origin may point against the sum of the parked ones. Looking at a second point, half a wavelength away along the growing wave, removes the danger. For the vorticity, the readout looks only at the origin and only at the parking times, where the construction knows the shear of each layer. Around both sits bookkeeping: the thirteen clauses and where each is proved, a rescaling that moves the result from the buoyancy constant $\kappa=10^5$ of the construction to every $\kappa>0$, and the removal of the hypotheses under which the construction was proved.

## The statement

::: plain
For every buoyancy constant the theorem promises a blowup time, a staircase and a solution with thirteen properties. The staircase is a sequence of times climbing to the blowup time, each with a height, and the heights grow faster than any exponential. The gradient bound is stated in terms of these heights.
:::

A staircase for a time $T$ is a structure with two sequences and six properties. The Lean statement also defines the stage of a time $\tau$, the index of the last step at or before $\tau$:

```lean
-- from BoussinesqBlowup.Main
structure Staircase (T : ℝ) where
  t : ℕ → ℝ
  A : ℕ → ℝ
  t_zero : t 0 = 0
  t_strictMono : StrictMono t
  t_lt : ∀ n, t n < T
  t_tendsto : Tendsto t atTop (𝓝 T)
  A_pos : ∀ n, 0 < A n
  superexp : ∀ q : ℝ, ∀ᶠ n in atTop, A (n + 1) ≥ q ^ n * A n

namespace Staircase
@[expose]
def stage {T : ℝ} (S : Staircase T) (τ : ℝ) : ℕ := sSup {n | S.t n ≤ τ}
end Staircase
```

The times start at $0$, increase strictly, stay below $T$ and converge to it. The heights are positive, and `superexp` says that for every $q$, from some index on, $A_{n+1}\ge q^nA_n$. The ratio of consecutive heights must beat every geometric sequence. A geometric staircase fails this, and so does $A_n=e^{n^2}$, whose ratio $e^{2n+1}$ loses to $q^n$ once $q>e^3$. A double exponential such as $A_n=e^{e^n}$ passes. The {{c11.staircase}} is how the statement says how fast the gradient grows without committing to a formula. For $\tau\in[t_k,t_{k+1})$ the set $\{n: t_n\le\tau\}$ is $\{0,\dots,k\}$, so the stage of $\tau$ is $k$.

With $\kappa>0$ given, the statement asks for $T>0$, a staircase $S$ for $T$, and fields $\theta,p,f_\theta,u,f_u$ with thirteen properties. The table lists them in the order of the Lean statement, with the theorem that supplies each one for the construction.

| Clause | What it says | Supplied in the original proof by |
|---|---|---|
| 1 | $\theta$, $u$, $p$ smooth on $[0,T)\times\mathbb R^2$, $u$ divergence free, $u(t)$ and $\theta(t)$ square integrable, and the forced equations hold | `BoussinesqBlowup.designed_pair_solves` |
| 2 | $\theta(t)$ and $u(t)$ are odd | `BoussinesqBlowup.designed_pair_solves` |
| 3 | $f_\theta(t)$ and $f_u(t)$ are odd | `BoussinesqBlowup.designed_pair_solves` |
| 4 | the solution is in the Lipschitz class on $[0,T']$ for every $T'<T$ | `BoussinesqBlowup.designed_pair_solves` |
| 5, 6 | $\theta(0)$ and $u(0)$ have compact support | `BoussinesqBlowup.designed_pair_solves`, from `BoussinesqBlowup.designed_data` |
| 7, 8 | $f_\theta$ and both components of $f_u$ are smooth forces | `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` |
| 9 | for every $\tau\in[0,T)$ some $x$ has $\lvert\nabla\theta(\tau,x)\rvert\ge A_{{\rm stage}(\tau)}/2$ | `BoussinesqBlowup.SolutionConstruction.readout_grad` |
| 10 | $A_{{\rm stage}(\tau)}\to\infty$ as $\tau\uparrow T$ | `BoussinesqBlowup.SolutionConstruction.readout_grad` |
| 11 | $\lvert\theta\rvert\le M$ on $[0,T)\times\mathbb R^2$ | `BoussinesqBlowup.SolutionConstruction.theta_bounded` |
| 12 | for every $M$ there are times arbitrarily close to $T$ with a point where $\lvert\omega\rvert\ge M$ | `BoussinesqBlowup.SolutionConstruction.readout_vorticity` |
| 13 | a Lipschitz class solution with the same forces and data agrees with this one on $[0,T']$ | [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]] |

The first twelve are theorems of the original library: `designed_pair_solves` and `designed_data` in `BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`, `exists_velocity_force` in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`, `readout_grad` in `BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`, `theta_bounded` in `BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean` and `readout_vorticity` in `BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`. The default proof takes all thirteen clauses at $\kappa=1$ from the affine-core theorem, which also proves uniqueness through [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]].

A few words carry precise meanings. The gradient size in clause 9 is [[BoussinesqBlowup.gradSize]], the operator norm of the derivative of $\theta(\tau,\cdot)$ at $x$, which for a function on the plane is the length of its gradient. The vorticity in clause 12 is [[BoussinesqBlowup.curl2]], $\omega=\partial_0u_1-\partial_1u_0$. Oddness is [[BoussinesqBlowup.InClassP]]: $\theta(-x)=-\theta(x)$ and $u(-x)=-u(x)$. The limits are taken in the filter $\mathcal N_{<}(T)$ of sets that contain an interval $(T-\delta,T)$, so "tends to infinity in $\mathcal N_{<}(T)$" is the limit as $\tau\uparrow T$.

::: details How the thirteen clauses are packaged
[[BoussinesqBlowup.GradientBlowupAt]] is the statement for one fixed $\kappa$, and [[BoussinesqBlowup.gradientBlowup_iff]] says that [[BoussinesqBlowup.GradientBlowup]] is the same as the body for every $\kappa>0$. The structures behind clauses 1, 4 and 7 are [[BoussinesqBlowup.ClassicalBoussinesq]], [[BoussinesqBlowup.InLipschitzClass]] and [[BoussinesqBlowup.SmoothForce]]. The staircase and its stage are [[BoussinesqBlowup.Staircase]] and [[BoussinesqBlowup.Staircase.stage]].
:::

## The staircase of the construction

::: plain
The heights of the staircase are the flat values of the layers, and its times are the parking times. Both come from the tower of chapter 9. The only work is to check that the heights grow in the sense the statement asks for, and the gap law gives far more than that.
:::

The staircase of the construction is [[BoussinesqBlowup.SolutionConstruction.staircaseOf]]. Its times are the parking times $t_n$ of the tower, and its heights are the flat values $A_n$, defined by [[BoussinesqBlowup.Tower.TowerData.Aflat]] as the gradient amplitude

$$
\mathcal A_n(t)=|\Theta_n(t)|\,|\xi_n(t)|
$$

of [[BoussinesqBlowup.Tower.TowerData.Agrad]] evaluated at $t=t_n$. I write $\mathcal A_n(t)$ for the amplitude at a general time and $A_n=\mathcal A_n(t_n)$ for the flat value. The six properties of a staircase are collected in [[BoussinesqBlowup.SolutionConstruction.StaircaseFacts]], and `BoussinesqBlowup.SolutionConstruction.staircase_facts` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) proves them from the tower specification. The first two, $t_0=0$ and the strict increase, come from the state records of the tower. The two facts about the blowup time, $t_n<T^*$ and $t_n\to T^*$, are [[BoussinesqBlowup.SolutionConstruction.Tstar_le]] from [A force that stays smooth](#/chapter/a-force-that-stays-smooth). Positivity of the $A_n$ comes with the tower.

The growth condition takes a short argument. Write $\mathfrak A_n=\kappa A_n$ for the scaled flat value and $\rho_n=A_n/A_{n-1}$ for the ratio, as in [[BoussinesqBlowup.Tower.TowerData.frakA]] and [[BoussinesqBlowup.Tower.TowerData.rho]]. Every ratio is at least $10^{10}$, so `BoussinesqBlowup.SolutionConstruction.staircase_facts_geom_aux` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) gives

$$
A_n\ge10^{10n}A_0. \tag{11.1}
$$

Given $q$, the bound (11.1) makes $\mathfrak A_n\ge\max(|q|,1)$ from some $n$ on. The gap law of the tower says that for $n\ge1$

$$
\rho_{n+1}\ge e^{67}\,\mathfrak A_n^{\,2.5+3.17(n-1)}. \tag{11.2}
$$

The exponent $2.5+3.17(n-1)$ is at least $n$, and $\mathfrak A_n\ge1$, so $\rho_{n+1}\ge\mathfrak A_n^{\,n}\ge\max(|q|,1)^n\ge q^n$. Since $A_{n+1}=\rho_{n+1}A_n$, this is `superexp`. The gap law was chosen for the estimates of the earlier chapters, and it gives much more than the statement needs: the ratio is a growing power of the height itself.

The staircase of the construction is also concrete. The base normalisation fixes $\mathfrak A_0=10^5$, and at $\kappa=10^5$, where the construction runs, this means $A_0=1$. The gap law bounds each ratio from below, so the smallest staircase it allows takes $\rho_1=2.8\times10^{23}$ and equality in (11.2). The stage lengths are bounded above by the schedule, and for $k\ge2$ the bound is about $1.16\,\mathfrak A_{k-1}^{-1/2}$. The table evaluates both at these extremes.

| $k$ | $\log_{10}A_k$ | $T^*-t_k$ at most about |
|---|---|---|
| 1 | 23.4 | $10^{-2.4}$ |
| 2 | 123.7 | $10^{-14.2}$ |
| 3 | 882.3 | $10^{-64.3}$ |
| 4 | 8,754.9 | $10^{-443.6}$ |
| 5 | 113,990.6 | $10^{-4380}$ |
| 6 | 1,844,473.4 | $10^{-56998}$ |

The true heights can only be larger, and the true distances to $T^*$ only smaller. The stage in which the lower bound first exceeds $10^{100}$ begins within $10^{-14}$ of the blowup time, and by the sixth stage the lower bound has almost two million digits. [Figure 11.1](#/chapter/reading-off-the-blowup/figure-ch11-readout) draws the bound $A_{{\rm stage}(t)}/2$ as a step function of time.

![A staircase of six horizontal blue steps rising from left to right on a logarithmic horizontal axis. Each step is labelled with its starting time and the number of digits of its height.](assets/ch11-readout.png "The gradient lower bound of the readout as a step function of time. The horizontal axis counts the decimal digits of the distance from t to T*, on a log scale, so T* lies at the far right. On the step that starts at t_k the bound is A_k / 2, and the vertical axis shows log10 log10 of it. The heights are those of the smallest staircase the gap law allows at buoyancy 10^5, with A_0 = 1, and the stage lengths are drawn at their upper bounds, so the true heights are no smaller and the true distances to T* no larger. By the sixth step the bound has about 1.8 million digits.")

::: details The Lean declarations
The staircase is [[BoussinesqBlowup.SolutionConstruction.staircaseOf]], built from [[BoussinesqBlowup.SolutionConstruction.StaircaseFacts]] and `BoussinesqBlowup.SolutionConstruction.staircase_facts` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`). The recursion $A_{n+1}=\rho_{n+1}A_n$ is `BoussinesqBlowup.SolutionConstruction.staircase_facts_succ_aux` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`), and (11.1) is `BoussinesqBlowup.SolutionConstruction.staircase_facts_geom_aux` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`). [[BoussinesqBlowup.SolutionConstruction.stage_eq]] shows that the stage of the construction's staircase is $k$ on $[t_k,t_{k+1})$. The tower and its specification are [[BoussinesqBlowup.Tower.TowerData]] and [[BoussinesqBlowup.Tower.TowerSpec]].
:::

## Parked sites

::: plain
Once a layer has parked, it sits near the origin as a plane wave that the flow tilts and stretches only slowly. Its gradient at the origin is its amplitude times its wave vector, up to a tiny relative error. The older layers are so much weaker than the newest parked one that together they hardly count.
:::

The base layer shows the idea in its cleanest form. It is the wave $\Theta_0\sin(\xi_0(\tau)\cdot x)$ times a cutoff, turned by the stirring angle, that equals $1$ near the origin. Its gradient at the origin is exactly $\Theta_0\xi_0(\tau)$, because the sine vanishes there and kills the derivative of the cutoff (`BoussinesqBlowup.SolutionConstruction.parked_site_grad_aux_fderiv`, in `BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`). A later layer is such a wave plus corrections, and `BoussinesqBlowup.SolutionConstruction.parked_site_grad` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) bounds them. For every $m$ and every $\tau\in[t_m,T^*)$,

$$
\bigl|\nabla\theta_m(\tau,0)-\Theta_m(\tau)\,\xi_m(\tau)\bigr|\le N_m^{-\beta_m}\,\mathcal A_m(\tau). \tag{11.3}
$$

The origin seen from a parked layer is its {{c11.parked}}. The thresholds of the tower make $N_m^{-\beta_m}\le10^{-4}$ for every $m\ge1$ (`BoussinesqBlowup.SolutionConstruction.readout_errors_small`, in `BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`), and the base layer has no error at all. So the gradient of a parked layer at the origin is its amplitude times its wave vector to four digits.

Two more facts about parked layers enter. The first is a window on the amplitude. After parking, the flow keeps tilting and stretching the wave, but the tower's windows hold its amplitude within narrow bounds, $e^{-10^{-6}}A_m\le\mathcal A_m(\tau)\le e^{0.123}A_m$ (`BoussinesqBlowup.SolutionConstruction.readout_grad_aux_amp_window`, in `BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`). In particular $\mathcal A_k(\tau)\ge0.99\,A_k$ during stage $k$. The second is that the older layers are negligible. Each flat value is at least $10^{10}$ times the one before, so the flat values below $A_k$ add up to at most $2\times10^{-10}A_k$ (`BoussinesqBlowup.SolutionConstruction.readout_grad_aux_aflat_sum`, in `BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`), and with the window,

$$
S_k(\tau)=\sum_{m<k}\mathcal A_m(\tau)\le10^{-9}\,\mathcal A_k(\tau) \tag{11.4}
$$

by `BoussinesqBlowup.SolutionConstruction.readout_grad_aux_older_sum` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`).

Put together, the parked gradient at the origin, $a=\sum_{m\le k}\nabla\theta_m(\tau,0)$, has almost exactly the length of the newest parked amplitude. The triangle inequality with (11.3) and (11.4) gives

$$
\mathcal A_k-S_k-10^{-4}(S_k+\mathcal A_k)\le|a|\le\mathcal A_k+S_k+10^{-4}(S_k+\mathcal A_k), \tag{11.5}
$$

with everything evaluated at $\tau$. Both sides are $\mathcal A_k$ to within about one part in $10^4$.

## The two-point argument

::: plain
At a single point the growing layer can cancel the parked ones: their gradients are two vectors that may point in opposite directions. The way out is to look at a second point, half a wavelength away along the growing wave. There the growing wave's gradient has turned around while the parked gradient has hardly moved, so the two points cannot both see a small gradient.
:::

Fix a stage $k$ and a time $\tau\in[t_k,t_{k+1})$. Layers $0$ to $k$ are parked, layer $k+1$ grows, and the later layers are not yet born. The statement to prove is the first conjunct of the following theorem, which says that at every time before $T^*$ some point has a gradient of at least half the current height, and that this height tends to infinity:

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.Readout.Gradient
theorem readout_grad (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (h : StaircaseFacts T) :
    (∀ τ ∈ Ico 0 T.Tstar, ∃ x,
      gradSize (Designed.theta T τ) x ≥ (staircaseOf T h).A ((staircaseOf T h).stage τ) / 2) ∧
    Tendsto (fun τ ↦ (staircaseOf T h).A ((staircaseOf T h).stage τ)) (𝓝[<] T.Tstar) atTop := by
```

The hypotheses `hNdom` and `hNuni` say that the frequency thresholds are large enough. After [[BoussinesqBlowup.SolutionConstruction.stage_eq]] the goal is a point $x$ with $|\nabla\theta(\tau,x)|\ge A_k/2$.

The first step makes the sum finite. `BoussinesqBlowup.SolutionConstruction.designed_theta_fin` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) shows that during stage $k$ the temperature is the finite sum $\theta(\tau,\cdot)=\sum_{m\le k+1}\theta_m(\tau,\cdot)$ of smooth layers, so its gradient at any point is the sum of the layer gradients. At the origin and at a second point $x_h$ this reads

$$
\nabla\theta(\tau,0)=a+g_0,\qquad\nabla\theta(\tau,x_h)=a'+g_1,
$$

where $a$ and $a'$ are the parked gradients at the two points and $g_0$ and $g_1$ those of the growing layer.

The second point is chosen for the growing wave. Let $\xi=\xi_{k+1}(\tau)$ be its wave vector and $b=\Theta_{k+1}(\tau)\,\xi$, so $|b|=\mathcal A_{k+1}(\tau)$. The point

$$
x_h=\frac{\pi}{|\xi|^2}\,\xi
$$

lies on the ray of $\xi$ with $\xi\cdot x_h=\pi$, half a wavelength from the origin. A wave $\Theta\sin(\xi\cdot x)$ has gradient $\Theta\cos(\xi\cdot x)\,\xi$, which is $+b$ at the origin and $-b$ at $x_h$. `BoussinesqBlowup.SolutionConstruction.growing_site_grad_two_points` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) proves this for the layer as it is, with an error:

$$
|g_0-b|\le E,\qquad|g_1+b|\le E,\qquad E=N_{k+1}^{-\beta_{k+1}}\bigl(\mathcal A_{k+1}+21\,|\xi|\,\Theta^{\rm seed}_{k+1}\bigr). \tag{11.6}
$$

Here $\Theta^{\rm seed}_{k+1}=N_{k+1}^{-1-m_0}$ is the amplitude the layer is seeded with, and `BoussinesqBlowup.SolutionConstruction.readout_errors_small` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) turns (11.6) into $E\le10^{-4}\mathcal A_{k+1}+10^{-3}\mathcal A_k$.

The parked layers barely notice the step from $0$ to $x_h$. Together they form the background of layer $k+1$. Its second derivatives near the origin are bounded by $P^3$, where the gauge $P$ of layer $k+1$ is a power of $\log N_{k+1}$, while $|\xi|\ge0.7\,N_{k+1}$. The step has length $|x_h|=\pi/|\xi|$, so the parked gradient moves by at most $18P^3/N_{k+1}$, very little. `BoussinesqBlowup.SolutionConstruction.parked_sum_two_points` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) gives

$$
|a'-a|\le10^{-2}\,\mathcal A_k. \tag{11.7}
$$

The proof never uses the direction of $b$. If $b$ pointed against $a$ with $|b|$ close to $|a|$, the gradient at the origin would be small, and one point would not be enough. The proof of readout_grad therefore splits on the size of the growing layer, with $\mathcal A_k$ and $\mathcal A_{k+1}$ evaluated at $\tau$.

**The growing layer is large.** If $\mathcal A_{k+1}\ge3\mathcal A_k$, the origin alone suffices. There $|\nabla\theta(\tau,0)|\ge|g_0|-|a|\ge\mathcal A_{k+1}-E-|a|$. With the bound on $E$ and (11.5), this is at least $0.9999\cdot3\mathcal A_k-0.001\mathcal A_k-1.0001\mathcal A_k\approx1.9986\,\mathcal A_k$, far above $A_k/2$.

**The growing layer is comparable.** If $\mathcal A_{k+1}<3\mathcal A_k$, then $E\le1.3\times10^{-3}\mathcal A_k$, and the two points are added. The growing parts cancel in the sum:

$$
(a+g_0)+(a'+g_1)=2a+(a'-a)+(g_0-b)+(g_1+b).
$$

The triangle inequality, (11.6) and (11.7) give

$$
|\nabla\theta(\tau,0)|+|\nabla\theta(\tau,x_h)|\ge2|a|-|a'-a|-2E\ge1.97\,\mathcal A_k. \tag{11.8}
$$

The Lean proof never writes $1.97$ down, since `linarith` goes from the middle expression straight to $A_k/2$. The arithmetic leaves some room: $2(1-10^{-4})-0.01-0.0026\approx1.987$. The larger of the two gradients is at least $0.985\,\mathcal A_k$, and with the window $\mathcal A_k\ge0.99\,A_k$ it is at least $0.975\,A_k$, which is more than $A_k/2$. The proof then takes $x=0$ or $x=x_h$, whichever gradient is larger.

This is the {{c11.twopoint}}, and [Figure 11.2](#/chapter/reading-off-the-blowup/figure-ch11-two-points) draws it for a synthetic temperature with $\mathcal A_k=1$ and a growing wave of amplitude $0.9$ whose gradient nearly cancels $a$ at the origin. There the gradient has size $0.344$, below the bound $1/2$. At $x_h$ it has size $1.868$, and the sum $2.211$ is comfortably above $1.97$. The bound $A_k/2$ is generous. The argument gives $0.975\,A_k$, and the factor $1/2$ is room to spare.

![Three panels. Left: a map of gradient size with light and dark diagonal bands and a segment from the origin to x_h. Middle: vector arrows showing a, plus and minus b, and the two sums. Right: a green curve of gradient size along the segment, rising from below a dashed line at one half to nearly two.](assets/ch11-two-points.png "The two-point argument. (a) The gradient size of a synthetic temperature near the origin, with the segment from 0 to x_h, half a wavelength along the growing wave. (b) The parked gradient a (blue), the growing gradient +b at the origin and -b at x_h (orange), and the two gradients a + b and a' - b (green). Circles of radius 0.01 + 2E mark how far the true gradients may sit from these, by the bounds of parked_sum_two_points and readout_errors_small. (c) The gradient size along the segment, in units of A_k, against the bound A_k / 2 (dashed). The growing wave has amplitude 0.9 A_k and nearly cancels a at the origin, where the gradient is 0.344 A_k, while at x_h it is 1.868 A_k. The fields are synthetic, with errors of the sizes the bounds allow.")

Over a stage the ratio $\mathcal A_{k+1}/\mathcal A_k$ goes from $0$ at $t_k$, where the ramp of layer $k+1$ is still off, to more than $8.8\times10^9$ at $t_{k+1}$, so it passes through the window where the origin alone may fail. [Figure 11.3](#/chapter/reading-off-the-blowup/figure-ch11-two-point-sweep) follows the argument through the start of that sweep.

![Left: a parallelogram of arrows from the origin that stretches as an orange segment through its centre lengthens. Its short green side shrinks into a shaded disc around the origin and grows out again, while the long purple side keeps growing. Right: curves of gradient size against the ratio r. A green curve dips to about a third near r equal to one, where a grey curve touches zero, a purple one rises, and a black bound stays near one until r equals three, then jumps to two.](assets/ch11-two-point-sweep.gif "The two-point argument during stage k, in units of $\mathcal A_k(\tau)$, as the ratio $r=\mathcal A_{k+1}/\mathcal A_k$ of the growing layer runs from 0 to 3.6, with b turned 20 degrees from the direction of -a. Left: the gradient a + b at the origin (green) and the gradient a' - b at x_h (purple) are two sides of a parallelogram whose diagonal 2a stays fixed, so they cannot both fall into the shaded disc of gradients below A_k / 2. Right: the two sizes, what the origin alone guarantees when b points straight against a (grey, below A_k / 2 for r between 0.5 and 1.5), and the bound of readout_grad for the better point (black), 0.994 below r = 3 and the bound of the origin alone from there. The errors the bounds allow are under 0.012, too small to draw.")

::: details The Lean declarations
The proof of `BoussinesqBlowup.SolutionConstruction.readout_grad` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) combines `BoussinesqBlowup.SolutionConstruction.designed_theta_fin` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) (the finite sum), `BoussinesqBlowup.SolutionConstruction.parked_site_grad` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) (11.3), `BoussinesqBlowup.SolutionConstruction.growing_site_grad_two_points` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) (11.6), `BoussinesqBlowup.SolutionConstruction.parked_sum_two_points` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) (11.7), `BoussinesqBlowup.SolutionConstruction.readout_errors_small` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) (the sizes of $N^{-\beta}$ and $E$, and the lower amplitude window) and `BoussinesqBlowup.SolutionConstruction.readout_grad_aux_older_sum` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) (11.4). The gradient at a point is taken with [[BoussinesqBlowup.Layer.siteGrad]], the gradient at the origin of a translated function. The temperature is `BoussinesqBlowup.SolutionConstruction.Designed.theta` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`).
:::

## The gradient tends to infinity

::: plain
The lower bound at time τ is half the height of the step that τ is on. As τ approaches the blowup time the step number goes to infinity, and so does the height. This part uses nothing about the construction beyond the definition of a staircase.
:::

The second conjunct of readout_grad is [[BoussinesqBlowup.Staircase.tendsto_A_stage]], which holds for every staircase. It composes two limits. The stage tends to infinity as $\tau\uparrow T$ ([[BoussinesqBlowup.Staircase.tendsto_stage]]): given $n$, every $\tau\in(t_n,T)$ has $t_n\le\tau$, so its stage is at least $n$. The heights tend to infinity ([[BoussinesqBlowup.Staircase.tendsto_A]]): `superexp` with $q=2$ gives $A_{n+1}\ge2^nA_n\ge2A_n$ from some $n$ on, so from there the heights at least double at every step.

One detail makes the stage well defined. In Lean the supremum of an unbounded set of natural numbers is $0$, so the stage of $\tau$ means what it should only if $\{n:t_n\le\tau\}$ is bounded. That holds because $t_n\to T>\tau$, and this is where `t_tendsto` enters the proof of the stage limit.

The two conjuncts together say that $\sup_x|\nabla\theta(\tau,x)|\ge A_{{\rm stage}(\tau)}/2$ for every $\tau$, with a right side that tends to infinity. The supremum of the gradient therefore has a limit, and the limit is infinite. It does not merely become large along a sequence of times. From $t_2$ on the bound exceeds $10^{123}$, even in the smallest staircase.

## Bounded temperature

::: plain
The temperature itself never grows. Each new layer is weaker than the one before, and their amplitudes add up to a finite number, so the blowup is in the gradient alone.
:::

Clause 11 is `BoussinesqBlowup.SolutionConstruction.theta_bounded` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`), proved in [A force that stays smooth](#/chapter/a-force-that-stays-smooth). Layer $m\ge1$ contributes at most $3e^{-m}$ to $|\theta|$, and the base layer at most a fixed constant, so $|\theta|$ is bounded on $[0,T^*)\times\mathbb R^2$. The contrast with the gradient is the whole mechanism. The temperature amplitude $|\Theta_m|$ of a layer shrinks while the length of its wave vector $|\xi_m|$ explodes, and their product, the flat value, grows like the staircase. Without clause 11 the statement would allow a blowup in which the temperature itself becomes infinite.

## Vorticity at the node

::: plain
The vorticity is read at a single point, the origin, and only at the parking times. At the moment a layer parks its own shear is zero, but the layer below it is spinning at more than twice its natural rate. That rate is the square root of the buoyancy constant times the flat value, so it grows without bound along the staircase.
:::

The {{c11.node}} is the origin. Every layer is centred there, and oddness makes $u(\tau,0)=0$, so the origin is a stagnation point at all times. `BoussinesqBlowup.SolutionConstruction.designed_vorticity_at_parking` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) computes the vorticity there at a parking time $t_k$ with $k\ge1$:

$$
\omega(t_k,0)=\psi'(t_k)\,\Delta H(0)+\sum_{m=0}^{k}\omega_m(t_k,0),\qquad|\psi'(t_k)|\le1. \tag{11.9}
$$

The first term is the stirrer, the flow $\psi'(t)\nabla^\perp H$ with a fixed profile $H$ and a stirring angle $\psi(t)$. It contributes at most $|\Delta H(0)|$, a fixed number. The rest is a sum over layers.

Each layer carries a shear amplitude $\Omega_m(\tau)$ ([[BoussinesqBlowup.Tower.TowerData.Omega]]), the number the tower tracks for its vorticity at the origin. `BoussinesqBlowup.SolutionConstruction.parked_node_vorticity` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) bounds the difference for $\tau\ge t_m$:

$$
|\omega_m(\tau,0)-\Omega_m(\tau)|\le2\Bigl(|\Omega_m(\tau)|\,N_m^{-\beta_m}+\sqrt{\kappa A^{(4)}_m}\,N_m^{-\beta_m/2}\Bigr),
$$

where $A^{(4)}_m$ is the size of the background temperature gradient at the origin when layer $m$ is born, the gradient of the layers below it. The thresholds make $N_m^{-\beta_m}\le0.013$ and the second product at most $0.0064$ (`BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_small`, in `BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`), so the error is at most $0.026\,|\Omega_m|+0.0128$. For the base layer there is no error: $\omega_0(\tau,0)=\Omega_0(\tau)$.

The natural rate of layer $m$ is $\sigma_m=\sqrt{\kappa A_m}$ ([[BoussinesqBlowup.Tower.TowerData.sigmaFlat]]). It has the units of a rate, because $\kappa$ times a temperature gradient is an acceleration per unit length. At a parking time $t_k$ with $k\ge2$, `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_shears` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) gives three facts.

- $\Omega_k(t_k)=0$. The layer that has just parked has no shear. The parking condition of [[BoussinesqBlowup.Tower.TowerSpec]] makes the quantity [[BoussinesqBlowup.Tower.TowerData.whatD]] vanish at $t_k$, and $\Omega_k$ is proportional to it.
- $\Omega_{k-1}(t_k)\ge2.1\,\sigma_{k-1}$. Layer $k-1$ parked one stage earlier. From $t_k$ on, the tower's windows keep its clock, the ratio of $\Omega_{k-1}$ to a rate at least $0.999\,\sigma_{k-1}$ ([[BoussinesqBlowup.Tower.TowerData.clock]]), between $2.12$ and $2.467$.
- $|\Omega_0(t_k)|\le3.3\,\sigma_0$. The same bound $|\Omega_m|\le3.3\,\sigma_m$ holds for the older layers, by the windows of [[BoussinesqBlowup.Tower.TowerSpec.older]].

The layer contributions to (11.9) then sort themselves. The newest parked layer $k$ contributes at most $0.0128$. The previous layer contributes at least $0.974\cdot2.1\,\sigma_{k-1}-0.0128\ge2.04\,\sigma_{k-1}-0.0128$. The older layers contribute at most $3.386\,\sigma_m+0.0128$ each, and their rates are tiny next to $\sigma_{k-1}$: `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_sigma` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) shows $\sigma_{m+1}\ge10^5\sigma_m$ and $\sigma_0=\sqrt{10^5}\approx316$, and `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_sigma_sum` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) turns this into $\sum_{m\le k-2}\sigma_m\le2\times10^{-5}\sigma_{k-1}$ and $\sigma_{k-1}\ge316\,k$. The last bound absorbs the small errors of $0.0128$, one for each layer. What is left is

$$
|\omega(t_k,0)|\ge\sigma_{k-1}-|\Delta H(0)|\qquad(k\ge2), \tag{11.10}
$$

which together with $\sigma_k\to\infty$ is `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`). At a parking time the vorticity at the node is roughly twice $\sigma_{k-1}$, the square root of $\kappa$ times the previous flat value, and the proof keeps only $\sigma_{k-1}$. In the smallest staircase at $\kappa=10^5$, $\sigma_1\approx1.7\times10^{14}$ and $\sigma_2\approx10^{64}$, so the vorticity at the origin at $t_3$ is at least about $10^{64}$.

`BoussinesqBlowup.SolutionConstruction.readout_vorticity` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) turns (11.10) into clause 12. Given $M$, the right side of (11.10) exceeds $M$ for all large $k$. The parking times increase to $T^*$ and stay below it, so every interval $(T^*-\delta,T^*)$ contains such a $t_k$. That is exactly the Lean form of clause 12, `∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M`, where "frequently" means "in every left neighbourhood of $T$". It says that the supremum of $|\omega(\tau,\cdot)|$ has limit superior infinity as $\tau\uparrow T^*$. Nothing is proved about the vorticity between parking times, and the statement does not ask for it.

::: details The Lean declarations
The vorticity at a parking time is `BoussinesqBlowup.SolutionConstruction.designed_vorticity_at_parking` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`), with the flow `BoussinesqBlowup.SolutionConstruction.Designed.vel` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`). The per-layer bound is `BoussinesqBlowup.SolutionConstruction.parked_node_vorticity` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`), with the exact base case `BoussinesqBlowup.SolutionConstruction.parked_node_vorticity_aux_base` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`). The shears at the parking time are `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_shears` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`), the growth of the rates is `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_sigma` with `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_sigma_sum` (both in `BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`), and the threshold sizes are `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower_aux_small` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`). The rate used by the clock is [[BoussinesqBlowup.Tower.TowerData.sigmaS2]].
:::

## The other clauses

::: plain
The rest of the theorem is assembly. One Lean theorem takes the tower, the force and the readouts and hands back all thirteen clauses at the buoyancy constant of the construction. The only new work in it is small: a positive blowup time, and square integrable forces for the uniqueness theorem.
:::

`BoussinesqBlowup.gradientBlowupAt_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) proves the body of the statement at $\kappa=10^5$. Read in order, it does the following.

1. It chooses the profiles ([[BoussinesqBlowup.Layer.profiles_exist]]), a base layer, a gauge exponent $C_g(\beta)$ for each $\beta$, and a threshold $N^\star(\beta)$, the largest of the eleven thresholds the estimates need. Then `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`) builds the tower.
2. `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) gives a velocity force $f_u$ with $\operatorname{curl}f_u=f_\omega$, odd, supported in a fixed ball, and the two smooth force clauses 7 and 8. This is [A force that stays smooth](#/chapter/a-force-that-stays-smooth).
3. `BoussinesqBlowup.designed_pair_solves` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`), applied to this $f_u$, gives a pressure $p$ and clauses 1 to 6. The initial data are described by `BoussinesqBlowup.designed_data` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`), which also shows that $u(0)=0$. The flow starts at rest, and the initial temperature has compact support.
4. `BoussinesqBlowup.SolutionConstruction.staircase_facts` and `BoussinesqBlowup.SolutionConstruction.readout_grad` (both in `BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) give clauses 9 and 10, `BoussinesqBlowup.SolutionConstruction.theta_bounded` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`) gives clause 11, and `BoussinesqBlowup.SolutionConstruction.readout_vorticity` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) gives clause 12.
5. The blowup time is positive because $0=t_0<T^*$.
6. Clause 13 is [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]], the subject of [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure). It needs the velocity force to be continuous on $[0,T']\times\mathbb R^2$, which holds because the force is smooth on $[0,T)\times\mathbb R^2$.

The temperature, the flow and the forces are built once, and the thirteen clauses are facts about them proved in several places.

## Rescaling the buoyancy

::: plain
The planar construction runs at one buoyancy constant, $10^5$. Multiplying the temperature by a number and dividing the buoyancy constant by the same number leaves the buoyancy force unchanged, so one solution gives all of them. The flow and the blowup time do not change at all.
:::

The construction needs a buoyancy constant of moderate size. `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`) builds the tower for every $\kappa$ with $0<\kappa\le10^5$ and $|\log\kappa|\le30$, and `BoussinesqBlowup.gradientBlowupAt_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) runs it at $\kappa=10^5$, where $\log10^5\approx11.5$. [[BoussinesqBlowup.boussinesq_rescale]] then passes from one constant $\kappa'$ to any other $\kappa$.

Set $c=\kappa'/\kappa$, and given a solution $(\theta',p,u,f_\theta',f_u)$ at $\kappa'$, put

$$
\theta=c\,\theta',\qquad f_\theta=c\,f_\theta',
$$

keeping $p$, $u$, $f_u$ and $T$. The buoyancy term does not change, since $\kappa\theta=\kappa c\theta'=\kappa'\theta'$, so the momentum equation holds as before. The temperature equation is linear in $\theta$ and $f_\theta$ for a fixed $u$, so it holds after multiplying both by $c$. Oddness, compact support, the smooth force clauses and the Lipschitz class all survive multiplication by $c>0$. The gradient is multiplied by $c$, so the staircase heights are multiplied by $c$ with the same times and stages ([[BoussinesqBlowup.boussinesq_rescale_aux_staircase]]), and `superexp` survives because $c$ appears on both sides. The temperature bound becomes $cM$. The vorticity clause passes over untouched, because $u$ is the same. For uniqueness, a competitor at $\kappa$ with temperature $\theta''$ gives a competitor $c^{-1}\theta''$ at $\kappa'$, which agrees with $\theta'$ there.

So the flow, the pressure, the velocity force and the blowup time are the same for every $\kappa$, and only the temperature and its force are multiplied by $10^5/\kappa$. `BoussinesqBlowup.gradientBlowup_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) is this rescaling applied to `gradientBlowupAt_of_windows`, after [[BoussinesqBlowup.gradientBlowup_iff]].

The default library applies the same lemma at $\kappa'=1$, to the solution of the affine-core theorem, in [[BoussinesqBlowup.gradientBlowup_of_affineCore]]. There the temperature and its force are multiplied by $1/\kappa$.

## The theorem without hypotheses

::: plain
The theorem proved so far rests on four assumptions: two facts of analysis in the plane, and two sets of numerical windows for the landing manoeuvre of a single stage. The analysis library proves the first two, and certificates checked by the Lean kernel prove the other two. A last short proof restates the result in the exact words of the public challenge.
:::

`BoussinesqBlowup.gradientBlowup_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) has four hypotheses, [[BoussinesqBlowup.BogovskiiAnnulusR2]], [[BoussinesqBlowup.PotentialTheoryR2]], [[BoussinesqBlowup.LandingWindowsW]] and `BoussinesqBlowup.FlatWindowsUndressed` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`). They are removed in three steps.

- `BoussinesqBlowup.theorem01'` (`BoussinesqBlowup/Original/Outline.lean`) discharges the first two with [[BoussinesqBlowup.Lit.bogovskii_annulus_R2]] and [[BoussinesqBlowup.Lit.potential_theory_R2]], proved in [The analysis underneath](#/chapter/the-analysis-underneath).
- `BoussinesqBlowup.theorem01''` (`BoussinesqBlowup/Original/Outline.lean`) replaces the two window hypotheses by the single hypothesis `BoussinesqBlowup.LandingWindowsODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`), through `BoussinesqBlowup.landingWindowsW_of_ODE` and `BoussinesqBlowup.flatWindowsUndressed_of_ODE` (both in `BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`).
- `BoussinesqBlowup.Num.gradientBlowup_of_certs` (`BoussinesqBlowup/Original/Outline.lean`) proves that hypothesis from a table of polynomial approximations on small cells and two lists of sub-box certificates, as in [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel).
- `BoussinesqBlowup.Num.Cert.gradientBlowup` (`BoussinesqBlowup/Original/Num/Cert/Final01.lean`) supplies the table and the certificates. It proves `GradientBlowup` with no hypotheses at all.

The default library has no hypothesis to remove. [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]] reads the body of the statement at $\kappa=1$ off the affine-core theorem [[AffineCore.StaircaseBlowupStatement.proof]], which has every clause of the body and six more, and [[BoussinesqBlowup.gradientBlowup_of_affineCore]] rescales it to every $\kappa>0$. [[BoussinesqBlowup.Num.Cert.gradientBlowup]] is that theorem under the name that the solution module reads.

The public statement is [[boussinesq_smooth_force_blowup]] in the module `BoussinesqBlowup.Solution`. It has no staircase. In place of clauses 9 and 10 it asks for a function $g$ with $g(\tau)\to\infty$ as $\tau\uparrow T$, and for every $\tau$ a point with $|\nabla\theta(\tau,x)|\ge g(\tau)$. Its proof takes `Num.Cert.gradientBlowup` at the given $\kappa$ and chooses

$$
g(\tau)=\frac{A_{{\rm stage}(\tau)}}{2},
$$

which tends to infinity because the heights do. It then lists the remaining clauses in the public order, where the Lipschitz clause comes after the vorticity clause. Nothing else changes. The internal statement is the stronger of the two: it records that the lower bound climbs a superexponential staircase, while the public one keeps only that it tends to infinity. The original library states and proves the public theorem in the same words, as `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` (`BoussinesqBlowup/Original/Solution.lean`), from its own `Num.Cert.gradientBlowup`.

The challenge module `ComparatorChallenges.BoussinesqBlowup` states the same theorem with `sorry` in place of the proof, after its own copies of the definitions it uses. They repeat [[BoussinesqBlowup.gradSize]], [[BoussinesqBlowup.curl2]], [[BoussinesqBlowup.InClassP]], [[BoussinesqBlowup.ClassicalBoussinesq]], [[BoussinesqBlowup.InLipschitzClass]] and the others word for word. The comparator compares the statement proved in the solution module with the statement of the challenge, and accepts the proof only if it uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`. How that check works is the subject of [Reading the Lean proof](#/chapter/reading-the-lean-proof).

::: details The chain of theorems
In the default library, from the top: [[boussinesq_smooth_force_blowup]] uses [[BoussinesqBlowup.Num.Cert.gradientBlowup]], which is [[BoussinesqBlowup.gradientBlowup_of_affineCore]], which is [[BoussinesqBlowup.boussinesq_rescale]] applied to [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]], which selects clauses of [[AffineCore.StaircaseBlowupStatement.proof]].

In the original library, from the top: `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` (`BoussinesqBlowup/Original/Solution.lean`) uses `BoussinesqBlowup.Num.Cert.gradientBlowup` (`BoussinesqBlowup/Original/Num/Cert/Final01.lean`), which is `BoussinesqBlowup.Num.gradientBlowup_of_certs` (`BoussinesqBlowup/Original/Outline.lean`) with the certificates, which is `BoussinesqBlowup.theorem01''` (`BoussinesqBlowup/Original/Outline.lean`) with the landing windows proved, which is `BoussinesqBlowup.theorem01'` (`BoussinesqBlowup/Original/Outline.lean`) after `BoussinesqBlowup.landingWindowsW_of_ODE` and `BoussinesqBlowup.flatWindowsUndressed_of_ODE` (both in `BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`), which is `BoussinesqBlowup.gradientBlowup_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) with the two library results. That theorem is [[BoussinesqBlowup.boussinesq_rescale]] applied to `BoussinesqBlowup.gradientBlowupAt_of_windows` (`BoussinesqBlowup/Original/Outline.lean`), which assembles `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`), `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`), `BoussinesqBlowup.designed_pair_solves` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`), the readouts of this chapter and [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]].
:::
