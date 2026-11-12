---
number: 34
slug: the-blowup-ladder
title: The blowup ladder
summary: The first four levels of the ladder that the package climbs from u' = u^p to Navier–Stokes, four model problems whose blowup can be followed by hand, one Lean library each. The equation u' = u^p and its exact lifespan. Burgers' equation, whose slope blows up along the steepest characteristic at the shock time -1/min u₀', with two certified data. The equation u_t - u_xx = u² on an interval, where the moment against the first eigenfunction obeys η' ≥ η² - λη, which excludes global solutions and bounds the lifespan, by log(π/(π - 1)) < 0.3832 for 4 sin x on (0, π). The vortex stretching model of Constantin, Lax and Majda, solved in closed form. Each of these levels reduces to the first, the general theorems come from LeanPDE, and De Gregorio's model is the next level.
---

::: plain
The proofs of this book are long because the growth they build has to beat every error term on the way to the blowup time. The package arranges all its proofs as one ladder, from an ordinary differential equation at level 0 to the Navier–Stokes equations at level 8, and its first four levels go the other way: four equations in which a solution blows up for a reason that fits in one line, each proved in one short Lean module. None of them enters the proofs of the earlier chapters. They show, in the simplest settings, the mechanism the four levels share: some quantity obeys $y'\ge y^2$, up to a linear term, and so cannot stay finite.
:::

Each level is one library of the package, with its main theorem in one module: `PowerODE/Blowup.lean`, `Burgers/Blowup.lean`, `Heat/Blowup.lean` and `Stretching/Blowup.lean`, and `Burgers/Data.lean` with two data for Burgers' equation. Each module doc explains its level and names the next one, and `lake build PowerODE Burgers Heat Stretching` checks all five modules. The general theorems behind them are LeanPDE's [@leanpde]: the solution of $u'=u^p$ and its lifespan, the characteristic solution of a scalar conservation law and its shock time, Kaplan's eigenfunction argument with its bound on the lifespan, and the Hilbert transform of the Poisson kernel. A level adds what is particular to it: the eigenfunction of an interval, the explicit solution of the stretching model, and numbers certified by FloatLib's `interval` tactic.

## An ordinary differential equation

::: plain
The equation $u'=u^2$ with $u(0)=u_0>0$ has the solution $u(t)=1/(u_0^{-1}-t)$, which becomes infinite at $t=1/u_0$. A larger start blows up sooner. Every power $p>1$ behaves the same way: growth faster than linear wins in finite time.
:::

For $p>1$ and $u_0>0$ the solution of $u'=u^p$, $u(0)=u_0$ is

$$
u(t)=\big((p-1)(T-t)\big)^{-1/(p-1)},\qquad T=\frac{u_0^{1-p}}{p-1}.
$$

`PowerODE.blowup` says that $T$ is the exact {{c34.lifespan}}. The solution exists on $[0,T)$, solves the equation there and tends to infinity at $T$, and every solution on a closed interval $[0,T']$, continuous with right derivatives on $[0,T')$, has $T'<T$ and equals this one. The second half is LeanPDE's `lt_odeBlowUpTime_and_eqOn`. A solution stays above $u_0$, since its derivative is positive wherever it equals $u_0$. Then $u^{1-p}$ has right derivative $1-p$, so it is the affine function $u_0^{1-p}-(p-1)t$. That function stays positive on $[0,T']$ because $u$ does, which is $T'<T$, and solving for $u$ gives the formula.

```lean
-- from PowerODE.Blowup
theorem blowup (hp : 1 < p) (hu₀ : 0 < u₀) :
    0 < odeBlowUpTime p u₀ ∧ odeSolution p u₀ 0 = u₀ ∧
      (∀ t < odeBlowUpTime p u₀, HasDerivAt (odeSolution p u₀) (odeSolution p u₀ t ^ p) t) ∧
      NormBlowsUpAt (odeSolution p u₀) (odeBlowUpTime p u₀) ∧
      ∀ ⦃T : ℝ⦄ ⦃u : ℝ → ℝ⦄, 0 ≤ T → u 0 = u₀ → ContinuousOn u (Icc 0 T) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt u (u t ^ p) (Ici t) t) →
        T < odeBlowUpTime p u₀ ∧ EqOn u (odeSolution p u₀) (Icc 0 T) :=
```

The module ends with one number. For $p=5/4$ and $u_0=2$ the lifespan is $4/2^{1/4}$, and `interval` encloses it:

```lean
-- from PowerODE.Blowup
theorem blowupTime_five_quarters_two :
    3.3635 < odeBlowUpTime (5 / 4) 2 ∧ odeBlowUpTime (5 / 4) 2 < 3.3636 := by
  unfold odeBlowUpTime
  constructor <;> interval
```

## Burgers' equation

::: plain
In Burgers' equation $u_t+uu_x=0$ every value of the initial profile moves at its own speed, which is the value itself. Where the profile decreases, the larger values behind catch up with the smaller ones ahead, the profile steepens, and its slope becomes infinite when the first two values meet. Along the steepest line the slope solves $w'=w^2$.
:::

On the {{c34.characteristic}} $x=\xi+tu_0(\xi)$ the solution keeps the value $u_0(\xi)$, and differentiating in $\xi$ gives its slope there:

$$
u_x\big(t,\xi+tu_0(\xi)\big)=\frac{u_0'(\xi)}{1+t\,u_0'(\xi)}.
$$

If $u_0'$ has a negative minimum $m=u_0'(\xi_0)$, the denominators first vanish at $T=-1/m$, on the line from $\xi_0$, and there the slope is $-w(t)$ for the level 0 solution $w$ of $w'=w^2$ from $w(0)=-m$ [@evans2010]. `Burgers.gradient_blowup` states this for every bounded $C^1$ profile. The characteristic solution has shock time $T$, the lifespan of $w$. It is $C^1$, solves the equation for $0<t<T$ and keeps the bound of the profile. Its slope on the line from $\xi_0$ is $-w(t)$, so it tends to infinity in absolute value as $t$ increases to $T$, and no $C^1$ solution from $u_0$ exists on $[0,T']$ for any $T'>T$. LeanPDE solves every scalar law $u_t+a(u)u_x=0$ by characteristics and computes its shock time, $-1/m$ when $a'(u_0)u_0'$ has infimum $m<0$. For Burgers $a$ is the identity.

`Burgers/Data.lean` applies the theorem to two profiles. For $(1+x^2)^{-1}$ the slope $-2x/(1+x^2)^2$ has its minimum $-3\sqrt3/8$ at $x=\sqrt3/3$, so the shock time is $8\sqrt3/9$, which lies in $(1.5396,1.5397)$ (`Burgers.shockTime_inv_one_add_sq`). The second profile is a sine polynomial of seventeen terms whose coefficients are the binary64 numbers nearest to the sine coefficients of $\sin x\,e^{\cos x}$. Its slope is close to $(\cos x-\sin^2x)\,e^{\cos x}$, whose minimum is $-1$, but the minimum of the rounded slope has no closed form. `interval` bounds it from below on the whole circle with a sum of squares certificate that the kernel checks, and at $\pi/2$ the kernel computes a value below $-1$, so the shock time lies in $(0.999999999999,1)$ (`Burgers.shockTime_sineExpCos`).

## Diffusion against a quadratic source

::: plain
Add diffusion and a boundary that drains the solution: $u_t-u_{xx}=u^2$ on an interval, with $u=0$ at both ends. Diffusion spreads the solution out and the boundary removes it, but both act linearly, while the source is quadratic. Once the solution is large enough in the right average, that average grows at least as fast as a solution of level 0 with a damping term, and it blows up.
:::

On $(0,L)$ the first Dirichlet {{c34.eigenfunction}}, normalized to integral one, is $w(x)=\frac{\pi}{2L}\sin(\pi x/L)$, with eigenvalue $\lambda=(\pi/L)^2$. Kaplan's argument [@kaplan1963] follows the moment $\eta(t)=\int w\,u(t)$. Two integrations by parts move the second derivative onto $w$, and Jensen's inequality for the probability density $w$ bounds the source term from below:

$$
\eta'=-\lambda\eta+\int w\,u^2\ \ge\ \eta^2-\lambda\eta.
$$

When $\eta(0)=\eta_0>\lambda$, the solution of $y'=y^2-\lambda y$ from $\eta_0$ blows up at $\lambda^{-1}\log\big(\eta_0/(\eta_0-\lambda)\big)$, and $\eta$ stays above it, so no solution lives longer. This is the blowup theorem for large data in §9.4.1 of Evans [@evans2010]. LeanPDE proves it on any bounded open set and for any nonnegative Dirichlet eigenfunction of integral one, as `IsInteriorDirichletSquareSolution.lifespan_le`, and `Heat/Blowup.lean` supplies the eigenfunction of the interval: `cas` computes $w''=-\lambda w$, $\int w=1$ and $\int w\,A\sin(\pi x/L)=A\pi/4$.

The solutions are LeanPDE's `IsInteriorDirichletSquareSolution`: $C^2$ inside the space-time cylinder, continuous up to its closure, zero at the two ends at positive times and equal to the datum $g\ge0$ at time zero. `Heat.blowup` says that no such solution exists for all time when $\int w\,g>\lambda$, and `Heat.lifespan_le` bounds how long one lives:

```lean
-- from Heat.Blowup
theorem lifespan_le (hL : 0 < L) (hg : ∀ x ∈ interval L, 0 ≤ g x)
    (hlarge : (π / L) ^ 2 < ∫ x in interval L, eigenfunction L x * g x)
    {T : ℝ} {u : ℝ → ℝ^1 → ℝ} (hu : IsInteriorDirichletSquareSolution (interval L) T g u) :
    T ≤ ((π / L) ^ 2)⁻¹ * log ((∫ x in interval L, eigenfunction L x * g x) /
      ((∫ x in interval L, eigenfunction L x * g x) - (π / L) ^ 2)) :=
```

For the datum $A\sin(\pi x/L)$ the moment is $A\pi/4$, so global solutions are excluded as soon as $A>4\pi/L^2$ (`Heat.sine_blowup`). On $(0,\pi)$ with $A=4$ the eigenvalue is $1$ and the moment is $\pi$, and the bound becomes a number:

```lean
-- from Heat.Blowup
theorem sine_lifespan_le_pi {T : ℝ} {u : ℝ → ℝ^1 → ℝ}
    (hu : IsInteriorDirichletSquareSolution (interval π) T (fun x ↦ 4 * sin (x 0)) u) :
    T ≤ log (π / (π - 1)) ∧ log (π / (π - 1)) < 0.3832 := by
```

The logarithm is about $0.38318$, and `interval` proves the comparison with $0.3832$ from rational enclosures of $\pi$.

## The vortex stretching model

::: plain
Level 3 replaces the local source $u^2$ by a nonlocal one. Constantin, Lax and Majda kept only the stretching term of the vorticity equation, on a line, with the velocity gradient given by the Hilbert transform of the vorticity. Their model has an explicit solution: a pole that moves toward the real line and reaches it at a finite time.
:::

The model is $\omega_t=(H\omega)\,\omega$ on the real line, with $u_x=H\omega$ and $H$ the {{c34.hilbert}} [@constantin1985]. It is the member without advection of LeanPDE's De Gregorio family $\omega_t+a\,u\,\omega_x=u_x\,\omega$. The function $z=H\omega+i\omega$ extends to the upper half plane, where the model becomes $z_t=z^2/2$, level 0 with $p=2$ in complex form. From $z_0=-iA/(x-ic)$ the solution is $z=-iA/(x-ib)$ with $b=c-At/2$: the pole moves down and reaches the real line at $T=2c/A$. The imaginary part of $z$ is the vorticity $-Ax/(x^2+b^2)$ and its real part the velocity gradient $Ab/(x^2+b^2)$, the derivative of the velocity $A\arctan(x/b)$:

```lean
-- from Stretching.Blowup
def height (A c t : ℝ) : ℝ :=
  c - A * t / 2

def vorticity (A c x t : ℝ) : ℝ :=
  -(A * x) / (x ^ 2 + height A c t ^ 2)

def velocity (A c x t : ℝ) : ℝ :=
  A * Real.arctan (x / height A c t)
```

The vorticity and the velocity gradient are rational functions of $x$ and $b$, so `cas` checks the equation directly. That the velocity gradient is the Hilbert transform of the vorticity is LeanPDE's theorem that the conjugate Poisson kernel $x/(b^2+x^2)$ is the Hilbert transform of the Poisson kernel $b/(b^2+x^2)$, turned once more with $H^2=-1$. `Stretching.blowup` gives, for all $A,c>0$, a classical solution on $[0,2c/A)$ from the vorticity $-Ax/(x^2+c^2)$ whose velocity vanishes at the origin and is bounded by $A\pi/2$. The maximum of $|\omega|$, at $x=b$, is $w(t)=A/(2c-At)$, the level 0 solution of $w'=w^2$ from $A/(2c)$, and the velocity gradient at the origin is $2w(t)$. Both blow up at $T$, while the velocity stays bounded.

## The next level

::: plain
The next step puts the transport term back. With it the explicit solutions are gone, and a proof needs a computed profile and certificates.
:::

De Gregorio's model $\omega_t+u\,\omega_x=u_x\,\omega$ is the member of the family with advection [@degregorio1990]. Chen, Hou and Huang proved that it blows up from smooth data, by a profile found numerically and a stability estimate checked with computer help [@chenhouhuang2021]. Its Lean proof, `DeGregorio.blowup`, is level 4, the library `DeGregorio` of this package, outside this book. Levels 5 to 7 are the proofs of Parts I and II: the forced Boussinesq system at level 5, the forced and the unforced Euler equations at level 6 and the forced Navier–Stokes equations at level 7. Level 8, the Navier–Stokes nonuniqueness of Hou, Wang and Yang, is also outside this book. The proofs of Parts I and II also drive their growth through ordinary differential equations, such as the four equations of one stage in [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation). What makes them long is that the growth has to be kept up over many scales and against error terms, which the first four levels never meet.
