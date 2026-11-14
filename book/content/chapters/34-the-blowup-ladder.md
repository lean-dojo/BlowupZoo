---
number: 34
slug: the-blowup-ladder
title: The blowup ladder
summary: Seven levels of the ladder that the package climbs from u' = u^p to Navier–Stokes, the model problems whose blowup can be followed by hand, one Lean library each. The equation u' = u^p and its exact lifespan. Burgers' equation, whose slope blows up along the steepest characteristic at the shock time -1/min u₀', with two certified data. The equation u_t - u_xx = u² on an interval, where the moment against the first eigenfunction obeys η' ≥ η² - λη, which excludes global solutions and bounds the lifespan, by log(π/(π - 1)) < 0.3832 for 4 sin x on (0, π). Wave equations with a power source, where negative energy bounds the lifespan by Levine's concavity argument, small data of positive mean in three dimensions have a finite lifespan by John's theorem, and smooth data give a solution that is unbounded near a finite time. The vortex stretching model of Constantin, Lax and Majda, solved in closed form, and the same model with half of De Gregorio's transport, also solved in closed form. The model of Luo and Hou for the flow at a wall, on the circle, where two moments of the solution obey I' ≥ J and J' ≥ (2/L²) I². Each of these levels reduces to a scalar inequality like the first, the general theorems come from LeanPDE, and De Gregorio's model, level 4, stands between the last two.
---

::: plain
The proofs of this book are long because the growth they build has to beat every error term on the way to the blowup time. The package arranges all its proofs as one ladder, from an ordinary differential equation at level 0 to the Navier–Stokes equations at level 8, and seven of its levels go the other way: equations in which a solution blows up for a reason that fits in a line or two. Levels 0, 1, 2 and 3 have their main theorem in one short Lean module each. Levels 2.5, 3.5 and 4.5 stand between the whole levels and take a library each. None of the seven enters the proofs of the earlier chapters. They show, in the simplest settings, the mechanism these levels share: some quantity obeys $y'\ge y^2$, or a second-order inequality of the same kind, up to constants and a linear term, and so cannot stay finite.
:::

Each level is one library of the package, with its main theorems in one module: `PowerODE/Blowup.lean`, `Burgers/Blowup.lean`, `Heat/Blowup.lean`, `Wave/Blowup.lean`, `Stretching/Blowup.lean`, `GeneralizedCLM/Blowup.lean` and `HouLuo/Blowup.lean`. `Burgers/Data.lean` adds two data for Burgers' equation, and the library `HouLuo` has 10 more modules with the lemmas of its level. Each of the seven module docs explains its level and says where it stands on the ladder, and `lake build PowerODE Burgers Heat Wave Stretching GeneralizedCLM HouLuo` checks all 18 modules. The general theorems behind them are LeanPDE's [@leanpde]: the solution of $u'=u^p$ and its lifespan, the characteristic solution of a scalar conservation law and its shock time, Kaplan's eigenfunction argument with its bound on the lifespan, the concavity argument and the small data theorem for wave equations, with local solutions for a $C^2$ source, the Hilbert transform as a Fourier multiplier and as a principal value, with the pair of Poisson kernels and their derivatives, the periodic Hilbert transform with its logarithmic kernel, and the comparison lemmas for Riccati inequalities and for the system $I'\ge J$, $J'\ge cI^2$. A level adds what is particular to it: the eigenfunction of an interval, explicit data for the wave equations, the explicit solutions of the two stretching models, the kernel and the quadratic form of the model at the wall, and numbers certified by FloatLib's `interval` tactic and SymLean's `cega`.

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

## Waves with a power source

::: plain
Level 2.5 replaces diffusion by waves: $u_{tt}-\Delta u=|u|^{p-1}u$ in the whole space, from data that vanish outside a ball. Nothing drains this solution. Its energy is conserved, but the source enters the energy with a minus sign, so the energy can be negative. Then the source has the upper hand at the start and conservation keeps it there: a negative power of $\int u^2$ is a positive and concave function of time, and once it decreases it would reach zero in finite time. The solution cannot live that long. With the source $|u|^p$ in three dimensions and $1<p<1+\sqrt2$, even small data have a finite lifespan, when the displacement has a nonnegative integral and the velocity a positive one.
:::

Let $u$ be a classical solution of $u_{tt}-\Delta u=|u|^{p-1}u$ on $\mathbb R^n$, $p>1$, with $u=g$ and $u_t=h$ at time zero, where $g$ and $h$ have compact support. Waves travel at speed one, so $u(t)$ vanishes outside a ball, every integral below is finite, and the {{c34.energy}}

$$
E=\int\Big(\tfrac12\big(u_t^2+|\nabla u|^2\big)-\frac{|u|^{p+1}}{p+1}\Big)\,dx
$$

is conserved. Levine's concavity argument [@levine1974], in the form of §12.5.1 of Evans [@evans2010], follows $I(t)=\frac12\int u^2$. Its derivative is $\int u\,u_t$, and the equation with one integration by parts gives $I''=\frac{p+3}{2}\int u_t^2+\frac{p-1}{2}\int|\nabla u|^2-(p+1)E$. When $E<0$ the last two terms are nonnegative, and the Cauchy-Schwarz inequality gives

$$
I\,I''\ \ge\ \frac{p+3}{4}\int u^2\int u_t^2\ \ge\ \Big(1+\frac{p-1}{4}\Big)I'^2 .
$$

So $I^{-(p-1)/4}$ is concave, and the ratio $y=I'/I$ obeys $y'\ge\frac{p-1}{4}\,y^2$, the inequality of level 0. When $y(0)>0$, that is $\int gh>0$, a solution of it becomes infinite no later than $\big(\frac{p-1}{4}\,y(0)\big)^{-1}=2\int g^2/\big((p-1)\int gh\big)$, so no classical solution lives longer:

```lean
-- from Wave.Blowup
theorem lifespan_le [Fact (0 < n)] (hp : 1 < p) {g h : ℝ^n → ℝ} (hg : HasCompactSupport g)
    (hh : HasCompactSupport h) (hE : energy p g h < 0) (hP : 0 < ∫ x, g x * h x) {T : ℝ}
    {u : ℝ^(n + 1) → ℝ} (hu : IsSolutionBefore (fun z ↦ -(|z| ^ (p - 1) * z)) g h T u) :
    T ≤ 2 * (∫ x, g x ^ 2) / ((p - 1) * ∫ x, g x * h x) := by
```

Here `energy p g h` is $E$ at time zero, and `IsSolutionBefore f g h T u` is LeanPDE's classical solution before $T$: the function $u$ is $C^2$ for $t<T$, solves $u_{tt}-\Delta u+f(u)=0$ for $0\le t<T$ and has the data $g$, $h$. LeanPDE writes the source on the left, so $f(z)=-|z|^{p-1}z$. `Wave.levine` needs no condition on $\int gh$ and states no time: for every compactly supported datum of negative energy on $\mathbb R^n$, $n\ge1$, the durations $T$ of all classical solutions have a common bound. Arbitrarily long solutions would glue to one that lives for all $t\ge0$, and on such a solution $I''\ge-(p+1)E>0$ makes $I'$ positive at some time, from which the argument runs. LeanPDE proves both statements for every potential $V\in C^2$ with $V(0)=0$ and $zV'(z)\le\Lambda V(z)$, $\Lambda>2$, in place of $-|z|^{p+1}/(p+1)$, for which $\Lambda=p+1$, and it derives them from the data alone: finite propagation keeps the solution in a ball, which makes the integrals finite and the energy conserved.

For the source $|u|^p$ in three dimensions no size is needed. John's theorem [@john1979], in the form that LeanPDE proves it, under two mean conditions that come from the proof in §12.5.2 of Evans [@evans2010], says that for $1<p<1+\sqrt2$ compactly supported data $g\in C^3$, $h\in C^2$ on $\mathbb R^3$ with $\int g\ge0$ and $\int h>0$, however small, have no arbitrarily long classical solutions of $u_{tt}-\Delta u=|u|^p$ (`Wave.john`). The quantity is now the mass $F(t)=\int u$, with $F''=\int|u|^p$. The source is nonnegative and so is the kernel of Kirchhoff's formula, so $u$ lies above the free wave with the same data. The free wave has mass $\int g+t\int h$ and sits in a shell of fixed width around the sphere $|x|=t$, whose volume is of order $t^2$. Jensen's inequality on the shell gives $F''\ge c\,t^{2-p}$ for large $t$, so $F$ grows at least like $t^{4-p}$. When the data vanish outside the ball of radius $R$, the solution itself stays in the ball of radius $R+t$, where Jensen's inequality gives $F''\ge C\,F^p/(R+t)^{3(p-1)}$. For $p^2-2p-1<0$, that is $p<1+\sqrt2$, a function that grows like $t^{4-p}$ cannot satisfy this inequality for all time.

The two theorems bound the lifespan of the solutions that exist, and they would hold for an equation without solutions. In $\mathbb R^3$ the solutions are there when the power is $C^2$. LeanPDE solves $u_{tt}-\Delta u+f(u)=0$ on $\mathbb R^3$ for a short time for every $f\in C^2$ and all compactly supported $g\in C^3$, $h\in C^2$, with no condition on the sign of $f$ or on $f(0)$. When the durations are bounded, the union of all solutions is a maximal solution: it lives up to a finite time, and no classical solution with the same data extends it. This is `Wave.levine_maximal` for $p>2$, where $|u|^{p-1}u$ is $C^2$, and `Wave.john_maximal` for $2\le p<1+\sqrt2$, where $|u|^p$ is $C^2$. At $p=2$ it is the polynomial $u^2$.

For smooth data and a smooth power the solution can be followed to the end of its lifespan. LeanPDE's maximal smooth wave either lives for all $t\ge0$ or is unbounded on every strip $[a,T)\times\mathbb R^3$ below a finite time $T$, and the two theorems exclude the first case: for $u_{tt}-\Delta u=u^3$ from smooth compactly supported data of negative energy (`Wave.levine_unbounded`), and for $u_{tt}-\Delta u=u^2$ from smooth compactly supported data with $\int g\ge0$ and $\int h>0$ (`Wave.john_unbounded`). The solution is smooth on $[0,T)\times\mathbb R^3$, every classical solution with the same data is a restriction of it, the durations of the classical solutions are exactly the times in $(0,T]$, and $T\le\int g^2/\int gh$ for the cubic equation when $\int gh>0$. Unbounded is a statement about a limit superior: there are times $t_k\to T$ and points $x_k$ with $|u(t_k,x_k)|\to\infty$. The theorems do not say that $\sup_x|u(t,x)|$ tends to infinity as $t\to T$.

The explicit data are multiples of two bumps on $\mathbb R^3$ that vanish outside the ball of radius $R>0$. The first is $(1-|x|^2/R^2)_+^4$, which is $C^3$, as the maximal solutions ask of a displacement. The second is smooth: it equals $\exp\big(-1/(1-|x|^2/R^2)\big)$ for $|x|<R$ and zero for $|x|\ge R$. Both are a profile $\psi$ of $P=1-|x|^2/R^2$ with $\psi(P)=0$ for $P\le0$: for $P>0$ the first has $\psi(P)=P^4$ and the second $\psi(P)=e^{-1/P}$. In polar coordinates every integral of such data becomes $4\pi R^3\int_0^1s^2\,\Phi(s,1-s^2)\,ds$. For the first bump $\Phi$ is a polynomial and `cas` evaluates the integral. For the cubic equation the data $A$ times the bump and $B$ times the bump have the energy

$$
E=\frac{65536\,\pi R}{2078505}\Big(B^2R^2+\frac{114}{7}A^2-\frac{425984}{2171085}A^4R^2\Big).
$$

When it is negative there is a maximal classical solution, and its lifespan is at most $A/B$ when $AB>0$. From $u=u_t=10\,(1-|x|^2)_+^4$ it is at most $1$ (`Wave.bump_levine_maximal_le_one`). For the smooth bump the energy is bounded, not evaluated: $\psi^2\le e^{-2}$ for $P\le1$, $\psi'\le4e^{-2}$ everywhere and $\psi^4\ge e^{-16/3}$ for $P\ge\frac34$ give $E\le4\pi R^3\big(\frac{B^2}{40}+\frac{A^2}{8R^2}-\frac{A^4}{25000}\big)$. This is negative when $625B^2R^2+3125A^2<A^4R^2$, as it is for $A=B=100$ and $R=1$:

```lean
-- from Wave.Blowup
theorem smoothBump_levine_unbounded_le_one :
    ∃ T u, IsUnboundedWave (fun z ↦ -z ^ 3) (fun x ↦ 100 * smoothBump 1 x)
      (fun x ↦ 100 * smoothBump 1 x) T u ∧ T ≤ 1 := by
```

Here `IsUnboundedWave f g h T u` is the statement of the paragraph on smooth data: $u$ is smooth on $[0,T)\times\mathbb R^3$ and solves the equation from the data $g$, $h$, no solution with the same data lives longer, and $u$ is unbounded on every strip $[a,T)\times\mathbb R^3$. For the quadratic equation $u_{tt}-\Delta u=u^2$ every pair $\delta$ times a bump, $\varepsilon$ times the same bump qualifies when $\delta\ge0$ and $\varepsilon>0$, because the bumps have positive integrals. The $C^3$ bump gives a maximal classical solution (`Wave.bump_john_maximal_sq`) and the smooth bump a solution that is unbounded near a finite time (`Wave.smoothBump_john_unbounded`). The level constructs no solution for $n\ne3$, for $p\le2$ in the first equation or for $p<2$ in the second, and it gives no limit of a norm at the end of the lifespan.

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

## Half of the transport

::: plain
Level 3.5 puts half of the transport term back: $\omega_t+\frac12\,u\,\omega_x=u_x\,\omega$. The velocity gradient is positive at the centre of the solution, so the flow carries the vorticity away from the centre while the stretching makes it grow. At half strength an explicit solution survives and still blows up. Its pole is a double pole, and its width shrinks like the cube root of the time that is left, more slowly than at level 3.
:::

The family $\omega_t+a\,u\,\omega_x=u_x\,\omega$, $u_x=H\omega$, of Okamoto, Sakajo and Wunsch [@okamoto2008] joins level 3, where $a=0$, to De Gregorio's model, where $a=1$. At $a=1/2$ it still has an explicit solution. Chen found it in self-similar form [@chen2020], and Lushnikov, Silantyev and Siegel found it independently, with a free scale, as their Theorem 2 [@lushnikov2021]. Take $K>0$ and a height $b(t)>0$, and let

$$
\omega=-\frac{2Kx}{(x^2+b^2)^2},\qquad u=\frac{Kx}{b\,(x^2+b^2)} .
$$

Then $u_x+i\omega=-K/\big(b\,(x-ib)^2\big)$: the simple pole of level 3 has become a double pole at height $b$. A computation by hand gives

$$
\omega_t+\tfrac12\,u\,\omega_x-u_x\,\omega=\frac{Kx\,(8b^2b'+K)}{b\,(x^2+b^2)^3},
$$

which vanishes at every $x$ exactly when $(b^3)'=-3K/8$. So the cube of the height decreases linearly, $b=(b_0^3-3Kt/8)^{1/3}$, and the pole reaches the real line at $T=8b_0^3/(3K)$. Lean checks the equation for this height: both fields are rational in $x$ and $b$, and `cas` verifies the identity. The model is invariant under translations, which moves the solution to any centre $x_0$, and the solution theorem `GeneralizedCLM.isClassicalSolutionOn_translate` holds for every $K>0$ and all real $b_0$ and $x_0$, which correspond to the three constants of Theorem 2: its scale, its singularity time and its centre.

The relation $u_x=H\omega$ comes from the Hilbert pair of level 3. The vorticity is $K/b$ times the derivative of the Poisson kernel $b/(b^2+x^2)$, and the velocity gradient is $K/b$ times the derivative of the conjugate kernel $x/(b^2+x^2)$. LeanPDE's classical solutions ask for the relation between $L^2$ classes, under the Fourier multiplier $-i\operatorname{sgn}\xi$, and in that sense the derivatives of this pair form a pair again (LeanPDE's `isHilbertPair_deriv_poisson`). The paper defines $H$ as a {{c34.principal-value}}, and the relation holds in that form too, at every point: the integrals $\frac1\pi\int_{|x-y|>\varepsilon}\omega(y)/(x-y)\,dy$ converge to $u_x(x)$ as $\varepsilon\to0$. LeanPDE's `IsHilbertPair.hasHilbertPV` proves the step from the first form to the second for every integrable, locally Lipschitz function whose Hilbert transform is continuous. It asks for no compact support, which the rational profiles here do not have. The theorem of the level states the solution, this relation and the quantities that blow up:

```lean
-- from GeneralizedCLM.Blowup
theorem blowup {K b₀ : ℝ} (hK : 0 < K) (hb₀ : 0 < b₀) (x₀ : ℝ) :
    let T := 8 * b₀ ^ 3 / (3 * K)
    let w := NonlinearHeat.odeSolution 2 (3 * K / (8 * b₀ ^ 3))
    let F := (fields K b₀).translate x₀
    DeGregorio.IsClassicalSolutionOn (1 / 2) F (Iio T) ∧
      (∀ x, F.vorticity x 0 = -(2 * K * (x - x₀)) / ((x - x₀) ^ 2 + b₀ ^ 2) ^ 2) ∧
      (∀ t, F.velocity x₀ t = 0) ∧
      (∀ t < T,
        (∀ x, HasHilbertPV (fun y ↦ F.vorticity y t) x (deriv (fun y ↦ F.velocity y t) x)) ∧
        IsGreatest (range fun x ↦ |F.vorticity x t|) (√3 * w t) ∧
        deriv (fun x ↦ F.velocity x t) x₀ = 8 / 3 * w t ∧
        Integrable (fun x ↦ F.velocity x t ^ 2) ∧
        ∫ x, F.velocity x t ^ 2 = 4 * Real.pi * K / 3 * w t ∧
        ∀ x, F.vorticity x t =
          (T - t)⁻¹ * profile K ((x - x₀) / (T - t) ^ (1 / 3 : ℝ))) ∧
      T = NonlinearHeat.odeBlowUpTime 2 (3 * K / (8 * b₀ ^ 3)) ∧ Tendsto w (𝓝[<] T) atTop :=
```

`GeneralizedCLM.blowup` gives, for all $K,b_0>0$ and real $x_0$, a classical solution at all times before $T$ from the vorticity $-2K(x-x_0)/((x-x_0)^2+b_0^2)^2$, with velocity zero at $x_0$. For $t<T$ the maximum of $|\omega|$ is $\sqrt3\,w(t)$, the velocity gradient at $x_0$ is $\frac83\,w(t)$ and the energy $\int u^2$ is $\frac{4\pi K}{3}\,w(t)$, where $w(t)=1/(T-t)$ is the level 0 solution of $w'=w^2$ from $3K/(8b_0^3)$. The vorticity is exactly self-similar, $\omega(x,t)=(T-t)^{-1}\,\Omega\big((x-x_0)/(T-t)^{1/3}\big)$ with $\Omega(\xi)=-2K\xi/(\xi^2+\beta^2)^2$ and $\beta=(3K/8)^{1/3}$, and the member $K=\sqrt{3/8}$ has Chen's profile (2.2), which is `GeneralizedCLM.profile_sqrt`.

Two things differ from level 3. The length scale is $(T-t)^{1/3}$ and not $T-t$: the transport slows the collapse. And the energy $\int u^2$ is finite before $T$, while the velocity $A\arctan(x/b)$ of level 3 has infinite energy. The family has no third member of this kind. By Theorem 3 of Lushnikov, Silantyev and Siegel, which is not formalized here, $a=0$ and $a=1/2$ are the only values with a solution of this form, one conjugate pair of power singularities and nothing else.

## The next level

::: plain
At full strength the transport term leaves no solution of this form, and a proof needs a computed profile and certificates.
:::

De Gregorio's model $\omega_t+u\,\omega_x=u_x\,\omega$ is the member $a=1$ of the family, with the whole advection [@degregorio1990]. Chen, Hou and Huang proved that it blows up from smooth data, by a profile found numerically and a stability estimate checked with computer help [@chenhouhuang2021]. Its Lean proof, `DeGregorio.blowup`, is level 4, the library `DeGregorio` of this package, outside this book. There the solution is self-similar only in the limit, and its profile expands as the blowup time comes near: the length scale is $(T-t)^{\gamma}$ with $\gamma=1$ at level 3, $\gamma=\frac13$ at level 3.5 and $\gamma=-1$ at level 4.

## The model at the wall

::: plain
Level 4.5 stands between De Gregorio's model and the Boussinesq system. Luo and Hou computed a solution of the axisymmetric Euler equations in a cylinder whose vorticity seems to become singular at a point of the wall, and wrote a model in one space dimension for the flow along the wall. The flow carries a second quantity, a temperature, and the slope of the temperature drives the vorticity. Where the flow converges the feedback closes: the vorticity pulls the fluid in, the incoming fluid steepens the temperature, and the steeper temperature feeds the vorticity. The proof needs no profile and no certificate. Two weighted averages, one of the temperature and one of its product with the vorticity, obey a pair of inequalities that leaves them only a finite time.
:::

The model is

$$
\omega_t+u\,\omega_x=\theta_x,\qquad\theta_t+u\,\theta_x=0,\qquad u_x=H\omega,
$$

for a vorticity $\omega$ and a temperature $\theta$ of period $L$ in $x$, with $H$ the {{c34.periodic-hilbert}}. Luo and Hou proposed it for the wall in their scenario for the axisymmetric Euler equations [@luo2014]: $\omega$ stands for the angular vorticity at the wall and $\theta$ for the square of the swirl, or for the temperature of a Boussinesq flow in a half plane. It is De Gregorio's model with the stretching term $u_x\,\omega$ replaced by the slope of a second field that the flow carries. Choi, Hou, Kiselev, Luo, Šverák and Yao proved that there are smooth data from which it has no smooth global solution [@choi2017]. In the periodic case, Section 4 of their paper, in the numbering of arXiv:1407.4776v2, takes smooth data with $\omega_0$ and $\theta_{0x}$ odd and nonnegative on the half period $[0,L/2]$ and with

$$
I_0=\int_0^{L/2}\big(\theta_0(x)-\theta_0(0)\big)\cot(\pi x/L)\,dx>0 .
$$

The last condition cannot be dropped: $\omega=0$ with $\theta$ constant satisfies the others, has $I_0=0$ and is a global solution.

The proof watches two moments of the solution,

$$
I(t)=\int_0^{L/2}\big(\theta(x,t)-\theta(0,t)\big)\cot(\pi x/L)\,dx,\qquad J(t)=\frac2\pi\int_0^{L/2}\big(\theta(x,t)-\theta(0,t)\big)\,\omega(x,t)\cot(\pi x/L)\,dx .
$$

The paper normalizes $\theta_0(0)=0$, and the flow keeps this, because the velocity of an odd vorticity vanishes at $x=0$. Subtracting $\theta(0,t)$ makes the normalization unnecessary. On the half period the vorticity is nonnegative and the velocity is not positive, so the flow carries the larger values of $\theta$ toward the origin, where the weight $\cot(\pi x/L)$ is large, and $I$ grows. More precisely, Lemma 4.1 of the paper writes $-u(x)\cot(\pi x/L)$ on the half period as $\frac1\pi\int_0^{L/2}K(x,y)\,\omega(y)\cot(\pi y/L)\,dy$, with a kernel $K\ge0$ that has $K\ge2$ for $x<y$, which gives $I'\ge J$. The derivative of $J$ has two parts. One is controlled by the sign of a quadratic form of the vorticity (Lemma 4.2), and the other is at least $(2/L^2)\,I^2$ by the Cauchy-Schwarz inequality. So

$$
I'\ge J,\qquad J'\ge\frac{2}{L^2}\,I^2,\qquad I(0)=I_0>0,\qquad J(0)\ge0 .
$$

This is level 0 at second order. Since $J\ge0$, the function $w=I_0+\int_0^tJ$ does not decrease and stays below $I$, so $J'\ge(2/L^2)\,I_0^2$, and $y=\sqrt{w-I_0}$ is at least $I_0t/L$. The quantity $J^2-\frac{4}{3L^2}\,w^3$ does not decrease either, which gives $y'\ge y^2/(\sqrt3\,L)$ for $t>0$. From the time $\delta=L\sqrt{\sqrt3/I_0}$ on, LeanPDE's lemma for this Riccati inequality leaves the solution less than $\sqrt3\,L/y(\delta)\le\delta$, so $T<2\delta$:

```lean
-- from HouLuo.Blowup
theorem lifespan_lt (hL : 0 < L) (h : IsSolution L T ω θ) (hω : (ω · 0).Odd)
    (hθ : (deriv (θ · 0)).Odd) (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω x 0)
    (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv (θ · 0) x) (hI : 0 < moment L (θ · 0)) :
    T < 2 * L * √(√3 / moment L (θ · 0)) := by
```

Here `moment L` is the functional $I$, and `IsSolution L T ω θ` asks that $\omega$ be $C^1$ and $\theta$ be $C^2$ on the closed slab $\mathbb R\times[0,T]$, both of period $L$, and that the two equations hold for $0<t<T$ with the velocity of the paper,

$$
u(x)=\frac1\pi\int_0^L\omega(y)\,\log\big|\sin(\pi(x-y)/L)\big|\,dy .
$$

The theorem of the paper states no time. The bound $T<2L\sqrt{\sqrt3/I_0}$ comes from this comparison, and its constant is not optimal. `HouLuo.blowup` is the consequence that no solution of the class exists for all time:

```lean
-- from HouLuo.Blowup
theorem blowup (hL : 0 < L) (hω : ω₀.Odd) (hθ : (deriv θ₀).Odd)
    (hω₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ ω₀ x) (hθ₀ : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv θ₀ x)
    (hI : 0 < moment L θ₀) :
    ¬ ∃ ω θ : ℝ → ℝ → ℝ,
      (∀ T > 0, IsSolution L T ω θ) ∧ (∀ x, ω x 0 = ω₀ x) ∧ (∀ x, θ x 0 = θ₀ x) := by
```

A smooth global solution is in the class for every $T$, so this contains the statement of the paper for the data of Section 4. It also excludes the global solutions that are only $C^1\times C^2$, of which the paper says nothing: that stronger conclusion is a statement of this library, proved by the argument of Section 4. `HouLuo.exists_blowup` is the theorem in the words of the paper: for every $L>0$ there are smooth data of period $L$ without a global solution. The data are $\sin(2\pi x/L)$ and $1-\cos(2\pi x/L)$, for which $I_0=L/\pi$, and for $L=1$ a solution from them lives less than $4.67$ units of time (`HouLuo.sine_lifespan_lt_one`).

The Lean proof keeps the order of the paper and adds what the paper takes as known. The solution is unique in the class $C^1\times C^2$, by an energy estimate with the $L^2$ bound of the periodic Hilbert transform, so the reflected solution is the solution and the symmetry persists. The signs persist by a minimum principle on the half period, whose end points the flow does not move. Lemma 4.2 is proved in the variable $\xi=\log\tan(\pi x/L)$, where the velocity formula is a convolution and the derivative falls on the density, not on the singular kernel. The level does not prove that a solution exists for a short time, and it does not say which norm becomes infinite. It excludes global solutions and bounds the time of every solution of the class.

## The upper levels

Levels 5 to 7 are the proofs of Parts I and II: the forced Boussinesq system at level 5, the forced and the unforced Euler equations at level 6 and the forced Navier–Stokes equations at level 7. Level 8, the Navier–Stokes nonuniqueness of Hou, Wang and Yang, is outside this book, like level 4. The proofs of Parts I and II also drive their growth through ordinary differential equations, such as the four equations of one stage in [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation). What makes them long is that the growth has to be kept up over many scales and against error terms, which the levels of this chapter never meet.
