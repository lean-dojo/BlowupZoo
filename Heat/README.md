# Level 2: The heat equation with a quadratic source

Burgers' equation of level 1 has no diffusion at all, and this level adds it. On an interval $(0,L)$ with zero boundary values, the heat equation with a quadratic source reads

$$
u_t-u_{xx}=u^2,\qquad u(t,0)=u(t,L)=0.
$$

Diffusion spreads a solution out, and a zero boundary value drains it. Neither stops the source $u^2$ once the solution is large in the right weighted average.

This is a different kind of result from levels 0 and 1. There we had a solution and watched it blow up. Here the theorems rule out a solution that exists for all time, and they bound how long one can exist. And the level 0 equation is still what drives the proof, in a new form: the moment $\eta$ of the solution against the first Dirichlet eigenfunction, with eigenvalue $\lambda$, satisfies $\eta'\geq\eta^2-\lambda\eta$. That's the level 0 equation with a linear damping term, and it's already enough.

## What we prove

Fix $L>0$. On the interval $(0,L)$ the first Dirichlet eigenfunction, scaled to have integral one, is

$$
w(x)=\frac{\pi}{2L}\sin\frac{\pi x}{L},
$$

with eigenvalue $\lambda=(\pi/L)^2$. A solution on $[0,T]$ from a datum $g$ is a function $u(t,x)$ with these five properties:

- $u$ is continuous on $[0,T]\times[0,L]$.
- $u$ is $C^2$ in $(t,x)$ on the open set $(0,T)\times(0,L)$.
- $u_t-u_{xx}=u^2$ on $(0,T)\times(0,L)$.
- $u(t,0)=u(t,L)=0$ for $0<t<T$.
- $u(0,x)=g(x)$ for $0<x<L$.

Let $g\geq 0$ on $(0,L)$, and suppose that its moment $\eta_0=\int_0^Lwg\thinspace dx$ is larger than $\lambda$. We prove the following two properties:

- **No global solution.** [`Heat.blowup`](Blowup.lean#L173): it is not true that a solution from $g$ exists on $[0,T]$ for every $T>0$.
- **A bound on the lifespan.** [`Heat.lifespan_le`](Blowup.lean#L227): a solution from $g$ on $[0,T]$ has

  $$
  T\leq\frac{1}{\lambda}\log\frac{\eta_0}{\eta_0-\lambda}.
  $$

The theorems cover every length $L>0$ and every such datum $g$. They exclude global solutions and bound the lifespan. They don't state that a solution exists for a short time, or what becomes unbounded.

Three corollaries evaluate the theorems on sine data.

- [`Heat.sine_blowup`](Blowup.lean#L207): the datum $A\sin(\pi x/L)$ has moment $A\pi/4$, so it has no global solution when $A>4\pi/L^2$.
- [`Heat.sine_blowup_pi`](Blowup.lean#L215): on $(0,\pi)$ the datum $(13/10)\sin x$ has no global solution.
- [`Heat.sine_lifespan_le_pi`](Blowup.lean#L241): on $(0,\pi)$ a solution from $4\sin x$ on $[0,T]$ has $T\leq\log(\pi/(\pi-1))$, and this number is below $0.3832$.

The two comparisons with $\pi$ in the last two corollaries, $4/\pi<13/10$ and $\log(\pi/(\pi-1))<0.3832$, are proved by the `interval` tactic of [FloatLib](https://github.com/lean-dojo/FloatLib). The two main theorems use no certified computation.

Nothing in [`ComparatorChallenges/`](../ComparatorChallenges/README.md) states this level's theorems. The statement is the one in [`Blowup.lean`](Blowup.lean), with the class of solutions of PDEAtlas, [`IsInteriorDirichletSquareSolution`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Parabolic/Heat/Nonlinear/DirichletMoment.lean#L42): $C^2$ inside the space-time cylinder, continuous up to its closure, zero at the two ends at positive times, and equal to $g$ at time zero.

## Comparison with the original result

The argument is known as Kaplan's eigenfunction method:

S. Kaplan, *On the growth of solutions of quasi-linear parabolic equations*, Communications on Pure and Applied Mathematics, 16 (1963), 305–330. [doi:10.1002/cpa.3160160307](https://doi.org/10.1002/cpa.3160160307).

The PDEAtlas module that holds the last step of the proof, `DirichletBlowup.lean`, cites this paper and L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19, American Mathematical Society, 2010, §9.4.1, Theorem 1 (blow-up for large data). The module of this folder cites Evans, for that theorem and its proof on pp. 548–549. The statement sheet sets the Lean statements against our own text, not against these two sources.

In Lean, a solution is $C^2$ only inside the cylinder and merely continuous up to its boundary, so nothing is assumed about derivatives of $u$ at the two ends, and the datum is taken on the open interval. This is why the proof differs from the classical sketch in one place, as described below. The other thing to keep in mind is that the thresholds we prove are upper bounds: the ratio $1$ in $\eta_0>\lambda$ is the ratio of Kaplan's argument, a bound for the threshold and not its exact value.

## Testing against the first eigenfunction

The idea is to follow a single number instead of the whole solution. We let

$$
\eta(t)=\int_0^Lw(x)u(t,x)\thinspace dx.
$$

Differentiating under the integral and integrating by parts twice gives

$$
\eta'=-\lambda\eta+\int_0^Lwu^2\thinspace dx.
$$

The weight $w$ is a probability density, so Jensen's inequality gives $\int wu^2\geq\eta^2$. Hence

$$
\eta'\geq\eta^2-\lambda\eta.
$$

This is the level 0 equation $\eta'=\eta^2$ with a linear damping term. When $\eta(0)>\lambda$ the right side is positive, and $\eta$ blows up no later than the solution of $\eta'=\eta^2-\lambda\eta$, whose blowup time is $\lambda^{-1}\log(\eta_0/(\eta_0-\lambda))$.

PDEAtlas proves this on every bounded open set of $\mathbb{R}^n$, for every nonnegative Dirichlet eigenfunction of integral one. Here we supply the interval and its eigenfunction.

In Lean we follow this sketch with one change. The solution is only continuous up to the boundary, so the integration by parts above is not available on the whole interval. Instead, we test against compactly supported truncations of $w$, which satisfy the eigenfunction equation as an inequality with a small additive error. The moment of $u$ against such a test function satisfies the inequality of the sketch up to that error. The error is absorbed by a slightly larger damping $\lambda+\delta$ and a slightly smaller initial moment, a comparison lemma for $y'+\lambda y\geq y^2$ bounds the time, and $\delta\to 0$ gives the stated bound. So we never use a derivative of $u$ at the boundary, or any regularity of the boundary. Multiplying the inequality for the test function by $u$ needs $u\geq 0$, which comes from the minimum principle, and the same nonnegativity gives the lower bound of the initial moment.

## How the proof is organized

The general argument is in three modules of PDEAtlas: [`DirichletMoment.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Parabolic/Heat/Nonlinear/DirichletMoment.lean), [`DirichletTest.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Parabolic/Heat/Nonlinear/DirichletTest.lean) and [`DirichletBlowup.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Parabolic/Heat/Nonlinear/DirichletBlowup.lean). [`Blowup.lean`](Blowup.lean) supplies the interval.

| Step | Main result |
|---|---|
| A solution from $g\geq 0$ is nonnegative, by the minimum principle | `IsInteriorDirichletSquareSolution.nonneg` |
| Compactly supported truncations of $w$ satisfy the eigenfunction equation up to a small additive error | `dirichletTest`, `neg_mul_dirichletTest_le_laplacian` |
| The moment against a truncation satisfies the inequality of the sketch up to that error | `IsInteriorDirichletSquareSolution.compact_moment_inequality` |
| The scalar comparison, with $\delta\to 0$, gives the bound on the lifespan | `IsInteriorDirichletSquareSolution.lifespan_le` |
| Taking $T$ beyond the bound excludes global solutions | `not_global_interior_square_solution` |
| The eigenfunction of the interval satisfies $w''=-\lambda w$ | [`laplacian_eigenfunction`](Blowup.lean#L139) |
| It has integral one | [`integral_eigenfunction`](Blowup.lean#L150) |
| It vanishes at the two ends | [`eigenfunction_eq_zero_of_mem_frontier`](Blowup.lean#L144) |
| The theorems on the interval | `Heat.blowup`, `Heat.lifespan_le` |

The derivative and the integrals of $w$ are computed by the `cas` tactic of [SymLean](https://github.com/lean-dojo/SymLean). Integrals over the interval in $\mathbb{R}^1$ become integrals over $(0,L)$ through the coordinate map, which preserves volume, and the boundary of the interval is contained in the two ends, where $w$ vanishes.

## Understanding the constants

Which numbers does Kaplan's argument on an interval give, which theorems link them, and what changes when one of them improves? [`Constants.lean`](Constants.lean) writes the answers down for our [web of constants](../Constants/README.md), with theorems that link the constants for every value of their inputs.

| Constant | What a value $v$ says | Value | Where it comes from |
|---|---|---|---|
| `heat.ratio` | on every interval, a datum $g\geq 0$ with $\eta_0>v\lambda$ has no global solution | $1$ | `Heat.blowup` |
| `heat.sine` | on every interval $(0,L)$, $A\sin(\pi x/L)$ has no global solution once $AL^2>v$ | $4\pi$ | `Heat.sine_blowup`, and $4\pi\kappa$ from a ratio $\kappa\geq 0$ (`Heat.sine_blowup_of_ratio`) |
| `heat.amplitude` | on $(0,\pi)$, $A\sin x$ has no global solution once $A>v$ | $1.27323955$ | $c/\pi^2$ from a value $c$ of `heat.sine`: $4/\pi$ rounded up |
| `heat.eigenvalue` | the eigenvalue $(\pi/L)^2$ of $(0,\pi)$ is at most $v$ | $1$ | $(\pi/\pi)^2=1$ |
| `heat.moment` | the moment of $4\sin x$ on $(0,\pi)$ is at least $v$ | $\pi$ | `Heat.integral_eigenfunction_mul_sine` |
| `heat.lifespan` | a solution from $4\sin x$ on $(0,\pi)$ on $[0,T]$ has $T\leq v$ | $\log(\pi/(\pi-1))\approx 0.38318$ | `Heat.sine_lifespan_le_pi`, and Kaplan's bound at $\lambda\leq 1$ and $\eta_0\geq\pi$ |

Kaplan's bound $\lambda^{-1}\log(\eta_0/(\eta_0-\lambda))$ grows with $\lambda$ and decreases with $\eta_0$ ([`Heat.inv_mul_log_div_sub_le`](Blowup.lean#L269)), so an upper bound of the eigenvalue and a larger lower bound of the moment bound the lifespan. The condition `heat.large`, Kaplan's hypothesis $\eta_0>\lambda$ for $4\sin x$ on $(0,\pi)$, holds with margin $\pi-1$.

The `propagate_constants` command proves the new value of `heat.amplitude` and the condition in Lean, as `Heat.certified.heat.amplitude` and `Heat.certified.heat.large`. So every $A>1.27323955$ excludes global solutions from $A\sin x$ on $(0,\pi)$, where `Heat.sine_blowup_pi` takes $A=13/10$. These values rest on `cert_close` of SymLean, whose interval test the kernel evaluates. The eigenvalue and the moment of $4\sin x$ are exact, so their values don't improve. Kaplan's bound at the eigenvalue $1$ and the moment $\pi$ is the proved $\log(\pi/(\pi-1))$, and the lifespan gets no new value.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Blowup.lean`](Blowup.lean) | The interval and its eigenfunction, `Heat.blowup`, `Heat.lifespan_le` and the three corollaries for sine data |
| [`Constants.lean`](Constants.lean) | The numbers of the level in the web of constants, the theorems that link them, and the values that `propagate_constants` proves |

The module docstring at the top of `Blowup.lean` tells the same story in a page, and that's where I'd begin. (LeanPDE, in that text, is PDEAtlas under the name of its Lake package.)

To build this part of the library:

`lake build Heat`

## Further reading

- [The ladder notes of level 2, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/ladder-level-2/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-2.pdf)
- [Level 2 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-2.html)
- [Previous level: Burgers' equation](../Burgers/README.md)
- [Next level: wave equations with a power source](../Wave/README.md)
