# Level 3: The vortex stretching model

At levels 2 and 2.5 the source is a power of the solution at the same point. At this level it becomes nonlocal. The vortex stretching model keeps only the stretching term of the vorticity equation, on the line,

$$
\omega_t=u_x\omega,\qquad u_x=H\omega,
$$

where $H$ is the Hilbert transform on $\mathbb{R}$. So the model is $\omega_t=(H\omega)\omega$.

This is the first nonlocal level of the ladder, and like level 0 it has explicit solutions. The theorem gives a two-parameter family of solutions that blow up at a finite time, and the maximum of the vorticity and the velocity gradient at the origin are written in terms of the level 0 solution of $w'=w^2$.

It's also the first member of a family that the next levels continue. In $\omega_t+au\omega_x=u_x\omega$, $u_x=H\omega$, it is the case $a=0$. Level 3.5 adds transport at half strength and still has an explicit solution. At full strength, level 4, the formula is gone, and the blowup is proved from a computer-assisted profile instead.

## What we prove

Let $A>0$ and $c>0$. Put $T=2c/A$ and $b(t)=c-At/2$, and define

$$
\omega(x,t)=\frac{-Ax}{x^2+b(t)^2},\qquad u(x,t)=A\arctan\frac{x}{b(t)}.
$$

Let $w(t)=A/(2c-At)$, the solution of $w'=w^2$ with $w(0)=A/(2c)$. In [`Stretching.blowup`](Blowup.lean#L178) we prove the following properties:

- **Classical solution.** The pair $(\omega,u)$ is a classical solution of the model on $[0,T)$. This means three things at every time $t$ in $[0,T)$: $\omega$ is differentiable in $(x,t)$ and $u$ is differentiable in $x$, $\omega_t=u_x\omega$ at every $x$, and $u_x(\cdot,t)$ is the Hilbert transform of $\omega(\cdot,t)$, as functions in $L^2$.
- **Initial vorticity.** $\omega(x,0)=-Ax/(x^2+c^2)$ for all $x$.
- **Bounded velocity.** $u(0,t)=0$ for all $t$, and $\lvert u(x,t)\rvert\leq A\pi/2$ for all $x$ and $t$.
- **Vorticity and velocity gradient.** For every $t$ in $[0,T)$, the maximum of $\lvert\omega(x,t)\rvert$ over $x$ is $w(t)$, and $u_x(0,t)=2w(t)$.
- **Finite-time blowup.** $T$ is the blowup time of $w$, and $w(t)$ tends to infinity as $t$ increases to $T$.

So the velocity stays bounded while the vorticity and the velocity gradient at the origin blow up at $T=2c/A$. The theorem is about this family of data. It says nothing about other data.

Like the levels before it, this one has no statement file in [`ComparatorChallenges/`](../ComparatorChallenges/README.md). The statement is the one in [`Blowup.lean`](Blowup.lean), with the two definitions of level 0 for the last two properties (`odeSolution`, `odeBlowUpTime`) and two more definitions of PDEAtlas. The first is [`DeGregorio.IsClassicalSolutionOn`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Fluid/DeGregorio/Model.lean#L115), the class of solutions of the family $\omega_t+au\omega_x=u_x\omega$, $u_x=H\omega$, here with $a=0$. The second is [`IsHilbertPair`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Analysis/Fourier/HilbertTransform/RealPair.lean#L36), the relation "$v$ is the Hilbert transform of $\omega$" that the class uses for $u_x=H\omega$, with $H$ the Fourier multiplier $-i\thinspace\mathrm{sgn}\thinspace\xi$ on $L^2$.

## Comparison with the original result

The model is due to

P. Constantin, P. D. Lax and A. Majda, *A simple one-dimensional model for the three-dimensional vorticity equation*, Communications on Pure and Applied Mathematics, 38 (1985), 715–724. [doi:10.1002/cpa.3160380605](https://doi.org/10.1002/cpa.3160380605).

They solved it for general data:

$$
\omega(x,t)=\frac{4\omega_0(x)}{\bigl(2-tH\omega_0(x)\bigr)^2+t^2\omega_0(x)^2}.
$$

We take this formula from equation (26) of P. M. Lushnikov, D. A. Silantyev and M. Siegel, Journal of Nonlinear Science, 31 (2021), article 82 ([arXiv:2010.01201v2](https://arxiv.org/abs/2010.01201v2)), who quote it from that paper. The family of this level is that formula for $\omega_0(x)=-Ax/(x^2+c^2)$, by a computation on paper.

We don't state the general formula in Lean. We check the family directly, and the statement sheet sets the theorem against our own text. So the formalization captures one explicit family of solutions, in a class where the relation $u_x=H\omega$ holds in $L^2$, and not the general solution formula.

## A pole that moves to the real line

Where do these formulas come from? The function

$$
z=H\omega+i\omega
$$

is the boundary value of a holomorphic function in the lower half plane, and the model becomes

$$
z_t=\frac{z^2}{2}
$$

there. This is the complex form of level 0 with $p=2$, with solution $z_0/(1-tz_0/2)$. For $z_0=-iA/(x-ic)$ it gives

$$
z=\frac{-iA}{x-ib(t)},
$$

a simple pole at $ib(t)$, in the upper half plane, that moves down and reaches the real line at $t=T$. The imaginary part of $z$ is $\omega$ and the real part is $u_x=Ab/(x^2+b^2)$.

The Lean proof does not use this derivation. We take the two formulas and check each property. Both derivatives are rational, so the equation $\omega_t=u_x\omega$ is an identity of rational functions. The relation $u_x=H\omega$ comes from the Poisson kernel: the function $x/(b^2+x^2)$ is the Hilbert transform of $b/(b^2+x^2)$, and $H^2=-1$ turns a pair $(f,Hf)$ into $(Hf,-f)$. Finally $\lvert\omega(\cdot,t)\rvert$ has maximum $A/(2b)$, at $x=b$, and $A/(2b)$ is $w(t)$. The blowup of $w$ is level 0.

## How the proof is organized

Everything is in [`Blowup.lean`](Blowup.lean), on top of two facts of PDEAtlas about the Hilbert transform.

| Step | Main result |
|---|---|
| The velocity gradient $u_x=Ab/(x^2+b^2)$ | [`hasDerivAt_velocity`](Blowup.lean#L92) |
| The time derivative $\omega_t=-A^2xb/(x^2+b^2)^2$ | [`hasDerivAt_vorticity`](Blowup.lean#L103) |
| The conjugate Poisson kernel is the Hilbert transform of the Poisson kernel | `isHilbertPair_poisson` (PDEAtlas) |
| $H^2=-1$ rotates a Hilbert pair | `IsHilbertPair.rotate` (PDEAtlas) |
| $u_x$ is the Hilbert transform of $\omega$ | [`isHilbertPair`](Blowup.lean#L111) |
| The classical solution for $0\leq t<T$, where $b(t)>0$ | [`isClassicalSolutionOn`](Blowup.lean#L123) |
| $\lvert\omega(\cdot,t)\rvert$ has maximum $A/(2b)$, at $x=b$ | [`isGreatest_abs_vorticity`](Blowup.lean#L155) |
| $A/(2b)$ is the level 0 solution $w(t)$ | [`solution_two_eq`](Blowup.lean#L146) |
| The five properties together | `Stretching.blowup` |

The proof of `Stretching.blowup` uses no certified computation. The time derivative of $\omega$ and the identity for $w$ are proved by `cas`, the computer algebra tactic of [SymLean](https://github.com/lean-dojo/SymLean). The other algebra is closed by tactics of Mathlib.

## Understanding the constants

How do the numbers of this solution depend on $A$ and $c$? Not at all, once we measure them in the right unit. The theorem names four quantities: the blowup time $T=2c/A$, the maximum $w(t)$ of $\lvert\omega(\cdot,t)\rvert$, the velocity gradient $2w(t)$ at the origin and the bound $A\pi/2$ of the velocity. The blowup time is $1/\max\lvert\omega_0\rvert$, the maximum of $\lvert\omega\rvert$ is $1/(T-t)$, the velocity gradient at the origin is $2/(T-t)$, and the velocity stays below $\pi/2$ times $A$.

In [`Constants.lean`](Constants.lean) each of these numbers goes into our [web of constants](../Constants/README.md) as a statement about the whole family. On $[0,T)$ the maximum of $\lvert\omega(\cdot,t)\rvert$ is at most and at least $1/(T-t)$ (`typeI_le`, `rate_ge`), and $\lvert u\rvert\leq(\pi/2)A$ (`velocity_le`). Two theorems derive the other values. At $t=0$ the upper bound gives the blowup time, $T\lvert\omega(x,0)\rvert\leq 1$ at every $x$ (`time_le`). Since $u_x(0,t)$ is twice the maximum of $\lvert\omega(\cdot,t)\rvert$, the lower bound gives $u_x(0,t)\geq 2/(T-t)$ (`gradient_ge`).

| Quantity | Unit | Proved value |
|---|---|---|
| Type I bound of the vorticity, `stretching.typeI` | $1/(T-t)$ | at most $1$ |
| Blowup rate of the vorticity, `stretching.rate` | $1/(T-t)$ | at least $1$ |
| Velocity gradient at the origin, `stretching.gradient` | $1/(T-t)$ | at least $2$ |
| Velocity, `stretching.velocity` | $A$ | at most $\pi/2$ |
| Blowup time, `stretching.time` | $1/\max\lvert\omega_0\rvert$ | at most $1$ |

The `propagate_constants` command proves the values $1$ and $2$ of the blowup time and the velocity gradient as `Stretching.certified.stretching.time` and `Stretching.certified.stretching.gradient`. They rest on `cert_close` of SymLean, a numerical check that the kernel evaluates. Each value agrees with the ladder text, which the module cites as the printed source. The level has no condition that must close.

The four numbers are exact for this family, but the web records one-sided bounds, and both sides are registered only for the maximum of $\lvert\omega\rvert$. Lean does not prove that $\pi/2$ and the value $1$ of the blowup time are the least values.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Blowup.lean`](Blowup.lean) | The explicit fields, the steps above and `Stretching.blowup` |
| [`Constants.lean`](Constants.lean) | The blowup time, the rates of the vorticity and of the velocity gradient at the origin and the bound of the velocity in the web of constants |

The whole proof is in one file, so the module text at the top of `Blowup.lean` is the obvious way in. Don't be thrown by LeanPDE there: it's the Lake package of PDEAtlas.

To build this part of the library:

`lake build Stretching`

## Further reading

- [The ladder notes of level 3, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/ladder-level-3/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-3.pdf)
- [Level 3 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-3.html)
- [Previous level: wave equations with a power source](../Wave/README.md)
- [Next level: the generalized Constantin–Lax–Majda model](../GeneralizedCLM/README.md)
