# Level 1: The inviscid Burgers equation

Level 0 was an ordinary differential equation. Our first partial differential equation is the inviscid Burgers equation,

$$
u_t+uu_x=0,\qquad u(0,x)=u_0(x).
$$

Each value of the datum $u_0$ travels along a straight line at its own speed. Where the datum decreases, faster values start behind slower ones, and the lines meet. The solution itself stays bounded, but its slope becomes infinite when the first two lines meet, at the time $T=-1/\min u_0'$. Along the steepest of these lines the negative slope solves the equation $w'=w^2$ of level 0, and $T$ is its blowup time.

Here, for the first time, the singularity is in a derivative rather than in the solution. There's also a bit of floating point in this level: one of the two data we treat comes out of a binary64 computation, and Lean bounds its shock time without trusting the computation that produced it.

## What we prove

As at level 0, [`ComparatorChallenges/`](../ComparatorChallenges/README.md) has no statement file for this one. We prove the library theorem [`Burgers.gradient_blowup`](Blowup.lean#L73) for every real function $u_0$ on the line with these four properties:

- $u_0$ is $C^1$.
- $u_0$ is bounded: $\lvert u_0(x)\rvert\leq M$ for all $x$.
- The slope of $u_0$ has a minimum at a point $\xi_0$: $u_0'(\xi_0)\leq u_0'(x)$ for all $x$.
- That minimum is negative: $m=u_0'(\xi_0)<0$.

Put $T=-1/m$. Let $u$ be the characteristic solution: $u(t,x)=u_0(\xi)$, where $\xi$ is the starting point of the line $x=\xi+tu_0(\xi)$ through $(t,x)$. For $0\leq t<T$ there is exactly one such $\xi$. The theorem establishes the following properties:

- **Shock time.** $T$ is the shock time of $u_0$, that is, the infimum of the times $t\geq 0$ at which $1+tu_0'(\xi)=0$ for some $\xi$.
- **Link with level 0.** $T$ is the blowup time of the level 0 solution $w$ of $w'=w^2$ with $w(0)=-m$.
- **Initial value.** $u(0,x)=u_0(x)$ for all $x$.
- **Classical solution.** At every point $(t,x)$ with $0<t<T$, $u$ is $C^1$ and $u_t+uu_x=0$.
- **Bounded solution.** $\lvert u\rvert\leq M$.
- **Gradient blowup.** On the line from $\xi_0$ the slope is $u_x(t,\xi_0+tu_0(\xi_0))=-w(t)$ for $0<t<T$. So $\lvert u_x\rvert$ tends to infinity on this line as $t$ increases to $T$.
- **No continuation.** Let $T'>T$. No function $v$ is $C^1$ near every point of the closed strip $0\leq t\leq T'$, solves $v_t+vv_x=0$ at these points, and has $v(0,x)=u_0(x)$ for all $x$.

The theorem covers all data with the four properties. It does not state that $u$ is continuous at $t=0$.

The statement uses two definitions of level 0, `odeBlowUpTime` in the link with level 0 and `odeSolution` in the gradient blowup, and the partial derivative `∂[i]` of PDEAtlas in the classical solution, the gradient blowup and the no-continuation property. It also uses two more definitions of PDEAtlas: [`conservationShockTime`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/ConservationLaw/Scalar/Characteristics.lean#L180) and [`conservationClassicalSolution`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/ConservationLaw/Scalar/Characteristics/GlobalInverse.lean#L128).

In [`Data.lean`](Data.lean) we apply the theorem to two data.

- [`Burgers.shockTime_inv_one_add_sq`](Data.lean#L104): for $u_0(x)=1/(1+x^2)$ the shock time is $8\sqrt{3}/9$, which lies between $1.5396$ and $1.5397$, and the slope blows up on the line from $\xi_0=\sqrt{3}/3$.
- [`Burgers.shockTime_sineExpCos`](Data.lean#L242): for a sine polynomial $\sum b_k\sin(kx)$, $0\leq k\leq 16$, with binary64 coefficients ($b_0=0$), the shock time lies between $0.999999999999$ and $1$, the solution is bounded by $1.8313$, and the slope blows up at the shock time. The coefficients are the rounded sine coefficients of $\sin x\exp(\cos x)$. Lean states nothing about that function and does not trust the computation that produced the coefficients.

## Comparison with the original result

This is the classical method of characteristics for a scalar conservation law. The modules cite

L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19, American Mathematical Society, 2010. [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).

They use §3.2.5 for the implicit formula for the solution and §3.4.1 for crossing characteristics for Burgers' equation. The statement with the exact lifespan $-1/\min u_0'$ and the blowup of the slope is set against our own text in the statement sheet, not against a published theorem.

We made a few choices in the Lean statement that are worth keeping in mind. The characteristic solution is defined at every time. For $t$ outside $[0,T)$ Lean's $u$ is still defined, as $u_0$ at some point, and only the bound $\lvert u\rvert\leq M$ concerns those values. The equation is stated on the open strip $0<t<T$, and the datum is taken in the sense $u(0,x)=u_0(x)$, without a statement of continuity at $t=0$. The no-continuation property, on the other hand, is about functions that are $C^1$ near every point of the closed strip $0\leq t\leq T'$, the edge $t=0$ included.

## Crossing characteristics

The value $u_0(\xi)$ travels on the line $x=\xi+tu_0(\xi)$. The map $\xi\mapsto\xi+tu_0(\xi)$ has derivative

$$
1+tu_0'(\xi).
$$

As long as this derivative stays positive for all $\xi$, the map can be inverted, and $u(t,x)=u_0(\xi)$ defines a solution. The derivative first reaches zero at $t=-1/m$, at the point $\xi_0$. On the line from $\xi_0$ the slope of $u$ is

$$
u_x\bigl(t,\xi_0+tu_0(\xi_0)\bigr)=\frac{m}{1+mt}=-w(t),
$$

where $w$ is the solution of $w'=w^2$ with $w(0)=-m$. So the slope on this line becomes infinite exactly when $w$ does, at $T=-1/m$, while $u$ itself only ever takes values of the datum.

PDEAtlas proves this for every law $u_t+a(u)u_x=0$ with $a$ of class $C^1$. There the shock time is the infimum of the times $t\geq 0$ at which $1+ta'(u_0(\xi))u_0'(\xi)$ vanishes for some $\xi$. Below it the characteristic solution is classical, no classical solution outlives it, and the slope blows up along a line where the infimum is attained. Burgers' equation is the case $a(u)=u$.

## How the proof is organized

The main entry point is [`Blowup.lean`](Blowup.lean). The general theory is in three modules of PDEAtlas: [`Characteristics.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/ConservationLaw/Scalar/Characteristics.lean) defines the shock time, [`GlobalInverse.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/ConservationLaw/Scalar/Characteristics/GlobalInverse.lean) builds the solution before it, and [`Breakdown.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/ConservationLaw/Scalar/Characteristics/Breakdown.lean) proves the blowup and the bound on the lifespan.

| Step | Main result |
|---|---|
| The shock time is $-1/m$ when $a'(u_0)u_0'$ has infimum $m<0$ | `conservationShockTime_eq_of_isGLB` |
| Below the shock time the derivative of the characteristic map has a positive lower bound, so the map is a bijection of the line and its inverse gives a $C^1$ solution | `contDiffAt_conservationClassicalSolution` |
| This solution solves the equation and takes the datum at $t=0$ | `conservationClassicalSolution_satisfies_pde`, `conservationClassicalSolution_initial` |
| On the line from $\xi$ the slope is $u_0'(\xi)$ divided by the derivative of the characteristic map | `partialDeriv_space_conservationClassicalSolution_characteristic` |
| Where that derivative vanishes at the shock time, the slope tends to infinity in absolute value | `tendsto_norm_partialDeriv_space_at_shock` |
| A solution that is $C^1$ near the closed strip $0\leq t\leq T'$ has $T'$ at most the shock time | `classical_lifespan_le_conservationShockTime` |
| Burgers' equation: $a(u)=u$, the shock time from the minimum of $u_0'$, and the slope as $-w(t)$ | `Burgers.gradient_blowup` |

## Certified computation

The proof of `Burgers.gradient_blowup` uses no certified computation. Both data of [`Data.lean`](Data.lean) do.

For $u_0(x)=1/(1+x^2)$ the slope is $-2x/(1+x^2)^2$. Its minimum $-3\sqrt{3}/8$, at $x=\sqrt{3}/3$, comes from the identity

$$
3\sqrt{3}(1+x^2)^2-16x=(\sqrt{3}x-1)^2(\sqrt{3}x^2+2x+3\sqrt{3}),
$$

whose last factor is positive. So the shock time is $8\sqrt{3}/9$, and the `interval` tactic of [FloatLib](https://github.com/lean-dojo/FloatLib) encloses it in $(1.5396,1.5397)$.

The second datum comes out of a computation. Its coefficients are the binary64 numbers nearest to the sine coefficients $2kI_k(1)$ of $\sin x\exp(\cos x)$, with $I_k$ the modified Bessel functions. Its slope $\sum kb_k\cos(kx)$ is a cosine polynomial close to $(\cos x-\sin^2x)\exp(\cos x)$, whose minimum $-1$ is attained where $\cos x=0$. We don't know the minimum of the rounded polynomial in closed form, so Lean bounds it from both sides.

- **From below, on the whole circle.** The lower bound $-1.000000000001$ is one sum-of-squares certificate, [`SineExpCosLower.txt`](SineExpCosLower.txt), which `interval` reads and Lean's kernel checks. The kernel checks that $\sum kb_k\cos(kx)+1.000000000001$ is a sum of squares of trigonometric polynomials up to a remainder it bounds, reading the binary64 values exactly.
- **From above, at one point.** At $x=\pi/2$ each $\cos(kx)$ is $1$, $0$ or $-1$, and one exact rational evaluation in the kernel shows that the slope there is below $-1$.

The polynomial is periodic, so it attains its minimum, and the shock time lies in $(0.999999999999,1)$. The same coefficient route of `interval` bounds $\lvert u_0\rvert$, and so the solution, by $1.8313$, from the sum of the $\lvert b_k\rvert$. Nothing that produced the coefficients or the certificate is trusted: the kernel checks the certificate.

## Understanding the constants

What does a better bound of the slope of a datum give for its shock time? [`ShockTime.lean`](ShockTime.lean) answers this for every law $u_t+a(u)u_x=0$ and every datum.

- `Burgers.le_conservationShockTime`: if $a'(u_0)u_0'\geq m$ everywhere, with $m<0$, the shock time is at least $-1/m$.
- `Burgers.conservationShockTime_le`: if $a'(u_0)u_0'\leq k$ at one point, with $k<0$, the shock time is at most $-1/k$.
- `Burgers.not_exists_global_solution`: for $a$ of class $C^1$ and a differentiable datum with $a'(u_0)u_0'<0$ at one point, no function that is $C^1$ near every point of $[0,\infty)\times\mathbb{R}$ solves the law there and takes the datum at $t=0$.

These bounds need no infimum. When $m$ is a minimum that is attained, the two bounds on the shock time meet at $-1/m$.

[`Constants.lean`](Constants.lean) hands these dependencies to our [web of constants](../Constants/README.md). Each datum has a lower bound of its slope, an upper bound of its minimum slope, and a lower and an upper bound of its shock time. The binary64 datum also has a bound of $\lvert u_0\rvert$ and a bound of the solution, because the characteristic solution takes only values of the datum. The proved values are the theorems of `Data.lean`, and the relations are the three theorems above at $a(u)=u$. The `propagate_constants` command derives the following values and conditions, together with their Lean proofs:

| Quantity | Certified bound |
|---|---|
| Shock time of the binary64 datum | $T\leq 1$ |
| Bound of its solution | $\lvert u\rvert\leq 1.8313$ |
| No classical solution for all time from $1/(1+x^2)$ | margin $3\sqrt{3}/8$ |
| No classical solution for all time from the binary64 datum | margin $1$ |

The first two values restate clauses of `shockTime_sineExpCos`, whose bound $T<1$ is stronger. The web derives them from the slope and from the bound of the datum. The margins are the distances below $0$ of the proved upper bounds $-3\sqrt{3}/8$ and $-1$ of the minimum slopes.

The propagation rounds the values it proves outward to nine digits. From the slopes alone it would prove $1.53960071\leq T\leq 1.53960072$ for $1/(1+x^2)$ and $T\geq 0.999999999$ for the binary64 datum, so the exact value $8\sqrt{3}/9$ and the twelve digits of `Data.lean` enter the web as proved values. A sharper bound of $\lvert u_0\rvert$ than the sum of the $\lvert b_k\rvert$ would pass to the solution through `solutionBound_sineExpCos`, but none is proved.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Blowup.lean`](Blowup.lean) | The theorem `Burgers.gradient_blowup` |
| [`Data.lean`](Data.lean) | The two data with their shock times |
| [`ShockTime.lean`](ShockTime.lean) | Bounds of the shock time of every scalar law from bounds of the slope |
| [`Constants.lean`](Constants.lean) | The numbers of the two data and their relations in the web of constants |
| [`SineExpCosLower.txt`](SineExpCosLower.txt) | The certificate for the lower bound on the slope of the second datum |

Read the module text at the top of `Blowup.lean` first. It refers to PDEAtlas by its Lake package name, LeanPDE.

To build this part of the library:

`lake build Burgers`

## Further reading

- [The proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-burgers/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-1.pdf)
- [Level 1 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-1.html)
- [Previous level: an ordinary differential equation](../PowerODE/README.md)
- [Next level: the heat equation with a quadratic source](../Heat/README.md)
