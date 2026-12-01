# Level 4.5: The Hou–Luo model on the circle

If we replace the stretching term of the De Gregorio model by the slope of a second quantity that the flow only carries along, we get the model that Luo and Hou proposed for the flow at the wall in their scenario for a singularity of the three-dimensional axisymmetric Euler equations,

$$
\omega_t+u\omega_x=\theta_x,\qquad\theta_t+u\theta_x=0,\qquad u_x=H\omega,
$$

with period $L$ in $x$ and $H$ the periodic Hilbert transform. Here $\omega$ stands for the angular vorticity at the wall and $\theta$, which we call the temperature, for the square of the swirl.

The mechanism is easy to describe. No particle has to heat up for the temperature profile to steepen: it is enough that warmer fluid moves towards a cold point. The temperature slope then produces vorticity, and the vorticity draws the warmer fluid in further. Choi, Hou, Kiselev, Luo, Šverák and Yao turned this loop into a proof that some smooth data have no smooth global solution.

Unlike level 4, the proof is by hand. There's no numerical profile and no stability argument: the proof follows one weighted integral of the temperature. And in two respects the Lean statement says a little more than the paper. It excludes every global solution with $C^1$ vorticity and $C^2$ temperature, not only the smooth ones, and it bounds how long a solution can exist.

## What we prove

[`ComparatorChallenges/`](../ComparatorChallenges/README.md) has no statement file for this level, so the statements are those in [`Blowup.lean`](Blowup.lean), with the class of solutions [`HouLuo.IsSolution`](Model.lean), the integral $I_0$ below as [`HouLuo.moment`](Functional.lean), and the velocity as the function [`logSinePotential`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Analysis/Fourier/HilbertTransform/Periodic/LogSinePotential.lean#L111) of PDEAtlas.

Fix $L>0$. The velocity of a vorticity $\omega$ of period $L$ is

$$
u(x)=\frac1\pi\int_0^L\omega(y)\log\lvert\sin(\pi(x-y)/L)\rvert\thinspace dy.
$$

A solution on $[0,T]$ is a pair $(\omega,\theta)$ with three properties. The vorticity $\omega$ is $C^1$ and the temperature $\theta$ is $C^2$ on the closed slab $\mathbb{R}\times[0,T]$. Both have period $L$ in $x$ at every time in $[0,T]$. And the two equations hold for $0<t<T$, with $u$ the velocity of $\omega(\cdot,t)$.

The data $\omega_0,\theta_0$ satisfy the following conditions.

- **Symmetry.** $\omega_0$ and the derivative $\theta_0'$ are odd.
- **Signs.** $\omega_0\geq0$ and $\theta_0'\geq0$ on $[0,L/2]$.
- **A positive moment.** The weighted integral

  $$
  I_0=\int_0^{L/2}(\theta_0(x)-\theta_0(0))\cot(\pi x/L)\thinspace dx
  $$

  is positive.

We prove the following.

- **No global solution.** [`HouLuo.blowup`](Blowup.lean): there is no pair $(\omega,\theta)$ that is a solution on $[0,T]$ for every $T>0$ and equals $(\omega_0,\theta_0)$ at $t=0$.
- **A bound on the lifespan.** [`HouLuo.lifespan_lt`](Blowup.lean): a solution on $[0,T]$ whose values at $t=0$ satisfy the conditions has

  $$
  T<\frac{\pi L}{\sqrt{2I_0}}.
  $$

- **Smooth data.** [`HouLuo.exists_blowup`](Blowup.lean): for every $L>0$ there are smooth data of period $L$ from which there is no global solution.
- **An explicit example.** [`HouLuo.sine_blowup`](Blowup.lean): the data $A\sin(2\pi x/L)$, $B(1-\cos(2\pi x/L))$ with $A\geq0$ and $B>0$ are such data, with $I_0=BL/\pi$. With $L=1$, [`HouLuo.sine_lifespan_lt_one`](Blowup.lean) says that a solution on $[0,T]$ from $\sin(2\pi x)$ and $1-\cos(2\pi x)$ has $T<3.94$.

`HouLuo.blowup` and `HouLuo.lifespan_lt` cover all data with the conditions. They ask no regularity of $\omega_0$ and $\theta_0$, but the data of a solution are $C^1$ and $C^2$ and of period $L$, so for other data the statements are empty. The theorems do not say that a solution exists for a short time, and they do not say which quantity becomes infinite.

The amplitude $A$ of the example does not enter the bound: even from rest, the initial temperature slope supplies the vorticity that starts the inflow.

## Comparison with the original result

Our starting point is Theorem 2.1 of:

K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák and Y. Yao, *On the finite-time blowup of a one-dimensional model for the three-dimensional axisymmetric Euler equations*, Communications on Pure and Applied Mathematics, 70 (2017), 2218–2243. [arXiv:1407.4776v2](https://arxiv.org/abs/1407.4776v2).

Theorem 2.1 (page 7 of the arXiv version) says that, in the periodic case and on the real line with compactly supported data, one can find smooth initial conditions from which the model cannot have a smooth global solution. Section 4 proves the periodic case, for smooth data of period $L$ with the three conditions above. The model is from:

G. Luo and T. Y. Hou, *Potentially singular solutions of the 3D axisymmetric Euler equations*, Proc. Natl. Acad. Sci. USA, 111 (2014), 12968–12973. [doi:10.1073/pnas.1405238111](https://doi.org/10.1073/pnas.1405238111).

The main subtlety is the class of solutions. The paper asks for smooth solutions, while `IsSolution` asks for $C^1$ vorticity and $C^2$ temperature on a closed slab. A smooth global solution is in this class for every $T>0$, so `HouLuo.blowup` excludes it, together with the global solutions that are only $C^1$ and $C^2$. The exclusion of smooth global solutions is the theorem of the paper. The larger class is a statement of this library, proved by the argument of Section 4. `HouLuo.exists_blowup` has the form of the periodic case of Theorem 2.1, and since its conclusion is for the larger class, it implies the statement of the paper.

Theorem 2.1 states no time. The proof in the paper ends with a sketched comparison that gives a finite time, while `HouLuo.lifespan_lt` states a bound, which we prove by a different comparison. The case of the real line, Section 3 of the paper, is not formalized.

There are three smaller differences in the formulation. The paper writes $u_x=H\omega$ with a principal value integral. We take the velocity formula as the definition and have $u_x=H\omega$ as an identity of Fourier coefficients, in PDEAtlas. The paper normalizes $\theta_0(0)=0$, while `moment` subtracts $\theta_0(0)$. And the paper argues by contradiction with a continuation criterion, while we work on a closed slab on which the solution exists by assumption, and need no criterion.

The module text at the head of `Blowup.lean` has a table that sets each clause of the paper against the Lean statement, and the [statement sheet](https://lean-dojo.github.io/BlowupZoo/sheets/level-4.5.pdf) sets the Lean statements against Theorem 2.1, clause by clause.

## Two moments that drive each other

How do we measure warm fluid moving towards the origin? Along a solution put, with $\mu=\pi/L$,

$$
I(t)=\int_0^{L/2}(\theta(x,t)-\theta(0,t))\cot(\mu x)\thinspace dx,\qquad J(t)=\frac2\pi\int_0^{L/2}(\theta(x,t)-\theta(0,t))\thinspace\omega(x,t)\cot(\mu x)\thinspace dx.
$$

The weight $\cot(\mu x)$ grows like $1/(\mu x)$ near the origin, so a temperature excess carried in from the right counts for more in $I$, even though its value has not changed.

The vorticity stays odd and nonnegative on the half period, so the velocity there points towards $x=0$. It carries the larger values of $\theta$ towards the origin, and $I$ grows. The slope $\theta_x\geq0$ is the source term of the vorticity equation, and a larger vorticity means a stronger flow towards the origin. The proof makes this loop quantitative with two inequalities,

$$
I'\geq J,\qquad J'\geq\frac{2}{L^2}I^2,
$$

with $I(0)=I_0>0$ and $J(0)\geq0$. The first comes from Lemma 4.1 of the paper, which writes the velocity on the half period as

$$
-u(x)\cot(\mu x)=\frac1\pi\int_0^{L/2}K(x,y)\thinspace\omega(y)\cot(\mu y)\thinspace dy,
$$

with an explicit kernel $K\geq0$ that is at least 2 for $y>x$. The second comes from Lemma 4.2, the sign of a quadratic form of the vorticity, and the Cauchy–Schwarz inequality.

Two functions with these four properties cannot exist on an interval of length $\pi L/\sqrt{2I_0}$. This last step is a lemma about real functions: if $I'\geq J$ and $J'\geq cI^2$ on $[t_0,T]$ with $c>0$, $I(t_0)>0$ and $J(t_0)\geq0$, then

$$
T<t_0+\frac{\pi}{\sqrt{cI(t_0)}}.
$$

For the proof, let $w$ be the primitive of $J$ with $w(t_0)=I(t_0)$. Then $w\leq I$, and the energy $J^2-\tfrac{2c}{3}w^3$ is nondecreasing. With $w_0=w(t_0)$ and $z=\sqrt{2(w-w_0)/(3w_0)}$ this gives

$$
\frac{d}{dt}\arctan z\geq\frac{\sqrt{cw_0}}{2}.
$$

Since $\arctan z$ starts at 0 and stays below $\pi/2$, the interval has length less than $\pi/\sqrt{cw_0}$. With $c=2/L^2$ this is the bound of `HouLuo.lifespan_lt`, and `HouLuo.blowup` follows by taking $T$ beyond it. The paper ends its proof differently, by comparing a primitive of $I^2$ with the solution of a second-order equation.

## How the proof is organized

The main entry point is [`Blowup.lean`](Blowup.lean), where the theorems are assembled from six steps.

| Step | Main results |
|---|---|
| The class of solutions, and what it gives for $\omega$, $\omega_x$, $\theta_x$, $\theta_{xx}$, $u$ and $u_x$ | `HouLuo.IsSolution`, with the lemmas of `Regularity.lean` |
| The symmetry and the signs of the data persist | `IsSolution.eq_of_initial_eq`, `IsSolution.isAdmissible` |
| Lemma 4.1: the velocity on the half period | `kernel`, `velocity_mul_cot` |
| Lemma 4.2: the sign of a quadratic form | `form_nonneg` |
| The two inequalities | `IsSolution.mixedMoment_le_deriv_moment`, `IsSolution.le_deriv_mixedMoment` |
| The scalar step | `right_endpoint_lt_arctan_of_deriv_ge` |

Three of these steps differ from the paper. For the persistence of the symmetry and the signs, the paper gives the transport structure of the model as the reason (page 14): "Thanks to transport structure of (1.7), the evolution preserves the assumptions as long as the solution exists." We prove uniqueness in the class by an energy estimate instead. The reflection of a solution is a solution, so a solution from symmetric data is symmetric, and the signs come from a minimum principle on the half period.

The paper states Lemma 4.1 for $\omega$ periodic and odd and for $x$ in $[0,L/2]$. We prove it for a continuous odd $\omega$ of period $L$ and $0<x<L/2$.

Lemma 4.2 says that for an odd $\omega$ of period $L$ with $\omega\geq0$ on the half period,

$$
\int_a^{L/2}\omega\thinspace\partial_x\bigl(u\cot(\mu x)\bigr)\thinspace dx\geq0
$$

for every $a$ in $[0,L/2]$. We prove a form with a nonnegative, nondecreasing, bounded weight under the integral, for $\omega$ of class $C^1$, which contains the lemma. The paper proves the lemma on the circle by symmetrizing a double integral. We follow instead the route that the paper takes on the real line: in the variable $\xi=\log\tan(\mu x)$ the formula of Lemma 4.1 is a convolution ([`Convolution.lean`](Convolution.lean)).

## Certified computation

This folder has one certified computation: a call of the `cega` tactic of SymLean that proves $\pi/\sqrt{2/\pi}<3.94$ for the corollary `sine_lifespan_lt_one`. The [proof in words](https://lean-dojo.github.io/BlowupZoo/overlay/informal-hou-luo/viewer/index.html) goes through the whole proof step by step, with the Lean statements in an appendix. It names two more certified computations, in lemmas of FloatLib that the three main theorems use: the rational enclosures of $\pi$ and $e$.

## Understanding the constants

How much could we shorten the lifespan bound? `HouLuo.lifespan_lt` bounds the lifespan by $\pi L/\sqrt{2I_0}$. The $\pi$ is the constant of the scalar step, and the 2 is the coefficient of $J'\geq(2/L^2)I^2$, which comes from a Cauchy–Schwarz step. A better value of either gives a shorter lifespan, for all data at once.

[`Constants.lean`](Constants.lean) puts these numbers into our [web of constants](../Constants/README.md): the constant $\pi$ of the scalar step, the coefficient 2 and the constant of the Cauchy–Schwarz step behind it, the constant of `lifespan_lt` and the bound 3.94 for the sine data, with theorems that link them for all values.

The level also proves a sharper Cauchy–Schwarz step. Along a solution, $J'=T_1+T_2$, where $T_1\geq0$ by Lemma 4.2 and

$$
T_2=\frac2\pi\int_0^{L/2}(\theta-\theta(0))\thinspace\theta_x\cot(\mu x)\thinspace dx
$$

is the production term. The paper applies the Cauchy–Schwarz inequality to $(\theta-\theta(0))\cot(\mu x)$ and 1, which gives $T_2\geq(2/L^2)I^2$. Applied to $(\theta-\theta(0))/\sin(\mu x)$ and $\cos(\mu x)$ instead, it gives $T_2\geq(4/L^2)I^2$. From this, `propagate_constants` proves the following in Lean, with the numerical checks in the kernel.

| Quantity | Library theorems | Propagated |
|---|---|---|
| Coefficient $\kappa$ in $J'\geq(\kappa/L^2)I^2$ | $2$ | $4$ |
| Constant $C$ in $T<CL/\sqrt{2I_0}$ | $\pi$ | $2.22144147$ |
| Lifespan from the sine data with $L=1$ | $3.94$ | $2.784164$ |

The propagated lifespan constant is $\pi/\sqrt2$ rounded up, so every solution on $[0,T]$ from the data has $T<2.22144147\thinspace L/\sqrt{2I_0}$, about $\pi L/(2\sqrt{I_0})$. The sharper step is `HouLuo.two_mul_pi_div_sq_mul_moment_sq_le` of `Functional.lean`. `Blowup.lean` states the lifespan and the blowup for every constant of the scalar comparison and every coefficient of the second inequality (`HouLuo.lifespan_lt_of`, `HouLuo.blowup_of`). `HouLuo.lifespan_lt` and `HouLuo.blowup` are these at the paper's constants $\pi$ and 2, and keep the paper's bounds.

The constant $\pi$ of the scalar step is not optimal either. The best constant is

$$
C_0=\sqrt{3/2}\int_1^\infty(x^3-1)^{-1/2}\thinspace dx\approx2.9745,
$$

a computation on paper in the proof in words, and $\pi$ exceeds it by less than six percent.

## Navigating the formalization

| File | Contents | Paper |
|---|---|---|
| [`Model.lean`](Model.lean) | The class of solutions, with the velocity | (1.7), (4.1) |
| [`Regularity.lean`](Regularity.lean), [`Uniqueness.lean`](Uniqueness.lean) | Regularity of the fields; equal data give equal solutions | Section 4 |
| [`Symmetry.lean`](Symmetry.lean) | The solution keeps the symmetry and the signs of the data | Section 4 |
| [`Kernel.lean`](Kernel.lean), [`Representation.lean`](Representation.lean) | Lemma 4.1 | (4.2) to (4.4) |
| [`Convolution.lean`](Convolution.lean), [`Form.lean`](Form.lean) | Lemma 4.2 | (4.5) |
| [`HalfPeriod.lean`](HalfPeriod.lean), [`Functional.lean`](Functional.lean) | The weight $\cot(\mu x)$; $I$, $J$ and the two inequalities | (4.7), (4.8) |
| [`ArctanComparison.lean`](ArctanComparison.lean) | The scalar step | (4.9) |
| [`Blowup.lean`](Blowup.lean) | The theorems and the sine data | Theorem 2.1 |
| [`Constants.lean`](Constants.lean) | The numbers of the lifespan in the web of constants | (4.9) |

Begin with the module text at the head of `Blowup.lean`. NB: LeanPDE, in the module texts, is the Lake package of PDEAtlas.

To build this part of the library:

`lake build HouLuo`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-hou-luo/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-4.5.pdf)
- [Level 4.5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-4.5.html)
- [Previous level: the De Gregorio model](../DeGregorio/README.md)
- [Next level: forced Boussinesq from an explicit datum](../AffineCore/README.md) and [for every buoyancy constant](../BoussinesqBlowup/README.md)
