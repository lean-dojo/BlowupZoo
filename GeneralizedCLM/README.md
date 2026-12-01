# Level 3.5: The generalized Constantin–Lax–Majda model with a = 1/2

Here we put transport into the vortex stretching model of level 3, but only at half strength. The resulting equation is

$$
\omega_t+\tfrac12u\omega_x=u_x\omega,\qquad u_x=H\omega,
$$

where $H$ is the Hilbert transform on $\mathbb{R}$. It is the member $a=1/2$ of the generalized Constantin–Lax–Majda family $\omega_t+au\omega_x=u_x\omega$, which also contains the stretching model of level 3 at $a=0$ and the De Gregorio model of level 4 at $a=1$.

At $a=1/2$ the model still has an explicit solution that blows up in finite time. A double pole in the complex plane now balances transport and stretching, and the blowup is exactly self-similar: the length scale shrinks like $(T-t)^{1/3}$, and the kinetic energy stays finite before the blowup time $T$.

So it sits rather nicely between levels 3 and 4. As at level 3, the amplitude follows the equation $w'=w^2$ of level 0, but there the length scale is $T-t$ and the kinetic energy is infinite. At level 4 the singularity expands, with scaling exponent $-1$, and the shape becomes stationary only in the limit. Here we can still write down the self-similar profile and its exponent in closed form.

## What we prove

No file in [`ComparatorChallenges/`](../ComparatorChallenges/README.md) states this theorem from Mathlib alone, so the statement is the library theorem [`GeneralizedCLM.blowup`](Blowup.lean). Let $K>0$, $b_0>0$ and $x_0\in\mathbb{R}$, and put

$$
T=\frac{8b_0^3}{3K},\qquad b(t)=\Bigl(b_0^3-\frac{3Kt}{8}\Bigr)^{1/3},\qquad y=x-x_0.
$$

The solution is

$$
\omega(x,t)=-\frac{2Ky}{(y^2+b(t)^2)^2},\qquad u(x,t)=\frac{Ky}{b(t)(y^2+b(t)^2)},
$$

and we write $w(t)=1/(T-t)$ for the solution of the level 0 equation $w'=w^2$ with $w(0)=3K/(8b_0^3)$. We prove the following properties.

- **Classical solution.** At all times $t<T$ the pair $(\omega,u)$ is a classical solution of the model. The vorticity is differentiable in $(x,t)$, the velocity is differentiable in $x$, the transport equation holds at every point, and $u_x(\cdot,t)$ is the Hilbert transform of $\omega(\cdot,t)$ as functions in $L^2$.
- **Initial datum.** The vorticity starts from $\omega(x,0)=-2K(x-x_0)/((x-x_0)^2+b_0^2)^2$, and the velocity vanishes at the centre, $u(x_0,t)=0$ for all $t$.
- **Principal value.** At every time $t<T$ and every point $x$,

  $$
  u_x(x,t)=\frac1\pi\thinspace\mathrm{p.v.}\int_{\mathbb{R}}\frac{\omega(z,t)}{x-z}\thinspace dz.
  $$

- **Exact sizes.** At every time $t<T$ the maximum of $\lvert\omega(\cdot,t)\rvert$ is $\sqrt3\thinspace w(t)$, the velocity gradient at the centre is $u_x(x_0,t)=\tfrac83w(t)$, and $u(\cdot,t)^2$ is integrable with

  $$
  \int_{\mathbb{R}}u(x,t)^2\thinspace dx=\frac{4\pi K}{3}w(t).
  $$

- **Self-similar form.** At every time $t<T$ and every point $x$,

  $$
  \omega(x,t)=\frac{1}{T-t}\thinspace\Omega\Bigl(\frac{x-x_0}{(T-t)^{1/3}}\Bigr),\qquad\Omega(\xi)=-\frac{2K\xi}{(\xi^2+\beta^2)^2},\qquad\beta=\Bigl(\frac{3K}{8}\Bigr)^{1/3}.
  $$

- **Blowup.** $T$ is the blowup time of $w$, and $w(t)\to\infty$ as $t$ increases to $T$.

The theorem is about this three-parameter family of solutions. It says nothing about other data, and nothing about the model for $a\neq1/2$.

Three more theorems enter the comparison with the sources. [`isClassicalSolutionOn_translate`](Blowup.lean) and [`hasHilbertPV_translate`](Blowup.lean) give the classical solution and the principal value for every $K>0$ and all real $b_0$ and $x_0$, so the time $T=8b_0^3/(3K)$ can be any real number. [`profile_sqrt`](Blowup.lean) says that at $K=\sqrt{3/8}$ the profile is $\Omega(\xi)=-2K\xi/(\xi^2+K^2)^2$.

Besides the explicit fields, the statement uses the two definitions of level 0 for the sizes and the blowup, `odeSolution` and `odeBlowUpTime`, and the translation `DeGregorio.Fields.translate` of PDEAtlas. It also uses three more definitions of PDEAtlas: [`DeGregorio.IsClassicalSolutionOn`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Fluid/DeGregorio/Model.lean#L115) with parameter $a=1/2$, [`IsHilbertPair`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Analysis/Fourier/HilbertTransform/RealPair.lean#L36) and [`HasHilbertPV`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Analysis/Fourier/HilbertTransform/PrincipalValue.lean#L36).

## Comparison with the original result

Our starting point is Theorem 2 of:

P. M. Lushnikov, D. A. Silantyev and M. Siegel, *Collapse versus blow-up and global existence in the generalized Constantin–Lax–Majda equation*, Journal of Nonlinear Science, 31 (2021), article 82. [arXiv:2010.01201v2](https://arxiv.org/abs/2010.01201v2).

We follow the numbering of the arXiv version. Theorem 2 (page 11) says that their formulas (38) and (39) solve the model with $a=1/2$ for all real constants $t_c$ and $x_0$ and every $\tilde v_c>0$. Remark 3 says that the kinetic energy is finite before $t_c$. The authors remark that the self-similar solution was discovered by J. Chen, and that they found it independently, with the additional parameter $\tilde v_c$:

J. Chen, *Singularity formation and global well-posedness for the generalized Constantin–Lax–Majda equation with dissipation*, Nonlinearity, 33 (2020), 2502–2532. [arXiv:1908.09385v1](https://arxiv.org/abs/1908.09385v1), equation (2.2).

Chen's profile is the member $K=\sqrt{3/8}$, which is `profile_sqrt`.

The main subtlety in the translation is the choice of constants. The correspondence is $K=8\tilde v_c^3/3$ and $t_c=8b_0^3/(3K)$. Then the functions $v_c$ and $\tilde\omega_{-2}$ of (37) are $b$ and $K/(2b)$, and with them the formulas (33) and (34) of the paper are the Lean fields $\omega$ and $u$. The self-similar form is the first expression of (38), with its two terms added up, in the variable (39). The second expression of (38) is not compared. These identifications are computations on paper, not Lean theorems. `GeneralizedCLM.blowup` is the case $t_c>0$, started at time 0.

Apart from the constants and this restriction to $t_c>0$, the Lean statement differs from Theorem 2 in two ways. It states $u_x=H\omega$ in two forms, in $L^2$ and as a principal value at every point. And it gives the exact sizes of the solution, where the paper says that the solution becomes singular and that its kinetic energy is finite. The [statement sheet](https://lean-dojo.github.io/BlowupZoo/sheets/level-3.5.pdf) sets the Lean statements against Theorem 2, clause by clause.

The solutions of levels 3 and 3.5 have the same form: one conjugate pair of power singularities in the complex plane and no less singular terms. Theorem 3 of Lushnikov, Silantyev and Siegel says that, under the assumptions of their Theorem 1, a solution of this form exists only for $a=0$ and $a=1/2$. Theorem 3 is not formalized here.

## From a simple pole to a double pole

Where does the solution come from? For $x_0=0$ the two fields combine into one rational function,

$$
u_x+i\omega=-\frac{K}{b(x-ib)^2}.
$$

It has a double pole at $ib$ in the upper half plane, where the solution of level 3 has a simple pole. If we let the height $b$ depend on time, the residual of the two formulas in the equation is

$$
\omega_t+\tfrac12u\omega_x-u_x\omega=\frac{Kx(8b^2b'+K)}{b(x^2+b^2)^3}.
$$

For $K>0$ and $b>0$ it vanishes for all $x$ exactly when $(b^3)'=-3K/8$. So the cube of the height decreases linearly, $b(t)^3=\tfrac{3K}{8}(T-t)$, and the pole reaches the real line at $T$.

Everything else follows from the height. Since $b(t)=\beta(T-t)^{1/3}$, the vorticity is exactly self-similar with length scale $(T-t)^{1/3}$. The level 0 solution is $w=3K/(8b^3)$. The maximum of $\lvert\omega\rvert$ is $\sqrt3\thinspace w$, attained at distance $b/\sqrt3$ from the centre, and the velocity gradient at the centre is $K/b^3=\tfrac83w$. The velocity is $K/b$ times the conjugate Poisson kernel $x/(b^2+x^2)$, whose square integral is $\pi/(2b)$, so the kinetic energy is $\pi K^2/(2b^3)=\tfrac{4\pi K}{3}w$.

The paper finds the solution by an analysis of the singularities of $\omega$ in the complex plane. In Lean we take the two formulas and check each clause. Both fields are rational in $x$ and $b$, so the equation is an identity of rational functions, which the `cas` tactic of SymLean verifies. The relation $u_x=H\omega$ takes a little more work. The vorticity is $K/b$ times the derivative of the Poisson kernel $b/(b^2+x^2)$, and PDEAtlas has the Hilbert transform of that derivative, in $L^2$ and as a principal value at every point. The pointwise form follows from the $L^2$ form because the vorticity is integrable and continuously differentiable and the velocity gradient is continuous. Finally, the model is invariant under translations in $x$, which moves the solution to any centre $x_0$.

## How the proof is organized

The main entry point is [`Blowup.lean`](Blowup.lean), which defines the explicit fields and proves `GeneralizedCLM.blowup` in five steps.

| Step | Main results |
|---|---|
| The height solves $b'=-K/(8b^2)$ where $b^3>0$ | `hasDerivAt_height` |
| The equation, as an identity of rational functions checked by `cas` | `hasDerivAt_vorticity`, `hasDerivAt_velocity`, `isClassicalSolutionOn` |
| The Hilbert transform, in $L^2$ and as a principal value | `vorticity_eq_deriv_poisson`, `isHilbertPair`, `hasHilbertPV` |
| Translation to any centre $x_0$ | `isClassicalSolutionOn_translate`, `hasHilbertPV_translate` |
| The sizes and the self-similar form | `isGreatest_abs_vorticity`, `integral_sq_velocity`, `solution_two_eq`, `vorticity_eq_profile` |

The two facts about the Poisson kernel are `isHilbertPair_deriv_poisson` and `hasHilbertPV_deriv_poisson` of PDEAtlas, and the translation is `IsClassicalSolutionOn.translate` of PDEAtlas. The proof uses no certified computation.

If you'd like to check the translation yourself, the module text at the top of `Blowup.lean` has a table that sets each formula of the two papers against its Lean counterpart. (LeanPDE there means PDEAtlas, under its Lake package name.)

## Understanding the constants

The numbers of this solution do not depend on the member of the family, once we measure them in units of $1/(T-t)$, and the kinetic energy in units of $K/(T-t)$. [`Constants.lean`](Constants.lean) registers them in our [web of constants](../Constants/README.md), each as a bound for every member ($K>0$ and all real $b_0$ and $x_0$) at every time $t<T$.

| Quantity | Value proved in Lean |
|---|---|
| $(T-t)\lvert\omega(x,t)\rvert$ | at most $\sqrt3$, with equality at some point |
| $(T-t)\thinspace u_x(x_0,t)$ | exactly $8/3$ |
| $(T-t)\int u^2\thinspace dx$ | exactly $(4\pi/3)K$ |
| Exponent of the self-similar length scale | $1/3$, and no other |
| $T\lvert\omega(x,0)\rvert$ for $b_0>0$ | at most $\sqrt3$ |

So the kinetic energy is finite before $T$ and equal to $(4\pi/3)K/(T-t)$. The theorem `isSelfSimilar_iff` shows that no other exponent works: for any other exponent, the member $K=8/3$, $b_0=1$, $x_0=0$ would force its profile to take the same value at 1 and at 2. The last row is `lifespan_le`. It turns the bound for the vorticity at time 0 into a bound for the blowup time, so a datum whose vorticity has maximum $M$ blows up by $\sqrt3/M$. The `propagate_constants` command proves that bound at 1.73205081, the value $\sqrt3$ rounded up to nine digits. Only `GeneralizedCLM.blowup` is the main theorem of the level, and `Constants.lean` does not change it.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Blowup.lean`](Blowup.lean) | The explicit fields, the five steps and `GeneralizedCLM.blowup` |
| [`Constants.lean`](Constants.lean) | The numbers of the solution in the web of constants |

To build this part of the library:

`lake build GeneralizedCLM`

## Further reading

- [The ladder notes of level 3.5, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/ladder-level-3.5/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-3.5.pdf)
- [Level 3.5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-3.5.html)
- [Previous level: the vortex stretching model](../Stretching/README.md)
- [Next level: the De Gregorio model](../DeGregorio/README.md)
