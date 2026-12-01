# Level 0: An ordinary differential equation

What is the simplest way for a solution to become infinite in finite time? The ladder starts with an ordinary differential equation,

$$
u'=u^p,\qquad u(0)=u_0,
$$

with a real exponent $p>1$ and an initial value $u_0>0$.

Here everything has a formula. The equation is separable, we can write the solution down, and the formula shows the blowup time. A short comparison argument then shows that no solution lives longer.

So why start the ladder here? Because this little equation keeps coming back further up. Levels 1, 3 and 3.5 state their blowup through the solution of $w'=w^2$. Along the steepest characteristic of a Burgers solution, for instance, the negative slope solves this equation, and the velocity gradient at the origin of the explicit solution of the vortex stretching model is twice a solution of it. The proof sketch of level 2 and Levine's sketch at level 2.5 reduce to an inequality of this kind. At level 2, the moment of a solution of $u_t-\Delta u=u^2$ against the first Dirichlet eigenfunction grows at least like a solution of $\eta'=\eta^2-\lambda\eta$.

## What we prove

Put

$$
T=\frac{u_0^{1-p}}{p-1},\qquad u(t)=\bigl((p-1)(T-t)\bigr)^{-1/(p-1)}.
$$

For all real numbers $p>1$ and $u_0>0$, we prove the following properties in [`PowerODE.blowup`](Blowup.lean#L65):

- **Positive blowup time.** $T>0$.
- **Initial value.** $u(0)=u_0$.
- **The equation.** $u'(t)=u(t)^p$ at every $t<T$. Negative times are included.
- **Finite-time blowup.** $\lvert u(t)\rvert$ tends to infinity as $t$ increases to $T$.
- **Exact lifespan.** Let $T'\geq 0$, and let $v$ be a real function that is continuous on $[0,T']$, has $v(0)=u_0$, and has right derivative $v(t)^p$ at every $t\in[0,T')$. Then $T'<T$, and $v=u$ on $[0,T']$.

So the maximal solution lives on $[0,T)$ and blows up at $T$. We don't assume a sign of $v$ in the last property: the proof shows that $v\geq u_0$, so $v^p$ is an ordinary power.

There's no statement file for this level in [`ComparatorChallenges/`](../ComparatorChallenges/README.md), i.e., no file that imports only Mathlib and states the theorem with its own definitions. So the statement is the one in [`Blowup.lean`](Blowup.lean), together with three definitions of PDEAtlas that it names: [`odeBlowUpTime`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Solution/Singularity/FiniteTime/NonlinearHeat/ConstantBlowUp.lean#L261) (the time $T$), [`odeSolution`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Solution/Singularity/FiniteTime/NonlinearHeat/ConstantBlowUp.lean#L267) (the function $u$) and [`NormBlowsUpAt`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Solution/Singularity/FiniteTime/Norm/Trajectory.lean#L73) (the blowup property).

A second theorem, [`PowerODE.blowupTime_five_quarters_two`](Blowup.lean#L77), evaluates one case. For $p=5/4$ and $u_0=2$ the blowup time is $4/2^{1/4}$, and it lies between $3.3635$ and $3.3636$.

## Comparison with the original result

There's no single paper behind this level. It's a classical fact: the equation is separable, and the formula for $u$ comes from integrating $u^{-p}u'=1$. We don't follow one source for the statement. The PDEAtlas module that holds the proof cites

L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19, American Mathematical Society, 2010, §9.4.1,

for the equation $u'=u^2$ as the mechanism behind blowup for $u_t-\Delta u=u^2$.

The Lean statement covers every real exponent $p>1$ and every initial value $u_0>0$. The formula is a solution at all times before $T$, negative ones included, while the uniqueness part is about functions on a closed interval $[0,T']$, continuous there and with right derivatives on $[0,T')$. Since there is no comparator file, the meaning of the statement also rests on the three PDEAtlas definitions above.

## From the formula to the exact lifespan

Existence is a computation with the formula. For the exact lifespan we use the substitution

$$
w=v^{1-p},
$$

which turns $v'=v^p$ into $w'=1-p$. So $w$ is an affine function of $t$,

$$
v(t)^{1-p}=u_0^{1-p}-(p-1)t\qquad\text{on }[0,T'].
$$

It must stay positive as long as $v$ exists, and it reaches zero at $T$. Positivity at $t=T'$ is exactly $T'<T$, and solving for $v$ gives $v=u$.

For the substitution we need $v>0$, and this is where the comparison comes in. At a time where $v$ equals $u_0$, its right derivative $u_0^p$ is positive, so $v$ cannot go below $u_0$. In particular $v$ is positive, and $v^p$ and $v^{1-p}$ are ordinary powers. The function $v^{1-p}$ is then continuous on $[0,T']$ with right derivative $1-p$ on $[0,T')$, which gives the affine formula above.

## How the proof is organized

All the steps are in one module of PDEAtlas, [`ConstantBlowUp.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Solution/Singularity/FiniteTime/NonlinearHeat/ConstantBlowUp.lean), where $u$ is the time profile of the spatially constant solution of $u_t=\Delta u+u^p$. [`Blowup.lean`](Blowup.lean) assembles them.

| Step | Main result |
|---|---|
| The formula starts at $u_0$ | `odeSolution_zero` |
| The formula solves $u'=u^p$ before $T$ | `hasDerivAt_odeSolution` |
| The formula tends to infinity as $t$ increases to $T$ | `tendsto_odeSolution` |
| A solution stays above $u_0$ | `le_of_hasDerivWithinAt_rpow` |
| The substitution gives $T'<T$ and $v=u$ | `lt_odeBlowUpTime_and_eqOn` |
| The five properties together | `PowerODE.blowup` |

The proof of `PowerODE.blowup` uses no certified computation.

## Understanding the constants

For every proof in BlowupZoo we'd like to know how its constants depend on one another, and here the question is a simple one: how does the blowup time move when $p$ or $u_0$ moves? [`Blowup.lean`](Blowup.lean) answers it in $u_0$ for all data, and in $p$ for $u_0\geq 1$. Below $1$ the blowup time is not monotone in $p$: $T(2,1/2)=2$ and $T(4,1/2)=8/3$.

- `odeBlowUpTime_le_of_le_initial`: for $p>1$, $T$ does not grow when $u_0>0$ grows.
- `odeBlowUpTime_le_of_le_exponent`: for $u_0\geq 1$, $T$ does not grow when $p>1$ grows.
- `odeBlowUpTime_le_of_le`: for $1<q\leq p$ and $1\leq a\leq u_0$, $T(p,u_0)\leq T(q,a)$.

So lower bounds of the data give an upper bound of $T$, and upper bounds of the data give a lower bound. We prove the dependence on $p$ for $u_0\geq 1$ only.

We record these dependencies in [`Constants.lean`](Constants.lean), with our [web of constants](../Constants/README.md). The web holds numbers, so its instance is the example $p=5/4$, $u_0=2$. The constants are the two data, $T$ and the lifespan, each bounded from above and from below, and the condition is $p>1$. An upper bound $b$ of the lifespan says that every solution on $[0,T']$ has $T'<b$. A lower bound $b$ says that a solution lives on $[0,T']$ for every $T'<b$. Each relation is one of the theorems above at the example, or `PowerODE.blowup` for the lifespan, with the hypotheses of the general theorem as side conditions. The relations write $T$ as $\exp(\log u_0\cdot(1-p))/(p-1)$ (`odeBlowUpTime_eq_exp`), because the numerical checks of SymLean do not evaluate real powers.

Starting from the enclosure of `blowupTime_five_quarters_two`, the `propagate_constants` command derives the following, together with their Lean proofs:

| Quantity | Certified bound |
|---|---|
| Blowup time | $3.36358566\leq T\leq 3.36358567$ |
| Lifespan | $3.36358566$ from below and $3.36358567$ from above |
| Condition $p>1$ | margin $1/4$ |

The value of $T$ is sharper than the enclosure it starts from. That enclosure of $4/2^{1/4}$ is proved by the `interval` tactic of [FloatLib](https://github.com/lean-dojo/FloatLib), and the values of `Constants.lean` are proved by `cert_close` of [SymLean](https://github.com/lean-dojo/SymLean), whose interval test the kernel evaluates.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Blowup.lean`](Blowup.lean) | The theorem `PowerODE.blowup`, the example `blowupTime_five_quarters_two`, and how the blowup time depends on $p$ and $u_0$ |
| [`Constants.lean`](Constants.lean) | The constants of the example in the web of constants, with the relations between them |

I'd start with the module text at the top of `Blowup.lean`. It calls PDEAtlas LeanPDE, the name of its Lake package.

To build this part of the library:

`lake build PowerODE`

## Further reading

- [The ladder notes of level 0, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/ladder-level-0/viewer/index.html)
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-0.pdf)
- [Level 0 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-0.html)
- [Next level: Burgers' equation](../Burgers/README.md)
