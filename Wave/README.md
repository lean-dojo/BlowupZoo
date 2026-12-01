# Level 2.5: Wave equations with a power source

Here the equation is of second order in time. In levels 0 to 2 the blowup comes from a first-order comparison, $\eta'\geq\eta^2-\lambda\eta$ at level 2. For a wave equation with a power source,

$$
u_{tt}-\Delta u=\lvert u\rvert^{p-1}u\qquad\text{or}\qquad u_{tt}-\Delta u=\lvert u\rvert^p,
$$

that comparison does not apply directly. Two classical arguments bound the lifespan of the solutions instead. Levine's argument needs data of negative energy and works in every dimension. John's needs no size condition, in three dimensions and below a critical exponent. The form we prove, after Evans, asks only that the data $g=u(0)$ and $h=u_t(0)$ have $\int g\geq 0$ and $\int h>0$.

We state both, construct solutions in $\mathbb{R}^3$ for the exponents where the power is a $C^2$ function, and give explicit data. The two arguments are quite different. In Levine's, the equation of level 0 survives in a new form: the ratio of two integrals of the solution satisfies a level 0 inequality. John's has no threshold at all: the mass $\int u$ grows too fast for a solution that stays in its light cone, however small the data are.

## What we prove

There's no Mathlib-only statement file for this level in [`ComparatorChallenges/`](../ComparatorChallenges/README.md). The statements are those in [`Blowup.lean`](Blowup.lean), with four definitions of PDEAtlas: [`IsSolutionBefore`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/SmallData/Classical/Solution.lean#L31), [`existenceTimes`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/SmallData/Classical/Solution.lean#L88), [`IsMaximalSolutionBefore`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/SmallData/Classical/Lifespan.lean#L45) and [`IsUnboundedWave`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/Cauchy/Regularity/Classical/Persistence/UnboundedWave.lean#L107).

The data are $u=g$ and $u_t=h$ at time zero. A classical solution before $T$, for $T>0$, is a $C^2$ function $u$ on $\lbrace t<T\rbrace$ that solves the equation for $0\leq t<T$ and has these data. The set `existenceTimes` collects the durations $T$ of all such solutions. For the first equation the energy of the data is

$$
E(g,h)=\int\Bigl(\frac{1}{2}\bigl(h^2+\lvert\nabla g\rvert^2\bigr)-\frac{\lvert g\rvert^{p+1}}{p+1}\Bigr)\thinspace dx.
$$

We prove the following:

- **Levine's theorem.** [`Wave.levine`](Blowup.lean#L403): for $u_{tt}-\Delta u=\lvert u\rvert^{p-1}u$ on $\mathbb{R}^n$, with $n\geq 1$ and $p>1$, and compactly supported data with $E<0$, the durations $T$ of all classical solutions have a common bound.
- **A lifespan bound with the energy.** [`Wave.lifespan_le_sqrt`](Blowup.lean#L421): for the same equation and compactly supported data with $E\leq e<0$, a classical solution before $T$ has

  $$
  T\leq\frac{4\int g^2}{(p-1)\Bigl(\sqrt{\bigl(\int gh\bigr)^2-2e\int g^2}+\int gh\Bigr)}.
  $$

- **A lifespan bound without it.** [`Wave.lifespan_le`](Blowup.lean#L438): for compactly supported data with $E<0$ and $\int gh>0$, a classical solution before $T$ has $T\leq 2\int g^2/((p-1)\int gh)$.
- **John's theorem.** [`Wave.john`](Blowup.lean#L486): for $u_{tt}-\Delta u=\lvert u\rvert^p$ on $\mathbb{R}^3$, with $1<p<1+\sqrt{2}$, and compactly supported data $g\in C^3$, $h\in C^2$ with $\int g\geq 0$ and $\int h>0$, the durations of all classical solutions have a common bound.
- **Maximal solutions.** [`Wave.levine_maximal`](Blowup.lean#L477), for the first equation on $\mathbb{R}^3$ with $p>2$ and compactly supported data $g\in C^3$, $h\in C^2$ with $E<0$, and [`Wave.john_maximal`](Blowup.lean#L498), for the second equation on $\mathbb{R}^3$ with $2\leq p<1+\sqrt{2}$ and the hypotheses of `Wave.john`: there is a classical solution before some $T$ that no classical solution before a later time extends.
- **Unbounded solutions.** [`Wave.levine_unbounded`](Blowup.lean#L524), for $u_{tt}-\Delta u=u^3$ on $\mathbb{R}^3$ and smooth compactly supported data with $E<0$ (with $p=3$), and [`Wave.john_unbounded`](Blowup.lean#L568), for $u_{tt}-\Delta u=u^2$ on $\mathbb{R}^3$ and smooth compactly supported data with $\int g\geq 0$ and $\int h>0$: there are $T>0$ and a solution, smooth on $[0,T)\times\mathbb{R}^3$, that is unbounded on $[a,T)\times\mathbb{R}^3$ for every $a<T$.
- **The time of an unbounded solution.** [`Wave.levine_unbounded_lifespan_le`](Blowup.lean#L557): for $u_{tt}-\Delta u=u^3$ on $\mathbb{R}^3$ and compactly supported data with $E<0$ and $\int gh>0$, such an unbounded solution has $T\leq\int g^2/\int gh$.

The first four theorems bound the durations of the solutions that exist. They don't say that a solution exists, and they hold when the set of durations is empty. The next four construct a solution, in $\mathbb{R}^3$ only, and only where the power is a $C^2$ function (the maximal solutions) or a polynomial (the unbounded solutions). No solution is constructed for $n\neq 3$, for $p\leq 2$ in Levine's equation, or for $p<2$ in John's.

For the unbounded solutions, the initial velocity $h$ is a derivative from the right, and no solution with the same data that is $C^2$ for $0<t<S$ and $C^1$ for $0\leq t<S$ has $S>T$. The two powers are locally Lipschitz, so every solution with the same data is a restriction of the unbounded one (`IsUnboundedWave.eqOn`, `IsUnboundedWave.unique`).

"Unbounded" is a statement about a limit superior: for every $a<T$ and every $B$ there are $t$ in $[a,T)$ and $x$ with $\lvert u(t,x)\rvert>B$. No theorem here says that the supremum of $\lvert u(t,\cdot)\rvert$ tends to infinity as $t\to T$.

We also apply the theorems to explicit data, multiples of two bumps on $\mathbb{R}^3$ with support in the ball of radius $R$: [`Wave.bump`](Blowup.lean#L631), which is $(1-\lvert x\rvert^2/R^2)^4_+$ and of class $C^3$, and [`Wave.smoothBump`](Blowup.lean#L767), which is $\exp(-1/(1-\lvert x\rvert^2/R^2))$ inside the ball and zero outside.

The fourth power makes a multiple of the first bump $C^3$, which is what the theorems on maximal solutions ask of a displacement. The first bump is not smooth, so the theorems on unbounded solutions take the second.

Two examples with numbers. From $u=u_t=10$ times the first bump with $R=1$, the equation $u_{tt}-\Delta u=u^3$ has a maximal classical solution before a time $T\leq 1$ ([`Wave.bump_levine_maximal_le_one`](Blowup.lean#L721)). From $u=u_t=100$ times the smooth bump with $R=1$, it has a smooth solution that is unbounded near a time $T\leq 1$ ([`Wave.smoothBump_levine_unbounded_le_one`](Blowup.lean#L903)).

The bumps also come with general theorems. For the cubic equation, with $u=A$ times the first bump and $u_t=B$ times the first bump, `Wave.energy_bump` computes the energy exactly:

$$
\frac{65536\pi R}{2078505}\Bigl(B^2R^2+\frac{114}{7}A^2-\frac{425984}{2171085}A^4R^2\Bigr).
$$

When it is negative, the durations of all solutions are bounded (`Wave.bump_levine`) and there is a maximal solution (`Wave.bump_levine_maximal`). When moreover $AB>0$, a solution before $T$ has $T\leq A/B$ (`Wave.bump_lifespan_le`).

For $u_{tt}-\Delta u=\lvert u\rvert^p$ with $1<p<1+\sqrt{2}$, `Wave.bump_john` excludes arbitrarily long solutions from $u=\delta$ times the bump and $u_t=\varepsilon$ times the bump, for every $\delta\geq 0$, $\varepsilon>0$ and $R>0$. For the smooth bump and the cubic equation, the energy is negative when $625B^2R^2+3125A^2<A^4R^2$ (`Wave.energy_smoothBump_neg`). This condition is sufficient and not sharp, because the energy is bounded rather than evaluated.

## Comparison with the original results

Our starting points are

H. A. Levine, *Instability and nonexistence of global solutions to nonlinear wave equations of the form* $Pu_{tt}=-Au+F(u)$, Transactions of the American Mathematical Society, 192 (1974), 1–21, Theorem I. [doi:10.1090/S0002-9947-1974-0344697-2](https://doi.org/10.1090/S0002-9947-1974-0344697-2).

F. John, *Blow-up of solutions of nonlinear wave equations in three space dimensions*, Manuscripta Mathematica, 28 (1979), 235–268, Theorem I and Corollary II. [doi:10.1007/BF01647974](https://doi.org/10.1007/BF01647974).

The modules also cite the textbook forms: L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19, American Mathematical Society, 2010, §12.5 for the two nonexistence theorems and §12.3.2 for the smooth solutions in three dimensions.

Translating these results into Lean takes a bit of care, and we'd rather keep the subtleties explicit.

- **Levine's setting is abstract.** His Theorem I is about an equation $Pu_{tt}=-A(t)u+F(u)$ in a Hilbert space. In `Wave.levine` we state the nonexistence part for the power source on $\mathbb{R}^n$, for classical solutions from compactly supported data. PDEAtlas has it for $u_{tt}-\Delta u+V'(u)=0$, with energy $\int\frac12(h^2+\lvert\nabla g\rvert^2)+V(g)$, for every $C^2$ potential $V$ with $V(0)=0$ and $zV'(z)\leq\Lambda V(z)$, $\Lambda>2$. The power source is $V(z)=-\lvert z\rvert^{p+1}/(p+1)$. PDEAtlas writes the reaction on the left, so in the Lean statements the focusing powers appear as $f(z)=-\lvert z\rvert^{p-1}z$ and $f(z)=-\lvert z\rvert^p$.
- **Levine's bound.** For the power source, part (A) of his Theorem I bounds $T$ by $\alpha^{-1}\int g^2/(\sqrt{-2E\int g^2+(\int gh)^2}+\int gh)$ with $\alpha=(p-1)/4$, with no condition on $\int gh$. We prove this bound in `Wave.lifespan_le_sqrt`, with any upper bound $e<0$ of the energy in place of $E$. For $\int gh>0$ it is smaller than the bound $\int g^2/(2\alpha\int gh)$ of `Wave.lifespan_le`, which follows from it. His theorem also states that $\int u^2$ becomes infinite at the end of the interval. The Lean theorems state no limit of a norm.
- **John's hypotheses.** John's Corollary II has no condition on the integrals of the data: a global $C^2$ solution with compactly supported data $g\in C^3$, $h\in C^2$ vanishes identically. The corollary is for an equation $u_{tt}-\Delta u=\varphi(u)$ on $\mathbb{R}^3$ with $\varphi(s)\geq A\lvert s\rvert^p$ for all $s$, $A>0$ and $1<p<1+\sqrt{2}$, and a condition on $\varphi$ near zero. In `Wave.john` we take the source $\lvert u\rvert^p$ only and assume $\int g\geq 0$ and $\int h>0$. These are the hypotheses of the proof that PDEAtlas formalizes, which follows the mass $\int u$.
- **The classes of solutions differ.** Levine's solutions take values in a Hilbert space on $[0,T)$, and John's are $C^2$ on the closed half space $t\geq 0$. The Lean class asks for a $C^2$ function on $\lbrace t<T\rbrace$, negative times included, that solves the equation for $0\leq t<T$. A solution that is $C^2$ on $[0,T)\times\mathbb{R}^n$ agrees for $t\geq 0$ with one of the Lean class (`exists_isSolutionBefore_of_contDiffOn_forward` in PDEAtlas), so the bounds apply to it.

The statement sheet sets each Lean statement against the statement in words, clause by clause, and the module text of [`Blowup.lean`](Blowup.lean) has tables that set each hypothesis against the textbook statements as the module texts of PDEAtlas cite them.

## Two ways to bound a lifespan

**Levine.** We put

$$
I(t)=\frac{1}{2}\int u^2\thinspace dx.
$$

The energy is conserved, and with $E<0$ the function $I$ satisfies

$$
II''\geq\Bigl(1+\frac{p-1}{4}\Bigr)I'^2.
$$

So $I^{-(p-1)/4}$ is positive and concave. Also $I''\geq-(p+1)E>0$, so $I'$ becomes positive and $I^{-(p-1)/4}$ decreases from some time on. From then on it lies below a line that reaches zero at a finite time, and a positive function cannot stay below that line beyond that time. With $P=I'=\int uu_t$ the same inequality reads

$$
\Bigl(\frac{P}{I}\Bigr)'\geq\frac{p-1}{4}\Bigl(\frac{P}{I}\Bigr)^2,
$$

a level 0 inequality for $P/I$, and its blowup time gives the bound of `Wave.lifespan_le`.

The inequality has the extra term $-(p+1)EI$ on the right. With it, the shifted function $I+\gamma(t+\tau)^2$, for $0\leq\gamma\leq-E$, satisfies the same inequality without that term. At $\gamma=-E$ and the best $\tau$ its horizon is the bound of `Wave.lifespan_le_sqrt`, which uses the energy and needs no sign of $\int gh$.

**John.** A solution from compactly supported data stays in a light cone. Jensen's inequality on the ball that contains the support turns the source $\int\lvert u\rvert^p$ into a lower bound for the second derivative of the mass $\int u$. Kirchhoff's formula and Huygens' principle for the linear wave in three dimensions give the mass a first lower bound. A scalar argument for the resulting differential inequality then excludes a global solution when $p^2-2p-1<0$, which for $p>1$ is $p<1+\sqrt{2}$.

## How the proof is organized

The steps are in PDEAtlas, under [`PDE/Hyperbolic/NonlinearWave/`](https://github.com/lean-dojo/PDEAtlas/tree/main/PDE/Hyperbolic/NonlinearWave), except the bound with the energy, which is in [`Lifespan.lean`](Lifespan.lean) here, and the explicit data in the second half of [`Blowup.lean`](Blowup.lean).

| Step | Main result |
|---|---|
| Negative energy, for a general potential: bounded durations, and the bound $2\int g^2/((\Lambda-2)\int gh)$ when $\int gh>0$ | `bddAbove_existenceTimes_of_compact_negative_energy`, `lifespan_le_of_compact_negative_energy` |
| The bound with the energy, from the same concavity inequality | `lifespan_le_sqrt_of_compact_negative_energy` |
| The potential $-\lvert z\rvert^{p+1}/(p+1)$ satisfies the hypotheses | [`Wave.potential_spec`](Blowup.lean#L387) |
| John's theorem under the two conditions on the integrals | `bddAbove_existenceTimes_three_of_lt_strauss` |
| Maximal solutions in $\mathbb{R}^3$ for a $C^2$ source and compactly supported data $g\in C^3$, $h\in C^2$ whose solutions have bounded durations | `exists_maximalSolution_of_compact_data` |
| For a smooth source with $f(0)=0$ and smooth compactly supported data in $\mathbb{R}^3$, a global solution or an unbounded one | `exists_global_or_isUnboundedWave`, `exists_isUnboundedWave_oddPower` |
| The energy and the integrals of the two bumps | [`Wave.energy_bump`](Blowup.lean#L659), [`Wave.energy_smoothBump_le`](Blowup.lean#L798), [`Wave.energy_smoothBump_neg`](Blowup.lean#L850) |

The negative-energy results are in [`NegativeEnergy/CompactData/Lifespan.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/NegativeEnergy/CompactData/Lifespan.lean), where finite speed of propagation, the conservation of the energy and the concavity inequality are derived from the data. John's theorem is in [`SmallData/Classical/StraussLifespan.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/SmallData/Classical/StraussLifespan.lean).

The maximal solutions come from [`Cauchy/Regularity/Classical/FinitePower/LocalExistence.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/Cauchy/Regularity/Classical/FinitePower/LocalExistence.lean), and the bound on the durations they need is one of the two nonexistence theorems. The unbounded solutions come from [`Cauchy/Regularity/Classical/Persistence/UnboundedWave.lean`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Hyperbolic/NonlinearWave/Cauchy/Regularity/Classical/Persistence/UnboundedWave.lean): there is a smooth solution for all $t\geq 0$, or there is one on $[0,T)$ that is unbounded near the finite time $T$, and the nonexistence theorems, in their form for solutions on $t\geq 0$, exclude the first case.

For the first bump the integrals are polynomial and exact. For the smooth bump the energy is bounded, not evaluated: `Wave.energy_smoothBump_le` bounds it through three values of the profile, and `Wave.energy_smoothBump_neg` takes the values $3/20$, $5/16$ and $12/3125$.

## Certified computation

Certified computation enters only in the explicit data and in the web of constants. The nine main theorems use none. In `Blowup.lean` the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean) appears only in the proof of `Wave.energy_smoothBump_neg`, where it bounds values of the exponential function and proves polynomial inequalities. `Constants.lean` has no call of its own: `propagate_constants` proves its values with `cert_close` of SymLean, an interval check that the kernel evaluates.

Both bumps are radial profiles $\psi(1-\lvert x\rvert^2/R^2)$, so every integral becomes $4\pi R^3$ times an integral over $[0,1]$ in the radius. For the first bump the `cas` tactic evaluates the three polynomial integrals: the mass, the square and the energy. For the smooth bump, $\psi(P)^2\leq e^{-2}\leq 3/20$ for $P\leq 1$, $\psi'(P)\leq 4e^{-2}\leq 11/20$ for every $P$, so $\psi'^2\leq 5/16$, and $\psi(P)^4\geq e^{-16/3}\geq 12/3125$ for $P\geq 3/4$, with the numerical bounds by `cega`. The integrand is then at most a polynomial on each half of $[0,1]$, `cas` evaluates the two polynomial integrals, and the energy is at most

$$
4\pi R^3\Bigl(\frac{B^2}{40}+\frac{A^2}{8R^2}-\frac{A^4}{25000}\Bigr).
$$

## Understanding the constants

Which numbers do these theorems carry, and what moves when one of them gets better? The answers live in [`Constants.lean`](Constants.lean), in our [web of constants](../Constants/README.md). The constants are:

- **John's exponent** $1+\sqrt{2}$, with the margin $\sqrt{2}-1$ of the power $u^2$.
- **Three values of the profile** $\psi$ of the smooth bump: $\psi(1)=e^{-1}$, the largest slope $4e^{-2}$ of $\psi$, and $\psi(3/4)=e^{-4/3}$.
- **The smooth data** $u=u_t=100$ times the smooth bump with $R=1$: the energy, the integral of the square of the bump, the amplitude above which the energy is negative, and the lifespan.
- **The bump data** $u=u_t=10$ times the first bump with $R=1$: the lifespan.

Each link is a Lean theorem for every value of its inputs. The `propagate_constants` command derives the values that follow from the proved ones, together with their Lean proofs. The lemmas that the links use, Levine's bound with the energy for proportional data and for the bump, and the bound of the integral of the square of the smooth bump, are at the end of `Blowup.lean`.

| Quantity | Value in `Blowup.lean` | Value proved in the web |
|---|---|---|
| Lifespan from $u=u_t=10$ bump | $T\leq 1$ | $T\leq 20/(\sqrt{425984/2171085\cdot 10^4-11400/7}+10)\approx 0.70766$ |
| Lifespan from $u=u_t=100$ smooth bump | $T\leq 1$ | $T\leq 0.389473425$ |
| Energy of $u=u_t=100$ smooth bump | negative | at most $-45632.9512$ |
| Integral of the square of the smooth bump | at most $4\pi t^2/3$ when $\psi(1)\leq t$ | at most $0.566891109$ |
| Amplitude $A$ for $u=u_t=A$ smooth bump | $\sqrt{3750}\approx 61.24$ | $52.7194040$ |

The values of `Blowup.lean` come from the bound of `Wave.lifespan_le`, which does not see the energy, and from the bounds $3/20$, $5/16$ and $12/3125$ of $\psi(1)^2$, $\psi'^2$ and $\psi(3/4)^4$, which are weaker than $e^{-2}$, $16e^{-4}$ and $e^{-16/3}$. The web uses `Wave.lifespan_le_sqrt` and the sharper values of the profile.

Even so, we bound the energy and the integral of the smooth bump through the largest and smallest values of its profile, which is rather crude. Numerical quadrature outside Lean gives the energy $-162551.41$, the integral $0.0961027$ and the amplitude $19.4508$, and with the first two the lifespan bound would be about $0.103$. Proving those values needs a certified quadrature of three radial integrals. No lower bound of a lifespan is proved, so every lifespan here is an upper bound. The exponent $1+\sqrt{2}$ cannot be raised: John's paper also has global solutions from small data above it, which Lean does not prove.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Blowup.lean`](Blowup.lean) | The nine theorems above, then the two bumps and the theorems for explicit data |
| [`Lifespan.lean`](Lifespan.lean) | Levine's lifespan bound with the energy, for every potential |
| [`Constants.lean`](Constants.lean) | The numbers of the level in the web of constants |

On the Lean side, the module text at the top of `Blowup.lean` is the natural first read, tables included. In that text LeanPDE stands for PDEAtlas, after the name of its Lake package.

To build this part of the library:

`lake build Wave`

## Further reading

- [The ladder notes of level 2.5, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/ladder-level-2.5/viewer/index.html)
- [Comparison with the original theorems](https://lean-dojo.github.io/BlowupZoo/sheets/level-2.5.pdf)
- [Level 2.5 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-2.5.html)
- [Previous level: the heat equation with a quadratic source](../Heat/README.md)
- [Next level: the vortex stretching model](../Stretching/README.md)
