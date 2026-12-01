# Elliptic systems: De Giorgi's discontinuous solution

This folder isn't a rung of the ladder. The ladder climbs to the Navier–Stokes equations, where a solution becomes singular in time; here nothing moves, and the singularity is in space. Is every weak solution of a linear elliptic system

$$
\mathrm{div}(A(x)\nabla u)=0
$$

with bounded measurable coefficients continuous, as it is for one equation?

Hilbert's 19th problem asks whether the solutions of regular variational problems are always analytic. For one unknown function, the step that settled it is the theorem of De Giorgi and Nash: weak solutions of one elliptic equation with bounded measurable coefficients are Hölder continuous, after which Schauder estimates and the regularity of analytic elliptic equations give analyticity. In 1968 De Giorgi showed that this theorem has no analogue for systems in dimension $n\ge3$.

We prove his example in Lean, for every $n\ge3$, as one member of a family of maps $x\lvert x\rvert^{-\gamma}$. Another member is the map $x/\lvert x\rvert$ of Giusti and Miranda, which satisfies the Euler equations of an integral whose integrand is analytic in the map and its gradient. De Giorgi's coefficients are discontinuous at the origin, so his integrand is not one of the analytic ones that Hilbert asked about. The minimizers of smooth and analytic integrands of the gradient alone that fail to be regular came later (Nečas, Šverák and Yan, Mooney and Savin). They are in the zoo, and we haven't formalized them.

Our proof uses no second derivative of $u$, no estimate near the origin beyond integrability, and no certified computation. The weak equation comes down to one equation between numbers.

## What we prove

Let $n\ge3$ and put

$$
\gamma=\frac{n}{2}\left(1-\frac{1}{\sqrt{(2n-2)^2+1}}\right),\qquad u(x)=x\lvert x\rvert^{-\gamma},\qquad b(x)=(n-2)I+n\frac{x\otimes x}{\lvert x\rvert^2},
$$

$$
A(x)(\xi,\eta)=\xi:\eta+(b(x):\xi)(b(x):\eta),
$$

where $\xi$ and $\eta$ are $n\times n$ matrices and $\xi:\eta$ is the sum of the products of their entries. These are the coefficients of the integral $\int\lvert\nabla u\rvert^2+(b:\nabla u)^2$.

The comparator statement, [`Elliptic.DeGiorgi.counterexample`](../ComparatorChallenges/DeGiorgiCounterexample.lean), establishes the following properties in every dimension $n\ge3$:

- **Ellipticity.** The coefficients are bilinear and measurable, and for all matrices, in the Frobenius norm,

  $$
  \lvert\xi\rvert^2\le A(x)(\xi,\xi),\qquad\lvert A(x)(\xi,\eta)\rvert\le(1+n^2(n-1))\lvert\xi\rvert\lvert\eta\rvert.
  $$

  So the system $\mathrm{div}(A\nabla u)=0$ is elliptic in the sense of Legendre, with bounded coefficients.

- **Symmetry.** $A(x)(\xi,\eta)=A(x)(\eta,\xi)$.
- **Weak solution.** $u$ is in $W^{1,2}$ of the unit ball, with weak gradient $\lvert x\rvert^{-\gamma}(I-\gamma x\otimes x/\lvert x\rvert^2)$, and $\int A(x)(\nabla u,\nabla\varphi)\thinspace dx=0$ for every smooth $\varphi$ with compact support in the ball.
- **Minimizer.** $u$ minimizes $\int A(x)(\nabla v,\nabla v)\thinspace dx$ on the ball and on every open subset $U$, among the maps $u+\psi$ with $\psi$ in $W_0^{1,2}(U)$, the closure of the smooth maps with compact support in $U$.
- **Singularity.** On every ball around the origin, no bound for $\lvert u\rvert$ holds almost everywhere.

The last property is the discontinuity. A map in $W^{1,2}$ is a class of maps that agree almost everywhere, so "$u$ is discontinuous" has to hold for every member of the class. [`Elliptic.DeGiorgi.not_continuousAt`](DeGiorgi/Counterexample.lean#L262) says exactly this: no function that agrees with $u$ almost everywhere on a ball around the origin is continuous at the origin. The theorem is an existence statement, one system and one solution in each dimension $n\ge3$.

The library theorem, [`Elliptic.DeGiorgi.counterexample`](DeGiorgi/Counterexample.lean#L246), has the same name and the same statement. We also prove that the bound $1+n^2(n-1)$ is the least one ([`Elliptic.DeGiorgi.le_of_legendre`](DeGiorgi/Counterexample.lean#L192)), and that $u$ is a weak solution for every $n\ge2$, on every bounded open set ([`Elliptic.DeGiorgi.isWeakSolution`](DeGiorgi/Counterexample.lean#L204)). In dimension two, where $\gamma=1-1/\sqrt5\lt1$, the same map is continuous ([`Elliptic.DeGiorgi.continuous_two`](DeGiorgi/Counterexample.lean#L286)).

One more theorem says what fails. For one equation, a weak solution is bounded on the half ball by a constant times its $L^2$ norm on the ball. For De Giorgi's system no constant gives such a bound ([`Elliptic.DeGiorgi.not_local_bound`](DeGiorgi/Counterexample.lean#L273)). PDEAtlas proves the bound for one equation (`SobolevSpace.GraphSpace.exists_local_norm_le_sqrt_integral_sq`), for its own notion of a weak solution. No theorem here identifies that notion with ours for one unknown function, so this contrast is in words.

Giusti and Miranda make the coefficients analytic functions of the solution,

$$
a(v)(\xi,\eta)=\xi:\eta+(B(v):\xi)(B(v):\eta),\qquad B(v)=I+\frac{4}{n-2}\frac{v\otimes v}{1+\lvert v\rvert^2},
$$

and their map is $u(x)=x/\lvert x\rvert$. For every $n\ge3$, [`Elliptic.GiustiMiranda.counterexample`](GiustiMiranda.lean#L292) establishes:

- **Analytic coefficients.** Every coefficient $a(v)(\xi,\eta)$ is an analytic function of $v$.
- **Ellipticity.** For every measurable map $w$, the coefficients $a(w(x))$ are elliptic with constant 1 and bounded by $1+n+8/(n-2)+16/(n-2)^2$, a bound that does not depend on $w$.
- **Weak solution.** $u$ is in $W^{1,2}$ of the unit ball and $\int a(u)(\nabla u,\nabla\varphi)=0$ for every smooth $\varphi$ with compact support in the ball.
- **Euler equations.** $u$ satisfies the Euler equations of the integral $\int a(v)(\nabla v,\nabla v)$ in weak form ([`Elliptic.GiustiMiranda.euler_lagrange`](GiustiMiranda.lean#L263)).
- **Discontinuity.** No function that agrees with $u$ almost everywhere on a ball around the origin is continuous at the origin.

The main theorems rest on the axioms `propext`, `Classical.choice` and `Quot.sound` only. These are `Elliptic.DeGiorgi.counterexample`, `Elliptic.DeGiorgi.not_continuousAt`, `Elliptic.DeGiorgi.not_local_bound`, `Elliptic.GiustiMiranda.counterexample`, `Elliptic.GiustiMiranda.euler_lagrange`, and `Elliptic.counterexample_radial` for the whole family.

## Comparison with the original results

Our starting point is

E. De Giorgi, *Un esempio di estremali discontinue per un problema variazionale di tipo ellittico*, Boll. Un. Mat. Ital. (4) 1 (1968), 135–137. [zbMATH 0155.17603](https://zbmath.org/?q=an:0155.17603).

We could not open the note itself, so the statement is the one that two later papers report:

- G. Mingione, *Regularity of minima: an invitation to the dark side of the calculus of variations*, Appl. Math. 51 (2006), 355–426. Section 3.1 prints the integral, the exponent, the unit ball, the dimensions $n\ge3$ and the minimality.
- P. Podio Guidugli, *De Giorgi's counterexample in elasticity*, Quart. Appl. Math. 34 (1977), 411–419. Section 3 prints the same coefficients and exponent, the notion of an extremal ($u$ in $H^1$ and the weak equation against smooth test fields) and the sentence that $u$ is neither continuous nor bounded at the origin.

The statement file, [`ComparatorChallenges/DeGiorgiCounterexample.lean`](../ComparatorChallenges/DeGiorgiCounterexample.lean), lists our readings of these papers as (R1) to (R7). It imports only Mathlib and defines every notion it uses: the weak gradient of a map on an open set, a weak solution in $W^{1,2}$, the space $W_0^{1,2}$, a minimizer, the ellipticity of the coefficients and the essential unboundedness of the last property. [`Defs.lean`](Defs.lean) has the same definitions, word for word, and the library is built on them. The weak gradient that the statement names is the only one, up to a null set ([`Elliptic.HasWeakGradient.ae_eq`](WeakGradient.lean#L258)). The comparator, run with [`DeGiorgiCounterexample.json`](../ComparatorChallenges/DeGiorgiCounterexample.json), checks that the definitions of the statement file are those of the library and that the two statements of the theorem are equal.

There are a few subtleties in the translation. In Podio Guidugli's account, an extremal is tested against smooth fields that vanish on the boundary with their gradients of every order. We test against smooth fields with compact support in the ball and name the weak gradient. The two classes of fields have the same closure in $H^1$, a standard fact that is not part of the statement (R4). Mingione's local minimality becomes minimality on every open subset of the ball (R5). At the origin, Lean's division gives $b(0)=(n-2)I$ and its powers give the gradient the value 0, which doesn't matter, since one point has measure zero (R7).

For $a\ne0$, the family $b=aI+cx\otimes x/\lvert x\rvert^2$ is Podio Guidugli's, formulas (3.8) to (3.17) of his paper, which he states with the words "by routine calculations". His $C=1+cB\otimes B$ with $B=1+bP$ and $c\gt0$ is our `coeff a c'` with $a^2=c$ and $c'=ab$, and his exponent is $\alpha=-\gamma$. We computed the two constants of the ellipticity property ourselves, since the sources don't print them.

For the second example:

E. Giusti and M. Miranda, *Un esempio di soluzioni discontinue per un problema di minimo relativo ad un integrale regolare del calcolo delle variazioni*, Boll. Un. Mat. Ital. (4) 1 (1968), 219–226. [zbMATH 0155.44501](https://zbmath.org/?q=an:0155.44501).

We could not open this paper either. The integrand is that of its review in zbMATH, which says that the system of the paper is that of the Euler equations of the integral. Mingione's survey, formula (3.3), prints the two brackets $B$ contracted with the gradient in the other order of the indices, which is another integrand. The review's form is also that of Podio Guidugli. In the Appendix of his paper (Remark 1, pp. 418–419) he notes that the example of Giusti and Miranda is the member $b=2/(n-2)$, $c=1$, $\alpha=-1$ of his family, with $x\otimes x/\lvert x\rvert^2$ replaced by $2u\otimes u/(1+\lvert u\rvert^2)$.

Several things are not proved here:

- **Uniqueness of the minimizer**, which Podio Guidugli states. The energy identity of the proof reduces it to the inequality of Poincaré. PDEAtlas has that inequality for its own space of zero boundary values, but the link from $W_0^{1,2}$ as defined here to that space is not proved. We also don't prove that the field $H$ in the definition of $W_0^{1,2}$ is the weak gradient of $\psi$, or that $u-x$ is in $W_0^{1,2}$ of the ball. The latter would make $u$ the minimizer with the boundary values of the identity.
- **Necessity of the conditions on the exponent.** They are sufficient ones. That the weak equation forces the characteristic equation of the proof, and that $W^{1,2}$ forces $2\gamma\lt n$, is not proved. Nor is it proved that 1 is the largest ellipticity constant.
- **Minimality for Giusti and Miranda.** Mingione's survey states that $x/\lvert x\rvert$ minimizes the integral that it prints, locally and for large $n$. We don't prove minimality for the integral $\int a(v)(\nabla v,\nabla v)$. With the coefficients frozen along the map, $x/\lvert x\rvert$ minimizes the quadratic energy $\int a(u(x))(\nabla v,\nabla v)$ ([`Elliptic.GiustiMiranda.isMinimizer`](GiustiMiranda.lean#L212)), which is a different statement.
- **The other examples of the zoo**, which are not formalized: the integrands that depend on the gradient alone (Nečas, Šverák and Yan, Mooney and Savin), and the solutions that are nowhere $C^1$ (Müller and Šverák).

## From the weak equation to an equation between numbers

We prove the theorem for a whole family at once. Take real numbers $a$, $c$ and $\gamma$, and put

$$
b(x)=aI+c\frac{x\otimes x}{\lvert x\rvert^2},\qquad u(x)=x\lvert x\rvert^{-\gamma}.
$$

De Giorgi's example is the member $a=n-2$, $c=n$.

Away from the origin, $u$ is smooth, with the symmetric gradient

$$
\nabla u=\lvert x\rvert^{-\gamma}\left(I-\gamma\frac{x\otimes x}{\lvert x\rvert^2}\right),
$$

so $\lvert u\rvert=\lvert x\rvert^{1-\gamma}$ and $\lvert\nabla u\rvert\le(1+\lvert\gamma\rvert)\lvert x\rvert^{-\gamma}$.

The origin is removable. A power $\lvert x\rvert^{-\alpha}$ is locally integrable on $\mathbb{R}^n$ when $\alpha\lt n$, so for $\gamma\lt n$ both $u$ and $\nabla u$ are locally integrable. In dimension at least two, a function that is $C^1$ off one point, with locally integrable derivative, has that derivative as its weak derivative. This is a theorem of PDEAtlas, `SobolevSpace.hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero`, applied to each component. For $2\gamma\lt n$ the squares are integrable on bounded sets, which is $W^{1,2}$.

For the weak equation we need one identity. If $G$ is the weak gradient of a map $u:\mathbb{R}^n\to\mathbb{R}^n$ and every $G(x)$ is symmetric, then

$$
\int G:\nabla\varphi=\int\mathrm{tr}\thinspace G\thinspace\mathrm{div}\thinspace\varphi
$$

for every smooth $\varphi$ with compact support. Both sides are $-\int u^j\partial_i\partial_j\varphi^i$, by two integrations by parts and the symmetry of the second derivatives of $\varphi$.

The pairing of $b$ with the gradient is a multiple of $\lvert x\rvert^{-\gamma}$: $b:\nabla u=\kappa\lvert x\rvert^{-\gamma}$ with $\kappa=an+c-(a+c)\gamma$. Since $x\otimes x/\lvert x\rvert^2$ is a combination of $I$ and $\nabla u$, so is $A\nabla u$, and for every matrix $\xi$

$$
\gamma A(x)(\nabla u,\xi)=(\gamma-\kappa c)\thinspace\nabla u:\xi+\kappa(a\gamma+c)\lvert x\rvert^{-\gamma}\thinspace\mathrm{tr}\thinspace\xi.
$$

Now we take $\xi=\nabla\varphi$. By the identity, with $\mathrm{tr}\thinspace\nabla u=(n-\gamma)\lvert x\rvert^{-\gamma}$, the integral $\gamma\int A(\nabla u,\nabla\varphi)$ is the number $(\gamma-\kappa c)(n-\gamma)+\kappa(a\gamma+c)$ times $\int\lvert x\rvert^{-\gamma}\thinspace\mathrm{div}\thinspace\varphi$. That number is $-(\gamma(\gamma-n)+\kappa\mu)$ with $\mu=c(n-1)-(a+c)\gamma$. So the weak equation holds as soon as the characteristic equation

$$
\gamma(\gamma-n)+\kappa\mu=0
$$

does. For De Giorgi's numbers $a=n-2$ and $c=n$, the two numbers $\kappa$ and $\mu$ coincide, both are $(n-1)(n-2\gamma)$, and the equation becomes

$$
\gamma(\gamma-n)+(n-1)^2(n-2\gamma)^2=0.
$$

De Giorgi's exponent is its root with $2\gamma\lt n$. And $\gamma\gt1$ for $n\ge3$, because $\sqrt{(2n-2)^2+1}\gt4$.

We get the minimality from the weak equation. Let $\psi$ be in $W_0^{1,2}(U)$ with gradient $H$, the limit of smooth maps with compact support in $U$. The weak equation holds for each of them, and the inequality of Hölder passes it to the limit, $\int A(\nabla u,H)=0$. The coefficients are symmetric, so

$$
A(\nabla u+H,\nabla u+H)=A(\nabla u,\nabla u)+2A(\nabla u,H)+A(H,H),
$$

and the energy of $u+\psi$ is the energy of $u$ plus the energy of $\psi$, which is nonnegative.

The singularity is the last step. $\lvert u(x)\rvert=\lvert x\rvert^{1-\gamma}$ exceeds any bound on a small ball that avoids the origin, and that ball has positive measure.

Everything except De Giorgi's numbers and the singularity holds for all real $a$ and $c$. For $n\ge2$, $\gamma\ne0$, $2\gamma\lt n$ and the characteristic equation, the map $x\lvert x\rvert^{-\gamma}$ is a weak solution in $W^{1,2}$ on every bounded open set, and it minimizes the energy. The coefficients are elliptic with constant 1 and bounded by $1+a^2n+\max(2ac+c^2,0)$, and no smaller bound holds at every point. When $2ac+c^2\lt0$, the larger value is that of the origin alone. For De Giorgi's numbers and for those of Giusti and Miranda, the origin plays no part.

At the origin, the exponent 1 separates three cases. For $\gamma\gt1$ the map is unbounded. For $\gamma=1$ it is $x/\lvert x\rvert$, which is bounded and has no continuous representative. For $\gamma\lt1$ it is continuous. So for $1\le\gamma$ and $2\gamma\lt n$, every member of the family is a discontinuous weak solution. These are Podio Guidugli's conditions (3.14), (3.15) and (3.16), which he sums up in (3.17).

The example of Giusti and Miranda is the boundary case $\gamma=1$. On their map $\lvert u\rvert=1$, so

$$
B(u(x))=I+\frac{2}{n-2}\frac{x\otimes x}{\lvert x\rvert^2}.
$$

Along $u$, their coefficients are those of the family with $a=1$ and $c=2/(n-2)$. Then $\kappa=n-1$ and $\mu=1$, and $\gamma=1$ solves the characteristic equation. The Euler equations of the integral have one more term than the weak equation, the derivative of $a(v)(\nabla u,\nabla u)$ in $v$. Since $a(v)(\xi,\xi)=\lvert\xi\rvert^2+(B(v):\xi)^2$ and $B(v):\xi=\mathrm{tr}\thinspace\xi+(4/(n-2))\langle v,\xi v\rangle/(1+\lvert v\rvert^2)$, this term vanishes at $v=u(x)$, $\xi=\nabla u(x)$: the gradient is a symmetric matrix and $\nabla u(x)u(x)=0$.

## How the proof is organized

The main entry point is [`DeGiorgi/Counterexample.lean`](DeGiorgi/Counterexample.lean). Its main theorems are the theorems of the family at $a=n-2$, $c=n$, and the lemmas on the exponent check the hypotheses.

| Step | Main result |
|---|---|
| The gradient away from the origin | [`Elliptic.hasFDerivAt_radial`](Radial.lean#L84) |
| The weak gradient through the origin | [`Elliptic.hasWeakGradient_radial`](Radial.lean#L281) |
| Square integrability of the gradient | [`Elliptic.memLp_radialGrad`](Radial.lean#L301) |
| The identity for symmetric gradients | [`Elliptic.HasWeakGradient.integral_frob_eq`](WeakGradient.lean#L315) |
| $A\nabla u$ as a combination of $\nabla u$ and $\lvert x\rvert^{-\gamma}I$ | [`Elliptic.coeff_radialGrad`](DeGiorgi/Family.lean#L191) |
| The weak equation from the characteristic equation | [`Elliptic.integral_coeff_radialGrad_eq_zero`](DeGiorgi/Family.lean#L213) |
| De Giorgi's exponent: the root, $2\gamma\lt n$ and $\gamma\gt1$ | [`Elliptic.DeGiorgi.exponent_char`](DeGiorgi/Counterexample.lean#L96), [`Elliptic.DeGiorgi.two_mul_exponent_lt`](DeGiorgi/Counterexample.lean#L130), [`Elliptic.DeGiorgi.one_lt_exponent`](DeGiorgi/Counterexample.lean#L138) |
| The weak equation against $W_0^{1,2}$ | [`Elliptic.IsWeakSolution.integral_eq_zero_of_memH10`](System.lean#L297) |
| The energy identity | [`Elliptic.IsWeakSolution.integral_add_eq`](System.lean#L352) |
| A weak solution of a symmetric system is a minimizer | [`Elliptic.IsWeakSolution.isMinimizer`](System.lean#L372) |
| The unbounded singularity, $\gamma\gt1$ | [`Elliptic.unboundedNear_radial`](Radial.lean#L317) |
| The bounded singularity of $x/\lvert x\rvert$ | [`Elliptic.not_continuousAt_radial_one`](Radial.lean#L482) |
| Continuity for $\gamma\lt1$ | [`Elliptic.continuous_radial`](Radial.lean#L396) |
| The bounds of the family, and their optimality | [`Elliptic.legendre_coeff`](DeGiorgi/Family.lean#L120), [`Elliptic.le_of_legendre_coeff`](DeGiorgi/Family.lean#L163) |
| The family: weak solution, minimizer, discontinuity | [`Elliptic.isWeakSolution_radial`](DeGiorgi/Family.lean#L261), [`Elliptic.isMinimizer_radial`](DeGiorgi/Family.lean#L281), [`Elliptic.counterexample_radial`](DeGiorgi/Family.lean#L300) |
| The extra term of the Euler equations of Giusti and Miranda vanishes | [`Elliptic.GiustiMiranda.fderiv_coeff_radial`](GiustiMiranda.lean#L252) |

## Understanding the constants

Which numbers does De Giorgi's counterexample rest on, and how much room do they leave? The map is unbounded because $\gamma\gt1$, and it has finite energy because $2\gamma\lt n$.

[`Constants.lean`](Constants.lean) puts the example into our [web of constants](../Constants/README.md) for the lowest dimension $n=3$, where $\gamma=(3/2)(1-1/\sqrt{17})$.

| Quantity | Certified value |
|---|---|
| Exponent $\gamma$ | $1.1361\le\gamma\le1.1362$ |
| Bound of De Giorgi's coefficients, the least one | $19$ |
| Bound of the coefficients of Giusti and Miranda | $28$ |

The two conditions are $\gamma\gt1$, which makes the map unbounded, and $2\gamma\lt3$, which makes the gradient square integrable. The `propagate_constants` command proves both, with margins $0.1361$ and $0.7276$.

The enclosure of the exponent comes from two bounds of $\sqrt{17}$, which `norm_num` checks ([`Elliptic.DeGiorgi.exponent_three_mem`](DeGiorgi/Counterexample.lean#L152)). The side conditions of `propagate_constants`, $1\lt1.1361$ and $2\cdot1.1362\lt3$, are proved by `cert_close` of [SymLean](https://github.com/lean-dojo/SymLean). In each dimension the exponent is an exact number, and the bound 19 is the least one, so neither value can improve. The enclosure is there to close the two conditions. The bound 28 is not shown to be the least one.

## Navigating the formalization

| File | Contents |
|---|---|
| [`Defs.lean`](Defs.lean) | The definitions that the statement file repeats; imports Mathlib only |
| [`Frob.lean`](Frob.lean) | The Frobenius pairing of matrices: bilinear, symmetric, Cauchy–Schwarz, the pairings of $I$ and $x\otimes x$ |
| [`WeakGradient.lean`](WeakGradient.lean) | Weak gradients of maps and the weak derivatives of PDEAtlas, uniqueness, the identity $\int G:\nabla\varphi=\int\mathrm{tr}\thinspace G\thinspace\mathrm{div}\thinspace\varphi$ |
| [`System.lean`](System.lean) | Elliptic systems: integrability of $A(\nabla u,\nabla v)$, the weak equation on $W_0^{1,2}$, the energy identity, and why a weak solution of a symmetric system is a minimizer |
| [`Radial.lean`](Radial.lean) | The map $x\lvert x\rvert^{-\gamma}$: gradient, weak gradient through the origin, $W^{1,2}$, and the three cases at the origin |
| [`DeGiorgi/Family.lean`](DeGiorgi/Family.lean) | The family with $b=aI+cx\otimes x/\lvert x\rvert^2$ and its characteristic equation |
| [`DeGiorgi/Counterexample.lean`](DeGiorgi/Counterexample.lean) | De Giorgi's exponent and the theorem of the statement file |
| [`GiustiMiranda.lean`](GiustiMiranda.lean) | The coefficients of Giusti and Miranda and the map $x/\lvert x\rvert$ |
| [`Constants.lean`](Constants.lean) | The constants of the example in dimension three |

For a first read, take the module text at the top of `DeGiorgi/Counterexample.lean`, then `DeGiorgi/Family.lean`. The files `Frob.lean`, `WeakGradient.lean`, `System.lean` and `Radial.lean` say nothing about De Giorgi's numbers. They are general lemmas on matrices, weak gradients, elliptic systems and one family of maps. The folder has no proof in words and no statement sheet, so the module texts and this README are its exposition.

To build this part of the library:

`lake build Elliptic`

## Further reading

- [Hilbert's 19th problem on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/zoo/elliptic-hilbert-19-question.html)
- [De Giorgi's example in the zoo](https://lean-dojo.github.io/BlowupZoo/zoo/elliptic-system-de-giorgi.html), with its relations to Hilbert's 19th problem and to the theorem of De Giorgi and Nash
- [The example of Giusti and Miranda in the zoo](https://lean-dojo.github.io/BlowupZoo/zoo/elliptic-system-giusti-miranda.html)
- [The constants of this folder on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/constants/index.html#family-elliptic)
- [The questions that the theorems are tagged with](../Questions/Elliptic.lean)
- [The theorem of De Giorgi and Nash for one equation in PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/main/PDE/Elliptic/Regularity/Interior/DeGiorgi)
