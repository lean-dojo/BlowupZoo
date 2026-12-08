# Level 8: Nonuniqueness for the Navier–Stokes equations

At level 7 a force drives smooth solutions of the Navier–Stokes equations to break down. Weak solutions, on the other hand, exist for all time. Are they at least determined by their initial velocity? Leray proved that every divergence-free initial velocity of finite energy has a weak solution of the equations

$$
\partial_t u+(u\cdot\nabla)u-\Delta u+\nabla p=0,\qquad\mathrm{div}\thinspace u=0,
$$

on $\mathbb{R}^3$ for all time, whose energy does not grow. These are the Leray–Hopf solutions.

The theorem of Hou, Wang and Yang says that they need not be unique: one initial velocity has infinitely many Leray–Hopf solutions on the time interval $[0,1]$, without any force. The proof finds a self-similar solution whose linearization has a growing mode. As at level 4, the proof starts from a numerically computed profile. Here a fixed point argument with certified bounds corrects it to an exact profile, and the sign of a certified determinant detects the growing mode. This is the largest level of the ladder.

The nice part is that Lean proves Theorem 1 of the paper as it is printed, starting from the data that the authors published. Even the second half of its last sentence, on the Prodi–Serrin condition, holds with no hypothesis: the route of the paper in `Exact/` proves it directly, and the determinant route derives it from the uniqueness theorem of Prodi and Serrin, which `Exact/` also proves. In the default build, every numerical fact of the proof is checked in Lean's kernel in exact arithmetic. [`VERIFICATION.md`](VERIFICATION.md) records the verified build: the commits, the commands, the axioms and the Comparator results.

## What we prove

The comparator statement, [`NavierStokes.nonuniqueness`](../../ComparatorChallenges/NavierStokesNonuniqueness.lean#L194), establishes the existence of an initial velocity $u_{\mathrm{in}}$ on $\mathbb{R}^3$ and a sequence of velocities $u_0,u_1,u_2,\ldots$ on $[0,1]\times\mathbb{R}^3$, solving the equations above with viscosity one, with the following properties:

- **Infinitely many distinct solutions.** For $m\ne n$ the velocities $u_m$ and $u_n$ differ on a set of positive measure in $(0,1)\times\mathbb{R}^3$.
- **Suitable Leray–Hopf solutions.** Each $u_n$ is a Leray–Hopf solution on $\mathbb{R}^3\times[0,1)$ with initial velocity $u_{\mathrm{in}}$, in the sense of Definition 1 of the paper with $T=1$, and it is suitable in the sense of Remark 1.
- **A compactly supported datum.** $u_{\mathrm{in}}$ is divergence-free in the sense of distributions, has compact support, is smooth on $\mathbb{R}^3\setminus\lbrace 0\rbrace$ and lies in $L^q(\mathbb{R}^3)$ for every $q\lt 3$.
- **Mixed norms.** Each $u_n$ lies in $L^s(0,1;L^q(\mathbb{R}^3))$ whenever $2\le q\le\infty$, $1\le s\le\infty$ and $3/q+2/s\gt 1$.
- **Smooth for positive times.** Each $u_n$ is smooth on $(0,1]\times\mathbb{R}^3$, with one-sided derivatives at $t=1$.

The theorem has no hypotheses. A Leray–Hopf solution, as the statement file defines it (`LerayHopf.IsSolution`), is a velocity $u$ that is square integrable and divergence-free at almost every time and has a weak gradient $\nabla u$. It satisfies the weak form of the equations against smooth, compactly supported, divergence-free test fields that vanish near $t=1$, starts from $u(0)=u_{\mathrm{in}}$ almost everywhere, and satisfies the energy inequality

$$
\frac12\lVert u(t)\rVert_{L^2}^2+\int_0^t\lVert\nabla u(s)\rVert_{L^2}^2\thinspace ds\le\frac12\lVert u_{\mathrm{in}}\rVert_{L^2}^2
$$

at every $t\in[0,1)$. Suitability (`LerayHopf.IsSuitable`) asks for a pressure $p$, locally in $L^{3/2}$ on $(0,1)\times\mathbb{R}^3$, with which $(u,p)$ solves the equations in the sense of distributions, and for the local energy inequality

$$
(\partial_t-\Delta)\tfrac12\lvert u\rvert^2+\lvert\nabla u\rvert^2+\mathrm{div}\left(\left(\tfrac12\lvert u\rvert^2+p\right)u\right)\le 0
$$

against nonnegative test functions.

The theorem is about one datum, and it states the smoothness of that datum only away from the origin. It doesn't say that a smooth datum can have several Leray–Hopf solutions. The datum is built from the far field of a refinement of the profile that the authors published, not from the published profile itself.

The library proves this statement as [`NavierStokes.nonuniqueness`](../Nonuniqueness.lean#L251), under the same name, so that Comparator checks the library theorem itself. From it we prove Theorem 1 as the paper prints it, [`NavierStokes.Nonuniqueness.exists_lerayHopfFamily`](LerayHopfFamily.lean#L414), and this is the form to quote. Its statement is the structure [`LerayHopfFamily`](LerayHopfFamily.lean#L349), with one field for each phrase of the printed theorem. Definition 1 is [`IsLerayHopf`](LerayHopfFamily.lean#L174), again phrase by phrase, and Definition 1 with Remark 1 is [`IsSuitableLerayHopf`](LerayHopfFamily.lean#L218). [`Statement.exists_lerayHopfFamily`](LerayHopfFamily.lean#L392) proves that the comparator statement implies the printed one, and `exists_lerayHopfFamily` is this step applied to `NavierStokes.nonuniqueness`. There is no converse.

The printed theorem ends with the sentence "They just miss the Prodi–Serrin condition that guarantees a unique solution, see (1.3)". Its first half is the mixed norms above. The second half, that none of the solutions satisfies (1.3), is [`LerayHopfFamily.not_isProdiSerrin`](LerayHopfFamily.lean#L469), which takes the uniqueness theorem of Prodi and Serrin as a hypothesis: if it holds, then no solution of the theorem satisfies (1.3). The uniqueness theorem is stated as a proposition, [`ProdiSerrinUniqueness`](LerayHopfFamily.lean#L456). It is not an axiom, and `exists_lerayHopfFamily` does not use it. The paper's own route proves it, [`Exact.prodiSerrinUniqueness`](Exact/Uniqueness/ProdiSerrin.lean#L219), so the second half holds with no hypothesis for every datum and sequence of the theorem ([`Exact.not_isProdiSerrin_of_lerayHopfFamily`](Exact/Uniqueness/ProdiSerrin.lean#L227)). The condition (1.3) itself can hold (`isProdiSerrin_const`), so `LerayHopfFamily.not_isProdiSerrin` does not hold for an empty reason.

A second theorem, [`Eigenvalue.exists_unstable_eigen_mem_Ioo`](Eigenvalue/EigenvalueEnclosure.lean#L83), locates a growing mode: the linearization at the exact self-similar profile has an eigenvalue $\mu$ with $0.105\lt\mu\lt 0.12$ and an odd axisymmetric divergence-free eigenfunction. The paper writes the eigenvalue problem with the opposite sign, in (1.12), so this eigenvalue appears there as $\tilde\lambda=-\mu\lt 0$. The main theorem does not use this second theorem.

## Comparison with the original result

Our starting point is Theorem 1 of:

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced incompressible 3D Navier–Stokes Equation*, [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3) (2026).

Theorem 1 is on page 1, and Definition 1, Remark 1 and the condition (1.3) are on page 2. Theorem 1 reads:

> There exist infinitely many distinct suitable Leray–Hopf solutions to the Navier–Stokes equation (1.1) on $\mathbb{R}^3 \times [0, 1]$ with the same divergence-free initial condition $u_{\mathrm{in}} = u_{\mathrm{loc}}$ of compact support, with $u_{\mathrm{loc}} \in C^\infty(\mathbb{R}^3 \setminus \lbrace 0\rbrace) \cap L^q$ for any $q \lt 3$. The solutions are $L^s([0, 1]; L^q(\mathbb{R}^3))$, for any $q \geqslant 2$, $3/q + 2/s \gt 1$, and smooth for positive times. They just miss the Prodi–Serrin condition that guarantees a unique solution, see (1.3).

The statement file [`NavierStokesNonuniqueness.lean`](../../ComparatorChallenges/NavierStokesNonuniqueness.lean) imports only Mathlib and defines Leray–Hopf solutions and suitability from scratch. Its proposition is [`Statement`](../../ComparatorChallenges/NavierStokesNonuniqueness.lean#L179). It was written from the paper alone, before there was a proof, and where a phrase could be read in two ways it took the reading that asks for more. We document these readings as (R1)–(R9) at the head of the file. Where the printed words leave a choice, the comparator statement and `exists_lerayHopfFamily` take the same reading. The energy inequality is asked at every $t\in[0,1)$, with the dissipation integrated over $[0,t]$, as Definition 1 prints it. Smoothness is asked up to $t=1$. Suitability is read as Caffarelli, Kohn and Nirenberg do, with a pressure locally in $L^{3/2}$. And "infinitely many distinct" is a sequence whose members differ pairwise on a set of positive measure. The text at the head of [`LerayHopfFamily.lean`](LerayHopfFamily.lean) lists the readings.

The statement file cites the second version of the paper. Theorem 1 has the same words there, and Definition 1 differs in one place: version 2 prints the dissipation of the energy inequality up to $T$, and version 3 prints it up to $t$. The statement file reads the first as a typo, so every Lean statement here integrates up to $t$.

The comparator statement is stronger than the printed theorem in three clauses.

- **The initial value.** It asks that $u_n(0)=u_{\mathrm{in}}$ almost everywhere. Definition 1 has the datum only on the right side of the weak form. The equations (1.1) do write $u(t=0,x)=u_{\mathrm{in}}(x)$, and the statement file asks it of the function itself, so that "initial condition" cannot be misread.
- **The infinite exponents.** Its mixed norms include $q=\infty$, where $s\lt 2$, and $s=\infty$, where $q\lt 3$. The paper says "for any $q\geqslant 2$", and its next display, (1.3), writes $q\lt\infty$ and $s\lt\infty$ where it means them, so the statement file allows $\infty$ here. The file was fixed before the proof, and the proof had to reach the endpoints.
- **The exponents of the datum.** It takes every $q\lt 3$, also below 1. This adds nothing, since the datum has compact support.

In the other direction, the printed Definition 1 asks for $T\gt 0$, for $u_{\mathrm{in}}\in L^2_\sigma$ and for the spaces $L^\infty_{\mathrm{loc}}([0,T);L^2)$ and $L^2_{\mathrm{loc}}([0,T);H^1)$, which the statement file does not list. Each follows from its clauses (`LerayHopf.IsSolution.isLerayHopf`). Definition 1 also stops before $T$, so reading "on $\mathbb{R}^3\times[0,1]$" as Definition 1 with $T=1$ could lose the energy inequality at $t=1$. It loses nothing: the solutions are smooth up to $t=1$, and `LerayHopfFamily.energyInequality_one` proves the inequality there too.

Neither of these two Lean statements contains the second half of the last sentence, that the solutions fail (1.3). For them Lean derives it from the uniqueness theorem of Prodi and Serrin, which `Exact/Uniqueness/ProdiSerrin.lean` proves. On the route of the paper in `Exact/`, Theorem 1 for the November data, [`Exact.November.exists_lerayHopfFamily_bogovskii`](Exact/Candidates/Nonuniqueness.lean#L141), states the failure of (1.3), and it is proved directly: the norm of each solution in $L^s(0,T;L^q)$ is infinite for every $T>0$ and all finite $q\gt 3$, $s\gt 0$ with $3/q+2/s\le 1$ ([`Exact.eLpNorm_eLpNorm_velocitySlice_eq_top`](Exact/Leray/ProdiSerrin.lean#L346)). That proof uses no module of `Exact/Uniqueness/`.

## From an unstable profile to many solutions

The proof has two parts of a rather different nature.

**Every unstable profile gives the theorem.** A self-similar solution

$$
u(t,x)=\frac{1}{\sqrt{t}}\widetilde U\left(\frac{x}{\sqrt{t}}\right)
$$

is stationary in the variables $\xi=x/\sqrt{t}$ and $\tau=\log t$, and its profile solves

$$
-\Delta\widetilde U-\tfrac12(1+\xi\cdot\nabla)\widetilde U+(\widetilde U\cdot\nabla)\widetilde U+\nabla\widetilde P=0,\qquad\mathrm{div}\thinspace\widetilde U=0.
$$

As $t\to 0$ it tends to the homogeneous field $\lvert x\rvert^{-1}A(x/\lvert x\rvert)$, the far field of the profile. Suppose that the linearization at $\widetilde U$ has an eigenvalue $\mu\gt 0$. A perturbation along the eigenfunction grows in $\tau$, so it vanishes as $t\to 0$, and the solutions that leave the self-similar one along this direction all have the same initial trace. Cutting off the far field without creating divergence gives a compactly supported datum and a family of suitable Leray–Hopf solutions from it, indexed by a parameter in $[0,1]$, the amplitude of the growing mode that is prescribed at time one. Lean takes the parameters $1/(n+2)$, and two of these solutions differ at time one. Jia and Šverák gave sufficient conditions of this kind for nonuniqueness, in terms of the spectrum of a linear operator associated with a scale-invariant solution (H. Jia and V. Šverák, [*Are the incompressible 3d Navier–Stokes equations locally ill-posed in the natural energy space?*](https://doi.org/10.1016/j.jfa.2015.04.006), J. Funct. Anal. 268 (2015), 3734–3766).

This part is analysis, without computation. An unstable profile is a smooth solution of the profile equation with bounds at infinity, a homogeneous far field and a real positive eigenvalue of its linearization. The core of the argument is in PDEAtlas: [`of_unstableProfile`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Fluid/NavierStokes/Nonuniqueness/SuitableFamily.lean#L62), for the class [`UnstableProfile`](https://github.com/lean-dojo/PDEAtlas/blob/main/PDE/Fluid/NavierStokes/Nonuniqueness/UnstableProfile.lean#L81). The passage to the statement above, with smoothness up to $t=1$ and the infinite exponents, is in this folder ([`Statement.of_unstableProfile`](Statement/OfUnstableProfile.lean#L97)).

**One unstable profile exists.** This is the content of this folder, and it is computer-assisted. We have no formula for $\widetilde U$. We start from an explicit field $\bar U$, the candidate [`frozenCandidate`](Profile/FrozenCandidate.lean#L41): a refinement of the profile that the authors published, with 1200 radial and 150 angular modes, its far field, its pressure $\bar P$ and a certified bound for its residual,

$$
\lVert E\rVert_{L^2(\mathbb{R}^3)}\le\frac{7}{5000000},\qquad E=-\Delta\bar U-\tfrac12(1+x\cdot\nabla)\bar U+(\bar U\cdot\nabla)\bar U+\nabla\bar P.
$$

A small residual does not by itself give an exact solution nearby. For that we'd like the linearization at $\bar U$ to be coercive, so that a fixed point can absorb the residual. It isn't: far from the origin the strain of $\bar U$ is small, but inside the ball of radius 32 it defeats the energy estimate. Following the paper, we add a symmetric matrix function $Q$, the compensation that the authors published, which vanishes outside the ball of radius 32. Lean proves the pointwise inequality

$$
\langle(\nabla\bar U(x)+Q(x))v,v\rangle\ge-0.199\lvert v\rvert^2\qquad(x\ne 0,\quad v\in\mathbb{R}^3),
$$

and the bounds $-1/5000\le Q\le 9/2$ as quadratic forms.

The compensation has to be paid back, and only finitely many directions cost too much. On every ball $B_\rho$ with $\rho\ge 32$, for every field $u$ in $H^1_0(B_\rho)$ with the symmetry of the profile (the even sector), the capture estimate

$$
\int_{B_\rho}\langle Qu,u\rangle-\sum_{j=1}^{19}\frac{\langle u,Q\bar\psi_j\rangle^2}{\tilde\lambda_j}\le M_1\lVert\nabla u\rVert^2+M_2\lVert u\rVert^2,\qquad M_1\approx 0.8963,\quad M_2\approx 0.00448,
$$

holds with 19 computed approximate eigenpairs of the capture problem on the ball of radius 32. It uses a basis of divergence-free modes of the ball, the roots that define them, and certified quadrature. For the odd sector, which serves the eigenvalue, the same estimate is proved with 25 eigenpairs.

Nineteen explicit fields $\varphi_j$ invert this finite-rank part up to bounded residuals. With them the corrected profile form is coercive on the even sector of every ball $B_\rho$ with $\rho\ge 32$,

$$
a\lVert u\rVert^2+b\lVert\nabla u\rVert^2\le\langle Lu,u\rangle,\qquad a=\frac{4251}{100000},\quad b=\frac{103}{1000},
$$

and a fixed point on each ball gives a correction with $\lVert U_1\rVert_{L^2}\le r_0$ and $\lVert\nabla U_1\rVert_{L^2}\le r_1$ as soon as

$$
\varepsilon_U+\left(\sqrt{g}\thinspace A+g\thinspace I\right)r_0^2\le a\thinspace r_0,\qquad a\thinspace r_0^2\le 4b\thinspace r_1^2,
$$

where $\varepsilon_U=7/5000000$ is the residual bound, $g$ bounds a Gram matrix of the capture directions, and $A$ and $I$ bound the gradients and the interactions of the nineteen fields. Lean checks both inequalities in exact arithmetic at the radii $r_0=83/2500000$ and $r_1=107/10^7$. The radii do not depend on $\rho$, and a limit $\rho\to\infty$ gives the exact profile

$$
\widetilde U=\bar U+U_1+U_2,\qquad\lVert U_1\rVert_{L^2}\le r_0,\qquad\lVert\nabla U_1\rVert_{L^2}\le r_1,
$$

where $U_2$ is the finite-rank reconstruction of $U_1$, with explicit bounds. This is the conclusion of Proposition 1 of the paper, for our candidate. The exact profile is then shown to be smooth.

The last ingredient is the growing mode. The profile is even, so its linearization carries odd fields to odd fields, and the instability is found there. We don't compute an eigenpair in Lean. Instead we take 25 odd fields that approximately solve the linearized equations with the 25 capture directions as right sides, and reduce the question to the sign of one determinant of size 25: the linearization at $\widetilde U$ has an eigenvalue $\mu\gt 0$ with an odd eigenfunction once $\det(1+\Lambda)\lt 0$ and

$$
1-\theta-\delta-\varepsilon\thinspace t_G\gt 0.
$$

Here $1-\theta=5448501589/57887826525\approx 0.0941$ comes from the odd capture estimate, $\delta\le 1/100$ and $t_G\le 1200$ bound the residual and the amplification of the 25 fields, and $\varepsilon=93/2500000$ bounds the change of the linearization from $\bar U$ to $\widetilde U$. The margin is about 0.0395. The second theorem repeats the construction with 25 odd fields solved at the shifts $21/200$ and $3/25$. Its determinant is negative at the first shift and positive at the second, which places an eigenvalue in $(0.105,0.12)$.

Finally the smooth exact profile, its pressure and the far field of the candidate form an unstable profile, [`unstableProfile`](../Nonuniqueness.lean#L232), and the general theorem gives the statement.

**Where the determinant route differs from the paper.** Section 4.4 of the paper proves the eigenvalue, Proposition 2, by a fixed point for the correction of an approximate eigenpair. The determinant route uses the determinant criterion instead and does not use the authors' approximate eigenpair: no module of this route loads it, and `Profile/Data/Eigenpair` holds only its `provenance.json`, with the digests of its arrays. So this route doesn't get the orthogonality to the approximate eigenfunction or the bound on the distance to the approximate eigenpair that Proposition 2 states. The route of the paper in `Exact/` proves Proposition 2 with both, the structure [`EigenpairPerturbation`](Exact/Statement/Perturbations.lean#L267) (lines 267 to 276) in [`Exact.November.exists_profileEigenpair`](Exact/Candidates/Nonuniqueness.lean#L119), and the far field (1.13). [`Exact/README.md`](Exact/README.md) has the details. The paper bounds the eigenvalue as $\bar\lambda+\lambda$ with $\bar\lambda\le-0.1131$ and $\lvert\lambda\rvert\lt 0.00243$; the bracket of the second theorem is two-sided and needs neither the approximate eigenpair nor the fixed point. The certificates are checked for the refined candidate rather than the published profile, with frozen rational constants. Where the paper solves the quadratic of its Assumption 6 for the radii of the invariant ball, we fix rational radii, so the assumption becomes the two closing inequalities above. The radii $r_0$ and $r_1$ are therefore those of the Lean proof, not the radii $x_0^U$ and $x_1^U$ of the paper. The paper proves smoothness for positive times by a bootstrap in the Duhamel formula and does not treat the closed end $t=1$ separately. The one-sided bootstrap and the reflection across $t=1$ that the statement needs are ours.

## How the proof is organized

The main entry point is [`Nonuniqueness.lean`](../Nonuniqueness.lean), next to this folder. Its module text states what is certified and how the theorems follow, and its record `NonuniquenessCertificates` collects the certificates.

| Step | Main result |
|---|---|
| The candidate and its residual | [`SpectralProfile.refinedCandidate_compactifiedResidualEnergy_le`](Profile/RefinedResidualEnergy.lean#L132) |
| The compensation | [`SpectralProfile.frozen_fluid_compensation`](Profile/FluidCompensation.lean#L74) |
| The capture estimate on balls | [`Ball.even_capture_of_certificates`](Ball/EvenCapture.lean#L152), [`Ball.odd_capture_of_certificates`](Ball/OddCapture.lean#L173) |
| The finite-rank fields, with all certificates of the profile | [`profileCertificates`](ProfilePerturbation.lean#L60) |
| The exact profile and its smoothness | [`exists_isExactCorrectionSplit_of_certificates`](ExactProfile.lean#L365), [`smoothExactProfile_spec_of_exists`](SmoothExactProfile.lean#L95) |
| The unstable eigenvalue | [`exists_unstable_eigen_of_certificates`](Eigenvalue/UnstableEigenvalue.lean#L254) |
| The unstable profile and the statement | [`unstableProfile`](../Nonuniqueness.lean#L232), [`Statement.of_unstableProfile`](Statement/OfUnstableProfile.lean#L97) |

The exact profile and the eigenvalue together are the existence part of Theorem 2 of the paper, [`hasUnstableCorrection`](../Nonuniqueness.lean#L240). Theorem 2 has two more clauses: the profile is smooth, which the fifth step proves, and its far field has the rate (1.13), which the determinant route does not prove. The route of the paper in `Exact/` proves it for the November profile: [`Exact.November.exists_profileEigenpair`](Exact/Candidates/Nonuniqueness.lean#L119) is Theorem 2 with (1.13).

The [proof graph](https://lean-dojo.github.io/BlowupZoo/proofs/hou-wang-yang/notes.html) follows the same proof step by step, with the place of each step in the paper and its Lean declarations.

## Certified computation

In the default build every numerical fact of this level is a theorem that Lean's kernel verifies in exact arithmetic. Many of them are proved with the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean). Most of its calls have the option `fast` or `batch`, and each of these checks a finite certificate, such as a table of inequalities. Its plain calls check one stored table each or prove one bound of a real expression. The folder also evaluates a decision procedure in the kernel, directly and in the declarations that some of its commands write. Part of this serves the second theorem, which locates the eigenvalue.

The stored numbers are binary64 words or integers on dyadic grids, and Lean decodes each as an exact rational number. The words come from the files of the authors' repository [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness), at the commit named at the head of [`Nonuniqueness.lean`](../Nonuniqueness.lean). These are the files of the second version of the paper, and Lean never reads the MAT files themselves. The function $Q$ and the roots of the ball modes are taken from them unchanged. The candidate, the eigenpairs of the capture problem and the finite-rank fields are computed from them. Each folder of extracted words has a `provenance.json` with the digests of its files, for example [`Profile/Data/provenance.json`](Profile/Data/provenance.json), and [NOTICE](../../NOTICE) records the terms under which the published data are included.

[`Computation/`](Computation) holds the data written by the programs that extracted the published data, computed the refined candidate, the eigenpairs and the fields, and proposed the tables and bounds. Lean trusts none of these programs: every table, row and bound that they propose is checked by Lean. The programs themselves are in the [Zenodo archive of the paper](https://doi.org/10.5281/zenodo.24760820).

Much of the analysis is developed in [PDEAtlas](https://github.com/lean-dojo/PDEAtlas): the self-similar semigroup and its spectral splitting, the Stokes modes of the ball, Schauder's fixed point theorem and the regularity of stationary profiles. (In the module texts it goes by LeanPDE, the name of its Lake package.)

## Understanding the constants

How much room does each number of the proof leave for the next one? [`Constants.lean`](Constants.lean) registers the numbers of the proof in our [web of constants](../../Constants/README.md): the residual of the candidate, the margin of the compensation, the certificates of the capture estimate in each sector, the norms of the finite-rank fields, the coercivity, the radii of Proposition 1, the perturbation, the amplifications and residuals of the determinant fields and the place of the unstable eigenvalue, each with the theorem of the level that proves its value.

| Quantity | Proved bound |
|---|---|
| Residual of the candidate | $\lVert E\rVert_{L^2}\le 7/5000000$ |
| Margin of the compensation | $\eta_1=0.199$ |
| Compensation | $-1/5000\le Q\le 9/2$ |
| Capture, even sector | $M_1\le 0.896282693$, $M_2\le 0.00448206555$ |
| Capture, odd sector | $M_1\le 0.905878284$, $M_2\le 0.00453197238$ |
| Coercivity | $a=4251/100000$, $b=103/1000$ |
| Radii of the correction | $r_0=83/2500000$, $r_1=107/10^7$ |
| Finite-rank part of the correction | $\lVert U_2\rVert_{L^2}\le 37101/250000000$ |
| Odd capture | $1-\theta=5448501589/57887826525$ |
| Perturbation and determinant fields | $\varepsilon\le 93/2500000$, $\delta\le 1/100$, $t_G\le 1200$ |
| Unstable eigenvalue | $21/200\lt\mu\lt 3/25$ |

The capture constants and the two margins of the bracket of the eigenvalue are theorems for every value of their inputs, and `propagate_constants` proves the bounds of $M_1$ and $M_2$ in the table and the bracket, with margins about 0.00356 and 0.00117. The rest of the route, from the capture constants through the coercivity, the radii and the perturbation to the determinant margin, is checked in the level at the frozen rationals only, so the web records it as printed relations. A better residual or capture constant therefore gives no proved smaller radius and no proved larger determinant margin, and the printed relations show what it would give. For instance, the main route takes $\varepsilon=93/2500000$, where $5787171/250000000000$ is proved; with it the determinant margin $1-\theta-\delta-\varepsilon\thinspace t_G$ would be about 0.0563 instead of 0.0395.

Where a number of the paper belongs to the published candidate or to the authors' eigenpairs rather than to the objects of Lean, the web cites it without taking it as a value. Only $\lambda_Q$ and $\eta_1$ are set against the Lean values, and they are the same.

## Navigating the formalization

| Folder or file | Contents |
|---|---|
| [`../Nonuniqueness.lean`](../Nonuniqueness.lean) | The certificates as one record, the existence part of Theorem 2, the unstable profile and the statement that Comparator checks |
| [`LerayHopfFamily.lean`](LerayHopfFamily.lean) | Theorem 1 as the paper prints it, with Definition 1 and Remark 1, proved from the statement that Comparator checks; its last sentence from the uniqueness theorem of Prodi and Serrin, which `Exact/Uniqueness/ProdiSerrin.lean` proves |
| [`Statement.lean`](Statement.lean), [`Statement/`](Statement), [`TerminalRegularity.lean`](TerminalRegularity.lean), [`EndpointIntegrability.lean`](EndpointIntegrability.lean) | The statement that Comparator checks, in the terms of Mathlib, and its proof from an unstable profile |
| [`Profile/`](Profile) | What depends on the published profile and on $Q$: the published profile and its refinement, the candidate with its regularity, decay, pressure, residual and far field; the function $Q$ and its certificates; the even and odd finite-rank fields |
| [`Ball/`](Ball) | The divergence-free basis on the ball of radius 32, its root tables, the approximate eigenpairs of the capture estimates, the certified quadrature and the capture certificates |
| [`Correction/`](Correction), [`EvenResidual/`](EvenResidual), [`ExactProfile.lean`](ExactProfile.lean), [`SmoothExactProfile.lean`](SmoothExactProfile.lean), [`ProfilePerturbation.lean`](ProfilePerturbation.lean), [`UnstableCorrection.lean`](UnstableCorrection.lean) | The corrections on balls, the exact profile on $\mathbb{R}^3$ and its smoothness |
| [`Determinant/`](Determinant), [`Eigenvalue/`](Eigenvalue) | The determinant route to the unstable eigenvalue, and the location of an eigenvalue |
| [`Analysis/`](Analysis), [`Precomputed.lean`](Precomputed.lean) | One trigonometric identity; the mechanism that reads stored numbers |
| [`Constants.lean`](Constants.lean) | The numbers of the proof in the web of constants, with the theorems that link them |
| [`Data/`](Data) | Data files with the values of stored numbers |
| [`Computation/`](Computation) | Data written by the programs that extracted the published data, computed the refined candidate, the eigenpairs and the fields, and proposed the tables and bounds |

This library is not part of plain `lake build`. To build this part of the library:

`lake build NavierStokesNonuniqueness`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-hou-wang-yang/viewer/index.html): the whole proof for mathematicians, step by step
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-8.pdf): the statement that Comparator checks, set against Theorem 1, clause by clause
- [Level 8 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-8.html)
- [Previous level: the forced Navier–Stokes equations](../README.md)
- [Next level: the Navier–Stokes equations without a force](../Unforced/README.md)
