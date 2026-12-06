# Level 9: The Navier–Stokes equations without a force

Can the force of level 7 be removed? Alpöge and Buckmaster claim that it can: the Navier–Stokes equations

$$
\partial_t u+(u\cdot\nabla)u=\nu\Delta u-\nabla p,\qquad\mathrm{div}\thinspace u=0,
$$

on $\mathbb{R}^3$ and on the torus, with viscosity $\nu\gt 0$ and no force, have smooth initial data from which no global smooth solution exists.

Their proof has an analytic part and a computer-assisted part. The analytic part shows that a certificate, an approximate solution that satisfies explicit inequalities, gives the profile of a blowup that repeats itself at smaller and smaller scales, and that such a profile rules out global smooth solutions. The computer-assisted part is the certificate itself, whose conditions, the paper says, were checked with interval arithmetic outside Lean.

The Lean proof of this level is the authors' own package, included with their permission and ported to Lean v4.36.0. It formalizes the analytic part, from a **certificate** to the breakdown. Their profile and its certificate have not been released yet, so the fifteen conditions can't be checked in Lean yet, and the claim is not checked. BlowupZoo counts the result as **proved in Lean from a certificate that is not released yet**, not as formalized.

What it does give us is an exact list of what's still missing. Every arrow from a certificate to the two breakdown statements is a theorem of Lean, and the conditions of a certificate are written out one by one. Applied to data that Lean has checked, the theorem from a cell system would give the alternatives (C) and (D) of the Clay problem with zero force, outright.

## What we prove

A smooth solution, [`Breakdown.IsSmoothSolution`](Defs.lean#L180), is a pair $(u,p)$ that is smooth on $[0,\infty)\times\mathbb{R}^3$, starts from $u_0$ at every point and satisfies the equations at every time $t\gt 0$. Nothing more is asked of the pressure. The two conclusions of the level are propositions about every viscosity:

- **Breakdown on $\mathbb{R}^3$** ([`Breakdown.BreakdownOnSpace`](Defs.lean#L224)). For every $\nu\gt 0$ there is a smooth, compactly supported, divergence-free initial velocity $u_0$ on $\mathbb{R}^3$ such that no smooth solution $(u,p)$ from $u_0$ has $\int\lvert u(t,x)\rvert^2\thinspace dx$ bounded uniformly in $t\ge 0$.
- **Breakdown on the torus** ([`Breakdown.BreakdownOnTorus`](Defs.lean#L250)). For every $\nu\gt 0$ there is a smooth divergence-free $u_0$ of period one in each coordinate such that no smooth solution $(u,p)$ from $u_0$ has $u$ of period one in each coordinate at every time. The pressure need not be periodic.

The theorems derive these conclusions from hypotheses, and the basic one is a profile. Before a time $T$, write a solution in the self-similar variables

$$
u(t,x)=\frac{1}{\sqrt{T-t}}W(s,y),\qquad p(t,x)=\frac{1}{T-t}q(s,y),\qquad y=\frac{x}{\sqrt{T-t}},\qquad s=-\log(T-t).
$$

For viscosity one the equations become

$$
\partial_sW+\tfrac12W+\tfrac12(y\cdot\nabla)W-\Delta W+(W\cdot\nabla)W+\nabla q=0,\qquad\mathrm{div}\thinspace W=0.
$$

A profile, [`Breakdown.PeriodicSimilarityProfileExists`](Defs.lean#L287), is a pair of smooth fields $W(s,y)$ and $q(s,y)$ that solve these equations for all real $s$, with $W$ not identically zero, that return to themselves after a period $P\gt 0$ up to a linear isometry $R$ of $\mathbb{R}^3$,

$$
W(s+P,y)=R\thinspace W(s,R^{-1}y),
$$

and that decay: $\lvert\nabla^jW(s,y)\rvert\le C(1+\lvert y\rvert)^{-1-j}$ for $j=0,1,2$ and $\lvert\nabla q(s,y)\rvert\le C(1+\lvert y\rvert)^{-3}$. Such a $W$ describes a blowup at the time $T$ that is self-similar up to a period.

The statement file [`Challenge.lean`](../../ComparatorChallenges/NavierStokesUnforced/Challenge.lean) of the package has these definitions, with the same text as [`Defs.lean`](Defs.lean), and its comparator statements [`Breakdown.breakdown_on_space`](../../ComparatorChallenges/NavierStokesUnforced/Challenge.lean#L105) and [`Breakdown.breakdown_on_torus`](../../ComparatorChallenges/NavierStokesUnforced/Challenge.lean#L108) derive the two conclusions from a profile. The main theorems of the level are [`NavierStokes.Unforced.breakdown_of_extendedCertificate`](Outline.lean#L171), [`breakdown_of_cellSystem`](Outline.lean#L201) and [`clay_of_cellSystem`](Outline.lean#L262). With the other theorems of the chain:

| Theorem | Hypothesis | Conclusion |
|---|---|---|
| [`Breakdown.breakdown_on_space`](Solution.lean#L207), [`Breakdown.breakdown_on_torus`](Solution.lean#L230) | a profile, [`PeriodicSimilarityProfileExists`](Defs.lean#L287) | breakdown on $\mathbb{R}^3$; on the torus |
| [`Breakdown.breakdown_on_space_of_weak`](Solution.lean#L248) | a weak profile, [`WeakPeriodicSimilarityProfileExists`](Defs.lean#L362) | breakdown on $\mathbb{R}^3$ |
| [`Breakdown.certificate_orbit`](Solution.lean#L322), [`Breakdown.extended_certificate_orbit`](Solution.lean#L691) | a certificate, in either form | a weak profile |
| [`Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition`](Solution.lean#L961) | a cell system | both |
| [`NavierStokes.Unforced.breakdown_of_certificate`](Outline.lean#L163), [`breakdown_of_extendedCertificate`](Outline.lean#L171), [`breakdown_of_cellSystem`](Outline.lean#L201) | a certificate, in either form; a cell system | both |
| [`NavierStokes.Unforced.clay_of_certificate`](Outline.lean#L241), [`clay_of_extendedCertificate`](Outline.lean#L250), [`clay_of_cellSystem`](Outline.lean#L262) | the same | for every $\nu\gt 0$, alternatives (C) and (D) of the Clay problem in the form of level 7 with the force fixed to zero, [`ClayBreakdown`](Outline.lean#L220) |

The first four rows are theorems of the package. [`Solution.lean`](Solution.lean) proves them, with further theorems on the coercive estimate of a certificate and with the analogues for fractional dissipation, 27 theorems in all. The statement files state 24 of them, and the six comparator configurations list 19. [`Outline.lean`](Outline.lean) states the chain of the hypotheses in one place, and [`Relations.lean`](Relations.lean) proves that the routes of the package meet.

[`Clay.lean`](Clay.lean) proves that the two conclusions imply the statements of level 7, [`NavierStokes.Comparator.navier_stokes_breakdown_R3`](../Comparator/Solution.lean) and `navier_stokes_breakdown_periodic`, with the force fixed to zero. The converse is not proved. The statements of level 7 ask for an initial velocity and some force, and level 7 proves them outright with a force that its construction needs, so they do not give the statements with zero force. Here the force is zero and every theorem is conditional.

Each hypothesis is a proposition that Lean does not prove. No instance of any of them is known in Lean, so nothing here shows that the hypotheses can hold.

| Hypothesis | What it is |
|---|---|
| [`PeriodicSimilarityProfileExists`](Defs.lean#L287) | A profile, as above. |
| [`WeakPeriodicSimilarityProfileExists`](Defs.lean#L362) | A field $W$ with weak first and second derivatives, bounded in $L^6$ with gradient bounded in $L^2$ uniformly in $s$, second derivatives square integrable over a period, that solves the same equations against divergence-free test fields, is periodic up to an isometry and is not zero almost everywhere. |
| [`CertificateHypothesis`](Cert/Statement.lean#L429) | There are a number $k$ of parameters and data `CertificateData k` with `IsCertificate` (49 conditions): for each parameter of a box, a period and an approximate profile, twice continuously differentiable, with a pressure; $k$ auxiliary fields with multipliers; weights; pinning fields; slope matrices; constants. The conditions: a coercive estimate for the equations linearized at each approximate profile, bounds on the amount by which each approximate profile fails to solve the equations, a lower bound for a frozen quadratic form, symmetries, and smallness, slope, inclusion and nondegeneracy inequalities. This is an earlier form, which the paper does not use. |
| [`ExtendedCertificateHypothesis`](Cert/ExtendedStatement.lean#L498) | The second form, `IsExtendedCertificate` (82 conditions). In this form the approximate profile is once continuously differentiable with a weak second derivative, the parameters range over a box in some coordinates and a ball in the others, the coercive estimate is made about a model profile near the approximate one, and the slope conditions are replaced by conditions on adjoint fields. Six of the conditions are estimates for every field of a class: four for every perturbation and two for every stationary field. Lean proves no implication between the two forms of a certificate. |
| [`CellLayerSystem.CellSystemCondition`](CertCell/StatementDefs.lean#L6424) | Data of seven kinds on a mesh of cells (cell layer data, which contain the data of an extended certificate; instance data; a cell calculus entry; a tree entry; cell layer entries; coercive numbers; reduction entries) with fifteen conditions. No condition is an estimate for every field of a class: in summary they are inequalities between numbers, comparisons of matrices, identities between polynomials, bounds at every point of a set, bounds for integrals of the given functions, and regularity and bookkeeping conditions. This is the form that a check of a released certificate has to discharge. |

The page [The fifteen conditions of the certificate, one by one](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/unforced-navier-stokes.html) lists the conditions of a certificate one by one.

## Comparison with the original result

Our starting point is:

L. Alpöge and T. Buckmaster, *Finite-time blow-up for the Navier–Stokes equations* (2026), [PDF in the authors' repository](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf).

The page and equation numbers below are those of this version. The Lean package is the folder `lean/` of [github.com/tristanbuckmaster/navier-stokes](https://github.com/tristanbuckmaster/navier-stokes) at commit ad53419, written for Lean v4.33.1. It is included here with the permission of the authors, Levent Alpöge and Tristan Buckmaster, and ported to Lean v4.36.0. [`NOTICE`](NOTICE) is the notice of that package, unchanged; it says in words what each statement file contains. The README of the package (`lean/README.md` at that commit) is not copied here, and where a text of this folder says what the authors say, it is from that file or from the paper. The paper says that Lean has Theorems 1.1 and 7.1 in the form in which an earlier version of the paper stated them (Subsection 1.5).

The conclusions say that from the data no global smooth solution of uniformly bounded energy starts on $\mathbb{R}^3$, and no global smooth solution with periodic velocity on the torus. They do not exclude other solutions. Theorem 1.1 of the paper gives more from a profile: a smooth solution, its blowup time, and the rates and the convergence to the profile of (1.6) and (1.7). None of these is part of the formal statements, and neither is the stability in finite codimension that the paper states after its Theorem 1.1 (p. 3): every smooth, compactly supported, divergence-free datum within a fixed distance of the profile at time zero, in the $L^2$ norm of the gradient, becomes, after the addition of an element of a fixed finite-dimensional space of such fields, the datum of a smooth solution of finite energy that blows up at time one at the same rate and converges to the profile.

On the side of the hypotheses there are three subtleties. The profile of the statement file asks for bounds of $\nabla^2W$ and $\nabla q$, which the bounds (1.3) of the paper do not ask; Remark 1.2 of the paper derives the first, and, as the authors say, the bounds of $\nabla W$, $\nabla^2W$ and $\nabla q$ follow from the bound of $W$ by standard estimates. The authors say that the extended certificate corresponds to the certificate of the paper and asks at least as much; they compared the two by reading, and no theorem of Lean states the comparison. And by the paper, the conditions of Appendix B are the hypothesis of the formal statement (pp. 49 and 50); Lean does not check that `CellSystemCondition` states them. More generally, which Lean field stands for which display of the paper is a reading of the two texts: the Lean files name no equation, and Lean does not check the correspondence.

What is not here:

- **No certificate, no profile and no cell system.** The paper gives the hash of its certificate, `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`, without naming the hash function (the value has the length of a SHA-256 digest). The certificate is not released.
- **The check of the conditions.** The paper says that they were verified by a rigorous computation with interval arithmetic of 128 bits of precision, with the Arb library, outside Lean. The library contains no data and no interval arithmetic.

The ten statement files of the package are in [`ComparatorChallenges/NavierStokesUnforced/`](../../ComparatorChallenges/NavierStokesUnforced/README.md), with one file written here, `FractionalCellSystemTheorems.lean`, and the six configurations that pair statement files with [`Solution.lean`](Solution.lean). Two of the compared files import their definitions from this library: the authors' `CellLayerTheorems.lean` imports `CertCell/StatementDefs.lean`, and `FractionalCellSystemTheorems.lean` imports `FracCell/StatementDefs.lean`. For those two configurations comparator compares the statements of the theorems, not the definitions. The README there says why and lists the lines that differ from the authors' files.

## From a certificate to breakdown

Read from the conclusion back, the argument is a chain, and every arrow of it is a theorem of Lean:

$$
\text{cell system}\Longrightarrow\text{certificate}\Longrightarrow\text{weak profile}\Longrightarrow\text{profile}\Longrightarrow\text{breakdown on }\mathbb{R}^3\text{ and on the torus}.
$$

**Why a profile gives breakdown.** Take $T=1$. We measure a divergence-free field by the $L^2$ norm of its gradient rather than by its energy, since a cutoff far from the origin may remove an infinite amount of kinetic energy but very little of the velocity gradient. In this space the profile is a periodic orbit of the flow in self-similar variables. A smooth, compactly supported datum close to the profile need not follow it, because a small error could double on each return. So we ask how many directions of the initial velocity we must adjust. A spectral dichotomy for the sum of a bounded operator and a compact one answers this: outside a disc that contains the spectrum of the first, the sum has a finite-dimensional unstable part. The transfer theorem then gives, near the periodic orbit, a mild solution, with its datum in a given dense subspace, that converges to the orbit in self-similar variables as $t\to 1$.

Taken from a smooth, compactly supported datum, this mild solution is a smooth solution before time one. Two smooth solutions of bounded energy with the same datum agree when one of them has bounded velocity and gradient, so a global smooth solution of bounded energy would agree with this one before time one. Seen in the self-similar variables, it would disappear: its velocity stays bounded near the origin up to time one, and multiplying it by $\sqrt{1-t}$ sends it to zero. The profile does not disappear, since each time it returns it has the same $L^6$ norm on a ball about the origin, which $R$ preserves. A scaling gives every viscosity.

On the torus the proof builds another solution, in a space of periodic fields: a mild solution near a copy of the self-similar solution at a small scale, placed in a periodic box by cutting off a vector potential, whose norm is unbounded before a finite time. A smooth solution with periodic velocity can be given a periodic pressure in a moving frame, is then a mild solution, and mild solutions are unique. So it would be bounded.

**Why a certificate gives a profile.** A profile is not written down. It is found near an approximate profile by a fixed point argument, which needs a coercive estimate for the equations linearized at the approximate profile, bounds on the amount by which the approximate profile fails to solve the equations, and smallness conditions. A certificate is data with these conditions, and Brouwer's fixed point theorem gives a weak profile. The library then proves that a weak profile is smooth and decays, so that a profile exists. This last statement is an implication between two existence statements, and it does not say that the two fields are the same. The coercive estimate itself is reduced to inequalities for weights attached to the modes of a perturbation, in time and in the angle about an axis.

**Why a cell system gives a certificate.** Six conditions of an extended certificate are estimates for every field of a class. A cell system replaces them by explicit data on a mesh of cells of the meridian plane, with fifteen conditions, none of which is such an estimate, and Lean proves that the fifteen conditions give an extended certificate. With [`Clay.lean`](Clay.lean) the two conclusions then give the alternatives (C) and (D) with zero force.

The same chain is proved for the dissipation $\nu(-\Delta)^\alpha$ with $1\lt\alpha\lt 5/4$. There the hypothesis is a steady profile in a rotating frame, and the theorem from a cell system is for $\alpha=501/500$ only. The paper does not use these theorems.

## How the proof is organized

[`Outline.lean`](Outline.lean) states the chain in one place and names the theorem of each step. [`Solution.lean`](Solution.lean) proves the theorems under the names and with the statements that the statement files fix.

| Step | Main result |
|---|---|
| From a profile to an orbit | [`Breakdown.profileOrbit_holds`](Profile/Orbit.lean#L125) |
| A solution that follows the orbit | [`Breakdown.dichotomyHolds`](Spectral/RealDichotomy.lean#L75), [`Breakdown.transferHolds_of_dichotomy`](Transfer/Exports.lean#L180) |
| No global smooth solution on $\mathbb{R}^3$ | [`Breakdown.breakdownOnSpace_of_profile`](Uniqueness/Space.lean#L109) |
| No global smooth solution on the torus | [`Breakdown.Periodic.breakdownOnTorus_of_profile`](Torus/Main.lean#L192) |
| From a weak profile | [`Breakdown.breakdownOnSpace_of_weak`](Weak/Main.lean#L84), [`Breakdown.FarField.periodicLerayProfileExists_of_weak`](CertTorus/Main.lean#L78) |
| From a certificate to a weak profile | [`Breakdown.certificate_orbit_proved`](Cert/Main.lean#L111), [`Breakdown.extended_certificate_orbit_proved`](Cert/ExtendedMain.lean#L137) |
| From a cell system to a certificate | [`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition`](CellReduction/CellLayerBreakdownClosed.lean#L126) |
| The Clay alternatives with zero force | [`breakdownR3_of_breakdownOnSpace`](Clay.lean#L361), [`breakdownPeriodic_of_breakdownOnTorus`](Clay.lean#L387) |
| Fractional dissipation | [`Breakdown.fracBreakdownOnSpace`](Frac/SpaceExports.lean#L286), [`Breakdown.fracBreakdownOnTorus`](Frac/TorusBlowupExports.lean#L436) |

The package also proves the statement on $\mathbb{R}^3$ directly from a weak profile, and both statements from a cell system in one theorem. [`Relations.lean`](Relations.lean) proves these two and two more statements of the package again from the chain, so the kernel checks that the routes meet. No relation between the two forms of a certificate is proved, and neither are the converse arrows of the chain.

The [proof graph](https://lean-dojo.github.io/BlowupZoo/proofs/alpoge-buckmaster-navier-stokes/notes.html) follows the same proof as a tree, step by step, down to the Lean declarations.

## Understanding the constants

A certificate carries many numbers: the constants $c_1$, $c_0$ and $c_2$ of the a priori estimate (7.18), the constant $c_L$ of (7.21), the bound $M$ and the radius $\varepsilon$ of the set in which the fixed point is found, the bounds $\delta$ and $\delta_0$ of the residual (7.23), and more. The certificate is not released, so Lean knows none of them. But the conditions of a cell system fix a few constants, the weight $w_\ast=39/50$ and the numbers $3/50$, $1000$ and $400(1+2^{-18})$ of (B.21) and (B.22). How much do these force on the others?

[`Constants.lean`](Constants.lean) puts the numbers of a cell system into our [web of constants](../../Constants/README.md). It proves, for every cell system, the bounds that the paper states on p. 70, through derivations that hold for all values of the numbers they start from.

| Quantity | Proved for every cell system | The paper, p. 70 |
|---|---|---|
| $c_1$, of (7.18) | $c_1\ge 50/3$ | $c_1\ge 50/3$ |
| $c_0$, of (7.18) | $c_0\ge 81.6498$ | $c_0\gt 81.64$ |
| $c_2$, of (7.18) | $c_2\ge 129.099$ | $c_2\gt 129$ |
| $c_L$, of (7.21) | $c_L\ge 98.3164$ | $c_L\gt 98.3$ |
| $M$, from (7.25) | $M\le 0.0169423$ | $M\lt 0.01695$ |
| $\varepsilon$, from (7.27) | $\varepsilon\le 0.00748152$ | $\varepsilon\lt 0.0075$ |

The theorems state the rational bounds behind these decimals, and the five strict bounds of the paper hold with margins from 0.099 for $c_2$ down to $7.7\cdot 10^{-6}$ for $M$. The same derivations give $\delta\le 0.000448891$, $\delta_0\le 0.00748152$, the gap $\lvert\bar\ell-\ell(W^a)\rvert\le 0.0000579516$ and $c_r\le 0.0101713$. The floor $c_1\ge 50/3$ is proved exactly by `c1_floor`, since the outward rounding of `propagate_constants` would give only $c_1\ge 16.6666666$.

Like every theorem here, these bounds say nothing until a cell system is known. As long as none is exhibited, nothing excludes that there is none, and then the bounds hold vacuously. The web registers them `assuming` a cell system, so the record and the site say so next to every proved value. The numbers that the conditions do not fix, such as the period, the constants $c_3$, $b_\ast$ and $\omega$, and $c_1$ beyond its floor, are data of the certificate and have no value here.

## Navigating the formalization

| Folder or file | Contents |
|---|---|
| [`Defs.lean`](Defs.lean) | The definitions of the main statement file: the equations, the two conclusions, the two kinds of profile |
| [`Solution.lean`](Solution.lean) | The theorems of the statement files, and three consequences |
| [`Outline.lean`](Outline.lean), [`Relations.lean`](Relations.lean), [`Clay.lean`](Clay.lean) | The chain of the hypotheses, the routes of the package proved to meet, and the Clay form of the conclusions with zero force |
| [`Constants.lean`](Constants.lean) | The numbers of a cell system in the web of constants |
| [`Space/`](Space) | Lemmas that many folders use, stated here so that no other module proves them again: facts on $\mathbb{R}^3$ with the unit vectors, the operators and the weak gradients of `Defs.lean` (coordinates, calculus, integration). A module `…Lemmas` beside a module of definitions, such as `Cert/CoerciveStatementLemmas.lean` or `FracCell/StatementDefsLemmas/`, does the same for those definitions |
| [`Base/`](Base) | An abstract setting: a Hilbert space with a heat semigroup, a bilinear term and a dilation (`MildFramework`), and what it means to realize the Navier–Stokes equations in it (`Realization`) |
| [`Profile/`](Profile), [`FreqTr/`](FreqTr) | The realization on the Fourier side, in the space of divergence-free fields with square integrable gradient; a profile gives a periodic orbit |
| [`Spectral/`](Spectral), [`Transfer/`](Transfer) | The spectral dichotomy, taken from PDEAtlas, and the transfer theorem |
| [`Uniqueness/`](Uniqueness) | The smoothness of the mild solution, the uniqueness of smooth solutions, and the breakdown on $\mathbb{R}^3$ for every viscosity |
| [`Torus/`](Torus) | The construction in a space of periodic fields and the breakdown on the torus |
| [`Weak/`](Weak), [`CertTorus/`](CertTorus) | The statement on $\mathbb{R}^3$ from a weak profile, by the same route for the orbit of the weak profile; and the proof that a weak profile is smooth and decays, so that a profile exists, which gives the statement on the torus |
| [`Cert/`](Cert), [`Held/`](Held) | The fixed point argument around the approximate profile, with Brouwer's theorem from PDEAtlas, and the reduction of the coercive estimate to inequalities for weights attached to modes |
| [`CertCell/`](CertCell), [`CellReduction/`](CellReduction) | The conditions on a mesh of cells and the proof that they give an extended certificate |
| [`Frac/`](Frac), [`FracCert/`](FracCert), [`FracCell/`](FracCell) | The chain for fractional dissipation; the cell layer of the main chain uses lemmas of these folders |
| [`NOTICE`](NOTICE) | The notice of the authors' package, unchanged |
| [`PORTING.md`](PORTING.md) | What changed against the authors' package |

The modules are the authors' modules, and [`PORTING.md`](PORTING.md) lists what changed. In short:

- The modules are renamed from `Breakdown.<Folder>.<File>` to `NavierStokes.Unforced.<Folder>.<File>`. The declarations keep their names, in the namespace `Breakdown`.
- The files are files of Lean's module system (`module`, `public import`, `@[expose] public section`). Without it the proofs see the bodies of definitions that Mathlib v4.36.0 does not expose, and unification runs out of time.
- Proofs were repaired where Lean v4.36.0 and Mathlib v4.36.0 differ from Lean v4.33.1 and the authors' Mathlib. Some internal helper lemmas got a hypothesis of measurability that Mathlib v4.36.0 makes necessary. No statement of a statement file or of `Solution.lean` changed.
- Declarations that no headline theorem uses were deleted. A theorem that was proved several times with the same statement was reduced to one copy. Where no copy was visible to all its users, one copy was written into the lowest module that all of them import: an existing module, a module of `Space/`, or a module `…Lemmas` beside a module of definitions that a statement file fixes. Duplicates whose uses pass the arguments in another way (a binder is implicit in one and explicit in the other, or an argument is given by a name) were merged too, and so were duplicate definitions.
- Two theorems of general mathematics are taken from PDEAtlas, where the package had proofs of its own: the spectral dichotomy for a compact perturbation of a bounded operator ([`Spectral/RealDichotomy.lean`](Spectral/RealDichotomy.lean)) and Brouwer's fixed point theorem ([`Cert/FixedPointBox.lean`](Cert/FixedPointBox.lean) and [`Held/ConvexCompactFixedPoint.lean`](Held/ConvexCompactFixedPoint.lean)). The statements that the rest of the library uses are the same.
- Small general lemmas are taken from where they are already proved. Lemmas that Mathlib, PDEAtlas or the library `Core` of this repository state, or that are a case of another lemma, are deleted and their uses name the general theorem, or they are proved from it in one line. The lemmas whose statement names no object of the package were searched in Mathlib, PDEAtlas, SymLean, FloatLib and `Core`. Those that a lemma of Mathlib, PDEAtlas or `Core` proves are deleted and their uses name it; `TimeCircle` is Mathlib's `UnitAddCircle`. Most of the others (inequalities between real and between complex numbers, limits and derivatives, null sets and integrals, $L^p$ spaces), and nine definitions that name nothing of the package, moved to PDEAtlas, into modules of [`PDE/Analysis/`](https://github.com/lean-dojo/PDEAtlas/tree/main/PDE/Analysis) by subject, in the namespace `PDE.Analysis`, which the modules that use them open. A module that cites PDEAtlas or `Core` imports it for its proofs only, so no module above it sees the import. Some general theorems and some classes of duplicates stay in the library, several of them because a statement file fixes a name.
- Four proofs were rewritten: they rewrite the arguments of a function, or unfold it, before two sides are compared. No statement changed.
- `Outline.lean`, `Relations.lean`, `Clay.lean`, `Constants.lean`, this README and the module documentation were written for this repository.

To build this part of the library:

`lake build NavierStokesUnforced`

## Further reading

- [Proof in words, with the Lean side by side](https://lean-dojo.github.io/BlowupZoo/overlay/informal-alpoge-buckmaster-navier-stokes/viewer/index.html): the proof from a certificate, step by step
- [Comparison with the original theorem](https://lean-dojo.github.io/BlowupZoo/sheets/level-9.pdf)
- [Level 9 on BlowupZoo](https://lean-dojo.github.io/BlowupZoo/ladder/level-9.html)
- [The fifteen conditions of the certificate, one by one](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/unforced-navier-stokes.html): the conditions of a certificate in its three forms
- [Previous level: nonuniqueness for the Navier–Stokes equations](../Nonuniqueness/README.md)
