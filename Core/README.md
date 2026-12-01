# Core: general lemmas used by the proofs of levels 4, 6, 7 and 9

The blowup proofs for the Euler and Navier–Stokes equations share some mathematics that has nothing to do with fluids, and this folder collects some of it: calculus on intervals, bounds for iterated derivatives, the curl on $\mathbb{R}^3$, differentiation under the integral, one inequality for quotients, the reflection in a line, and six certified numerical constants. It is not a level of the ladder, and it proves no theorem about a fluid equation.

The modules (a module is one Lean file) are small, and their lemmas are general. Two of them settle a point that two proofs used to settle separately. The torus Euler proof and the forced Navier–Stokes proof each proved for themselves that dividing by a number that is at least one doesn't increase the absolute value. The Euler proofs on $\mathbb{R}^3$ and on the torus each proved that the reflection in a line keeps the norm. We state each of these once.

From this folder, the Navier–Stokes library without a force imports only

- [`Calculus/IteratedDeriv.lean`](Calculus/IteratedDeriv.lean), for the lemma that a finite order of differentiability is at most $\infty$ (`Core.natCast_le_infty`),
- [`Geometry/EuclideanNotation.lean`](Geometry/EuclideanNotation.lean), and
- [`Integration/ParameterIntegral.lean`](Integration/ParameterIntegral.lean), for the lemma that a slice of a function that is continuous on a product is continuous (`Core.ParameterIntegral.continuous_slice`).

## Where the lemmas come from

Every module of the folder except `Geometry/LineReflection.lean`, `Integration/EndpointFlux.lean` and `Algebra/AbsDiv.lean` comes from the folder `Core/` of OpenAI's [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler), the repository of the proofs in [`Euler/`](../Euler/README.md) and [`NavierStokes/`](../NavierStokes/README.md). Each of them carries a notice that it was modified from that repository. Of these modules, `Calculus/Spatial.lean`, `Calculus/SpatialCurl.lean`, `Integration/ParameterIntegral.lean` and `Topology/ContinuousMap.lean` use PDEAtlas, and `Numerics/CertifiedBounds.lean` uses SymLean and FloatLib. The others import only Mathlib.

[`Geometry/LineReflection.lean`](Geometry/LineReflection.lean) carries the same notice, but its lemma and the proof were in [`Euler/Packets/`](../Euler/Packets) of that repository. Here the proofs on $\mathbb{R}^3$ and on the torus both import the module.

The other two modules carry no such notice. [`Integration/EndpointFlux.lean`](Integration/EndpointFlux.lean) uses PDEAtlas and is imported by the De Gregorio proof only. [`Algebra/AbsDiv.lean`](Algebra/AbsDiv.lean) imports only Mathlib and holds one lemma, `Core.abs_div_le_abs_of_one_le`, the one on quotients that the Navier–Stokes proof and the torus Euler proof both use.

## What each file holds

| File | Contents | Imported directly by |
|---|---|---|
| [`Algebra/AbsDiv.lean`](Algebra/AbsDiv.lean) | Dividing by a number that is at least one does not increase the absolute value, in every linearly ordered field | Euler (the torus proof), NavierStokes |
| [`Algebra/QuadraticRoots.lean`](Algebra/QuadraticRoots.lean) | On which side of the positive root of a quadratic a trial value lies; a bound for the derivative of a root that depends on a parameter | NavierStokes |
| [`Calculus/IntervalPath.lean`](Calculus/IntervalPath.lean) | Integration of continuous paths on a closed interval as a bounded operator; integral equations and derivatives | Euler, NavierStokes |
| [`Calculus/IteratedDeriv.lean`](Calculus/IteratedDeriv.lean) | Bounds for iterated derivatives of products at a point | NavierStokes, EulerBlowup |
| [`Calculus/Spatial.lean`](Calculus/Spatial.lean) | Joint regularity of the spatial partial derivatives of a field $f(t,x)$ | Euler, NavierStokes, Core |
| [`Calculus/SpatialCurl.lean`](Calculus/SpatialCurl.lean) | The curl on $\mathbb{R}^3$: its regularity, its support, and $\mathrm{div}\thinspace\mathrm{curl}\thinspace A=0$ for $A$ of class $C^2$ | Euler, NavierStokes |
| [`Geometry/EuclideanNotation.lean`](Geometry/EuclideanNotation.lean) | The notation $\mathbb{R}^n$ and the coordinate plane of the Navier–Stokes charts | Euler, NavierStokes |
| [`Geometry/LineReflection.lean`](Geometry/LineReflection.lean) | The reflection in a line of a real inner product space keeps the norm | Euler (the proof on $\mathbb{R}^3$ and the torus proof) |
| [`Geometry/PositiveInterval.lean`](Geometry/PositiveInterval.lean) | Closed intervals $[a,b]$ with $0\lt a\lt b$, their halves and the projection onto them | NavierStokes |
| [`Integration/EndpointFlux.lean`](Integration/EndpointFlux.lean) | For a continuous function with a weak derivative in $L^2$, the squared increment divided by the distance to an endpoint tends to zero | DeGregorio |
| [`Integration/ParameterIntegral.lean`](Integration/ParameterIntegral.lean) | Differentiation under the integral sign, for integrands that are smooth jointly in the parameter and the integration variable | NavierStokes (also the library without a force, for the continuity of a slice) |
| [`Numerics/CertifiedBounds.lean`](Numerics/CertifiedBounds.lean) | Six numerical constants of the Euler and Navier–Stokes proofs | Euler, NavierStokes |
| [`Topology/ContinuousMap.lean`](Topology/ContinuousMap.lean) | Bounds in the supremum norm for bilinear operations on continuous functions on a compact space | Euler, NavierStokes |

The last column lists the folders with a module that imports the file directly. The folders `Euler/Original/` and `NavierStokes/Original/` are counted with `Euler` and `NavierStokes`, the torus proof is in `Euler/Torus/`, and the library without a force is in `NavierStokes/Unforced/`.

## Certified computation

[`Numerics/CertifiedBounds.lean`](Numerics/CertifiedBounds.lean) proves six bounds for explicit numbers, one of them two-sided.

| Bound | Where it is used | Lean theorem |
|---|---|---|
| $0.6257391613\lt(256/257)\tanh(\sqrt2)/\sqrt2$ | the reduction integral of the Euler proof | [`euler_reduction_integral_lower`](Numerics/CertifiedBounds.lean#L35) |
| $0.562471372415\lt\log(4-\sqrt2)/\log(4+\sqrt2)\lt0.562471372417$ | the charts of the Navier–Stokes proof | [`chart_log_ratio_mem_Ioo`](Numerics/CertifiedBounds.lean#L41) |
| $0.2499999999987\lt(1-e^{-26})/4$ | the pulse of the Navier–Stokes proof | [`pulse_energy_debt_lower`](Numerics/CertifiedBounds.lean#L47) |
| $0.24504923279\lt(5101/20000)e^{-1/25}-(1102901/20000)e^{-20}$ | the pulse of the Navier–Stokes proof | [`pulse_integral_lower`](Numerics/CertifiedBounds.lean#L52) |
| $1/4-(103/20000)e^{-1/25}\lt0.24505193439$ | the pulse of the Navier–Stokes proof | [`pulse_integral_upper`](Numerics/CertifiedBounds.lean#L58) |
| $e^{1/5}\lt1.22140275817$ | the exterior constant of the Navier–Stokes proof | [`exterior_exp_upper`](Numerics/CertifiedBounds.lean#L62) |

In the first row, $(256/257)\tanh(\sqrt2)/\sqrt2$ is the integral of $(256/257)/\cosh(\sqrt{2}\thinspace t)^2$ over $0\le t\le1$. The first two bounds are proved by the `interval` tactic of [FloatLib](https://github.com/lean-dojo/FloatLib) (a tactic is a command that builds a proof), and the enclosure of the logarithm ratio holds to twelve digits. The other four are proved by the `cega` tactic of [SymLean](https://github.com/lean-dojo/SymLean). Lean's kernel, the small program that checks every proof, verifies each of them in exact arithmetic.

To build this part of the library:

`lake build Core`

## Further reading

- The proofs that use these lemmas: [unforced Euler](../Euler/README.md), [unforced Euler on the torus](../Euler/Torus/README.md), [forced Navier–Stokes](../NavierStokes/README.md), [Navier–Stokes without a force](../NavierStokes/Unforced/README.md), [forced Euler](../EulerBlowup/README.md) and [the De Gregorio model](../DeGregorio/README.md)
- [NOTICE](../NOTICE), which records where each part of the repository comes from. It lists `Core/` under OpenAI's NavierStokesAndEuler, and `Algebra/AbsDiv.lean` among the files that were written for this repository.
