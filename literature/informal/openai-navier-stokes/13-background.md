# The analysis that the steps share

## What it is

The steps above rest on analysis that is not specific to any one of them: extensions of smooth
functions from matching derivatives, sums with shrinking cutoffs, primitives of flat functions,
dependence of solutions of ordinary differential equations on parameters, Fourier series on the
torus, and the finite-dimensional algebra of moments. In the Lean proof this is the folder
`NavierStokes/Analysis/`, with a few general lemmas in `Core/` and what the proof takes from the
libraries LeanPDE, SymLean and FloatLib. Mathlib, on which everything rests, is outside the
closure that this text measures. This section says what is there, by subject. It is an inventory
and not a proof: it argues nothing, and the lemmas are stated and proved in the Lean files that it
points to. It names only a few declarations, so its share of named coverage is small; the proofs
are standard analysis.

## Extensions and sums

- *Borel sums* (`Extensions/`). A formal series whose terms have known bounds is summed after
  multiplying the $j$-th term by a cutoff $\chi(a_j q)$. One lemma produces the scales $a_j$: they
  increase at least geometrically, tend to infinity, and make the bounds
  $C_{j, m} \, q^{g_j / 2} (1 + |\log q|)^{P_{j, m}}$ of the $j$-th term, $j \ge 1$, for the derivatives of
  order $m \le j + 2$, at most $2^{-j}$ where its cutoff does not vanish. Sections 4 and 8 use it. The
  same folder has the Taylor series with cutoffs that continues the force past time one in
  Section 9.
- *Gluing* (`Extensions/`, `Generic/`). A function that is smooth on a closed half-space of
  spacetime, in the one-sided sense, extends to a smooth function on all of spacetime. This is
  how the force, defined as a residual for $t < 1$ with limits at $t = 1$, becomes a smooth
  function.
- *Flat edges* (`Flat/`). The factor $e^{-c / x^2}$, which vanishes to infinite order at $x = 0$ and of
  which the weight $\zeta$ of Section 3 is built, with its primitives and the bounds on their
  derivatives; and the amplitudes $\sqrt{y_\sigma}$ of Section 6 across such an edge.
- *Radial functions* (`Parametric/Extension/`, `Calculus/`). A smooth even function of the radius
  is a smooth function of its square, jointly with parameters. This is what makes axisymmetric
  fields given by profiles in $X = r^2 / (2q)$ smooth across the axis.

## Equations with parameters

- *Linear differential equations* (`Calculus/ODE/`, `Parametric/`, `Smooth/Families/`). Solutions
  on a finite interval depend smoothly on parameters, with weighted bounds on every parameter
  derivative. The pulse equation of Section 6 is such an equation, and its parameters are the
  slow variables; these bounds are what puts the pulses in the classes of Section 5.
- *Volterra equations* (`Volterra/`, `Calculus/ODE/`, `Calculus/Holomorphic/`). The equations for
  the higher orders of the base flow near the axis are singular at the axis and are solved as
  Volterra integral equations, with coefficients analytic in $\eta$ on a disk (Section 4). The axis
  profile of Section 3 is a fixed point in a space of analytic coefficients and uses the
  holomorphic calculus only.
- *The torus* (`Smooth/`, `Parametric/TorusInverse.lean`). Fourier coefficients of smooth periodic
  functions, and the operators defined by a Fourier multiplier of polynomial growth, with bounds
  that lose a fixed number of derivatives. The inverses of $v_r \cdot \partial_Y$ and $v_t \cdot \partial_Y$ of
  Sections 5 and 7 are of this kind.
- *Moments* (`Moments/`, `Smooth/Moments/`). The matrix of moments of bumps with ordered supports
  against distinct powers is invertible, and a quadratic perturbation of an invertible linear
  system has a unique small solution. The moment corrections of Sections 3, 4 and 7 rest on the
  first fact. The second is used in Section 3, for the angular correction of the outer profile.
- *Periodic fields* (`Periodic/`). Integration by parts over a period, a bound of the supremum by
  derivatives up to order three, and the uniqueness of Section 11.

## The libraries

- *LeanPDE.* Calculus of partial derivatives and of the Laplacian, also in cylindrical
  coordinates; integration by parts for compactly supported functions, which the energy
  identities of Sections 9 and 10 use; smooth dependence of integrals on parameters; Gronwall
  inequalities, behind the energy bound of Section 9 and the uniqueness of Sections 10 and 11; a
  bound for linear evolutions by an envelope, behind the pulse estimates; the
  contraction of an iterated Volterra operator, behind existence for the pulse equation; the
  density of compactly supported functions among Schwartz functions and the bound on the Hessian
  of the heat kernel, both used in Section 10.
- *SymLean.* The tactics `cas` and `cega` close routine identities, derivatives, integrals and
  interval bounds. Part of their work is proof by reflection: the kernel runs a verified
  procedure of SymLean, and the correctness theorem of the procedure gives the goal. Those
  procedures and theorems are therefore part of the closure. Other goals are closed by tactics
  of Mathlib and of Lean, with ordinary proofs.
- *FloatLib.* Certified enclosures of elementary functions. They prove the one numerical
  enclosure of Section 5, to twelve digits: the exponent
  $\rho_g = \log ( 4 - \sqrt2 ) / \log ( 4 + \sqrt2 )$ lies between $0.562471372415$ and $0.562471372417$.
  The proof uses it only through $\rho_g > \kappa_s$.
- *Core.* Lemmas shared with the Euler proof of this repository, and the file of certified
  constants: besides $\rho_g$, three bounds for integrals of the axial pulse of the outer profile
  of Section 3 and one for $e^{1/5}$, which `cega` proves.

**Lean.** [`NavierStokes.DiagonalScale.exists_diagonal_scales`](../../../NavierStokes/Analysis/Extensions/DiagonalScale.lean#L177),
the scales of a sum with cutoffs;
[`NavierStokes.GenericEndpointExtension.Gluing.smoothExtension_contDiff`](../../../NavierStokes/Analysis/Generic/EndpointExtension.lean#L410),
the smooth extension from a closed half-space;
[`NavierStokes.PowerMomentMatrix.bumpMomentMatrix_det_ne_zero`](../../../NavierStokes/Analysis/Moments/PowerMomentMatrix.lean#L229),
the moment matrix of ordered bumps against distinct powers is invertible (Lemma A.1);
[`NavierStokes.MomentRepair.exists_unique_small_correction`](../../../NavierStokes/Analysis/Moments/Repair.lean#L80),
the small solution of a quadratic moment system (Lemma A.2);
[`NavierStokes.WeightedODEJets.norm_iteratedFDeriv_odeFamily_le_polynomial`](../../../NavierStokes/Analysis/Calculus/ODE/WeightedJets.lean#L668),
parameter derivatives of solutions of linear differential equations;
[`NavierStokes.SmoothFamilyTorusInverse.applyMultiplier_finiteJets`](../../../NavierStokes/Analysis/Smooth/Families/FamilyTorusInverse.lean#L817),
Fourier multipliers on the torus lose a fixed number of derivatives;
[`Core.CertifiedBounds.chart_log_ratio_mem_Ioo`](../../../Core/Numerics/CertifiedBounds.lean#L41),
the enclosure of $\rho_g$;
[`PDE.Analysis.ODE.exists_contractingWith_iterate_volterra`](https://github.com/Robertboy18/PDEAtlas/blob/main/PDE/Analysis/ODE/Volterra.lean#L127),
an iterate of a Volterra operator is a contraction;
[`PDE.Analysis.Evolution.norm_le_envelope_mul_integral`](https://github.com/Robertboy18/PDEAtlas/blob/main/PDE/Analysis/Evolution/Hilbert/Propagator/Envelope.lean#L71),
the envelope bound for a linear evolution;
[`SchwartzMap.dense_hasCompactSupport`](https://github.com/Robertboy18/PDEAtlas/blob/main/PDE/Analysis/Distribution/Schwartz/Density.lean#L213),
compactly supported functions are dense among Schwartz functions.

**Code.** [`NavierStokes/Analysis/`](../../../NavierStokes/Analysis), [`Core/`](../../../Core),
[`PDE/`](https://github.com/Robertboy18/PDEAtlas/tree/main/PDE) of LeanPDE,
[`CAS/`](https://github.com/Robertboy18/SymLean/tree/main/CAS) of SymLean,
[`FloatLib/`](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib) of FloatLib.

**Paper.** The moment lemmas are [Lemma A.1, p. 126](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=126)
and [Lemma A.2, p. 127](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=127).
