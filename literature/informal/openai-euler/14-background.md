# The analysis that the steps share

## What it is

The steps above rest on a body of analysis that is not specific to any one of them: function
spaces on $\mathbb{R}^3$ and on the cylinder $\mathbb{R}^3 \times \mathbb{T}$, the factorial calculus,
and estimates for transport, pressure and heat equations. In the Lean proof this is the folder
`Euler/Analysis/`, together with a few general lemmas in `Core/` and what the proof takes from the
libraries LeanPDE, SymLean and FloatLib. Mathlib, on which everything rests, is outside the closure
that this text measures. This section says what is there, by subject. It is an inventory and
not a proof: it argues nothing, and the lemmas are stated and proved in the Lean files that it
points to. It names only a few declarations, so its share of named coverage is small; the proofs
are standard analysis.

## Function spaces and the factorial calculus

- *Fields on $\mathbb{R}^3$* (`Lp/`, `Curl/`, and the Fourier norms and embeddings of `Sobolev/`):
  square integrable fields with their translations, cutoffs and multipliers, smooth fields with
  all derivatives in $L^2$, the embedding $H^3 \subset C^1$, and the curl, with the vorticity
  equation and the fact that a smooth field in the closed space of divergence-free fields has
  zero divergence at every point. The local theory of Section 12 and the comparison of Section 11
  use these, and so does the passage to the vorticity in Section 13.
- *The cylinder* (`Cylinder/`, the rest of `Sobolev/`, `Fields/`): $L^2$ and Sobolev spaces on
  $\mathbb{R}^3 \times \mathbb{T}$ with their product and transport estimates and with point evaluation,
  paths that are given at every Sobolev order at once, the angle average and the primitive
  $\partial_\theta^{-1}$ on functions of mean zero, the lifted derivatives
  $D_i = \kappa \partial_{y_i} + (m_0)_i \partial_\theta$ with their gradient space and its projection, and
  the restriction to the phase graph with the trace inequality that bounds it. Sections 5 to 8
  work here, and the construction of Section 10 uses the paths.
- *Gevrey classes* (`Gevrey/`, `Parameters/`): the majorant $R^{n+d} ((n+d)!)^2$ of Section 3, the
  product rule and the triangular induction that keep one growth constant, cutoffs and the periodic
  profile with factorial bounds, the weighted norms $\| \cdot \|_\rho$, and the composition estimate
  behind the particle-map bound of Section 8.
- *Paths in time* (`Time/`, `Smooth/`, `Bounded/`, `Continuous/`, `Calculus/`): continuous and
  differentiable paths with values in these spaces, time traces, and smooth dependence on
  parameters. They carry the coefficients $F, M, H$ of a parent and the solutions of the two
  inverses.

## Equations

- *Coercive problems* (`Hilbert/`): the inverse of a coercive bilinear form, from the
  Lax–Milgram theorem of Mathlib, with its dependence on parameters. Sections 4 and 5 use it.
- *Linear equations in time* (`Linear/`): the fundamental solution of a linear equation with
  continuous coefficients and the Duhamel formula for the forced problem, with weighted bounds.
  The forward solve of Section 5 and the amplitude equation of the packets use them.
- *Transport, pressure and energy* (`Transport/`, `Pressure/`, `Energy/`): the cancellations of
  Section 7 for a divergence-free transport field, the pressure projection for a variable metric,
  and the weighted energies $X_m$.
- *Heat and Volterra estimates* (`Heat/`, `Mollification/`, `Volterra/`): the heat semigroup on the
  cylinder, mollifiers, and the Grönwall inequality with a singular kernel that the Lean route of
  Section 7 uses in place of maximal regularity.
- *Physical space* (`Physical/`, `Cutoffs/`): the passage between the cylinder and physical space,
  spatial cutoffs, and the optimization of the logarithmic bound of Section 12.

## The libraries

- *LeanPDE.* Ordinary differential equations in Banach spaces, with existence for a Lipschitz right
  side; the files of the amplitude equation of Sections 3 and 9, of the regularized Euler flows of
  Section 12 and of the paths in time use them. Also the Sturm comparison theorems of Section 9,
  and integration and calculus lemmas for partial derivatives, which the mean inverse and the
  local theory use.
- *SymLean.* The tactics `cas` and `cega` close routine identities, derivatives and interval bounds.
  Part of their work is proof by reflection: the kernel runs a verified procedure of SymLean, and
  the correctness theorem of the procedure gives the goal. Those procedures and theorems are
  therefore part of the closure, which is why a computer algebra library appears in the dependency
  closure of a theorem about fluids. Other goals are closed by tactics of Mathlib and of Lean,
  with ordinary proofs.
- *FloatLib.* Certified enclosures of elementary functions, behind the one numerical constant of
  Section 9.
- *Core.* Lemmas shared with the Navier–Stokes proof of this repository, and the file of certified
  constants.

**Lean.** [`Euler.CoerciveProjection.coerciveInverse`](../../../Euler/Analysis/Hilbert/Coercive/Projection.lean#L79),
the inverse of a coercive form;
[`Euler.VolterraConvolution.mild_norm_le`](../../../Euler/Analysis/Volterra/Bound.lean#L141),
the Grönwall inequality with a singular kernel;
[`PDE.Analysis.ODE.Sturm.Solves.tanh_le`](https://github.com/Robertboy18/PDEAtlas/blob/main/PDE/Analysis/ODE/SturmComparison.lean#L223),
[`PDE.Analysis.ODE.Sturm.Solves.le_coth`](https://github.com/Robertboy18/PDEAtlas/blob/main/PDE/Analysis/ODE/SturmComparison.lean#L239)
and
[`PDE.Analysis.ODE.Sturm.Solves.relative_energy_le`](https://github.com/Robertboy18/PDEAtlas/blob/main/PDE/Analysis/ODE/SturmComparison.lean#L342),
the Sturm comparison theorems.

**Code.** [`Euler/Analysis/`](../../../Euler/Analysis), [`Core/`](../../../Core),
[`PDE/`](https://github.com/Robertboy18/PDEAtlas/tree/main/PDE) of LeanPDE,
[`CAS/`](https://github.com/Robertboy18/SymLean/tree/main/CAS) of SymLean,
[`FloatLib/`](https://github.com/lean-dojo/FloatLib/tree/main/FloatLib) of FloatLib.
