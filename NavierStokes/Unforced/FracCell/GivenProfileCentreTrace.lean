/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfileCentre

/-!
# The curl gradient matrix of the centre field has trace zero

## Motivation

Outside the cell region the model of the cell certificate uses the centre field itself, and
the estimate for the exterior needs that the gradient of its curl is trace free (the curl is
divergence free). This module proves that algebraic fact for the centre given by profile
data. It serves the analogue with fractional dissipation (question `unforced`), in the step
from the cell system to the cell certificate (a clause on the exterior).

## The idea

For a second derivative `H` (a bilinear map with values in vectors) the matrix
`curlGradMatrix H` has the entries `(j, l) ↦ Σ_{b,q} ε_{jbq} H(e_l, e_b)_q`, the derivative
in the direction `l` of the component `j` of the curl. Its trace is
`Σ_{i,b,q} ε_{ibq} H(e_i, e_b)_q`. If `H` is symmetric in its two arguments, this sum
vanishes, because `ε_{ibq}` is antisymmetric in `(i, b)`. The second derivative of the centre
field is symmetric by `Breakdown.CellCert.GivenFields.centreSecond_symm_of`.

## Main results

* **all** `Breakdown.CellCert.GivenFields.centreTraceFree_of`: for valid profile data `D` and
  `IsCentreInstance D c`, `Σ_i entry (c.centreCurlGrad y) i i = 0` for every `y`.

## Relations

The module uses `Breakdown.CellCert.GivenFields.centreSecond_symm_of` of
`NavierStokes.Unforced.FracCell.GivenProfileCentre`. `NavierStokes.Unforced.FracCell.FinalChain`
uses the theorem to close `Breakdown.CellCert.FinalCellSystem.CentreTraceFreeOfStatement`,
which gives the clause `curlGrad_traceFree` of
`Breakdown.CellCert.FinalCellSystem.IsGivenExterior`.

The module uses the shared lemma `Breakdown.CellCert.curlGrad_trace` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`.

## What stays open

Nothing: the two lemmas are algebra, and the theorem holds for all valid profile data.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

namespace GivenProfileCentreTraceInternal

end GivenProfileCentreTraceInternal

open GivenProfileCentreTraceInternal

theorem centreTraceFree_of {k N : ℕ} (D : ProfileData k) (c : FracCellData k N)
    (hD : IsProfileData D) (hc : IsCentreInstance D c) :
    ∀ y, ∑ i : Fin 3, entry (c.centreCurlGrad y) i i = 0 := by
  intro y
  exact curlGrad_trace (c.centreSecond y) (centreSecond_symm_of D c hD hc y)

end GivenFields

end CellCert

end Breakdown
