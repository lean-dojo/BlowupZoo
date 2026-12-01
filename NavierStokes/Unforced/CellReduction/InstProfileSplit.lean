/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.InstanceStatements

/-!
# The profile is the centre field plus the parameter times the tangent fields

For a valid profile entry the profile splits as `W(q) = c(q) + ∑ qᵢ tᵢ(q)`, with a centre field `c`
and tangent fields `tᵢ` that still depend on `q`.
`Breakdown.CellReduction.Instantiation.profileSplit_holds` records this: for cell layer data `D` and
a valid profile entry `R`, `D.cert.profile q σ y = profileCentreAt R q σ y + ∑ qᵢ • profileTangentAt
R q i σ y`. The identity holds by unfolding the definitions.
`NavierStokes.Unforced.CellReduction.InstAdjointStructure` uses it for the adjoint structure.

## Motivation

The proof of the adjoint structure behind the clause `adjoint_defect` uses the profile in
the form `W(q) = c(q) + ∑ qᵢ tᵢ(q)`, with a centre field and tangent fields that still depend
on `q` through the radial phase. Is the profile of a valid profile entry of this form? This module
records that it is. It serves the instantiation of the extended certificate by shape data, a
step of the cell layer (question `unforced`).

## The idea

A valid profile entry says that the profile of the certificate is the affine field of the
entry. The affine field is by definition the shape field of the centre data plus `∑ qᵢ` times
the shape fields of the tangent data, all with the parameters moved by `q`. These are the
fields `profileCentreAt` and `profileTangentAt`, so the identity holds by unfolding.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.profileSplit_holds`: the proposition
  `ProfileSplitHolds`: for cell layer data `D` and a valid profile entry `R`, for all `q`, `σ`
  and `y`, `D.cert.profile q σ y = profileCentreAt R q σ y + ∑ qᵢ • profileTangentAt R q i σ y`.

The module has this one declaration.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`, which states
`Breakdown.CellReduction.Instantiation.ProfileSplitHolds`. The two fields
`Breakdown.CellReduction.Instantiation.profileCentreAt` and
`Breakdown.CellReduction.Instantiation.profileTangentAt` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The result is used in
`NavierStokes.Unforced.CellReduction.InstAdjointStructure`.

## What stays open

Nothing: the identity follows from the definitions. That the profile of the certificate is
given by a profile entry is a condition of the cell system.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape

/-- For cell layer data `D` with a valid profile entry `R`, `D.cert.profile q σ y = profileCentreAt
R q σ y + ∑ i, q i • profileTangentAt R q i σ y`. This holds for all `q`, `σ` and `y`, where valid
means `IsProfileShapeEntry D R`. It is the proposition `ProfileSplitHolds`, proved with no
hypothesis. -/
theorem profileSplit_holds : ProfileSplitHolds := by
  intro k C nE nM D R hR q σ y
  rw [hR.profile_eq q]
  rfl

end Instantiation

end CellReduction

end Breakdown
