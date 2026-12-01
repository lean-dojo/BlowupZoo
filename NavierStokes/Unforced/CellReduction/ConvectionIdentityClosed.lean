/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ConvectionIdentity
public import NavierStokes.Unforced.CellReduction.ProfileFieldApprox

/-!
# The convection identity for profile fields, without hypotheses

For a profile field `(w, G, H)` and a `C¹` divergence-free `W` with bounded value and gradient,
`∫ ⟨G W, -trace H⟩ = ∫ Σᵢ ⟨∇W Gᵀeᵢ, Gᵀeᵢ⟩`. `Breakdown.CertReduction.convectionIdentity_holds`
proves this, the proposition `ConvectionIdentityHolds`, without the approximation hypothesis under
which it was first proved. `NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it
to `Breakdown.CertReduction.frozenFormBridgeHolds_of_convection`, for the clause `frozen_form`.

## Motivation

The convection identity was proved under the hypothesis that profile fields are limits of
smooth compactly supported fields. This module inserts the approximation theorem and so closes
the identity. It serves the cell chain, in the clause `frozen_form` of the step from a cell
system to an extended certificate (question `unforced`).

## The idea

The approximation theorem gives, for every profile field `(w, G, H)`, smooth compactly
supported fields `u_n` with `∇u_n → G` and `Δu_n → trace H` in `L²`. This is the hypothesis of
the conditional identity, so the identity `∫ ⟨G W, -trace H⟩ = ∫ Σᵢ ⟨∇W Gᵀeᵢ, Gᵀeᵢ⟩` holds
for every `C¹` divergence-free `W` with bounded value and gradient.

## Main results

* **general lemma** `Breakdown.CertReduction.convectionIdentity_holds`: `ConvectionIdentityHolds`.
  For every `C¹` divergence-free `W` with `|W| ≤ C` and `|∇W| ≤ C` and every profile field
  `(w, G, H)`, `∫ ⟨G W, -trace H⟩ = ∫ Σᵢ ⟨∇W Gᵀeᵢ, Gᵀeᵢ⟩`.

This is the only declaration of the module.

## Relations

The proof applies `Breakdown.CertReduction.convectionIdentityHolds_of_approx` to
`Breakdown.CertReduction.profileFieldApprox` of
`NavierStokes.Unforced.CellReduction.ProfileFieldApprox`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.CertReduction.frozenFormBridgeHolds_of_convection`, and
`NavierStokes.Unforced.CertTorus.CertificateCorollary` uses it too.

## What stays open

Nothing: the identity is proved for all fields that satisfy its hypotheses.
-/

@[expose] public section

namespace Breakdown

namespace CertReduction

/-- Profile fields satisfy the convection identity `∫ ⟨G W, -trace H⟩ = ∫ Σᵢ ⟨∇W Gᵀeᵢ, Gᵀeᵢ⟩`
(`ConvectionIdentityHolds`). Here `(w, G, H)` is a profile field and `W` is `C¹` and divergence free
with `‖W‖ ≤ C` and `‖∇W‖ ≤ C`. The proof is `convectionIdentityHolds_of_approx` applied to the
approximation theorem `profileFieldApprox`. -/
theorem convectionIdentity_holds : ConvectionIdentityHolds :=
  convectionIdentityHolds_of_approx (fun _ _ _ _ h => profileFieldApprox h)

end CertReduction

end Breakdown
