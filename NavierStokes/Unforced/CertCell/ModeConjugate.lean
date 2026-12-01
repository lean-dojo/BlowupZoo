/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements

/-!
# The mode of index `-ξ` of a real field is the conjugate of the mode of index `ξ`

The modes of a real field in time and in the angle are complex, and the modes of opposite index
carry the same information. The main result is `Breakdown.CertCell.Bridge.modeConjugate`: for all
fields `v`, `G`, `H`, every `ξ`, every time `σ` and every point `y`, the modes `modeVel (-ξ) v σ y`,
`modeGrad (-ξ) G σ y` and `modeSecondDeriv (-ξ) H σ y` are the conjugates of the modes of index `ξ`.
`NavierStokes.Unforced.CertCell.CreditLeavesBound` and
`NavierStokes.Unforced.CertCell.GaugePlanePairBase` use it.

## Motivation

The modes of a real field in time and in the angle are complex, and the modes of opposite
index carry the same information. The cell layer uses this to pair the label `ξ` with `-ξ`.
This module proves the conjugation rule. It serves the passage from space-time integrals to
forms on the half plane in the cell layer (question `unforced`).

## The idea

A mode is `(1/2π) ∫₀¹ ∫₀^{2π} e^{-i(2π ξ₁ τ + ξ₂ φ)} f(τ, φ) dφ dτ` with a real function `f`.
Complex conjugation commutes with the integral, fixes `f` and replaces the exponential by the
one with index `-ξ`. The velocity, the gradient and the second derivative are treated by the
same lemma, since their modes are averages of real frame components.

## Main results

* **all** `Breakdown.CertCell.Bridge.modeConjugate`: the proposition `ModeConjugateHolds`: for
  all fields `v`, `G`, `H`, every `ξ`, every time `σ` and every point `y`, the modes
  `modeVel (-ξ) v σ y`, `modeGrad (-ξ) G σ y` and `modeSecondDeriv (-ξ) H σ y` are the
  conjugates of the modes of index `ξ`.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.BridgeStatements`; the modes are
those of `NavierStokes.Unforced.Cert.CoerciveStatement`. The results are used in
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandCoupling`,
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowCoupling`,
`NavierStokes.Unforced.CertCell.CreditLeavesBound` and
`NavierStokes.Unforced.CertCell.GaugePlanePairBase`.

The module uses the shared lemma `Breakdown.modeAverage_neg` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

Nothing: the rule holds for all fields, with no hypothesis of measurability or integrability.
-/

@[expose] public section

open scoped ComplexConjugate

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

/-- The proposition `ModeConjugateHolds`. For all fields `v`, `G`, `H`, every `ξ`, every time `σ`
and every point `y`, the modes `modeVel (-ξ) v σ y`, `modeGrad (-ξ) G σ y` and
`modeSecondDeriv (-ξ) H σ y` are the conjugates of the modes of index `ξ`. -/
theorem modeConjugate : ModeConjugateHolds := by
  intro v G H ξ σ y
  refine ⟨?_, ?_, ?_⟩
  · funext i
    exact modeAverage_neg ξ _ i
  · funext ij
    exact modeAverage_neg ξ _ ij
  · funext ijl
    exact modeAverage_neg ξ _ ijl

end Bridge

end CertCell

end Breakdown
