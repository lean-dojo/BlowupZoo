/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotThetaSmooth
public import NavierStokes.Unforced.CellReduction.PotPhiDecay

/-!
# The potential `φ` of a potential series is regular and decays at rate one

The vector potential `φ` of a valid potential series is built from scalars that vanish to order two
at the origin and to order one at infinity. `Breakdown.PotentialShape.phiPotentialRegular_of`
derives from three statements on scalars that `φ` is `C¹` in `(σ, y)` with a weak second derivative,
`|φ| ≤ C/(1 + |y|)`, `|∇φ| ≤ C/(1 + |y|)²`, and `|Δφ| ≤ C/(1 + |y|)³` almost everywhere. The three
statements are `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder 1`,
which `NavierStokes.Unforced.CellReduction.PotentialPartsClosed` supplies.

## Motivation

The remainder of an adjoint defect contains `w₀ Δφ` for a vector potential `φ` given by a
potential series. The bridge asks that `φ` be jointly `C¹`, have a weak second derivative,
and decay. This module derives that from three statements on potential scalars. It serves
the potentials of the adjoint defect in the cell layer, for the clause `adjoint_defect` of
the extended certificate (question `unforced`).

## The idea

In a valid potential series the scalars of `φ` vanish to order two at the origin and to
order one at infinity. Joint smoothness and the weak second derivative come from the
smoothness of the scalars away from the origin and near it. The decay comes from the decay
of order one of the scalars. The theorem collects the three results.

## Main results

* **all** `Breakdown.PotentialShape.phiPotentialRegular_of`: from
  `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder 1`, the
  proposition `PhiPotentialRegular`: for valid shape parameters and a valid potential series
  there is `C` such that `φ` is `C¹` in `(σ, y)`, its classical second derivative is the weak
  one, `|φ| ≤ C/(1 + |y|)`, `|∇φ| ≤ C/(1 + |y|)²`, and `|Δφ| ≤ C/(1 + |y|)³` almost
  everywhere.

The module has this one declaration.

## Relations

The module uses `Breakdown.PotentialShape.vectorPotential_contDiff_of` and
`Breakdown.PotentialShape.vectorPotential_weakSecond_of` of
`NavierStokes.Unforced.CellReduction.PotThetaSmooth`, and
`Breakdown.PotentialShape.potentialDecay_of_scalarParts` of
`NavierStokes.Unforced.CellReduction.PotPhiDecay`.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` supplies the three hypotheses and
puts the result into the field `phi` of `Breakdown.PotentialShape.PotentialPieces`.

## What stays open

Nothing here: the theorem only assembles. Its three hypotheses are proved in
`NavierStokes.Unforced.CellReduction.PotScalarOff`,
`NavierStokes.Unforced.CellReduction.PotScalarOrigin` and
`NavierStokes.Unforced.CellReduction.PotScalarDecay`.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace PotentialShape

open CertCell CertCell.GivenShape AdjointDefect

/-- The scalar statements `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and
`ScalarDecayOrder 1` imply `PhiPotentialRegular`. This says that for valid shape parameters `P` and
a valid potential series `F` there is `C` such that `φ = vectorPotential P F PotKeyData.phi` is `C¹`
in `(σ, y)` and its classical second derivative is the weak one. Moreover `|φ| ≤ C/(1 + |y|)` and
`|∇φ| ≤ C/(1 + |y|)²` everywhere, and `|Δφ| ≤ C/(1 + |y|)³` almost everywhere. -/
theorem phiPotentialRegular_of (hoff : ScalarSmoothAwayFromOrigin) (hnear : ScalarSmoothNearOrigin)
    (hdec : ScalarDecayOrder 1) : PhiPotentialRegular := by
  intro P F hP hF
  have hpick := isPotentialPick_phi hF
  obtain ⟨C, hb, hs⟩ := potentialDecay_of_scalarParts hoff hnear hdec hP hpick
  refine ⟨C, vectorPotential_contDiff_of hoff hnear hP hpick,
    fun σ j => vectorPotential_weakSecond_of hoff hnear hP hpick σ j, fun σ y => ?_, fun σ => ?_⟩
  · simpa only [pow_one, Nat.reduceAdd] using hb σ y
  · simpa only [Nat.reduceAdd] using hs σ

end PotentialShape

end Breakdown
