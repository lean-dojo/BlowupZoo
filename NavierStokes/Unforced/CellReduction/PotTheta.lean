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
# The potential `θ` of a potential series is regular and decays at rate two

In a valid potential series the scalars of the vector potential `θ` vanish to order two at the
origin and at infinity. `Breakdown.PotentialShape.thetaPotentialRegular_of` derives from three
statements on scalars that `θ` is `C¹` in `(σ, y)` with a weak second derivative,
`|θ| ≤ C/(1 + |y|)²`, `|∇θ| ≤ C/(1 + |y|)³`, and `|Δθ| ≤ C/(1 + |y|)⁴` almost everywhere. The
statements are `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder 2`, and
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` supplies them.

## Motivation

The remainder of an adjoint defect contains `Δθ` for a vector potential `θ` given by a
potential series. The bridge asks that `θ` be jointly `C¹`, have a weak second derivative,
and decay one order faster than the potential `φ`. This module derives that from three
statements on potential scalars. It serves the potentials of the adjoint defect in the cell
layer, for the clause `adjoint_defect` of the extended certificate (question `unforced`).

## The idea

In a valid potential series the scalars of `θ` vanish to order two at the origin and at
infinity. Joint smoothness and the weak second derivative come from the smoothness of the
scalars away from the origin and near it. The decay comes from the decay of order two of
the scalars, once the gradients of the components are known to be differentiable almost
everywhere. The theorem collects these results.

## Main results

* **all** `Breakdown.PotentialShape.thetaPotentialRegular_of`: from
  `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder 2`, the
  proposition `ThetaPotentialRegular`: for valid shape parameters and a valid potential
  series there is `C` such that `θ` is `C¹` in `(σ, y)`, its classical second derivative is
  the weak one, `|θ| ≤ C/(1 + |y|)²`, `|∇θ| ≤ C/(1 + |y|)³`, and `|Δθ| ≤ C/(1 + |y|)⁴` almost
  everywhere.

The module has this one declaration.

## Relations

The module uses `Breakdown.PotentialShape.vectorPotential_contDiff_of`,
`Breakdown.PotentialShape.vectorPotential_weakSecond_of` and
`Breakdown.PotentialShape.component_smooth_of` of
`NavierStokes.Unforced.CellReduction.PotThetaSmooth`, and
`Breakdown.PotentialShape.potentialDecay_of_pick` of
`NavierStokes.Unforced.CellReduction.PotPhiDecay`.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` supplies the three hypotheses and
puts the result into the field `theta` of `Breakdown.PotentialShape.PotentialPieces`.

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

/-- `ScalarSmoothAwayFromOrigin`, `ScalarSmoothNearOrigin` and `ScalarDecayOrder 2` imply
`ThetaPotentialRegular`, the regularity and decay of the potential `θ`. Here
`θ = vectorPotential P F PotKeyData.theta` for valid shape parameters `P` and a valid potential
series `F`. There is `C` such that `θ` is `C¹` in `(σ, y)`, its classical second derivative is the
weak one, `|θ| ≤ C/(1 + |y|)²` and `|∇θ| ≤ C/(1 + |y|)³` everywhere, and `|Δθ| ≤ C/(1 + |y|)⁴`
almost everywhere. -/
theorem thetaPotentialRegular_of (hoff : ScalarSmoothAwayFromOrigin) (hnear : ScalarSmoothNearOrigin)
    (hdec : ScalarDecayOrder 2) : ThetaPotentialRegular := by
  intro P F hP hF
  have hpick := isPotentialPick_theta hF
  obtain ⟨C, hb, ha⟩ := potentialDecay_of_pick hdec hP hpick
    (fun κ hκ c σ => (component_smooth_of hoff hnear hP hpick hκ c σ).1.differentiable one_ne_zero)
    (fun κ hκ c σ => ae_differentiableAt_of_slopeOn (component_smooth_of hoff hnear hP hpick hκ c σ).2)
  exact ⟨C, vectorPotential_contDiff_of hoff hnear hP hpick,
    fun σ j => vectorPotential_weakSecond_of hoff hnear hP hpick σ j, hb, ha⟩

end PotentialShape

end Breakdown
