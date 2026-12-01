/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Bound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.MomentJoin
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowJoin

/-!
# The pointwise map norm of the frozen even fields

With the moment checks and the row checks, the pointwise map norm bound `G^U_∞` holds for the
frozen even fields, given an enclosure of the ball Gram matrix of the capture vectors within
`2^-14` of the center `evenGramCenter / 2^60` (`norm_representative_frozenEvenFields_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open MeasureTheory NavierStokes.Nonuniqueness.FiniteRank
  NavierStokes.Nonuniqueness.FiniteRank.EvenMass
open SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **The pointwise map norm `G^U_∞` of the frozen even fields**, given an enclosure of the ball
Gram matrix of the capture vectors within `2^-14` of the center `evenGramCenter / 2^60`: the
representative of the combination with coefficients `⟪evenCaptureCoordinates j, g⟫` is bounded
almost everywhere by `Frozen.pointwiseMapNorm * ‖g‖`. -/
theorem norm_representative_frozenEvenFields_le
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (g : M) :
    ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * ‖g‖ :=
  norm_representative_frozenEvenFields_le_of_checks (fun _ hk ↦ momChecks_all hk)
    (fun _ hr ↦ supRowCheck_all hr) hH g

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
