/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Final
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Final
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Trace.Final

/-!
# The three map norms of the frozen even fields

The centre `evenGramCenter / 2^60` of the capture certificates lies within `2^22` units of the
Gram centres `evenGramCenterNum / 2^60` of the ball certificate (`evenGramCenter_sub_num_le`,
kernel reduction), so the ball Gram matrix of the capture vectors lies within `2^-14` of it
(`evenCaptureGramIntegral_enclosure`). This discharges the enclosure hypothesis of the bounds of
the mass, pointwise and gradient map norms of the frozen even fields
(`EvenMass.frozenEvenFields_norm_massCLM_le`, `EvenSup.frozenEvenFields_norm_representative_le`,
`EvenGrad.frozenEvenFields_gradientNorm_le`).

The certificate modules of `EvenMass/`, `EvenSup/`, `EvenOp/` and `EvenGrad/Trace/` are written by
`generate-even-mass.py`, `generate-even-sup.py` and `generate-even-gradient.py` in
`Computation/FiniteRankCertificates`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open MeasureTheory NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.FiniteRank
open SobolevSpace SobolevSpace.GraphSpace
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

set_option maxRecDepth 100000 in
/-- Every entry of the stored even Gram center differs from its numerical center by at most `2^22`
integer units. -/
theorem evenGramCenter_sub_num_le :
    ∀ i j : Fin 19, |evenGramCenter i j - evenGramCenterNum i j| ≤ 2 ^ 22 := by
  decide +kernel

/-- The ball Gram matrix of the capture vectors lies within `2^-14` of `evenGramCenter / 2^60`. -/
theorem evenCaptureGramIntegral_enclosure (i j : Fin 19) :
    |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14 := by
  have h := evenGram_hH_of_table (T := evenGramCenter) (D := 2 ^ 22)
    (fun i j ↦ by exact_mod_cast evenGramCenter_sub_num_le i j) (by norm_num) i j
  exact h

/-- **The `L²` map norm `G^U` of the frozen even fields.** The mass part `Stationary.massCLM` of
the combination of the frozen even fields with coefficients `⟪evenCaptureCoordinates j, g⟫` has
norm at most `Frozen.mapNorm * ‖g‖`. -/
theorem frozenEvenFields_norm_massCLM_le (g : M) :
    ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j))‖ ≤
        (Frozen.mapNorm : ℝ) * ‖g‖ :=
  norm_massCLM_frozenEvenFields_le evenCaptureGramIntegral_enclosure g

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open MeasureTheory NavierStokes.Nonuniqueness.FiniteRank
  NavierStokes.Nonuniqueness.FiniteRank.EvenMass
open SobolevSpace SobolevSpace.GraphSpace
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **The pointwise map norm `G^U_∞` of the frozen even fields.** The representative of the
combination of the frozen even fields with coefficients `⟪evenCaptureCoordinates j, g⟫` is bounded
almost everywhere by `Frozen.pointwiseMapNorm * ‖g‖`. -/
theorem frozenEvenFields_norm_representative_le (g : M) :
    ∀ᵐ x ∂volume, ‖Stationary.representative (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * ‖g‖ :=
  norm_representative_frozenEvenFields_le evenCaptureGramIntegral_enclosure g

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

open MeasureTheory NavierStokes.Nonuniqueness.FiniteRank
  NavierStokes.Nonuniqueness.FiniteRank.EvenMass
open SobolevSpace SobolevSpace.GraphSpace
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **The pointwise gradient map norm `G^U_∇` of the frozen even fields.** The gradient norm of
the combination of the frozen even fields with coefficients `⟪evenCaptureCoordinates j, g⟫` is
bounded almost everywhere by `Frozen.gradientMapNorm * ‖g‖`. -/
theorem frozenEvenFields_gradientNorm_le (g : M) :
    ∀ᵐ x ∂volume, gradientNorm (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x ≤
        (Frozen.gradientMapNorm : ℝ) * ‖g‖ :=
  gradientNorm_frozenEvenFields_le evenCaptureGramIntegral_enclosure g

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
