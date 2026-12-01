/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalSolution
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalSolution

/-!
# PDEAtlas's ancient family is a correction of its explicit localization

## Motivation

The modules of this folder build the solution for every localization `L` of the far field and
every correction `U_cor` of `L`. PDEAtlas builds it for one family: its explicit decomposition
at a radius `R`, and the fixed point `ancientCorrection D R s` of its chosen dichotomy. Is that
family a case of the general construction, so that PDEAtlas's theorems follow from the general
ones?

## The idea

Yes. Above the threshold radius and for `s ∈ [0, 1]` the decoded path
`ancientLift η (ancientCorrection D R s)` is continuous, it is bounded by the norm of the fixed
point, it is divergence free (`leraySobolev_ancientLift_ancientCorrection`), and it solves the
free forward mild equation (`isCorrectionLift_two`). So it is a correction of the explicit
localization. The objects of the general construction at this pair are PDEAtlas's objects by
definition: the correction field, the velocity and the pressure agree by `rfl`.

## Main results

* `isCorrection_ancientCorrection` (**family**: PDEAtlas's paths, for all unstable profiles, all
  radii at or above the threshold, all `s ∈ [0, 1]`): the path is a correction of the explicit
  localization.
* `exists_norm_ancientLift_ancientCorrection_le` (**family**: PDEAtlas's paths, all unstable
  profiles, all `R`, all `s`): the path is bounded on `τ ≤ 0`.
* `correctionField_ancientCorrection`, `liftForcing_explicitLocalization`,
  `correctionOperator_explicitLocalization`, `correctionLift_explicitLocalization`,
  `physicalCorrection_explicitLocalization`, `physicalForcing_explicitLocalization`,
  `physicalCutoffSobolev_explicitLocalization`, `physicalCoefficient_explicitLocalization`,
  `physicalConvectionRemainder_explicitLocalization`, `physicalVelocity_explicitLocalization`,
  `physicalPressure_explicitLocalization` (**family**: all unstable profiles, all `R > 0`, all
  `s`): the general correction field, operator family, lifts, physical correction, forcing,
  cutoff field, coefficient, convection remainder, velocity and pressure at this pair are
  PDEAtlas's.

## Relations

With these, the theorems of PDEAtlas's chain for `(D, R, s)` with `R > 0` follow from the
general theorems at `UnstableProfile.explicitLocalization` and this path. Two of them need
more: PDEAtlas's `eq_of_velocitySlice_physicalVelocity_one_ae_eq` and
`physical_injective_at_one` conclude `s = s'`, the general theorems conclude equal values at
`τ = 0`, and `injOn_ancientCorrection_terminal` closes the gap. The script
`scripts/ConclusionRelations.lean` proves theorems of PDEAtlas and of level 8 again in this
way, and Lean checks each against the statement of the earlier theorem. Uses PDEAtlas's
`isCorrectionLift_two`, `leraySobolev_ancientLift_ancientCorrection` and `norm_ancientLift_le`.

## What stays open

The script lists the theorems of PDEAtlas's chain that are proved again; for the others the
link is not checked in Lean. When the folder moves to PDEAtlas, the definitions of its chain
for `(D, R, s)` become these instances.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Evolution
open scoped ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable (D : UnstableProfile) {R s : ℝ}

/-- PDEAtlas's path is bounded on `τ ≤ 0`, for every radius and every parameter. A bound is
`‖ancientCorrection D R s‖`, which is zero when the ball contains no fixed point. -/
theorem exists_norm_ancientLift_ancientCorrection_le (R s : ℝ) :
    ∃ M, ∀ τ ≤ 0, ‖ancientLift D.dichotomy.η (ancientCorrection D R s) τ‖ ≤ M :=
  ⟨‖ancientCorrection D R s‖, fun τ hτ ↦ (norm_ancientLift_le _ _ τ).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos D.dichotomy.η_pos.le hτ)))⟩

/-- **PDEAtlas's ancient correction is a correction of its explicit localization.** Above the
threshold radius and for `s ∈ [0, 1]`, the decoded path `ancientLift η (ancientCorrection D R s)`
is continuous, bounded on `τ ≤ 0`, divergence free, and solves (2.27) in free forward mild
form with the cutoff of the explicit decomposition at the radius `R`. -/
theorem isCorrection_ancientCorrection (hR : D.ancientThreshold ≤ R) (hs : s ∈ Icc (0 : ℝ) 1) :
    (D.explicitLocalization R (one_pos.trans_le (D.one_le_ancientThreshold.trans hR))).IsCorrection
      (ancientLift D.dichotomy.η (ancientCorrection D R s)) where
  continuous := (ancientLift D.dichotomy.η (ancientCorrection D R s)).continuous
  eq_forward := (Nonuniqueness.isCorrectionLift_two hR hs (by norm_num)).2.2
  leraySobolev_eq _ hτ := leraySobolev_ancientLift_ancientCorrection hR hs hτ
  bounded := exists_norm_ancientLift_ancientCorrection_le D R s

/-- PDEAtlas's correction field is the correction field of its path. -/
theorem correctionField_ancientCorrection (R s : ℝ) :
    correctionField (ancientLift D.dichotomy.η (ancientCorrection D R s)) =
      Nonuniqueness.correctionField D R s :=
  rfl

/-- PDEAtlas's integrand of the forward mild equation is the one of its explicit
localization. -/
theorem liftForcing_explicitLocalization (hR : 0 < R) (m : ℕ) (hm : (3 : ℝ) < 2 * m)
    (V : ℝ → VectorH 3 (m + 1)) :
    (D.explicitLocalization R hR).liftForcing m hm V = Nonuniqueness.liftForcing D R m hm V :=
  rfl

/-- PDEAtlas's operator family of the correction equation is the one of its explicit
localization. -/
theorem correctionOperator_explicitLocalization (hR : 0 < R) (m : ℕ) (hm : (3 : ℝ) < 2 * m) :
    (D.explicitLocalization R hR).correctionOperator m hm =
      Nonuniqueness.correctionOperator D R m hm :=
  rfl

/-- PDEAtlas's chosen lift of its ancient correction is the chosen lift of its path. -/
theorem correctionLift_explicitLocalization (hR : 0 < R) (s : ℝ) (m : ℕ) (hm : (3 : ℝ) < 2 * m) :
    (D.explicitLocalization R hR).correctionLift
        (ancientLift D.dichotomy.η (ancientCorrection D R s)) m hm =
      Nonuniqueness.correctionLift D R s m hm :=
  rfl

/-- PDEAtlas's physical correction is the physical correction of its explicit localization and
its path. -/
theorem physicalCorrection_explicitLocalization (hR : 0 < R) (s : ℝ) (m : ℕ)
    (hm : (3 : ℝ) < 2 * m) :
    (D.explicitLocalization R hR).physicalCorrection
        (ancientLift D.dichotomy.η (ancientCorrection D R s)) m hm =
      Nonuniqueness.physicalCorrection D R s m hm :=
  rfl

/-- PDEAtlas's physical forcing is the physical forcing of its explicit localization and its
path. -/
theorem physicalForcing_explicitLocalization (hR : 0 < R) (s : ℝ) (m : ℕ)
    (hm : (3 : ℝ) < 2 * m) :
    (D.explicitLocalization R hR).physicalForcing
        (ancientLift D.dichotomy.η (ancientCorrection D R s)) m hm =
      Nonuniqueness.physicalForcing D R s m hm := by
  funext t
  rw [physicalForcing, Nonuniqueness.physicalForcing, correctionLift_explicitLocalization,
    liftForcing_explicitLocalization]

/-- PDEAtlas's cutoff field in physical variables, in `W^{k,r}`, is the one of its explicit
localization. -/
theorem physicalCutoffSobolev_explicitLocalization (hR : 0 < R) (k : ℕ) {r : ℝ≥0∞}
    (hr : 4 ≤ r) :
    (D.explicitLocalization R hR).physicalCutoffSobolev k hr =
      Nonuniqueness.physicalCutoffSobolev D R k hr :=
  rfl

/-- PDEAtlas's linear coefficient in physical variables is the one of its explicit
localization. -/
theorem physicalCoefficient_explicitLocalization (hR : 0 < R) (m : ℕ) :
    (D.explicitLocalization R hR).physicalCoefficient m = Nonuniqueness.physicalCoefficient D R m :=
  rfl

/-- PDEAtlas's convection of the physical velocity minus that of the physical profile is the
one of its explicit localization and its path. -/
theorem physicalConvectionRemainder_explicitLocalization (hR : 0 < R) (s : ℝ) (m : ℕ)
    (hm : (3 : ℝ) < 2 * m) :
    (D.explicitLocalization R hR).physicalConvectionRemainder
        (ancientLift D.dichotomy.η (ancientCorrection D R s)) m hm =
      Nonuniqueness.physicalConvectionRemainder D R s m hm := by
  funext t
  simp only [physicalConvectionRemainder, Nonuniqueness.physicalConvectionRemainder,
    physicalCutoffSobolev_explicitLocalization, physicalCorrection_explicitLocalization]

/-- PDEAtlas's physical velocity is the velocity of its explicit localization and its path. -/
theorem physicalVelocity_explicitLocalization (hR : 0 < R) (s : ℝ) :
    (D.explicitLocalization R hR).physicalVelocity
        (ancientLift D.dichotomy.η (ancientCorrection D R s)) =
      Nonuniqueness.physicalVelocity D R s :=
  rfl

/-- PDEAtlas's physical pressure is the pressure of its explicit localization and its path. -/
theorem physicalPressure_explicitLocalization (hR : 0 < R) (s : ℝ) :
    (D.explicitLocalization R hR).physicalPressure
        (ancientLift D.dichotomy.η (ancientCorrection D R s)) =
      Nonuniqueness.physicalPressure D R s :=
  rfl

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
