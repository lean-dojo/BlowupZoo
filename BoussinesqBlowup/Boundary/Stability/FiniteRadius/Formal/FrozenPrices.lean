module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
import BoussinesqBlowup.Boundary.Stability.GrowingWeights

/-!
# The frozen residual inside the one-point and strain comparisons

## Motivation
Can the final comparisons charge the exact residual at the observation instead of two upper tables?

## The idea
The charge has positive coefficient in both point tests, in the exterior remainders and under
the strain integral. Glue with the new charges outside the box; inside, keep the stored table.

## Main results
* `BoxCertificates.ofFrozenResidual` and `FarFieldCertificates.ofFrozenResidual` (all): the
  same margins suffice at the same radius.
* `StrainBounds.ofFrozenResidual` (all): the old nonlinear integral price still suffices.
* `StabilityTables.frozenNonlinearGlue_le` (all): the exterior nonlinear prices can decrease.

## Relations
Uses `ResidualBudget.ofFrozen`; `Certificates.residual` feeds both bootstrap arguments.

## What stays open
The combined checks at the exact parameters, and the corrected axis comparison, remain inputs.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE
open scoped ENNReal

variable {P : FrozenProfile} {A : VelocityApproximation} {r : ResidualBudget}

/-- Separate upper tables can only enlarge the two nonlinear one-point charges on the quadrant. -/
theorem ResidualCertificates.frozenCosts_le (h : ResidualCertificates P A r) (bf : ForcingBudget)
    (a E : ℝ) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    decayNonlinearBound (.ofFrozen P A r.axis r.poissonNorm) bf a E i x ≤
      decayNonlinearBound r bf a E i x ∧
    growNonlinearBound (.ofFrozen P A r.axis r.poissonNorm) bf a E i x ≤
      growNonlinearBound r bf a E i x := by
  constructor
  · unfold decayNonlinearBound
    gcongr
    exact h.decay i x hx
  · unfold growNonlinearBound
    gcongr
    · exact (growScale_pos i).le
    · exact h.grow i x hx

/-- The box comparison survives the substitution at exactly the same caps. All three damping
tests and the final signed margins are unchanged. -/
theorem BoxCertificates.ofFrozenResidual {bf : ForcingBudget} {v : VelocityBudget A}
    {rate Y radius : ℝ} {b : StabilityTables} (test : BoxCertificates P r bf A v rate b Y radius)
    (h : ResidualCertificates P A r) :
    BoxCertificates P (.ofFrozen P A r.axis r.poissonNorm) bf A v rate b Y radius where
  decay i x hx := by
    refine le_trans ?_ (test.decay i x hx)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (h.frozenCosts_le bf _ _ i hx.1).1) zero_le_one) le_rfl
  axis := test.axis
  grow i x hx := by
    refine le_trans ?_ (test.grow i x hx)
    have hk := (growScale_pos i).le
    exact add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_right (h.frozenCosts_le bf _ _ i hx.1).2 hk)) hk)
      le_rfl
  holder := test.holder

/-- The same exterior remainder prices work at the original radius, without recomputing any
of the three margins from independent maxima. -/
theorem FarFieldCertificates.ofFrozenResidual {bf : ForcingBudget} {b : FarFieldBudget}
    {rate Y : ℝ} (test : FarFieldCertificates P r bf b rate Y) (h : ResidualCertificates P A r) :
    FarFieldCertificates P (.ofFrozen P A r.axis r.poissonNorm) bf b rate Y where
  radius := test.radius
  spatialRate_nonneg := test.spatialRate_nonneg
  decay i x hx := by
    refine (test.decay i x hx).trans (sub_le_sub_left ?_ _)
    unfold ResidualBudget.nonlinearDecay ResidualBudget.exteriorDecayRest
    exact add_le_add le_rfl (add_le_add (add_le_add le_rfl (h.decay i x hx.1)) le_rfl)
  axis := test.axis
  grow i x hx := by
    refine (test.grow i x hx).trans (sub_le_sub_left ?_ _)
    unfold ResidualBudget.nonlinearGrow ResidualBudget.exteriorGrowRest
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (add_le_add le_rfl (h.grow i x hx.1))) (growScale_pos i).le)

/-- The old nonlinear strain comparison implies the new one, by pointwise monotonicity on the
open quadrant before taking the nonnegative integral. -/
theorem StrainBounds.ofFrozenResidual {D : FiniteRankData} {lbar : ℝ} {b : ScalarBudget}
    {st : SpaceTimeBudget D} {bf : ForcingBudget} (test : StrainBounds P D lbar b r st bf)
    (h : ResidualCertificates P A r) :
    StrainBounds P D lbar b (.ofFrozen P A r.axis r.poissonNorm) st bf where
  strainLinear_nonneg := test.strainLinear_nonneg
  cutoff_le := test.cutoff_le
  strainDefect_nonneg := test.strainDefect_nonneg
  finiteRank_le := test.finiteRank_le
  joint_le k := by
    refine le_trans (add_le_add (lintegral_mono_ae ?_) le_rfl) (test.joint_le k)
    filter_upwards [ae_restrict_mem (μ := volume) isOpen_quadrant.measurableSet] with y hy
    apply ENNReal.ofReal_le_ofReal
    refine add_le_add le_rfl ?_
    unfold strainNonlinearIntegrand
    dsimp only
    gcongr
    · exact (decayWeight_pos _ hy).le
    · exact h.decay _ y hy

/-- Lowering the physical residual can only lower the two glued nonlinear prices, both on the
box (by monotonicity of the signed transfer) and beyond it (by their physical formulas). -/
theorem StabilityTables.frozenNonlinearGlue_le (b : StabilityTables)
    (h : ResidualCertificates P A r)
    (bf : ForcingBudget) (v : VelocityBudget A) (rate Y inner : ℝ)
    (sep : SeparatedPairBudget) (pair : FarPairBudget) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    let low := b.glue P (.ofFrozen P A r.axis r.poissonNorm) bf A v rate Y inner sep pair
    let high := b.glue P r bf A v rate Y inner sep pair
    low.nonlinearDecay i x ≤ high.nonlinearDecay i x ∧
      low.nonlinearGrow i x ≤ high.nonlinearGrow i x := by
  simp only [StabilityTables.glue]
  obtain ⟨hd, hg⟩ := h.frozenCosts_le bf P.strainBound energyThreshold i hx
  split_ifs
  · exact ⟨PDE.Analysis.jointNonlinear_mono hd _ _ _ _ _,
      PDE.Analysis.jointNonlinear_mono (div_le_div_of_nonneg_right hg (growScale_pos i).le)
        _ _ _ _ _⟩
  · exact ⟨hd, div_le_div_of_nonneg_right hg (growScale_pos i).le⟩

end Boussinesq.BoundaryBlowup
