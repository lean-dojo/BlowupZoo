module

public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.DirectionBin
public import Upstream.PDEAtlas.Analysis.Approximation.DisplacementChart
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# The far-pair remainder on the actual displacement chart

## Motivation
Which directional error can be added to the principal and forcing price of a far-pair bin?

## The idea
Normalize the signed displacement, use the same bin for every term, and price the two
square-root lengths at its upper corner and the decreasing Hölder gap at its lower corner.
The change from the writer's directional price to the physical one uses the same bin reserve.

## Main results
* `FarPairCertificates.of_writerBins` (all): the joint chart test implies the physical margin.
* `FrozenProfile.firstBaseProduct_le` (all): a coefficient height and an increment at the
  other endpoint pay the old oriented damping split.

## Relations
Combines `PDE.Analysis.exists_direction_bin`, `anisotropicWeight_sqrt_price_le_bin`, and
`FrozenProfile.ExteriorPairMargin` without a separate velocity cap.

## What stays open
No enclosure of a coefficient increment, computed margin, or exact-to-binary gap is assumed free.
-/

@[expose] public noncomputable section

open PDE.Analysis

namespace Boussinesq.BoundaryBlowup

/-- The residual leg charge, with the gap evaluated independently of the lengths. -/
def exteriorLegPrice (scale : ℝ) (gap : ℝ^2 → ℝ) (leg : Fin 2 → ℝ) (lower upper : ℝ^2) : ℝ :=
  scale * (gap lower * (leg 0 * √|upper 0| + leg 1 * √|upper 1|))

/-- Switching both reference ratios to the fixed opposite endpoint costs the two weighted
differences. Equality holds for monotone coefficient values and a tight sum of leg prices. -/
theorem dampingIncrement_le_of_leg_ratios (first corner last opposite leftRatio rightRatio paid : ℝ)
    (positive : 0 ≤ opposite)
    (legs : |first - corner| * leftRatio + |corner - last| * rightRatio ≤ paid) :
    |first - last| * opposite ≤ paid + |first - corner| * (opposite - leftRatio) +
      |corner - last| * (opposite - rightRatio) := by
  linarith only [legs, mul_le_mul_of_nonneg_right (abs_sub_le first corner last) positive]

/-- At the first base a height of the centered coefficient pays the principal change; its
weighted increment pays the damping difference term with the state ratio at z, not at x. -/
theorem FrozenProfile.firstBaseProduct_le (P : FrozenProfile) (j : Fin 3) (x z : ℝ^2)
    (principal height : ℝ) (leg : Fin 2 → ℝ)
    (base : P.dampingCoefficient j (holderWeight j) x - principal ≤ height)
    (increment : |P.dampingCoefficient j (holderWeight j) x -
      P.dampingCoefficient j (holderWeight j) z| * holderWeightRatio j z ≤
        leg 0 * √|(x - z) 0| + leg 1 * √|(x - z) 1|) :
    (P.dampingCoefficient j (holderWeight j) x - principal) * energyThreshold +
      holderScale j * P.dampingDifferenceBound j true x z energyThreshold ≤
      (height + exteriorLegPrice (holderScale j) (holderGap j) leg (x - z) (x - z)) *
        energyThreshold := by
  have hg := mul_le_mul_of_nonneg_left increment (mul_nonneg (holderScale_nonneg j)
    (holderGap_nonneg j (x - z)))
  have hp := mul_le_mul_of_nonneg_right (add_le_add base hg) energyThreshold_nonneg
  simpa only [FrozenProfile.dampingDifferenceBound, holderWeightRatio, ite_true, exteriorLegPrice,
    mul_assoc, mul_add, add_mul, sub_mul] using hp

/-- One component of the far-pair check. The callbacks use corners of the stored binary
knot list; the gap and scale here need not be the functions at the printed parameters. -/
structure FarPairWriterRow where
  reaction : ℝ
  spatial : ℝ
  degree : ℝ
  mixed : ℝ
  shear : Fin 2 → ℝ
  gapDerivativeRatio : Fin 2 → ℝ^2 → ℝ
  coupling : ℝ^2 → ℝ^2 → ℝ
  dilationProduct : ℝ^2 → ℝ^2 → ℝ
  velocityProduct : ℝ^2 → ℝ^2 → ℝ
  nonlinearProduct : ℝ^2 → ℝ^2 → ℝ
  nonlocalLeg : Fin 2 → ℝ
  scale : ℝ
  gap : ℝ^2 → ℝ
  errorLeg : Fin 2 → ℝ

/-- One bin of the full gradient movement, including the common diagonal and both shears. -/
def FarPairWriterRow.principalMotion (row : FarPairWriterRow) (lower upper : ℝ^2) : ℝ :=
  -(row.spatial / 2) +
    (row.mixed * upper 0 + row.shear 0 * upper 1) * |row.gapDerivativeRatio 0 lower| +
    (row.shear 1 * upper 0 + row.mixed * upper 1) * |row.gapDerivativeRatio 1 lower| +
    row.spatial * row.degree + row.reaction

/-- Coupling and both nominal products, the directional nonlocal price (already scaled),
and the enabled nonlinear product enter the same bin. -/
def FarPairWriterRow.bad (row : FarPairWriterRow) (lower upper : ℝ^2) : ℝ :=
  row.coupling lower upper + row.spatial * row.dilationProduct lower upper +
    row.velocityProduct lower upper + exteriorLegPrice 1 row.gap row.nonlocalLeg lower upper +
    row.nonlinearProduct lower upper

/-- The signed lower remainder of a single complete row, before either chart minimum. -/
def FarPairWriterRow.remainder (row : FarPairWriterRow) (lower upper : ℝ^2) : ℝ :=
  -(row.principalMotion lower upper + row.bad lower upper +
    exteriorLegPrice row.scale row.gap row.errorLeg lower upper)

/-- The complete two-chart test pays the old ordered-pair conclusion when the physical
excess and the printed-to-writer error-price difference fit its very same bin. No strict
inequality is converted to an independently prescribed rate. -/
theorem FarPairCertificates.of_writerBins {P : FrozenProfile} {A : VelocityApproximation}
    {v : VelocityBudget A} {b : FarPairBudget} {rate : ℝ} (radii : Fin 748 → ℝ)
    (knots : Fin 1001 → ℝ) (mono : Monotone knots) (first : knots 0 = 0)
    (last : knots (Fin.last 1000) = 1) (rows : ℝ → Fin 3 → FarPairWriterRow)
    (leg : Fin 3 → Fin 2 → ℝ) (positive : ∀ j k, 0 ≤ leg j k)
    (excess : Fin 3 → Bool × Fin 1000 → ℝ)
    (receipt : ∀ j (bin : Bool × Fin 1000),
      let row := rows (radii 729) j
      let lower := directionCorner bin.1 (knots bin.2.castSucc)
      let upper := directionCorner bin.1 (knots bin.2.succ)
      rate + excess j bin + (exteriorLegPrice (holderScale j) (holderGap j) (leg j) lower upper -
        exteriorLegPrice row.scale row.gap row.errorLeg lower upper) ≤ row.remainder lower upper)
    (transfer : ∀ j, ∀ x ∈ farRegion (radii 729), ∀ z ∈ farRegion (radii 729),
      x 0 ≤ z 0 → x ≠ z → ∀ (bin : Bool × Fin 1000) (scale : ℝ) (unit : ℝ^2),
      let row := rows (radii 729) j
      let lower := directionCorner bin.1 (knots bin.2.castSucc)
      let upper := directionCorner bin.1 (knots bin.2.succ)
      0 < scale → x - z = scale • unit → (∀ k, |lower k| ≤ |unit k|) →
      (∀ k, |unit k| ≤ |upper k|) →
      P.holderDampingCoefficient j x x z * energyThreshold +
        P.linearHolderBound A v j true x z energyThreshold + b.nonlinear j x z -
        exteriorLegPrice (holderScale j) (holderGap j) (leg j) (x - z) (x - z) * energyThreshold ≤
        (row.principalMotion lower upper + row.bad lower upper + excess j bin +
          max 0 (exteriorLegPrice (holderScale j) (holderGap j) (leg j) lower upper -
            exteriorLegPrice (holderScale j) (holderGap j) (leg j) (x - z) (x - z))) *
          energyThreshold) :
    FarPairCertificates P A v b rate (radii 729) := by
  constructor
  intro j x hx z hz ordered distinct
  obtain ⟨bin, scale, unit, hs, eq, hl, hu⟩ := exists_direction_bin (n := 999) mono first last
    (sub_ne_zero.mpr distinct)
  have nonzero : directionCorner bin.1 (knots bin.2.castSucc) ≠ 0 := by
    rcases bin with ⟨chart, idx⟩
    cases chart with
    | false => intro he; have := congrArg (· 1) he; simp [directionCorner] at this
    | true => intro he; have := congrArg (· 0) he; simp [directionCorner] at this
  have hleg := anisotropicWeight_sqrt_price_le_bin (fun k ↦ holderGapCoeff_pos j k) hs
    (positive j 0) (positive j 1) nonzero hl hu
  rw [← eq] at hleg
  have scaled := mul_le_mul_of_nonneg_left hleg (holderScale_nonneg j)
  have test := mul_le_mul_of_nonneg_right (receipt j bin) energyThreshold_nonneg
  have physical := transfer j x hx z hz ordered distinct bin scale unit hs eq hl hu
  dsimp only [FarPairWriterRow.remainder, exteriorLegPrice, holderGap] at test physical
  rw [max_eq_right (sub_nonneg.mpr scaled)] at physical
  linarith only [test, physical]

end Boussinesq.BoundaryBlowup
