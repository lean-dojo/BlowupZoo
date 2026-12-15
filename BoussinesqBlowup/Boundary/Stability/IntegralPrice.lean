module

public import BoussinesqBlowup.Boundary.Analysis.FunctionalInterval
public import BoussinesqBlowup.Boundary.Interfaces.ScalarInterval
public import BoussinesqBlowup.Boundary.Stability.StrainForcing

/-!
# Using the computed integral prices at the printed weights

## Motivation

Can the cutoff and the velocity functionals use their computed prices without changing the energy?

## The idea

The cutoff sum is a strict interval comparison below 76. The functional prices have two distinct
inflations of the same saved coefficient. In each case the space between the checked and final
prices absorbs the error introduced by `functional_integral_le_binary`.

## Main results

* `cutoff_le_of_binary_check`: the cutoff integral at the printed parameters (construction).
* `functional_price_of_binary_check`: each of the normalized functional prices (construction).

## Relations

Produces the integral estimates in `StrainBounds.cutoff_le` and `VelocityCertificates.kernel_le`.

## What stays open

The input enclosures are assumed, not replayed.
-/

public section

namespace Boussinesq.BoundaryBlowup

open PDE MeasureTheory FloatLib.Floats.Formats.BinaryInterchange
open scoped ENNReal

/-- Spacing below the checked threshold pays for both the weight and the divisor. -/
theorem cutoff_price_le_of_interval {price : ℝ} {upper threshold : Model FloatFormat.binary64}
    (hu : upper.isFinite = true) (ht : threshold.isFinite = true)
    (hprice : price + binaryStrainDivisor true ≤ upper.toReal)
    (hcheck : upper.toReal < threshold.toReal)
    (hthreshold : threshold.toReal ≤ vorticityStrainScale) :
    (vorticityWeightInflation : ℝ) * price ≤ vorticityStrainScale - scalarScale 0 := by
  by_cases hbin : (64 : ℝ) ≤ upper.toReal
  · have hh := Model.add_bin_step_le_of_lt (lo := upper) (hi := threshold) 6 hu ht
      (by norm_num [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]; exact hbin) hcheck
    norm_num [FloatFormat.binary64, FloatLib.Floats.Formats.Flocq.bpow_binaryRadix,
      binaryStrainDivisor, vorticityWeightInflation, scalarScale, vorticityStrainScale]
      at hprice hh hthreshold ⊢
    linarith
  · norm_num [binaryStrainDivisor, vorticityWeightInflation, scalarScale, vorticityStrainScale]
      at hprice ⊢
    linarith

/-- The strict computed sum bounds the printed cutoff integral of `StrainBounds.cutoff_le`. -/
theorem cutoff_le_of_binary_check {price : ℝ} {upper threshold : Model FloatFormat.binary64}
    (hu : upper.isFinite = true) (ht : threshold.isFinite = true)
    (hprice : price + binaryStrainDivisor true ≤ upper.toReal)
    (hcheck : upper.toReal < threshold.toReal)
    (hthreshold : threshold.toReal ≤ vorticityStrainScale)
    (hinput : ∫⁻ y in quadrant, ENNReal.ofReal
      (4 / Real.pi * ((1 - odeCutoff y) * strainKernel y) / binaryFunctionalWeight y) ≤
      ENNReal.ofReal price) :
    ∫⁻ y in quadrant, ENNReal.ofReal
      (4 / Real.pi * ((1 - odeCutoff y) * strainKernel y) / strainWeight 0 y) ≤
      ENNReal.ofReal (vorticityStrainScale - scalarScale 0) := by
  let kernel := fun y ↦ 4 / Real.pi * ((1 - odeCutoff y) * strainKernel y)
  have hpos (y) (hy : y ∈ quadrant) : 0 ≤ kernel y := by
    have hk : 0 ≤ strainKernel y := by unfold strainKernel; have := hy.1; have := hy.2; positivity
    exact mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr (odeCutoff_mem_Icc y).2) hk)
  refine (functional_integral_le_binary kernel hpos).trans ?_
  refine le_trans (mul_le_mul_right hinput _) ?_
  rw [← ENNReal.ofReal_mul (by norm_num [vorticityWeightInflation])]
  exact ENNReal.ofReal_le_ofReal (cutoff_price_le_of_interval hu ht hprice hcheck hthreshold)


/-- The stored coefficient may be used either at its exact inflated product (interval mode)
 or at the nearest-rounded product. The only integral input is the computed upper enclosure. -/
theorem functional_price_of_binary_check (kernel : ℝ^2 → ℝ) {saved price : ℝ}
    {upper : Model FloatFormat.binary64} (hu : upper.isFinite = true) (hs : 0 ≤ saved)
    (hcheck : upper.toReal <
      Model.roundAt FloatFormat.binary64 (binaryFunctionalScale false * saved))
    (hprice : min (binaryFunctionalScale true * saved)
      (Model.roundAt FloatFormat.binary64 (binaryFunctionalScale true * saved)) ≤ price)
    (hinput : ∫⁻ y in quadrant, ENNReal.ofReal (|kernel y| / binaryFunctionalWeight y) ≤
      ENNReal.ofReal upper.toReal) (hn : 0 ≤ upper.toReal) :
    ∫⁻ y in quadrant, ENNReal.ofReal (|kernel y| / functionalWeight y) ≤ ENNReal.ofReal price := by
  let delta : ℝ := vorticityWeightInflation - 1
  have hd : 0 ≤ delta := by norm_num [delta, vorticityWeightInflation]
  have hscale : (1 + 3 * delta) * (binaryFunctionalScale false * saved) ≤
      (binaryFunctionalScale true : ℝ) * saved := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hs
    norm_num [delta, vorticityWeightInflation, binaryFunctionalScale]
  have hround := Model.mul_le_round_of_slack hu hn hd
    (by norm_num [delta, vorticityWeightInflation]) hcheck hscale
  have hexact : upper.toReal < (binaryFunctionalScale false : ℝ) * saved := by
    by_contra! h
    exact hcheck.not_ge ((Model.roundAt_mono _ h).trans_eq (Model.roundAt_toReal_eq _ hu))
  have hboth : (vorticityWeightInflation : ℝ) * upper.toReal ≤ price := by
    rw [show (vorticityWeightInflation : ℝ) = 1 + delta by dsimp [delta]; ring]
    apply le_trans (le_min ?_ ?_) hprice
    · nlinarith only [hscale, hexact, mul_nonneg hd hn, mul_nonneg hd (sub_nonneg.mpr hexact.le)]
    · exact hround
  refine (functional_integral_le_binary (fun y ↦ |kernel y|) (fun y _ ↦ abs_nonneg _)).trans ?_
  refine le_trans (mul_le_mul_right hinput _) ?_
  rw [← ENNReal.ofReal_mul (by norm_num [vorticityWeightInflation])]
  exact ENNReal.ofReal_le_ofReal hboth

end Boussinesq.BoundaryBlowup
