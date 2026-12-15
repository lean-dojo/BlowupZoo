module

public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import BoussinesqBlowup.Boundary.Interfaces.Constants
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The inverse vorticity weight at the computational parameters

## Motivation

Does a price computed with the machine weight control the same integral at the printed weight?

## The idea

Each perturbed power is between two printed powers. Convexity in the exponent bounds it by their
chord; the maximum of the growing and decaying weights pays for the remaining small coefficients.
Integration only needs the resulting comparison in one direction.

## Main results

* `binaryFunctionalWeight_le` and `functional_integral_le_binary` (all).

## Relations

Uses `decayWeight_zero_expand` and `growWeight_zero_eq` for `VelocityCertificates.kernel_le` and
`StrainBounds.cutoff_le`.

## What stays open

This is not equivalence of the two weights for arbitrary data.
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup

open PDE MeasureTheory
open scoped ENNReal

noncomputable section

/-- Maximum of the two vorticity weights evaluated at the computational parameters. -/
def binaryFunctionalWeight (point : ℝ^2) : ℝ :=
  let decay := |point 0| ^ (-(1 / 2) : ℝ) * (‖point‖ ^ (binaryVorticityLead : ℝ) +
    binaryVorticityMiddleCoeff * ‖point‖ ^ (-(1 / 2) : ℝ)) +
    binaryVorticityTailCoeff * ‖point‖ ^ (binaryVorticityTail : ℝ)
  max decay (binaryVorticityScale * (decay + ‖point‖ ^ (1 / 16 : ℝ)))

private theorem rpow_chord {radius lower upper offset part : ℝ} (hr : 0 < radius)
    (hpart : 0 ≤ part) (hone : part ≤ 1) (hoff : (1 - part) * lower + part * upper = offset) :
    radius ^ offset ≤ (1 - part) * radius ^ lower + part * radius ^ upper := by
  rw [← hoff]
  exact (convexOn_rpow_left hr).2 (Set.mem_univ lower) (Set.mem_univ upper)
    (sub_nonneg.mpr hone) hpart (sub_add_cancel 1 part)

/-- The two displaced powers can be interpolated between their printed neighbors. This bounds
the weight in the direction required for its reciprocal, even arbitrarily near the origin. -/
theorem binaryFunctionalWeight_le {point : ℝ^2} (hr : 0 < ‖point‖) :
    binaryFunctionalWeight point ≤ (vorticityWeightInflation : ℝ) * functionalWeight point := by
  let angular := |point 0| ^ (-(1 / 2) : ℝ)
  let lead := ‖point‖ ^ (-(12 / 5) : ℝ)
  let mid := ‖point‖ ^ (-(1 / 2) : ℝ)
  let tail := ‖point‖ ^ (-(1 / 6) : ℝ)
  let growth := ‖point‖ ^ (1 / 16 : ℝ)
  let leftPart : ℝ := ((binaryVorticityLead : ℝ) + 12 / 5) / (12 / 5 - 1 / 2)
  let rightPart : ℝ := ((binaryVorticityTail : ℝ) + 1 / 6) / (1 / 6 + 1 / 16)
  have ha : 0 ≤ angular := Real.rpow_nonneg (abs_nonneg _) _
  have hm : 0 ≤ mid := Real.rpow_nonneg hr.le _
  have ht : 0 ≤ tail := Real.rpow_nonneg hr.le _
  have hg : 0 ≤ growth := Real.rpow_nonneg hr.le _
  have hl : 0 ≤ lead := Real.rpow_nonneg hr.le _
  have hlead : ‖point‖ ^ (binaryVorticityLead : ℝ) ≤ (1 - leftPart) * lead + leftPart * mid :=
    rpow_chord hr (by norm_num [leftPart, binaryVorticityLead])
      (by norm_num [leftPart, binaryVorticityLead]) (by norm_num [leftPart, binaryVorticityLead])
  have htail : ‖point‖ ^ (binaryVorticityTail : ℝ) ≤ (1 - rightPart) * tail + rightPart * growth :=
    rpow_chord hr (by norm_num [rightPart, binaryVorticityTail])
      (by norm_num [rightPart, binaryVorticityTail]) (by norm_num [rightPart, binaryVorticityTail])
  let printed := angular * (lead + 3 / 5 * mid) + 3 / 10 * tail
  let binary := angular * (‖point‖ ^ (binaryVorticityLead : ℝ) +
    binaryVorticityMiddleCoeff * mid) +
    binaryVorticityTailCoeff * ‖point‖ ^ (binaryVorticityTail : ℝ)
  let full := functionalWeight point
  have hprint : printed ≤ full := by
    simpa only [full, functionalWeight, printed, angular, lead, mid, tail,
      decayWeight_zero_expand] using
      (le_max_left (decayWeight 0 point) (growScale 0 * growWeight 0 point))
  have hscale : (growScale 0 : ℝ) * (printed + growth) ≤ full := by
    simpa only [full, functionalWeight, printed, angular, lead, mid, tail, growth,
      growWeight_zero_eq, decayWeight_zero_expand]
      using (le_max_right (decayWeight 0 point) (growScale 0 * growWeight 0 point))
  have hn : 0 ≤ printed := by dsimp [printed]; positivity
  have hmid : (3 / 5 : ℝ) * (angular * mid) ≤ full := by
    apply le_trans _ hprint
    dsimp [printed]
    linarith only [mul_nonneg ha hl, ht]
  have hgrowth : (growScale 0 : ℝ) * growth ≤ full := by
    apply le_trans _ hscale
    norm_num [growScale]
    linarith only [hn]
  have hprice : binary ≤ printed + leftPart * (angular * mid) + (3 / 10) * rightPart * growth := by
    have hmb := mul_le_mul_of_nonneg_left hlead ha
    norm_num [binary, printed, leftPart, rightPart, binaryVorticityLead, binaryVorticityTail,
      binaryVorticityMiddleCoeff, binaryVorticityTailCoeff] at hmb htail ⊢
    linarith only [hmb, htail, mul_nonneg ha hl, mul_nonneg ha hm, ht, hg]
  let extra := leftPart / (3 / 5) + 3 / 10 * rightPart / (growScale 0 : ℝ)
  have hcost : binary ≤ printed + extra * full := by
    norm_num [extra, growScale, leftPart, rightPart, binaryVorticityLead, binaryVorticityTail]
      at hprice hgrowth ⊢
    linarith only [hprice, hmid, hgrowth]
  change max binary ((binaryVorticityScale : ℝ) * (binary + growth)) ≤ _ * full
  apply max_le
  · norm_num [extra, growScale, leftPart, rightPart, binaryVorticityLead, binaryVorticityTail,
      vorticityWeightInflation] at hcost ⊢
    linarith only [hcost, hprint, hn]
  · norm_num [extra, growScale, leftPart, rightPart, binaryVorticityLead, binaryVorticityTail,
      vorticityWeightInflation, binaryVorticityScale] at hcost hscale ⊢
    linarith only [hcost, hscale, hprint, hn]

/-- Any nonnegative kernel can be priced with the printed denominator by inflating the
corresponding integral at the computational weight. No integrability of the kernel is required. -/
theorem functional_integral_le_binary (kernel : ℝ^2 → ℝ)
    (hkernel : ∀ point ∈ quadrant, 0 ≤ kernel point) :
    ∫⁻ point in quadrant, ENNReal.ofReal (kernel point / functionalWeight point) ≤
      ENNReal.ofReal vorticityWeightInflation *
        ∫⁻ point in quadrant, ENNReal.ofReal (kernel point / binaryFunctionalWeight point) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' isOpen_quadrant.measurableSet
  intro point hp
  have hr : 0 < ‖point‖ := norm_pos_iff.mpr fun h ↦ by simp [h, quadrant] at hp
  have hbin : 0 < binaryFunctionalWeight point := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    dsimp [binaryVorticityMiddleCoeff, binaryVorticityTailCoeff]
    positivity
  have hinf : 0 ≤ (vorticityWeightInflation : ℝ) := by norm_num [vorticityWeightInflation]
  rw [← ENNReal.ofReal_mul hinf]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_le_div_iff₀ (functionalWeight_pos hp) hbin]
  calc kernel point * binaryFunctionalWeight point ≤
      kernel point * ((vorticityWeightInflation : ℝ) * functionalWeight point) :=
        mul_le_mul_of_nonneg_left (binaryFunctionalWeight_le hr) (hkernel point hp)
    _ = _ := by ring

end

end Boussinesq.BoundaryBlowup
