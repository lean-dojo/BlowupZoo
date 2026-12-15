module

public import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.Tail
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Analysis.EnergyBootstrap
public import BoussinesqBlowup.Boundary.Interfaces.ScalarInterval
public import PDE.Analysis.Calculus.CoordinatePaths
public import Upstream.FloatLib.IntervalInterior

/-!
# The direct vorticity-weight price on one segment

## Motivation
Which stored derivative intervals price the exact vorticity weight in the direct mode check?

## The idea
The rounded and printed parameters lie in the same two machine gaps.
Use the lower radius for all three decreasing powers. Apply the product rule along the segment.

## Main results
* `holderDerivativeParameter_mem_interval` (all): both printed parameters belong to the enclosures.
* `vorticityWeightedMode_direct_prices` (all): a common height and slope for the same mode.

## Relations
Uses `Model.mem_Icc_of_common_adjacent_gap` and `exact_holder_tail_mass_le` to supply the
direct height and increment in `strainFlowTerm_vorticity_pairPrice_le`.

## What stays open
Identifying the mode jets on the stored cell, the factored competitor and the signed margin.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE FloatLib.Floats.Formats.BinaryInterchange

/-- Outward coefficient multiplication and exponent subtraction for the ordinary vorticity
weight derivative enclose the two exact printed parameters, with no condition on the radius. -/
theorem holderDerivativeParameter_mem_interval (exponent : Bool)
    {low high : Model FloatFormat.binary64}
    (hl : low.isFinite = true) (hu : high.isFinite = true)
    (hi : (if exponent then (binaryVorticityTail : ℝ) - 1
      else -(binaryHolderTailCoeff : ℝ) * (binaryVorticityTail : ℝ)) ∈
        Set.Icc low.toReal high.toReal) :
    (if exponent then -(7 / 6 : ℝ) else 1 / 30) ∈ Set.Icc low.toReal high.toReal := by
  let base : Model FloatFormat.binary64 := Model.ofNatBits (holderDerivativeFloorWord exponent)
  have hb : base.isFinite = true := by cases exponent <;> decide +kernel
  have hn : base.nextUp.isFinite = true := by cases exponent <;> decide +kernel
  have hq : base.toRat? = some (if exponent then (-5254199565265579 / 2^52 : ℚ)
      else 4803839602528529 / 2^57) := by cases exponent <;> decide +kernel
  have hs : base.nextUp.toRat? = some (if exponent then (-2627099782632789 / 2^51 : ℚ)
      else 2401919801264265 / 2^56) := by cases exponent <;> decide +kernel
  apply Model.mem_Icc_of_common_adjacent_gap hb hn hl hu _ _ hi <;>
    rw [Model.Algebraic.toReal_of_toRat?_eq_some hq,
      Model.Algebraic.toReal_of_toRat?_eq_some hs] <;>
    cases exponent <;> norm_num [Set.mem_Ioo, binaryHolderTailCoeff, binaryVorticityTail]

/-- The ordinary upper derivative branch for the vorticity weight, with a common radial
lower endpoint and the directional cosine of the actual cell. -/
theorem abs_partialDeriv_vorticityWeight_le {x : ℝ^2} (axis : Fin 2) {lower cosine : ℝ}
    (hl : 0 < lower) (hr : lower ≤ ‖x‖) (hc : |x axis| / ‖x‖ ≤ cosine) :
    |partialDeriv axis (holderWeight 0) x| ≤ cosine *
      (2 * lower ^ (-3 : ℝ) + 1 / 4 * lower ^ (-(3 / 2) : ℝ) +
        1 / 30 * lower ^ (-(7 / 6) : ℝ)) := by
  have hp := hl.trans_le hr
  have hx := norm_pos_iff.mp hp
  have shift (a : ℝ) : ‖x‖ ^ (a - 2) = ‖x‖ ^ (a - 1) / ‖x‖ := by
    rw [← Real.rpow_sub_one hp.ne']; congr 1; ring
  let cost := fun r : ℝ ↦ 2 * r ^ (-3 : ℝ) + 1 / 4 * r ^ (-(3 / 2) : ℝ) +
    1 / 30 * r ^ (-(7 / 6) : ℝ)
  have ident : partialDeriv axis (holderWeight 0) x = -(x axis / ‖x‖) * cost ‖x‖ := by
    unfold partialDeriv
    rw [(hasFDerivAt_holderWeight 0 hx).fderiv, Fin.sum_univ_four]
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial, shift]
    norm_num [holderWeightCoeff, holderWeightExponent, cost]; ring
  have mono (a : ℝ) (ha : a ≤ 0) := Real.rpow_le_rpow_of_nonpos hl hr ha
  have hcost : cost ‖x‖ ≤ cost lower := by
    dsimp only [cost]
    linarith only [mono (-3) (by norm_num), mono (-(3 / 2)) (by norm_num),
      mono (-(7 / 6)) (by norm_num)]
  have hpos : 0 ≤ cost ‖x‖ := by dsimp [cost]; positivity
  rw [ident, abs_mul, abs_neg, abs_div, abs_of_nonneg (norm_nonneg x), abs_of_nonneg hpos]
  exact mul_le_mul hc hcost hpos ((div_nonneg (abs_nonneg _) hp.le).trans hc)

/-- Above the cutoff, the binary value price at the lower radius bounds the entire exact
vorticity weight, not just its mildest power. -/
theorem holderWeight_zero_le_binary_cell {x : ℝ^2} {lower : ℝ}
    (hcut : (signedSlopeComparisonRadius : ℝ) ≤ lower) (hr : lower ≤ ‖x‖) :
    holderWeight 0 x ≤ lower ^ (-2 : ℝ) + 1 / 2 * lower ^ (-(1 / 2) : ℝ) +
      (binaryHolderTailCoeff : ℝ) * lower ^ (binaryVorticityTail : ℝ) := by
  have hl : 0 < lower := lt_of_lt_of_le (by norm_num [signedSlopeComparisonRadius]) hcut
  have mono (a : ℝ) (ha : a ≤ 0) := Real.rpow_le_rpow_of_nonpos hl hr ha
  rw [holderWeight_zero_eq]
  linarith only [mono (-2) (by norm_num), mono (-(1 / 2)) (by norm_num),
    mono (-(1 / 6)) (by norm_num), exact_holder_tail_mass_le hcut]

/-- The direct height and increment of one normalized mode use the same finite weight jets
and the same segment. This pays both terms of the product rule without nodal data. -/
theorem vorticityWeightedMode_direct_prices (axis : Fin 2) (base : ℝ^2) (mode : ℝ^2 → ℝ)
    {s t lower cosine amp slope : ℝ} (hcut : (signedSlopeComparisonRadius : ℝ) ≤ lower)
    {cl cu pl pu : Model FloatFormat.binary64}
    (hcl : cl.isFinite = true) (hcu : cu.isFinite = true)
    (hpl : pl.isFinite = true) (hpu : pu.isFinite = true)
    (hcoef : -(binaryHolderTailCoeff : ℝ) * (binaryVorticityTail : ℝ) ∈
      Set.Icc cl.toReal cu.toReal)
    (hpow : (binaryVorticityTail : ℝ) - 1 ∈ Set.Icc pl.toReal pu.toReal)
    (hjet : ∀ u ∈ Set.uIcc s t, let x := coordinateLine axis base u
      lower ≤ ‖x‖ ∧ |x axis| / ‖x‖ ≤ cosine ∧ DifferentiableAt ℝ mode x ∧
      |mode x| ≤ amp ∧ |partialDeriv axis mode x| ≤ slope) :
    let field := fun x ↦ mode x * holderWeight 0 x
    let height := lower ^ (-2 : ℝ) + 1 / 2 * lower ^ (-(1 / 2) : ℝ) +
      (binaryHolderTailCoeff : ℝ) * lower ^ (binaryVorticityTail : ℝ)
    let gradient := cosine * (2 * lower ^ (-3 : ℝ) + 1 / 4 * lower ^ (-(3 / 2) : ℝ) +
      cu.toReal * max (lower ^ pl.toReal) (lower ^ pu.toReal))
    (∀ u ∈ Set.uIcc s t, |field (coordinateLine axis base u)| ≤ amp * height) ∧
      |field (coordinateLine axis base t) - field (coordinateLine axis base s)| ≤
        (slope * height + amp * gradient) * |t - s| := by
  intro field height gradient
  have hl : 0 < lower := lt_of_lt_of_le (by norm_num [signedSlopeComparisonRadius]) hcut
  have hC := (holderDerivativeParameter_mem_interval false hcl hcu hcoef).2
  have he := holderDerivativeParameter_mem_interval true hpl hpu hpow
  change (1 / 30 : ℝ) ≤ cu.toReal at hC
  change pl.toReal ≤ -(7 / 6 : ℝ) ∧ -(7 / 6 : ℝ) ≤ pu.toReal at he
  have hP : lower ^ (-(7 / 6) : ℝ) ≤ max (lower ^ pl.toReal) (lower ^ pu.toReal) := by
    rcases le_total lower 1 with h | h
    · exact (Real.rpow_le_rpow_of_exponent_ge hl h he.1).trans (le_max_left ..)
    · exact (Real.rpow_le_rpow_of_exponent_le h he.2).trans (le_max_right ..)
  constructor
  · intro u hu
    obtain ⟨hr, _, _, ha, _⟩ := hjet u hu
    have hx := norm_pos_iff.mp (hl.trans_le hr)
    rw [show field _ = mode _ * holderWeight 0 _ from rfl, abs_mul,
      abs_of_nonneg (holderWeight_pos 0 hx).le]
    exact mul_le_mul ha (holderWeight_zero_le_binary_cell hcut hr) (holderWeight_pos 0 hx).le
      ((abs_nonneg _).trans ha)
  apply PDE.Analysis.abs_sub_le_of_partialDeriv_le_coordinateLine
    (f := fun x ↦ mode x * holderWeight 0 x) axis base (s := s) (t := t)
  · intro u hu
    obtain ⟨hr, _, hd, _⟩ := hjet u hu
    exact hd.mul (hasFDerivAt_holderWeight 0 (norm_pos_iff.mp (hl.trans_le hr))).differentiableAt
  · intro u hu
    obtain ⟨hr, hc, hd, ha, hs⟩ := hjet u hu
    have hx := norm_pos_iff.mp (hl.trans_le hr)
    rw [partialDeriv_mul hd (hasFDerivAt_holderWeight 0 hx).differentiableAt]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (holderWeight_pos 0 hx).le]
    have hc0 := (div_nonneg (abs_nonneg _) (norm_nonneg _)).trans hc
    have tail := mul_le_mul hC hP (Real.rpow_pos_of_pos hl _).le
      ((by norm_num : (0 : ℝ) ≤ 1 / 30).trans hC)
    have hgrad := (abs_partialDeriv_vorticityWeight_le axis hl hr hc).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) tail) hc0)
    exact add_le_add (mul_le_mul hs (holderWeight_zero_le_binary_cell hcut hr)
      (holderWeight_pos 0 hx).le ((abs_nonneg _).trans hs))
      (mul_le_mul ha hgrad (abs_nonneg _) ((abs_nonneg _).trans ha))

end Boussinesq.BoundaryBlowup
