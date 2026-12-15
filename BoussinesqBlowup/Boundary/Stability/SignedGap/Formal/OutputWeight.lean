module

public import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.BinaryPrices
public import BoussinesqBlowup.Boundary.Stability.HolderLinear
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
import Upstream.PDEAtlas.Analysis.Approximation.PowerExponentError

/-!
# The output weight of the signed nonlocal vorticity increment

## Motivation
What does it cost to replace the writer's outer weight after the two velocity products are added?

## The idea
The leading two powers cancel. Bound the change of the mild tail in the exponent, including at
unbounded radius. Pay the resulting absolute error on the signed sum at each endpoint.

## Main results
* `abs_vorticityOutputWeight_sub_binary` (family): an absolute error of two binary64 unit roundoffs.
* `FrozenProfile.nonlocalVorticityIncrement_le_binary` (family): the price at the two endpoints.
* `FrozenProfile.abs_vorticityVelocity_le_of_productHeights` (family): reuse the factor heights.

## Relations
Uses `abs_rpow_sub_rpow_le_log_step` and `velocityTerm_zero_state_mul_holderWeight` for (D.16).

## What stays open
The corrected factor enclosures, the source normalization and the accepted same-bin margin.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- Outside the innermost tested abscissa the two output weights differ by at most two unit
roundoffs, in absolute units. This compares exact functions, not their interval evaluations. -/
theorem abs_vorticityOutputWeight_sub_binary {point : ℝ^2} (floor : 1 / 1024 ≤ ‖point‖) :
    |holderWeight 0 point - binaryHolderWeightZero point| ≤ 2 * Model.unitRoundoffAt .binary64 := by
  let radius := ‖point‖
  have positive : 0 < radius := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1024) floor
  have bound (power : ℝ) (lower : -(1 / 6 : ℝ) ≤ power) (upper : power ≤ -(1 / 7 : ℝ)) :
      radius ^ power ≤ 4 ∧ radius ^ power * |Real.log radius| ≤ 40 := by
    rcases le_total radius 1 with inner | outer
    · have small : (4 : ℝ) ^ (-6 : ℝ) ≤ radius := le_trans (by norm_num) floor
      have height : radius ^ power ≤ 4 := calc
        _ ≤ radius ^ (-(1 / 6 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge positive inner lower
        _ ≤ ((4 : ℝ) ^ (-6 : ℝ)) ^ (-(1 / 6 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) small (by norm_num)
        _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      have low : (2 : ℝ) ^ (-10 : ℝ) ≤ radius := by convert floor using 1; norm_num
      have logs := Real.log_le_log (by positivity) low
      rw [Real.log_rpow (by norm_num)] at logs
      have logCap : |Real.log radius| ≤ 10 := by
        rw [abs_of_nonpos (Real.log_nonpos positive.le inner)]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact ⟨height, (mul_le_mul height logCap (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
    · have height := Real.rpow_le_rpow_of_exponent_le outer upper
      have decay := Real.rpow_le_one_of_one_le_of_nonpos outer (show power ≤ 0 by linarith)
      have logCap := Real.log_le_rpow_div positive.le (by norm_num : (0 : ℝ) < 1 / 7)
      rw [abs_of_nonneg (Real.log_nonneg outer)]
      refine ⟨decay.trans (by norm_num), ?_⟩
      calc
        radius ^ power * Real.log radius ≤
            radius ^ (-(1 / 7 : ℝ)) * (radius ^ (1 / 7 : ℝ) / (1 / 7)) :=
          mul_le_mul height logCap (Real.log_nonneg outer) (Real.rpow_nonneg positive.le _)
        _ ≤ 40 := by rw [← mul_div_assoc, ← Real.rpow_add positive]; norm_num
  have printed := bound (-(1 / 6)) le_rfl (by norm_num)
  have binary := bound (binaryVorticityTail : ℝ) (by norm_num [binaryVorticityTail])
    (by norm_num [binaryVorticityTail])
  have logCap : max (radius ^ (-(1 / 6 : ℝ))) (radius ^ (binaryVorticityTail : ℝ)) *
      |Real.log radius| ≤ 40 := by
    rw [max_mul_of_nonneg _ _ (abs_nonneg _)]; exact max_le printed.2 binary.2
  have step := PDE.Analysis.abs_rpow_sub_rpow_le_log_step positive (-(1 / 6)) binaryVorticityTail
  rw [abs_mul, ← mul_assoc] at step
  have error := PDE.Analysis.abs_mul_sub_mul_le_of_le
    (le_refl |(1 / 5 : ℝ) - binaryHolderTailCoeff|)
    (step.trans (mul_le_mul_of_nonneg_right logCap (abs_nonneg _)))
    (le_refl |(binaryHolderTailCoeff : ℝ)|)
    ((abs_of_nonneg (Real.rpow_nonneg positive.le _)).le.trans printed.1)
  rw [holderWeight_zero_eq, binaryHolderWeightZero, radialPrice, add_sub_add_left_eq_sub]
  exact error.trans (by norm_num [binaryHolderTailCoeff, binaryVorticityTail,
    Model.unitRoundoffAt_eq, FloatFormat.binary64])

/-- Convert an increment of the two corrected velocity products together. The two endpoint
heights are of their signed physical sum; no division by this sum or comparison of auxiliary
velocity weights is needed. The source price must already be in the chosen constant scale. -/
theorem FrozenProfile.nonlocalVorticityIncrement_le_binary (profile : FrozenProfile)
    (approx : VelocityApproximation) (vorticity stream : ℝ^2 → ℝ) {x z : ℝ^2}
    (hx : 1 / 1024 ≤ ‖x‖) (hz : 1 / 1024 ≤ ‖z‖) (scale : ℝ) {gap price : ℝ} (hg : 0 ≤ gap) :
    let raw := fun p ↦ scale * (velocityTerm (profile.modifiedRemainder approx vorticity stream)
      0 profile.state).component 0 p
    gap * |raw x * binaryHolderWeightZero x - raw z * binaryHolderWeightZero z| ≤ price →
    gap * |scale * profile.nonlocalSum approx vorticity stream 0 x -
      scale * profile.nonlocalSum approx vorticity stream 0 z| ≤
        price + gap * ((|raw x| + |raw z|) * (2 * Model.unitRoundoffAt .binary64)) := by
  intro raw archived
  have ident (p : ℝ^2) (hp : 1 / 1024 ≤ ‖p‖) :
      scale * profile.nonlocalSum approx vorticity stream 0 p = raw p * holderWeight 0 p := by
    have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1024) hp)
    dsimp only [raw]; rw [mul_assoc, profile.velocityTerm_zero_state_mul_holderWeight _ _ hn]; rfl
  have endpoint (p : ℝ^2) (hp : 1 / 1024 ≤ ‖p‖) :
      |raw p * (holderWeight 0 p - binaryHolderWeightZero p)| ≤
        |raw p| * (2 * Model.unitRoundoffAt .binary64) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_vorticityOutputWeight_sub_binary hp) (abs_nonneg _)
  rw [ident x hx, ident z hz]
  have split : raw x * holderWeight 0 x - raw z * holderWeight 0 z =
      (raw x * binaryHolderWeightZero x - raw z * binaryHolderWeightZero z) +
      (raw x * (holderWeight 0 x - binaryHolderWeightZero x) -
       raw z * (holderWeight 0 z - binaryHolderWeightZero z)) := by ring
  rw [split, add_mul]
  have errors := (abs_sub _ _).trans (add_le_add (endpoint x hx) (endpoint z hz))
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl errors)) hg).trans ?_
  rw [mul_add]; exact add_le_add archived le_rfl

/-- The two factor heights already used in the product increment also bound its unweighted
endpoint value. Any nonzero auxiliary velocity weights cancel; only the positive output weight
remains in the denominator. The scale on the velocity cap must be the scale on the target. -/
theorem FrozenProfile.abs_vorticityVelocity_le_of_productHeights (profile : FrozenProfile)
    (velocity : VelocityComponent → ℝ^2 → ℝ) (point : ℝ^2) (scale weight : ℝ) (hw : 0 < weight)
    (aux capV capP : Fin 2 → ℝ) (hn : ∀ idx, aux idx ≠ 0) :
    let comp : Fin 2 → VelocityComponent := ![.u, .v]
    (∀ idx, |scale * (aux idx * velocity (comp idx) point)| ≤ capV idx) →
    (∀ idx, |profile.profileFactor 0 (comp idx) point * weight / aux idx| ≤ capP idx) →
    |scale * (velocityTerm velocity 0 profile.state).component 0 point| ≤
      (∑ idx, capV idx * capP idx) / weight := by
  intro comp hv hp
  apply (le_div_iff₀ hw).2
  have terms : (velocityTerm velocity 0 profile.state).component 0 point =
      ∑ idx : Fin 2, velocity (comp idx) point * profile.profileFactor 0 (comp idx) point := by
    rw [profile.velocityTerm_zero_state_component]
    simp [comp, velocityComponents, Fin.sum_univ_two, Fin.sum_univ_five,
      FrozenProfile.profileFactor]
  have weighted : scale * (velocityTerm velocity 0 profile.state).component 0 point * weight =
      ∑ idx, (scale * (aux idx * velocity (comp idx) point)) *
        (profile.profileFactor 0 (comp idx) point * weight / aux idx) := by
    rw [terms, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun idx _ ↦ by field_simp [hn idx]
  calc
    _ = |∑ idx, (scale * (aux idx * velocity (comp idx) point)) *
        (profile.profileFactor 0 (comp idx) point * weight / aux idx)| := by
      rw [← weighted, abs_mul (_ * _) weight, abs_of_pos hw]
    _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hv idx) (hp idx) (abs_nonneg _) ((abs_nonneg _).trans (hv idx)))

end Boussinesq.BoundaryBlowup
