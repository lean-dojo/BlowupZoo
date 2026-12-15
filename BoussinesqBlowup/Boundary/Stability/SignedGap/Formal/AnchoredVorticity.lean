module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.OutputWeight

/-!
# The complete modified vorticity increment at an anchored price

## Motivation
Can the local temperature allowance pay the nonlocal output-weight error in the same row?

## The idea
Split the physical modified operator into its local and nonlocal increments. Convert the latter
from the binary output weight. Only their sum must fit; the cost of this conversion need not
come from the final strict margin if the local operand already pays for it.

## Main results
* `FrozenProfile.modifiedVorticityIncrement_le_of_binary` (family): the full linear increment
  with the printed weight fits the unchanged sum of the two source operands.

## Relations
Uses `modifiedBadTerm_mul_holderWeight` and `nonlocalVorticityIncrement_le_binary` for (D.16).

## What stays open
The actual calibrated prices in both anchored splits, both direct competitors and the signed row.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open FloatLib.Floats.Formats.BinaryInterchange

/-- Bound the printed increment of the whole modified linear vorticity forcing by the sum of a
binary nonlocal price and a local allowance. Surplus in that allowance can pay the output-weight
conversion on both physical heights, without enlarging either source operand. -/
theorem FrozenProfile.modifiedVorticityIncrement_le_of_binary (profile : FrozenProfile)
    (approx : VelocityApproximation) (state : PerturbationState) (stream : ℝ^2 → ℝ)
    {x z : ℝ^2} (hx : 1 / 1024 ≤ ‖x‖) (hz : 1 / 1024 ≤ ‖z‖)
    (scale : ℝ) {gap binaryPrice localPrice allowance : ℝ} (hg : 0 ≤ gap) :
    let raw := fun p ↦ scale * (velocityTerm (profile.modifiedRemainder approx state.omega stream)
      0 profile.state).component 0 p
    let coupling := fun p ↦ scale * (state.eta p * holderWeight 0 p)
    let forcing := fun p ↦ scale * ((profile.modifiedBadTerm approx state stream).omega p *
      holderWeight 0 p)
    gap * |raw x * binaryHolderWeightZero x - raw z * binaryHolderWeightZero z| ≤ binaryPrice →
    gap * |coupling x - coupling z| ≤ localPrice →
    localPrice + gap * ((|raw x| + |raw z|) * (2 * Model.unitRoundoffAt .binary64)) ≤ allowance →
    gap * |forcing x - forcing z| ≤ binaryPrice + allowance := by
  intro raw coupling forcing binary localBound paid
  let nonlocalPart := fun p ↦ scale * profile.nonlocalSum approx state.omega stream 0 p
  have assemble (p : ℝ^2) (hp : 1 / 1024 ≤ ‖p‖) : forcing p = coupling p + nonlocalPart p := by
    have ne := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 1024) hp)
    change scale * ((profile.modifiedBadTerm approx state stream).component 0 p *
      holderWeight 0 p) = _
    rw [profile.modifiedBadTerm_mul_holderWeight approx state stream 0 ne,
      ← profile.numericalCoupling_mul_holderWeight state 0 ne, mul_add]
    rfl
  have converted : gap * |nonlocalPart x - nonlocalPart z| ≤ binaryPrice +
      gap * ((|raw x| + |raw z|) * (2 * Model.unitRoundoffAt .binary64)) :=
    profile.nonlocalVorticityIncrement_le_binary approx state.omega stream hx hz scale hg binary
  rw [assemble x hx, assemble z hz, add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hg).trans ?_
  rw [mul_add]; linarith only [localBound, converted, paid]

end Boussinesq.BoundaryBlowup
