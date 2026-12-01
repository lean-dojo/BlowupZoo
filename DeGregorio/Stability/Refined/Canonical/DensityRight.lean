/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.DensityAlgebra
public import DeGregorio.Stability.Refined.Canonical.DensityRightJets
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.DensityAlgebra
public meta import DeGregorio.Stability.Refined.Canonical.DensityRightJets

/-!
# The refined derivative density near the support endpoint

Both the profile and normalized transport vanish at ten. Dividing these
functions by `x-10` before interval evaluation removes the endpoint
singularity. The checked derivative and secant ranges then prove the weighted `-1/4` bound on
`9.98 ≤ x < 10`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.2, the bound `S₁ < -0.25` of (8.28).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.DensityRight

open Profiles Set CAS.Continuum RationalInterval
open Nonlocal.Canonical.ReserveCells _root_.DeGregorio.LinearStability

local notation "C" => RationalInterval.const

/-- The signed distance to the support endpoint. -/
def distance : RationalInterval := coordinate.sub (C 10)

/-- The positive factor `x+10` in the support gap. -/
def positiveDistance : RationalInterval := coordinate.add (C 10)

/-- The endpoint transport secant, including the fixed normalization. -/
def transportSlope : RationalInterval := normalization.add velocitySlope

/-- The normalized density with the support zero factored out before evaluation. -/
def density : RationalInterval :=
  let reaction := (C (1 / 2)).mul transportSlope
  let profileTerm := (C (1 / 2)).mul
    (divPositiveOrZero (transportSlope.mul profileSlope) profileSlope)
  let originTerm := (C (1 / 2)).mul
    (divPositiveOrZero (transportSlope.mul distance) coordinate)
  let supportTerm := divPositiveOrZero (transportSlope.mul coordinate) positiveDistance
  let hardyTerm := divPositiveOrZero ((C (1000 / 9)).mul profileSlope)
    (coordinate.mul positiveDistance)
  ((((reaction.sub profileTerm).sub originTerm).add supportTerm).add
    (C (1 / 60))).add hardyTerm

/-- All four denominators in the right density calculation are strictly positive. -/
private theorem denominators_pos :
    0 < profileSlope.lo ∧ 0 < coordinate.lo ∧ 0 < positiveDistance.lo ∧
      0 < (coordinate.mul positiveDistance).lo := by
  cega [fast]

/-- The right collar has a strict rational reserve below the required density bound. -/
private theorem density_hi_lt : density.hi < -1 / 4 := by
  cega [fast]

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₂" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)

/-- Factoring the support zero gives an exact formula with bounded endpoint secants. -/
private theorem derivativeDensity_div_weight_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    Refined.derivativeDensity D₂ ψ x / ψ x =
      (c₀ + deriv u₀ x) / 2 -
        (c₀ + (u₀ x - u₀ 10) / (x - 10)) / (f₀ x / (x - 10)) * deriv f₀ x / 2 -
        (c₀ + (u₀ x - u₀ 10) / (x - 10)) * (x - 10) / x / 2 +
        (c₀ + (u₀ x - u₀ 10) / (x - 10)) * x / (x + 10) +
        1 / 60 + (1000 / 9 : ℝ) * (f₀ x / (x - 10)) / (x * (x + 10)) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hf : f₀ x ≠ 0 := (interpolatedProfile_exactSlopes_neg hx).ne
  have hm : x - 10 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hsq : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  rw [derivativeDensity_div_weight_eq_origin hx]
  cas

/-- The interval calculation encloses the normalized density throughout the collar. -/
private theorem density_mem {x : ℝ} (hx : x ∈ Ico (499 / 50 : ℝ) 10) :
    density.MemReal (Refined.derivativeDensity D₂ ψ x / ψ x) := by
  have hX : coordinate.MemReal x := by
    simpa only [coordinate, MemReal, Rat.cast_div, Rat.cast_ofNat]
      using And.intro hx.1 hx.2.le
  have hR := sub_sound hX (memReal_const 10)
  have hH := add_sound hX (memReal_const 10)
  have hT := add_sound normalization_sound (velocity_secant_mem hx)
  have hV := add_sound normalization_sound (derivatives_mem hx).2
  have hP := profile_div_mem hx
  have hF := (derivatives_mem hx).1
  have h := add_sound (add_sound (add_sound
    (sub_sound (sub_sound
      (mul_sound (memReal_const (1 / 2)) hV)
      (mul_sound (memReal_const (1 / 2))
        (divPositiveOrZero_sound denominators_pos.1 (mul_sound hT hF) hP)))
      (mul_sound (memReal_const (1 / 2))
        (divPositiveOrZero_sound denominators_pos.2.1 (mul_sound hT hR) hX)))
      (divPositiveOrZero_sound denominators_pos.2.2.1 (mul_sound hT hX) hH))
    (memReal_const (1 / 60)))
    (divPositiveOrZero_sound denominators_pos.2.2.2
      (mul_sound (memReal_const (1000 / 9)) hP) (mul_sound hX hH))
  change density.MemReal _ at h
  convert h using 1
  rw [derivativeDensity_div_weight_eq ⟨by linarith [hx.1], hx.2⟩]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The refined density satisfies the paper bound on the entire right collar. -/
theorem derivativeDensity_le {x : ℝ} (hx : x ∈ Ico (499 / 50 : ℝ) 10) :
    Refined.derivativeDensity D₂ ψ x ≤ -(1 / 4 : ℝ) * ψ x := by
  apply derivativeDensity_le_of_div_weight_le ⟨by linarith [hx.1], hx.2⟩
  have h : (density.hi : ℝ) < ((-1 / 4 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr density_hi_lt
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] at h
  exact ((density_mem hx).2.trans_lt h).le

end

end DeGregorio.Stability.Refined.Canonical.DensityRight
