/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.DensityAlgebra
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.DensityAlgebra
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover

/-!
# The refined derivative density on an explicit origin collar

Eighty checked canonical velocity cells give narrow derivative ranges on
`[0, 1/10]`. The mean value theorem gives the same ranges for the profile and
velocity divided by `x`. Evaluating the regularized density then proves the
weighted `-1/4` bound throughout the punctured collar.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.2, the bound `S₁ < -0.25` of (8.28).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.DensityOrigin

open Profiles Certificates.Residual Set CAS.Continuum RationalInterval
open Nonlocal.Canonical.ReserveCells
open Profiles.NonlinearWeightBounds _root_.DeGregorio.LinearStability

local notation "C" => RationalInterval.const

/-- The complete origin collar, including its limiting endpoint. -/
def coordinate : RationalInterval := ⟨⟨0, 1 / 10⟩, by norm_num⟩

/-- A common enclosure for `f'` and `f/x` on the collar. -/
def profileSlope : RationalInterval := ⟨⟨-1001 / 1000, -99 / 100⟩, by norm_num⟩

/-- A common enclosure for `u'` and `u/x` on the collar. -/
def velocitySlope : RationalInterval := ⟨⟨179 / 50, 18 / 5⟩, by norm_num⟩

/-- All eighty canonical whole-cell ranges lie in the stated slope intervals. -/
private theorem slopes_checked : ∀ j : Fin 80,
    let i : Fin 8000 := ⟨j.val, by omega⟩
    profileSlope.lo ≤ (inputs i).p.lo ∧ (inputs i).p.hi ≤ profileSlope.hi ∧
      velocitySlope.lo ≤ (inputs i).v.lo ∧ (inputs i).v.hi ≤ velocitySlope.hi := by
  cega [fast]

/-- The squared support gap remains positive on the closed origin collar. -/
def gap : RationalInterval := (C 100).sub (coordinate.powNat 2)

/-- The normalized transport interval encloses both `c+u'` and `c+u/x`. -/
def transportSlope : RationalInterval := normalization.add velocitySlope

/-- The complete normalized derivative density, after cancellation of origin poles. -/
def density : RationalInterval :=
  let reaction := (C (1 / 2)).mul transportSlope
  let profileTerm := (C (1 / 2)).mul
    (divPositiveOrZero (transportSlope.mul profileSlope.neg) profileSlope.neg)
  let supportTerm := divPositiveOrZero (transportSlope.mul (coordinate.powNat 2)) gap
  let hardyTerm := divPositiveOrZero ((C (1000 / 9)).mul profileSlope.neg) gap
  (((reaction.sub profileTerm).sub reaction).sub supportTerm).add (C (1 / 60)) |>.add
    hardyTerm

/-- Every reciprocal used in the normalized density has a positive denominator. -/
private theorem denominators_pos : 0 < profileSlope.neg.lo ∧ 0 < gap.lo := by
  cega [fast]

/-- The exact rational density enclosure is strictly below `-1/4`. -/
private theorem density_hi_lt : density.hi < -1 / 4 := by
  cega [fast]

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₂" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)

private theorem interior {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 10)) :
    x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩

/-- The checked slope bounds hold at every positive point of the explicit collar. -/
private theorem derivatives_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 10)) :
    profileSlope.MemReal (deriv f₀ x) ∧ velocitySlope.MemReal (deriv u₀ x) := by
  have hblock : x ∈ Icc (((0 : ℕ) : ℝ) / 800) (((0 + 80 : ℕ) : ℝ) / 800) := by
    norm_num
    exact ⟨hx.1.le, hx.2⟩
  obtain ⟨i, _, hi, hcell⟩ :=
    exists_cell_mem_block (base := 0) (count := 80) (by norm_num) (by norm_num) hblock
  have hcheck := slopes_checked ⟨i.val, hi⟩
  have hp := (inputs_jets_sound i (interior hx) hcell).2.1
  exact ⟨memReal_of_bounds hcheck.1 hcheck.2.1 hp,
    memReal_of_bounds hcheck.2.2.1 hcheck.2.2.2
      (Nonlocal.Canonical.Convolution.firstCell_sound i (by omega) hcell)⟩

/-- The exact vanishing of the profile at zero gives the regular profile quotient. -/
private theorem profile_div_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 10)) :
    profileSlope.MemReal (f₀ x / x) := by
  have hs : Icc 0 x ⊆ Ioo (-10 : ℝ) 10 := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2, hx.2]
  have hreg := contDiffOn_two_interpolatedProfile_exactSlopes
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f₀ hx.1
    (hreg.continuousOn.mono hs)
    ((hreg.differentiableOn (by norm_num)).mono
      (Ioo_subset_Icc_self.trans hs))
  have h := (derivatives_mem ⟨hy.1, hy.2.le.trans hx.2⟩).1
  simpa only [he, (odd_interpolatedProfile exactSlopes).map_zero, sub_zero] using h

/-- The odd velocity has the same quotient range as its checked first derivative. -/
private theorem velocity_div_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 10)) :
    velocitySlope.MemReal (u₀ x / x) := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope u₀ hx.1
    (contDiff_one_interpolatedVelocity exactSlopes).continuous.continuousOn
    (fun z _ ↦
      (hasDerivAt_interpolatedVelocity exactSlopes z).differentiableAt.differentiableWithinAt)
  have h := (derivatives_mem ⟨hy.1, hy.2.le.trans hx.2⟩).2
  simpa only [he, interpolatedVelocity_zero, sub_zero] using h

/-- The rational density enclosure contains the normalized S₁ density. -/
private theorem density_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 10)) :
    density.MemReal (Refined.derivativeDensity D₂ ψ x / ψ x) := by
  have hX : coordinate.MemReal x := by
    simpa only [coordinate, MemReal, Rat.cast_zero, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using And.intro hx.1.le hx.2
  have hgap := sub_sound (memReal_const 100) (powNat_sound hX 2)
  have hT := add_sound normalization_sound (velocity_div_mem hx)
  have hV := add_sound normalization_sound (derivatives_mem hx).2
  have hP := neg_sound (profile_div_mem hx)
  have hF := neg_sound (derivatives_mem hx).1
  have h := add_sound (add_sound
    (sub_sound (sub_sound (sub_sound
      (mul_sound (memReal_const (1 / 2)) hV)
      (mul_sound (memReal_const (1 / 2))
        (divPositiveOrZero_sound denominators_pos.1 (mul_sound hT hF) hP)))
      (mul_sound (memReal_const (1 / 2)) hT))
      (divPositiveOrZero_sound denominators_pos.2 (mul_sound hT (powNat_sound hX 2)) hgap))
    (memReal_const (1 / 60)))
    (divPositiveOrZero_sound denominators_pos.2 (mul_sound (memReal_const (1000 / 9)) hP) hgap)
  change density.MemReal _ at h
  convert h using 1
  rw [derivativeDensity_div_weight_eq_origin (interior hx)]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The refined density satisfies the paper bound throughout `0 < x ≤ 1/10`. -/
theorem derivativeDensity_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 10)) :
    Refined.derivativeDensity D₂ ψ x ≤ -(1 / 4 : ℝ) * ψ x := by
  apply derivativeDensity_le_of_div_weight_le (interior hx)
  have h : (density.hi : ℝ) < ((-1 / 4 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr density_hi_lt
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat] at h
  exact ((density_mem hx).2.trans_lt h).le

end

end DeGregorio.Stability.Refined.Canonical.DensityOrigin
