module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import BoussinesqBlowup.Boundary.Stability.StrainForcing
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Conversion
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Reusing the binary denominator for the first gradient

## Motivation
Can the same positive cell denominator price both angular factors in the frozen strain integral?

## The idea
Rounding the leading coefficient down pays for three coefficients rounding up and for a small
change in the last power. On the unit disk convexity in the exponent bounds that last loss even
arbitrarily close to the origin. Expanding the physical weight identifies the radial sum.

## Main results
* `etaStoredMass_lt_printed` (all): a strict uniform reserve for the rounded radial sum.
* `inv_strainWeight_le_eta_cell` (family): any positive lower enclosure of that sum pays for
  the physical inverse weight throughout its cell in the unit disk.

## Relations
Uses `decayCoeff`, `decayExponent` and FloatLib nearest rounding. The resulting reciprocal bound
supplies the radial factor for both moments in `lintegral_frozen_stretch_le_two_moments`.

## What stays open
No cell enclosure or aggregate stretching margin for the constructed profile is assumed verified.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

namespace EtaMass

open FloatLib.Floats.Formats.BinaryInterchange

local notation "printed" => (decayCoeff 1)
local notation "rounded" => (fun val : ℚ ↦ Model.ofRat FloatFormat.binary64 val)

/-- The numerical coefficient: round each factor, then round their product. -/
def etaCoefficientWord (index : Fin 5) : Model FloatFormat.binary64 :=
  (rounded (printed index / etaDecayMultiplier)).mul (rounded etaDecayMultiplier)

/-- Exact rational value of the rounded coefficient; `massWords_finite` excludes the fallback. -/
abbrev coeff (index : Fin 5) := (etaCoefficientWord index).toRat?.getD 0
/-- Raw radial exponent of the third term before regularization. -/
abbrev middle := (rounded (decayExponent 1 2 - 1 / 2)).toRat?.getD 0
/-- The last exponent is formed by doubling a rounded half-exponent. -/
abbrev last := ((rounded 2).mul (rounded (decayExponent 1 4 / 2))).toRat?.getD 0
/-- Fraction of the chord from the printed final exponent to zero. -/
abbrev part : ℚ := (decayExponent 1 4 - last) / (3 + decayExponent 1 4)

/-- All five products and both exponents decode to finite rationals. -/
theorem massWords_finite : (∀ index, (etaCoefficientWord index).toRat?.isSome = true) ∧
    (rounded (decayExponent 1 2 - 1 / 2)).toRat?.isSome = true ∧
    ((rounded 2).mul (rounded (decayExponent 1 4 / 2))).toRat?.isSome = true := by decide +kernel

/-- Regularized radial weight with the binary64 coefficients and exponents of option five. -/
def etaStoredMass (radius angular : ℝ) : ℝ :=
  (coeff 0 : ℝ) + coeff 1 * radius + coeff 2 * radius ^ (3 + (middle : ℝ)) +
    angular * (coeff 3 * radius ^ (11 / 4 : ℝ) + coeff 4 * radius ^ (3 + (last : ℝ)))

/-- On the unit disk the leading coefficient pays for all rounding losses, with a uniform
strict reserve. The final power is compared by convex interpolation with exponent zero. -/
theorem etaStoredMass_lt_printed {radius angular : ℝ} (hr : 0 < radius) (hu : radius ≤ 1)
    (ha : 0 ≤ angular) (ha1 : angular ≤ 1) :
    etaStoredMass radius angular + 1 / 2 ^ 57 < (printed 0 : ℝ) + printed 1 * radius +
      printed 2 * radius ^ (7 / 3 : ℝ) + angular * (printed 3 * radius ^ (11 / 4 : ℝ) +
        printed 4 * radius ^ (22 / 7 : ℝ)) := by
  have data : (0 : ℝ) ≤ part ∧ (part : ℝ) ≤ 1 ∧ (7 / 3 : ℝ) ≤ 3 + (middle : ℝ) ∧
      3 + (last : ℝ) = (1 - (part : ℝ)) * (22 / 7) ∧ (coeff 1 : ℝ) ≤ printed 1 ∧
      (0 : ℝ) ≤ coeff 2 ∧ (0 : ℝ) ≤ coeff 4 ∧
      (printed 2 : ℝ) ≤ coeff 2 ∧ (printed 3 : ℝ) ≤ coeff 3 ∧ (printed 4 : ℝ) ≤ coeff 4 ∧
      (coeff 0 : ℝ) + (coeff 2 - printed 2 : ℝ) + (coeff 3 - printed 3 : ℝ) +
        (coeff 4 - printed 4 : ℝ) + coeff 4 * (part : ℝ) + 1 / 2 ^ 57 < printed 0 := by
    have rat : (0 : ℚ) ≤ part ∧ part ≤ 1 ∧ (7 / 3 : ℚ) ≤ 3 + middle ∧
      3 + last = (1 - part) * (22 / 7) ∧ coeff 1 ≤ printed 1 ∧ 0 ≤ coeff 2 ∧ 0 ≤ coeff 4 ∧
      printed 2 ≤ coeff 2 ∧ printed 3 ≤ coeff 3 ∧ printed 4 ≤ coeff 4 ∧
      coeff 0 + (coeff 2 - printed 2) + (coeff 3 - printed 3) + (coeff 4 - printed 4) +
        coeff 4 * part + 1 / 2 ^ 57 < printed 0 := by decide +kernel
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := rat
    refine ⟨by exact_mod_cast r0, by exact_mod_cast r1, ?_, ?_, by exact_mod_cast r4,
      by exact_mod_cast r5, by exact_mod_cast r6, by exact_mod_cast r7, by exact_mod_cast r8,
      by exact_mod_cast r9, ?_⟩
    · have lifted := (Rat.cast_le (K := ℝ)).2 r2
      push_cast at lifted
      exact lifted
    · have lifted := congrArg (Rat.cast : ℚ → ℝ) r3
      push_cast at lifted
      simpa only [part, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat] using lifted
    · have lifted := (Rat.cast_lt (K := ℝ)).2 r10
      push_cast at lifted
      simpa only [part, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat] using lifted
  obtain ⟨hpart, hpart1, hexp, hlast, hone, hpos, htpos, herr2, herr3, herr4, hbudget⟩ := data
  have chord := (convexOn_rpow_left hr).2 (Set.mem_univ (22 / 7 : ℝ)) (Set.mem_univ (0 : ℝ))
    (sub_nonneg.mpr hpart1) hpart (sub_add_cancel 1 _)
  change radius ^ ((1 - (part : ℝ)) * (22/7) + (part : ℝ) * 0) ≤
    (1 - (part : ℝ)) * radius ^ (22/7 : ℝ) + (part : ℝ) * radius ^ (0 : ℝ) at chord
  rw [mul_zero, add_zero, ← hlast, Real.rpow_zero, mul_one] at chord
  have shift : radius ^ (3 + (last : ℝ)) ≤ radius ^ (22/7 : ℝ) + (part : ℝ) := by
    nlinarith only [chord, mul_nonneg hpart (Real.rpow_nonneg hr.le (22/7 : ℝ))]
  have excess {high low val : ℝ} (hle : low ≤ high) (hval : val ≤ 1) :
      high * val ≤ low * val + (high - low) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hval)]
  have ang (expo : ℝ) (he : 0 ≤ expo) : angular * radius ^ expo ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha1 (Real.rpow_nonneg hr.le _)).trans
      (by simpa using Real.rpow_le_one hr.le hu he)
  unfold etaStoredMass
  nlinarith only [hbudget, mul_le_mul_of_nonneg_right hone hr.le,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu hexp) hpos,
    excess herr2 (Real.rpow_le_one hr.le hu (by norm_num : 0 ≤ (7 / 3 : ℝ))),
    excess herr3 (ang (11 / 4) (by norm_num)), excess herr4 (ang (22 / 7) (by norm_num)),
    mul_le_mul_of_nonneg_left shift (mul_nonneg ha htpos),
    mul_le_mul_of_nonneg_right ha1 (mul_nonneg htpos hpart)]

/-- The polynomial on the right is the printed decay weight times its regularizing factor:
three axial terms lose their angular singularity and two radial terms retain the angular factor. -/
theorem etaStoredMass_lt_regularized {point : ℝ^2} (hpoint : point ∈ quadrant)
    (hunit : ‖point‖ ≤ 1) :
    etaStoredMass ‖point‖ (Real.sqrt (|point 0| / ‖point‖)) + 1 / 2 ^ 57 <
      ‖point‖ ^ 3 * Real.sqrt (|point 0| / ‖point‖) * decayWeight 1 point := by
  let radius := ‖point‖
  let ang := Real.sqrt (|point 0| / radius)
  have hx : 0 < |point 0| := abs_pos.mpr hpoint.1.ne'
  have hr : 0 < radius := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hpoint)
  have hcos : |point 0| / radius ≤ 1 := (div_le_one hr).2
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le point 0)
  have hang : ang ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by simpa using hcos)
  have cancel : ang * |point 0| ^ (-(1 / 2) : ℝ) = radius ^ (-(1 / 2) : ℝ) := by
    simp only [ang, Real.sqrt_eq_rpow, Real.div_rpow hx.le hr.le, Real.rpow_neg hx.le,
      Real.rpow_neg hr.le]
    field_simp [(Real.rpow_pos_of_pos hx (1/2 : ℝ)).ne', (Real.rpow_pos_of_pos hr (1/2 : ℝ)).ne']
  have split (expo : ℝ) : radius ^ 3 * ang * (|point 0| ^ (-(1/2) : ℝ) * radius ^ expo) =
      radius ^ (5/2 + expo) := by
    calc _ = radius ^ 3 * (ang * |point 0| ^ (-(1 / 2) : ℝ)) * radius ^ expo := by ring
         _ = _ := by
           rw [cancel, ← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
           norm_num
  have radial (expo : ℝ) : radius ^ 3 * radius ^ expo = radius ^ (3 + expo) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num
  have one := split (-(5/2))
  have two := split (-(3/2))
  have three := split (-(1/6))
  have four := radial (-(1/4))
  have five := radial (1/7)
  norm_num at one two three four five
  apply (etaStoredMass_lt_printed hr hunit (Real.sqrt_nonneg _) hang).trans_eq
  have fourth := congrArg (ang * ·) four
  have fifth := congrArg (ang * ·) five
  dsimp only [ang, radius] at fourth fifth
  rw [Real.sqrt_div (abs_nonneg _)] at fourth fifth
  norm_num [decayWeight, decayCoeff, decayExponent, Fin.sum_univ_two,
    Fin.sum_univ_three, ang, radius] at one two three ⊢
  linarith only [one, two, three, fourth, fifth]

/-- A positive lower enclosure for this same point suffices for either angular moment.
Inverting the larger physical weight can only lower the cost. No origin value is needed. -/
theorem inv_strainWeight_le_eta_cell {point : ℝ^2} (hpoint : point ∈ quadrant)
    (hunit : ‖point‖ ≤ 1) {lower : ℝ} (hl : 0 < lower)
    (hstored : lower ≤ etaStoredMass ‖point‖ (Real.sqrt (|point 0| / ‖point‖))) :
    (strainWeight 1 point)⁻¹ / ‖point‖ ^ 2 ≤ ‖point‖ / lower := by
  have hr := norm_pos_iff.mpr (ne_zero_of_mem_quadrant hpoint)
  have hw := strainWeight_pos 1 hpoint
  have hcos : |point 0| / ‖point‖ ≤ 1 := (div_le_one hr).2
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le point 0)
  have hang : Real.sqrt (|point 0| / ‖point‖) ≤ 1 :=
    (Real.sqrt_le_left (by norm_num)).2 (by simpa using hcos)
  have comparison := etaStoredMass_lt_regularized hpoint hunit
  have lower_le : lower ≤ _ := hstored.trans ((le_add_of_nonneg_right
    (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 57)).trans comparison.le)
  have weight_le : decayWeight 1 point ≤ strainWeight 1 point := le_max_left _ _
  have cap := lower_le.trans
    (mul_le_mul_of_nonneg_left weight_le
      (mul_nonneg (pow_nonneg hr.le _) (Real.sqrt_nonneg _)))
  have final := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hang (pow_nonneg hr.le 3)) hw.le
  field_simp [hw.ne', hr.ne', hl.ne']
  linarith only [cap, final]

end EtaMass

end Boussinesq.BoundaryBlowup
