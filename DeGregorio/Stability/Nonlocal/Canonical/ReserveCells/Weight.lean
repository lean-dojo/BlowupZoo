/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs
public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial

/-!
# Soundness of the canonical weight evaluation on cutoff plateaus

The exact cutoff identities select one profile factor. Its value and derivative
then follow from the canonical spline jet enclosures. The rational logarithmic
weight formula avoids differentiating interval expressions.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The selected rational factor contains the profile combination. -/
theorem factor_sound {i : Fin 8000} {origin : Bool} (hi : InRegion i origin) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : ((inputs i).factor origin).MemReal (H x) := by
  obtain ⟨hX, hF, hP, _⟩ := inputs_sound hi hx
  have hr := (region_mem hi hx).2
  cases origin
  · have h := sub_sound hF (mul_sound
      (mul_sound (memReal_const (1 / 3)) (sub_sound hX (memReal_const 10))) hP)
    simpa [Inputs.factor, Inputs.slopeFactor, profileCombination, originProfileFactor,
      rightProfileFactor, rightCutoff, originCutoff_eq_zero hr] using h
  · have h := sub_sound hF (mul_sound (mul_sound (memReal_const (1 / 5)) hX) hP)
    simpa [Inputs.factor, Inputs.slopeFactor, profileCombination, originProfileFactor,
      rightProfileFactor, rightCutoff, originCutoff_eq_one hr] using h

/-- The exact derivative has no cutoff contribution on either plateau. -/
theorem factorDerivative_sound {i : Fin 8000} {origin : Bool}
    (hi : InRegion i origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    ((inputs i).factorDerivative origin).MemReal (deriv H x) := by
  obtain ⟨hX, _, hP, hQ, _⟩ := inputs_sound hi hx
  have hr := (region_mem hi hx).2
  cases origin
  · have h := sub_sound (mul_sound (memReal_const (2 / 3)) hP)
      (mul_sound (mul_sound (memReal_const (1 / 3))
        (sub_sound hX (memReal_const 10))) hQ)
    change ((inputs i).factorDerivative false).MemReal _ at h
    convert h using 1
    rw [deriv_profileCombination_eq (region_mem hi hx).1,
      originCutoff_eq_zero hr, deriv_originCutoff_eq_zero_of_ge hr]
    norm_num
    ring
  · have h := sub_sound (mul_sound (memReal_const (4 / 5)) hP)
      (mul_sound (mul_sound (memReal_const (1 / 5)) hX) hQ)
    change ((inputs i).factorDerivative true).MemReal _ at h
    convert h using 1
    rw [deriv_profileCombination_eq (region_mem hi hx).1,
      originCutoff_eq_one hr, deriv_originCutoff_eq_zero_of_le hr]
    norm_num
    ring

/-- The numerator range is the exact polynomial appearing in the weight. -/
theorem kernel_sound {i : Fin 8000} {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (inputs i).kernel.MemReal (Comparison.kernelNumerator x) := by
  have h := add_sound
    (sub_sound (memReal_const 100) (mul_sound (memReal_const (1 / 2)) (powNat_sound hx 2)))
    (mul_sound (memReal_const (3 / 1000)) (powNat_sound hx 4))
  change (inputs i).kernel.MemReal _ at h
  convert h using 1
  norm_num [Comparison.kernelNumerator]
  ring

/-- The numerator derivative is also evaluated by rational arithmetic. -/
theorem kernelDerivative_sound {i : Fin 8000} {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (inputs i).kernelDerivative.MemReal (-x + 3 * x ^ 3 / 250) := by
  have h := add_sound (neg_sound hx)
    (mul_sound (memReal_const (3 / 250)) (powNat_sound hx 3))
  change (inputs i).kernelDerivative.MemReal _ at h
  convert h using 1
  norm_num
  ring

/-- The squared support gap stays explicit in every quotient check. -/
theorem gap_sound {i : Fin 8000} {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (inputs i).gap.MemReal (100 - x ^ 2) := by
  simpa [Inputs.gap, inputs] using sub_sound (memReal_const 100) (powNat_sound hx 2)

/-- The denominator check validates the entire canonical weight enclosure. -/
theorem weight_sound {i : Fin 8000} {origin : Bool} (hi : InRegion i origin)
    (hv : (inputs i).Valid origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    ((inputs i).weight origin).MemReal (φ x) := by
  have h := divPositiveOrZero_sound hv.1 (kernel_sound hx)
    (mul_sound (mul_sound (powNat_sound hx 3) (gap_sound hx))
      (neg_sound (factor_sound hi hx)))
  change ((inputs i).weight origin).MemReal _ at h
  convert h using 1
  rw [energyWeight_exactSlopes_eq_kernel_quotient (region_mem hi hx).1]
  simp only [mul_neg, div_neg, neg_div, Comparison.kernelNumerator]

/-- The computed logarithmic derivative contains the one on the closed cell. -/
theorem logarithm_sound {i : Fin 8000} {origin : Bool} (hi : InRegion i origin)
    (hv : (inputs i).Valid origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    ((inputs i).logarithm origin).MemReal (deriv φ x / φ x) := by
  obtain ⟨_, hN, hX, hG, hH, _⟩ := hv
  have h := add_sound (add_sound
    (sub_sound (divPositiveOrZero_sound hN (kernelDerivative_sound hx) (kernel_sound hx))
      (divPositiveOrZero_sound hX (memReal_const 3) hx))
    (divPositiveOrZero_sound hG (mul_sound (memReal_const 2) hx) (gap_sound hx)))
    (divPositiveOrZero_sound hH (factorDerivative_sound hi hx) (neg_sound (factor_sound hi hx)))
  change ((inputs i).logarithm origin).MemReal _ at h
  convert h using 1
  rw [logDeriv_energyWeight_eq (region_mem hi hx).1]
  norm_num only [Rat.cast_ofNat]
  ring

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
