/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Inputs
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Weight

/-!
# Continuum soundness of the refined weight ranges

These enclosures retain the signed cutoff derivative before division by the
profile factor. Every quotient has an explicit positive-denominator check;
the conclusion holds on closed cells, including spline knots.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The affine cutoff expression encloses the profile combination. -/
private theorem factor_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (factor i).MemReal (H x) := by
  obtain ⟨hX, hF, hP, _⟩ := inputs_mem hlo hhi hx
  have hχ := cutoff_mem hx
  have h0 := mul_sound (memReal_const (1 / 5)) hX
  have h1 := mul_sound (memReal_const (1 / 3)) (sub_sound hX (memReal_const 10))
  have h := sub_sound hF (mul_sound (add_sound h1 (mul_sound hχ (sub_sound h0 h1))) hP)
  change (factor i).MemReal _ at h
  convert h using 1
  unfold profileCombination originProfileFactor rightProfileFactor rightCutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The derivative enclosure includes the cutoff derivative with its sign. -/
private theorem factorDerivative_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    {χ' : RationalInterval} {x : ℝ} (hχ' : χ'.MemReal (deriv originCutoff x))
    (hx : (referencePanelCell i).MemReal x) :
    (factorDerivative i χ').MemReal (deriv H x) := by
  obtain ⟨hX, _, hP, hQ, _⟩ := inputs_mem hlo hhi hx
  have hχ := cutoff_mem hx
  have h0 := mul_sound (memReal_const (1 / 5)) hX
  have h1 := mul_sound (memReal_const (1 / 3)) (sub_sound hX (memReal_const 10))
  have hd0 := sub_sound (mul_sound (memReal_const (4 / 5)) hP) (mul_sound h0 hQ)
  have hd1 := sub_sound (mul_sound (memReal_const (2 / 3)) hP) (mul_sound h1 hQ)
  have h := add_sound (mul_sound hχ' (mul_sound (sub_sound h1 h0) hP))
    (add_sound hd1 (mul_sound hχ (sub_sound hd0 hd1)))
  change (factorDerivative i χ').MemReal _ at h
  convert h using 1
  rw [deriv_profileCombination_eq (mem_support hlo hhi hx)]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- Every successful denominator check validates the canonical weight range. -/
theorem weight_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (weight i).MemReal (φ x) := by
  have h := divPositiveOrZero_sound hv.1 (kernel_sound hx)
    (mul_sound (mul_sound (powNat_sound hx 3) (gap_sound hx))
      (neg_sound (factor_mem hlo hhi hx)))
  have h := compact_sound h
  change (weight i).MemReal _ at h
  convert h using 1
  rw [energyWeight_exactSlopes_eq_kernel_quotient (mem_support hlo hhi hx)]
  simp only [mul_neg, div_neg, neg_div, Comparison.kernelNumerator]

/-- The logarithmic derivative belongs to the computed interval. -/
theorem logarithm_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {χ' : RationalInterval} {x : ℝ}
    (hχ' : χ'.MemReal (deriv originCutoff x)) (hx : (referencePanelCell i).MemReal x) :
    (logarithm i χ').MemReal (deriv φ x / φ x) := by
  have hD := factorDerivative_mem hlo hhi hχ' hx
  obtain ⟨_, hN, hX, hG, hH, _⟩ := hv
  have h := add_sound (add_sound
    (sub_sound (divPositiveOrZero_sound hN (kernelDerivative_sound hx) (kernel_sound hx))
      (divPositiveOrZero_sound hX (memReal_const 3) hx))
    (divPositiveOrZero_sound hG (mul_sound (memReal_const 2) hx) (gap_sound hx)))
    (divPositiveOrZero_sound hH hD (neg_sound (factor_mem hlo hhi hx)))
  have h := compact_sound h
  change (logarithm i χ').MemReal _ at h
  convert h using 1
  rw [logDeriv_energyWeight_eq (mem_support hlo hhi hx)]
  norm_num only [Rat.cast_ofNat]
  simp only [div_neg, sub_eq_add_neg]


end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
