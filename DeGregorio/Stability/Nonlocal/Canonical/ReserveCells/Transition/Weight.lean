/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Cutoff
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Weight

/-!
# Canonical weight soundness in the transition

Both cutoff factors and the cutoff derivative enter the same canonical
weight formula used on the plateaus. The derivative contribution is retained
with its sign before enclosing the logarithmic weight derivative.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

local notation "f₀" => interpolatedProfile exactSlopes
local notation "H" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The affine cutoff expression encloses the profile combination. -/
private theorem factor_sound {i : Fin 8000} (hi : InTransition i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (factor (inputs i)).MemReal (H x) := by
  obtain ⟨hX, hF, hP, _⟩ := inputs_sound hi hx
  have hχ := cutoff_sound hX (transition_mem hi hx)
  have h0 := mul_sound (memReal_const (1 / 5)) hX
  have h1 := mul_sound (memReal_const (1 / 3)) (sub_sound hX (memReal_const 10))
  have h := sub_sound hF (mul_sound (add_sound h1 (mul_sound hχ (sub_sound h0 h1))) hP)
  change (factor (inputs i)).MemReal _ at h
  convert h using 1
  unfold profileCombination originProfileFactor rightProfileFactor rightCutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The derivative enclosure includes the cutoff derivative with its sign. -/
private theorem factorDerivative_sound {i : Fin 8000} (hi : InTransition i)
    (hv : Valid (inputs i)) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (factorDerivative (inputs i)).MemReal (deriv H x) := by
  obtain ⟨hX, _, hP, hQ, _⟩ := inputs_sound hi hx
  have hχ := cutoff_sound hX (transition_mem hi hx)
  have hχ' := cutoffDerivative_sound hX (transition_mem hi hx) hv.1
  have h0 := mul_sound (memReal_const (1 / 5)) hX
  have h1 := mul_sound (memReal_const (1 / 3)) (sub_sound hX (memReal_const 10))
  have hd0 := sub_sound (mul_sound (memReal_const (4 / 5)) hP) (mul_sound h0 hQ)
  have hd1 := sub_sound (mul_sound (memReal_const (2 / 3)) hP) (mul_sound h1 hQ)
  have h := add_sound (mul_sound hχ' (mul_sound (sub_sound h1 h0) hP))
    (add_sound hd1 (mul_sound hχ (sub_sound hd0 hd1)))
  change (factorDerivative (inputs i)).MemReal _ at h
  convert h using 1
  rw [deriv_profileCombination_eq (support_mem hi hx)]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- Every successful denominator check validates the canonical weight range. -/
theorem weight_sound {i : Fin 8000} (hi : InTransition i)
    (hv : Valid (inputs i)) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (weight (inputs i)).MemReal (φ x) := by
  have h := divPositiveOrZero_sound hv.2.1 (kernel_sound hx)
    (mul_sound (mul_sound (powNat_sound hx 3) (gap_sound hx))
      (neg_sound (factor_sound hi hx)))
  change (weight (inputs i)).MemReal _ at h
  convert h using 1
  rw [energyWeight_exactSlopes_eq_kernel_quotient (support_mem hi hx)]
  simp only [mul_neg, div_neg, neg_div, Comparison.kernelNumerator]

/-- The logarithmic derivative belongs to the computed interval. -/
theorem logarithm_sound {i : Fin 8000} (hi : InTransition i)
    (hv : Valid (inputs i)) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (logarithm (inputs i)).MemReal (deriv φ x / φ x) := by
  have hD := factorDerivative_sound hi hv hx
  obtain ⟨_, _, hN, hX, hG, hH, _⟩ := hv
  have h := add_sound (add_sound
    (sub_sound (divPositiveOrZero_sound hN (kernelDerivative_sound hx) (kernel_sound hx))
      (divPositiveOrZero_sound hX (memReal_const 3) hx))
    (divPositiveOrZero_sound hG (mul_sound (memReal_const 2) hx) (gap_sound hx)))
    (divPositiveOrZero_sound hH hD (neg_sound (factor_sound hi hx)))
  change (logarithm (inputs i)).MemReal _ at h
  convert h using 1
  rw [logDeriv_energyWeight_eq (support_mem hi hx)]
  norm_num only [Rat.cast_ofNat]
  simp only [div_neg, sub_eq_add_neg]

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
