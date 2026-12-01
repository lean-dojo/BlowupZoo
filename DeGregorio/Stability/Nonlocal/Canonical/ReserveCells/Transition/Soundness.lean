/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Table
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Weight
public import DeGregorio.LinearStability.Coercivity

/-!
# Positive canonical reserve from transition checks

The soundness proof retains both cutoff multipliers and the signed transport.
Thus a successful cell check gives the full canonical reserve throughout the
closed cell, including spline knots and the two cutoff joins.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => dampingCoefficient c₀ c₀ u₀ (deriv u₀) φ (deriv φ)
local notation "A₀" =>
  interiorInteractionCoefficient 10 (deriv f₀) originCutoff rightCutoff φ
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)

/-- The signed transport and logarithmic weight derivative give the damping. -/
private theorem damping_sound {i : Fin 8000} (hi : InTransition i)
    (hv : Valid (inputs i)) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (damping (inputs i)).MemReal (D₀ x) := by
  obtain ⟨hX, _, _, _, hU, hV, hC⟩ := inputs_sound hi hx
  have h := add_sound (mul_sound (memReal_const (3 / 2)) (add_sound hC hV))
    (mul_sound (mul_sound (memReal_const (1 / 2)) (add_sound (mul_sound hC hX) hU))
      (logarithm_sound hi hv hx))
  change (damping (inputs i)).MemReal _ at h
  have hφ : φ x ≠ 0 :=
    ne_of_gt ((Rat.cast_pos.mpr hv.2.2.2.2.2.2.2.2.2).trans_le (weight_sound hi hv hx).1)
  convert h using 1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  unfold dampingCoefficient transportWeightDerivative transportProfile
  cas

/-- Each of the three singular kernels has a checked positive denominator. -/
private theorem kernelTerms_sound {i : Fin 8000} (hv : Valid (inputs i)) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (inputs i).kernelTerms.MemReal
      ((1 / 6 : ℝ) / x ^ 4 + (7 / 1250 : ℝ) / (x - 10) ^ 2 +
        (7 / 1250 : ℝ) / (x + 10) ^ 2) := by
  obtain ⟨_, _, _, _, _, _, h0, hm, hp, _⟩ := hv
  have h := add_sound (add_sound
    (divPositiveOrZero_sound h0 (memReal_const (1 / 6)) (powNat_sound hx 4))
    (divPositiveOrZero_sound hm (memReal_const (7 / 1250))
      (powNat_sound (sub_sound hx (memReal_const 10)) 2)))
    (divPositiveOrZero_sound hp (memReal_const (7 / 1250))
      (powNat_sound (add_sound hx (memReal_const 10)) 2))
  change (inputs i).kernelTerms.MemReal _ at h
  convert h using 1
  norm_num

/-- Both canonical cutoff multipliers are included with their paper constants. -/
private theorem multiplierTerm_sound {i : Fin 8000} (hi : InTransition i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (multiplierTerm (inputs i)).MemReal
      ((x ^ 3 * deriv f₀ x * originCutoff x) ^ 2 / (100 * (1 / 6 : ℝ)) +
        ((x - 10) ^ 2 * deriv f₀ x * rightCutoff x) ^ 2 / (36 * (7 / 1250 : ℝ))) := by
  obtain ⟨hX, _, hP, _⟩ := inputs_sound hi hx
  have hχ := cutoff_sound hX (transition_mem hi hx)
  have h := add_sound
    (mul_sound (memReal_const (3 / 50))
      (powNat_sound (mul_sound (mul_sound (powNat_sound hX 3) hP) hχ) 2))
    (mul_sound (memReal_const (625 / 126))
      (powNat_sound (mul_sound
        (mul_sound (powNat_sound (sub_sound hX (memReal_const 10)) 2) hP)
        (sub_sound (memReal_const 1) hχ)) 2))
  change (multiplierTerm (inputs i)).MemReal _ at h
  convert h using 1
  unfold rightCutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The complete canonical interaction coefficient belongs to the computed range. -/
private theorem interaction_sound {i : Fin 8000} (hi : InTransition i)
    (hv : Valid (inputs i)) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (interaction (inputs i)).MemReal (A₀ x) := by
  have hw := weight_sound hi hv hx
  have h := add_sound
    (divPositiveOrZero_sound hv.2.2.2.2.2.2.2.2.2 (kernelTerms_sound hv hx) hw)
    (mul_sound (multiplierTerm_sound hi hx) hw)
  change (interaction (inputs i)).MemReal _ at h
  convert h using 1
  unfold interiorInteractionCoefficient
  ring

/-- A successful exact check proves reserve positivity on the entire closed cell. -/
theorem reserve_pos_of_check {i : Fin 8000} (hc : CellCheck i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : 0 < R₀ x := by
  obtain ⟨hi, hv, hpos⟩ := hc
  have h := sub_sound
    (sub_sound (neg_sound (damping_sound hi hv hx)) (interaction_sound hi hv hx))
    (memReal_const (3 / 10))
  change (reserve (inputs i)).MemReal _ at h
  have hpos' := (Rat.cast_pos.mpr hpos).trans_le h.1
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using hpos'

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
