/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Table
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Weight
public import DeGregorio.LinearStability.Coercivity

/-!
# From a finite interval check to positive canonical reserve

The damping uses the signed transport, while the interaction includes all
three singular kernels and the surviving cutoff multiplier. A successful check
therefore proves strict reserve positivity everywhere on its closed paper cell.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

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

/-- All terms of the damping coefficient are contained in the computed range. -/
private theorem damping_sound {i : Fin 8000} {origin : Bool} (hi : InRegion i origin)
    (hv : (inputs i).Valid origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    ((inputs i).damping origin).MemReal (D₀ x) := by
  obtain ⟨hX, _, _, _, hU, hV, hC⟩ := inputs_sound hi hx
  have h := add_sound (mul_sound (memReal_const (3 / 2)) (add_sound hC hV))
    (mul_sound (mul_sound (memReal_const (1 / 2)) (add_sound (mul_sound hC hX) hU))
      (logarithm_sound hi hv hx))
  change ((inputs i).damping origin).MemReal _ at h
  have hφ : φ x ≠ 0 :=
    ne_of_gt ((Rat.cast_pos.mpr hv.2.2.2.2.2.2.2.2).trans_le (weight_sound hi hv hx).1)
  convert h using 1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  unfold dampingCoefficient transportWeightDerivative transportProfile
  cas

/-- Each singular kernel has its own positive squared-denominator check. -/
private theorem kernelTerms_sound {i : Fin 8000} {origin : Bool}
    (hv : (inputs i).Valid origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (inputs i).kernelTerms.MemReal
      ((1 / 6 : ℝ) / x ^ 4 + (7 / 1250 : ℝ) / (x - 10) ^ 2 +
        (7 / 1250 : ℝ) / (x + 10) ^ 2) := by
  obtain ⟨_, _, _, _, _, h0, hm, hp, _⟩ := hv
  have h := add_sound (add_sound
    (divPositiveOrZero_sound h0 (memReal_const (1 / 6)) (powNat_sound hx 4))
    (divPositiveOrZero_sound hm (memReal_const (7 / 1250))
      (powNat_sound (sub_sound hx (memReal_const 10)) 2)))
    (divPositiveOrZero_sound hp (memReal_const (7 / 1250))
      (powNat_sound (add_sound hx (memReal_const 10)) 2))
  change (inputs i).kernelTerms.MemReal _ at h
  convert h using 1
  norm_num

/-- The multiplier coefficient reduces to one square on each cutoff plateau. -/
private theorem multiplierTerm_sound {i : Fin 8000} {origin : Bool}
    (hi : InRegion i origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    ((inputs i).multiplierTerm origin).MemReal
      ((x ^ 3 * deriv f₀ x * originCutoff x) ^ 2 / (100 * (1 / 6 : ℝ)) +
        ((x - 10) ^ 2 * deriv f₀ x * rightCutoff x) ^ 2 / (36 * (7 / 1250 : ℝ))) := by
  obtain ⟨hX, _, hP, _⟩ := inputs_sound hi hx
  have hr := (region_mem hi hx).2
  cases origin
  · have h := mul_sound (memReal_const (625 / 126))
      (powNat_sound (mul_sound (powNat_sound (sub_sound hX (memReal_const 10)) 2) hP) 2)
    change ((inputs i).multiplierTerm false).MemReal _ at h
    convert h using 1
    rw [rightCutoff, originCutoff_eq_zero hr]
    norm_num
    ring
  · have h := mul_sound (memReal_const (3 / 50))
      (powNat_sound (mul_sound (powNat_sound hX 3) hP) 2)
    change ((inputs i).multiplierTerm true).MemReal _ at h
    convert h using 1
    rw [rightCutoff, originCutoff_eq_one hr]
    norm_num
    ring

/-- No nonlocal interaction term is dropped from the reserve computation. -/
private theorem interaction_sound {i : Fin 8000} {origin : Bool} (hi : InRegion i origin)
    (hv : (inputs i).Valid origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    ((inputs i).interaction origin).MemReal (A₀ x) := by
  have hw := weight_sound hi hv hx
  have h := add_sound (divPositiveOrZero_sound hv.2.2.2.2.2.2.2.2 (kernelTerms_sound hv hx) hw)
    (mul_sound (multiplierTerm_sound hi hx) hw)
  change ((inputs i).interaction origin).MemReal _ at h
  convert h using 1
  unfold interiorInteractionCoefficient
  ring

/-- A positive checked lower endpoint proves positivity throughout the whole closed cell. -/
theorem reserve_pos_of_check {i : Fin 8000} {origin : Bool}
    (hc : CellCheck i origin) {x : ℝ} (hx : (referencePanelCell i).MemReal x) : 0 < R₀ x := by
  obtain ⟨hi, hv, hpos⟩ := hc
  have h := sub_sound
    (sub_sound (neg_sound (damping_sound hi hv hx)) (interaction_sound hi hv hx))
    (memReal_const (3 / 10))
  change ((inputs i).reserve origin).MemReal _ at h
  have hpos' := (Rat.cast_pos.mpr hpos).trans_le h.1
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using hpos'

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
