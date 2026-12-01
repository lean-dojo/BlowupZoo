/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Weight
public import DeGregorio.LinearStability.Coercivity

/-!
# Signed continuum reserve enclosures

The cutoff derivative enters damping with its sign. The interaction calculation
retains all three singular kernels and both transport multipliers. These are
ranges of the reserve, suitable for division in signed Gram entries.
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
private theorem damping_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {χ' : RationalInterval} {x : ℝ}
    (hχ' : χ'.MemReal (deriv originCutoff x)) (hx : (referencePanelCell i).MemReal x) :
    (damping i χ').MemReal (D₀ x) := by
  obtain ⟨hX, _, _, _, hU, hV, hC⟩ := inputs_mem hlo hhi hx
  have h := add_sound (mul_sound (memReal_const (3 / 2)) (add_sound hC hV))
    (mul_sound (mul_sound (memReal_const (1 / 2)) (add_sound (mul_sound hC hX) hU))
      (logarithm_mem hlo hhi hv hχ' hx))
  have h := compact_sound h
  change (damping i χ').MemReal _ at h
  have hφ : φ x ≠ 0 :=
    ne_of_gt ((Rat.cast_pos.mpr hv.2.2.2.2.2.2.2.2).trans_le (weight_mem hlo hhi hv hx).1)
  convert h using 1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  unfold dampingCoefficient transportWeightDerivative transportProfile
  cas

/-- Each of the three singular kernels has a checked positive denominator. -/
private theorem kernelTerms_mem {i : Fin 8000} (hv : Valid i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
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

/-- Both canonical cutoff multipliers are included with their paper constants. -/
private theorem multiplierTerm_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (multiplierTerm i).MemReal
      ((x ^ 3 * deriv f₀ x * originCutoff x) ^ 2 / (100 * (1 / 6 : ℝ)) +
        ((x - 10) ^ 2 * deriv f₀ x * rightCutoff x) ^ 2 / (36 * (7 / 1250 : ℝ))) := by
  obtain ⟨hX, _, hP, _⟩ := inputs_mem hlo hhi hx
  have hχ := cutoff_mem hx
  have h := add_sound
    (mul_sound (memReal_const (3 / 50))
      (powNat_sound (mul_sound (mul_sound (powNat_sound hX 3) hP) hχ) 2))
    (mul_sound (memReal_const (625 / 126))
      (powNat_sound (mul_sound
        (mul_sound (powNat_sound (sub_sound hX (memReal_const 10)) 2) hP)
        (sub_sound (memReal_const 1) hχ)) 2))
  change (multiplierTerm i).MemReal _ at h
  convert h using 1
  unfold rightCutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The complete canonical interaction coefficient belongs to the computed range. -/
private theorem interaction_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (interaction i).MemReal (A₀ x) := by
  have hw := weight_mem hlo hhi hv hx
  have h := add_sound
    (divPositiveOrZero_sound hv.2.2.2.2.2.2.2.2 (kernelTerms_mem hv hx) hw)
    (mul_sound (multiplierTerm_mem hlo hhi hx) hw)
  have h := compact_sound h
  change (interaction i).MemReal _ at h
  convert h using 1
  unfold interiorInteractionCoefficient
  ring

/-- The computed range encloses the reserve on the whole closed panel. -/
theorem reserve_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {χ' : RationalInterval} {x : ℝ}
    (hχ' : χ'.MemReal (deriv originCutoff x)) (hx : (referencePanelCell i).MemReal x) :
    (reserve i χ').MemReal (R₀ x) := by
  have h := compact_sound (sub_sound
    (sub_sound (neg_sound (damping_mem hlo hhi hv hχ' hx)) (interaction_mem hlo hhi hv hx))
    (memReal_const (3 / 10)))
  change (reserve i χ').MemReal _ at h
  simpa only [interactionReserve, Rat.cast_div, Rat.cast_ofNat] using h

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
