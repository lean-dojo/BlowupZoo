/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Profile
public import DeGregorio.LinearStability.Estimates.PerturbationDamping
import CAS.ExactTactic
import DeGregorio.Stability.Nonlocal.ProfileDomain

/-!
# Bounded canonical vorticity damping

The fixed Hilbert velocity is C¹ on the closed support. Its derivative is
therefore bounded, and normalization bounds the constant rate by the same
number. The proved finite logarithmic-weight bound then controls the complete
damping coefficient, including the endpoint collars.

This absolute bound is used for integrability. The negative margin needed for
coercivity is a separate estimate.
-/

@[expose] public section

noncomputable section

open Set

namespace DeGregorio.Stability.Nonlocal.Canonical

open Profiles _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The normalized canonical damping has a finite absolute bound on its whole support. -/
theorem exists_dampingCoefficient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ioo 0 10,
      |dampingCoefficient c₀ c₀ u₀ (deriv u₀) φ (deriv φ) x| ≤ C := by
  obtain ⟨B, hB, hlog⟩ := exists_logBound_energyWeight_exactSlopes
  have hu := contDiff_one_interpolatedVelocity exactSlopes
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuous_deriv_one.continuousOn (s := Icc (0 : ℝ) 10))
  let U : ℝ := max K 0
  have hU : 0 ≤ U := le_max_right _ _
  have hb : ∀ x ∈ Icc 0 10, |deriv u₀ x| ≤ U := fun x hx ↦
    (hK x hx).trans (le_max_left _ _)
  have hd : ∀ x, HasDerivAt u₀ (deriv u₀ x) x :=
    fun x ↦ (hu.differentiable one_ne_zero x).hasDerivAt
  have hn : c₀ * 10 + u₀ 10 = 0 := by cas
  have hc := abs_rate_le_of_normalized_velocity (by norm_num : (0 : ℝ) < 10)
    hd hb (interpolatedVelocity_zero exactSlopes) hn
  refine ⟨(nonlinearTransportConstant B + 2) * U, ?_, fun x hx ↦ ?_⟩
  · unfold nonlinearTransportConstant
    positivity
  · exact abs_dampingCoefficient_le_of_weight_bound hB hU hx
      (EvolvedSpatial.energyWeight_pos hx)
      hc hd hb (interpolatedVelocity_zero exactSlopes) hn (hlog x hx)

end DeGregorio.Stability.Nonlocal.Canonical
