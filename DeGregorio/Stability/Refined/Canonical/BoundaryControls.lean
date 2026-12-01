/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.BoundaryWeight
public import DeGregorio.Stability.Refined.ReserveDomain
import DeGregorio.Stability.Nonlocal.ProfileDomain

/-!
# Quantitative controls supplied by the canonical boundary reserve

The proved half-weight margin bounds the entire nonnegative bulk by fourteen
times the remaining boundary weight. Its individual squares give weight floors
and control the three refined boundary remainders. These bounds are used for
integrability; the signed Gram estimate requires a separate numerical replay.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "B₀" => Refined.bulkDensity 10 A₀ refinedCoefficientRightDeriv φ

/-- Every bulk term can be controlled by the remaining boundary weight. -/
private theorem bulkDensity_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    B₀ x ≤ 14 * W₀ x := by
  have h := half_energyWeight_le_boundaryWeight hx
  unfold Refined.boundaryWeight at h ⊢
  linarith

private theorem boundary_components {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (1 / 2500 : ℝ) ≤ 14 * W₀ x ∧
      2 / x ^ 4 ≤ 14 * W₀ x ∧
      (3 / 100 : ℝ) / (x - 10) ^ 2 ≤ 14 * W₀ x ∧
      625 * Refined.hilbertRemainder A₀ x ^ 2 ≤ 14 * W₀ x ∧
      refinedCoefficientRightDeriv x ^ 2 * Refined.stepLeft x /
        Refined.leftDenominator x ≤ 14 * W₀ x ∧
      (100 / 27 : ℝ) *
        ((x - 10) ^ 2 * refinedCoefficientRightDeriv x * Refined.stepRight x) ^ 2 ≤
          14 * W₀ x := by
  have hφ : 0 < φ x := EvolvedSpatial.energyWeight_pos hx
  have hstep : 0 ≤ Refined.stepLeft x := by
    unfold Refined.stepLeft
    split_ifs <;> norm_num
  have hden := Refined.leftDenominator_pos hx.1.ne'
  have h0 : 0 ≤ (3 / 20 : ℝ) * φ x := by positivity
  have h1 : 0 ≤ 625 * Refined.hilbertRemainder A₀ x ^ 2 := by positivity
  have h2 : 0 ≤ (2 : ℝ) / x ^ 4 := by positivity
  have h3 : 0 ≤ (1 / 20 : ℝ) / x ^ 2 := by positivity
  have h4 : 0 ≤ refinedCoefficientRightDeriv x ^ 2 * Refined.stepLeft x /
      Refined.leftDenominator x := by positivity
  have h5 : 0 ≤ (3 / 100 : ℝ) / (x - 10) ^ 2 := by positivity
  have h6 : 0 ≤ (3 / 100 : ℝ) / (x + 10) ^ 2 := by positivity
  have h7 : 0 ≤ (100 / 27 : ℝ) *
      ((x - 10) ^ 2 * refinedCoefficientRightDeriv x * Refined.stepRight x) ^ 2 := by
    positivity
  have h := bulkDensity_le_boundaryWeight hx
  simp only [Refined.bulkDensity, mul_add, mul_one_div] at h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A global positive constant floor for the boundary weight. -/
theorem boundaryWeight_constant_floor {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (1 / 35000 : ℝ) ≤ W₀ x := by
  linarith [(boundary_components hx).1]

/-- The inverse fourth-power origin singularity remains in the boundary weight. -/
theorem boundaryWeight_origin_floor {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (1 / 7 : ℝ) / x ^ 4 ≤ W₀ x := by
  have h := (div_le_iff₀ (pow_pos hx.1 4)).mp (boundary_components hx).2.1
  apply (div_le_iff₀ (pow_pos hx.1 4)).mpr
  linarith

/-- The inverse square endpoint singularity also remains in the boundary weight. -/
theorem boundaryWeight_endpoint_floor {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (3 / 1400 : ℝ) / (x - 10) ^ 2 ≤ W₀ x := by
  have hr : 0 < (x - 10) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)
  have h := (div_le_iff₀ hr).mp (boundary_components hx).2.2.1
  apply (div_le_iff₀ hr).mpr
  linarith

/-- The completed Hilbert square is controlled by the remaining boundary weight. -/
theorem hilbertRemainder_sq_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    Refined.hilbertRemainder A₀ x ^ 2 ≤ (14 / 625 : ℝ) * W₀ x := by
  linarith [(boundary_components hx).2.2.2.1]

/-- The left Young density has a pointwise majorant from the proved reserve. -/
theorem leftDensity_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    refinedCoefficientRightDeriv x ^ 2 * Refined.stepLeft x /
      Refined.leftDenominator x ≤ 14 * W₀ x :=
  (boundary_components hx).2.2.2.2.1

/-- The right Young square has the same pointwise reserve majorant. -/
theorem rightDensity_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    ((x - 10) ^ 2 * refinedCoefficientRightDeriv x * Refined.stepRight x) ^ 2 ≤
      (189 / 50 : ℝ) * W₀ x := by
  linarith [(boundary_components hx).2.2.2.2.2]

end DeGregorio.Stability.Refined.Canonical
