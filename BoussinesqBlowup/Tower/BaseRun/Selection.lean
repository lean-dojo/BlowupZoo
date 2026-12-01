/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.StageStep.Landing.Selection.SlopeFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Tower.BaseRun.Built
import CAS.CEGA

/-!
# The prefix and the selection hypothesis of the base stage

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `base_prefix_aux_curl_zero`: The curl of zero is zero.
* `base_prefix_aux_hypRot_apply`: `hypRot a` in coordinates.
* `base_prefix_aux_hypRot_add`: `hypRot a ∘ hypRot c = hypRot (a + c)`.
* `base_prefix_aux_hypRot_zero`: `hypRot 0` is the identity.
* `base_prefix_aux_hypRot_isUnit`: `hypRot a` is invertible.
* `base_prefix_aux_hypRot_inverse`: The inverse of `hypRot a` is `hypRot (-a)`.
* `base_prefix_aux_hypRot_cont`: `hypRot (σ (t - s))` is jointly continuous.
* `base_hab_aux_tanh_two`: `tanh x ≥ 0.96` for `x ≥ 2`.
* `base_hab_aux_torque`: The torque coefficient `cos (ψ0 H) - (C / ψ0) sin (ψ0 H)` is `cos (ψ0 H) (1
  - overTilt)`, with `cos (ψ0 H) > 0`.
* `base_hab_aux_bform`: After the crossing, with over-tilt `β ≥ 1`, the torque coefficient is
  nonpositive and at most `β - 1` in size.
* `base_hab_aux_bcross`: At the crossing the torque coefficient vanishes.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The curl of zero is zero. -/
theorem base_prefix_aux_curl_zero (x : R2) : curl2 (fun _ : R2 ↦ (0 : R2)) x = 0 := by
  unfold curl2 pd; simp

/-- `hypRot a` in coordinates. -/
theorem base_prefix_aux_hypRot_apply (a : ℝ) (v : R2) :
    hypRot a v = (Real.cosh a * v 0 + Real.sinh a * v 1) • e 0 +
      (Real.sinh a * v 0 + Real.cosh a * v 1) • e 1 := by
  ext i; fin_cases i <;> simp [hypRot, ampGen, e]; ring

/-- `hypRot a ∘ hypRot c = hypRot (a + c)`. -/
theorem base_prefix_aux_hypRot_add (a c : ℝ) : (hypRot a).comp (hypRot c) = hypRot (a + c) := by
  ext v i
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [base_prefix_aux_hypRot_apply, base_prefix_aux_hypRot_apply,
      base_prefix_aux_hypRot_apply (a + c), Real.cosh_add, Real.sinh_add]
  fin_cases i <;> simp [e] <;> ring

/-- `hypRot 0` is the identity. -/
theorem base_prefix_aux_hypRot_zero : hypRot 0 = ContinuousLinearMap.id ℝ R2 := by
  ext v i; fin_cases i <;> simp [hypRot]

/-- `hypRot a * hypRot c = hypRot (a + c)` in the ring of linear maps. -/
private theorem base_prefix_aux_hypRot_mul (a c : ℝ) : hypRot a * hypRot c = hypRot (a + c) :=
  base_prefix_aux_hypRot_add a c

/-- `hypRot a` is a unit with inverse `hypRot (-a)`. -/
private theorem base_prefix_aux_hypRot_unit (a : ℝ) : ∃ u : (R2 →L[ℝ] R2)ˣ,
    (u : R2 →L[ℝ] R2) = hypRot a ∧
    (↑u⁻¹ : R2 →L[ℝ] R2) = hypRot (-a) := by
  refine ⟨⟨hypRot a, hypRot (-a), ?_, ?_⟩, rfl, rfl⟩
  · rw [base_prefix_aux_hypRot_mul, add_neg_cancel, base_prefix_aux_hypRot_zero]; rfl
  · rw [base_prefix_aux_hypRot_mul, neg_add_cancel, base_prefix_aux_hypRot_zero]; rfl

/-- `hypRot a` is invertible. -/
theorem base_prefix_aux_hypRot_isUnit (a : ℝ) : IsUnit (hypRot a) := by
  obtain ⟨u, hu, -⟩ := base_prefix_aux_hypRot_unit a; exact ⟨u, hu⟩

/-- The inverse of `hypRot a` is `hypRot (-a)`. -/
theorem base_prefix_aux_hypRot_inverse (a : ℝ) : Ring.inverse (hypRot a) = hypRot (-a) := by
  obtain ⟨u, hu, hu'⟩ := base_prefix_aux_hypRot_unit a
  rw [← hu, Ring.inverse_unit, hu']

/-- `hypRot (σ (t - s))` is jointly continuous. -/
theorem base_prefix_aux_hypRot_cont (σ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ hypRot (σ * (p.1 - p.2))) := by
  unfold hypRot
  fun_prop

/-- `tanh x ≥ 0.96` for `x ≥ 2`. -/
theorem base_hab_aux_tanh_two (x : ℝ) (hx : 2 ≤ x) : 0.96 ≤ Real.tanh x := by
  have hmono : Real.tanh 2 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have h0 : 0 ≤ Real.sinh (x - 2) := Real.sinh_nonneg_iff.2 (by linarith)
    rw [Real.sinh_sub] at h0
    linarith
  refine le_trans ?_ hmono
  have hE : (7.38 : ℝ) ≤ Real.exp 2 := by cega
  have hpos : 0 < Real.exp (2 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-(2 : ℝ)) = (Real.exp 2)⁻¹ := by rw [Real.exp_neg]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hinv, le_div_iff₀ (by positivity)]
  rw [show (Real.exp 2 + (Real.exp 2)⁻¹) / 2 =
      (Real.exp 2 * Real.exp 2 + 1) / (2 * Real.exp 2) by field_simp,
    show (Real.exp 2 - (Real.exp 2)⁻¹) / 2 =
      (Real.exp 2 * Real.exp 2 - 1) / (2 * Real.exp 2) by field_simp,
    mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hE, hpos, mul_le_mul hE hE (by norm_num) hpos.le]

/-- The torque coefficient `cos (ψ0 H) - (C / ψ0) sin (ψ0 H)` is `cos (ψ0 H) (1 - overTilt)`, with
`cos (ψ0 H) > 0`. -/
theorem base_hab_aux_torque {ψ₀ H C : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) (hH : 0 ≤ H ∧ H ≤ 1) :
    Real.cos (ψ₀ * H) - C / ψ₀ * Real.sin (ψ₀ * H) = Real.cos (ψ₀ * H) * (1 - overTilt ψ₀ H C) ∧
      0 < Real.cos (ψ₀ * H) := by
  have hx0 : 0 ≤ ψ₀ * H := mul_nonneg hψ.le hH.1
  have hx1 : ψ₀ * H < Real.pi / 2 := by cega
  have hcos : 0 < Real.cos (ψ₀ * H) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  refine ⟨?_, hcos⟩
  unfold overTilt
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- After the crossing, with over-tilt `β ≥ 1`, the torque coefficient is nonpositive and at most
`β - 1` in size. -/
theorem base_hab_aux_bform (ψ₀ β C : ℝ) (hψ : 0 < ψ₀) (hC : 0 < C) (hβ : 1 ≤ β) :
    Real.cos (Real.arctan (ψ₀ * β / C)) - C / ψ₀ * Real.sin (Real.arctan (ψ₀ * β / C)) ≤ 0 ∧
    |Real.cos (Real.arctan (ψ₀ * β / C)) - C / ψ₀ * Real.sin (Real.arctan (ψ₀ * β / C))| ≤
        β - 1 := by
  have hs : 0 < Real.sqrt (1 + (ψ₀ * β / C) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + (ψ₀ * β / C) ^ 2) := by cas
  have key : Real.cos (Real.arctan (ψ₀ * β / C)) - C / ψ₀ * Real.sin (Real.arctan (ψ₀ * β / C)) =
      (1 - β) / Real.sqrt (1 + (ψ₀ * β / C) ^ 2) := by
    rw [Real.cos_arctan, Real.sin_arctan]
    field_simp
  rw [key]
  refine ⟨div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le, ?_⟩
  rw [abs_div, abs_of_pos hs, abs_of_nonpos (by linarith), neg_sub, div_le_iff₀ hs]
  nlinarith

/-- At the crossing the torque coefficient vanishes. -/
theorem base_hab_aux_bcross (ψ₀ φ C : ℝ) (hcos : Real.cos φ ≠ 0) (h1 : C * Real.tan φ / ψ₀ = 1) :
    Real.cos φ - C / ψ₀ * Real.sin φ = 0 := by
  rw [← Real.tan_mul_cos hcos]
  have e : Real.cos φ - C / ψ₀ * (Real.tan φ * Real.cos φ) =
      Real.cos φ * (1 - C * Real.tan φ / ψ₀) := by ring
  rw [e, h1]; ring

end Tower
end BoussinesqBlowup
