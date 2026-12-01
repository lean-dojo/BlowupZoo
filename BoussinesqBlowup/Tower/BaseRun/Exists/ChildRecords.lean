/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Tower.BaseRun.Family
import CAS.CEGA

/-!
# The prefix of the base run and the records of its child

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `flow_shear_aux_frameE2_sq`: `frameE2 ψ` is a unit vector.
* `flow_shear_aux_norm_sq`: Pythagoras in the frame `frameE2 ψ`, `frameE2 ψ^⊥`.
* `base_child_records_aux_hypRot_norm`: `‖hypRot x‖ ≤ e^|x|`.
* `base_child_records_aux_thetaPark`: `θseed e^Λ = θpark`.
* `base_child_records_aux_psi0_ge`: The base tilt is at least `0.0057`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- `frameE2 ψ` is a unit vector. -/
theorem flow_shear_aux_frameE2_sq (ψ : ℝ) : inner ℝ (frameE2 ψ) (frameE2 ψ) = 1 := by
  simp only [frameE2, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  nlinarith [Real.sin_sq_add_cos_sq ψ]

/-- Pythagoras in the frame `frameE2 ψ`, `frameE2 ψ^⊥`. -/
theorem flow_shear_aux_norm_sq (w : R2) (ψ : ℝ) :
    ‖w‖ ^ 2 = inner ℝ (frameE2 ψ) w ^ 2 + inner ℝ (perp (frameE2 ψ)) w ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [frameE2, perp, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct]
  nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (w 0), sq_nonneg (w 1)]

/-- `‖hypRot x‖ ≤ e^|x|`. -/
theorem base_child_records_aux_hypRot_norm (x : ℝ) : ‖hypRot x‖ ≤ Real.exp |x| := by
  unfold hypRot
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ampGen_opNorm, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      max_self, mul_one,
    abs_of_pos (Real.cosh_pos x)]
  have h1 : Real.cosh x * ‖ContinuousLinearMap.id ℝ R2‖ ≤ Real.cosh x :=
    mul_le_of_le_one_right (Real.cosh_pos _).le ContinuousLinearMap.norm_id_le
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx), ← Real.cosh_add_sinh]; linarith
  · rw [abs_of_neg hx, abs_of_neg (Real.sinh_neg_iff.2 hx), ← Real.cosh_sub_sinh]; linarith

/-- `θseed e^Λ = θpark`. -/
theorem base_child_records_aux_thetaPark (p : LayerParams) : p.thetaSeed * Real.exp p.Λ =
    p.thetaPark := by
  have hNpos : 0 < p.N := Real.exp_pos _
  have hden : 0 < (p.m0 : ℝ) + p.β := by have := p.β_pos; positivity
  have hNpow : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold LayerParams.N; rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  rw [← hNpow]; unfold LayerParams.thetaSeed LayerParams.thetaPark
  rw [← Real.rpow_add hNpos]; congr 1; ring

/-- The base tilt is at least `0.0057`. -/
theorem base_child_records_aux_psi0_ge :
    (0.0057 : ℝ) ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hs2 : Real.sqrt 2 ≤ 1.415 := by cega
  have h1 : 0.45 / 1.415 ≤ 0.45 / Real.sqrt 2 := by gcongr
  have h2 : 1 / 46.5 ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
  calc (0.0057 : ℝ) ≤ 0.45 / 1.415 * (1 / 46.5) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)

end Tower
end BoussinesqBlowup
