/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.StageStep.StepRecords.RunFacts.History

/-!
# The facts of a partial run at the parking time

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `stepFacts_suppliers_aux_phaseDatum_facts`: The initial phase datum of a background has norm at
  most `sqrt (1 + Xin^2)` and linear part the seed direction.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The seed direction `e₁' - X e₂'` has length `sqrt (1 + X^2)`. -/
private theorem stepFacts_suppliers_aux_norm_seed (a X : ℝ) : ‖(frameE1 a - X • frameE2 a : R2)‖ =
    Real.sqrt (1 + X ^ 2) := by
  have hseed : (frameE1 a - X • frameE2 a : R2) = (Real.cos a + X * Real.sin a) • e 0 +
      (Real.sin a - X * Real.cos a) • e 1 := by
    simp only [frameE1, frameE2, smul_add, smul_smul]
    module
  rw [hseed, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp [e]
  linear_combination (1 + X ^ 2) * Real.cos_sq_add_sin_sq a

/-- The initial phase datum of a background has norm at most `sqrt (1 + Xin^2)` and linear part the
seed direction. -/
theorem stepFacts_suppliers_aux_phaseDatum_facts (B : Background) (M : ℕ) (hM : 1 ≤ M) :
    ‖Layer.phaseDatum B M‖ ≤ Real.sqrt (1 + B.Xin ^ 2) ∧
    Analysis.Poly.linVec (Layer.phaseDatum B M) = B.seedDir ∧
      ‖B.seedDir‖ = Real.sqrt (1 + B.Xin ^ 2) := by
  have hnorm : ‖B.seedDir‖ = Real.sqrt (1 + B.Xin ^ 2) := by
    unfold Background.seedDir Background.e1' Background.e2'
    exact stepFacts_suppliers_aux_norm_seed _ _
  refine ⟨?_, ?_, hnorm⟩
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun ij ↦ ?_
    rw [← hnorm, Real.norm_eq_abs]
    have hc : Layer.phaseDatum B M ij =
        (Analysis.jet M (Analysis.linForm B.seedDir)).coeff ij.val.1 ij.val.2 := by
      unfold Layer.phaseDatum Analysis.Poly.coeff
      rw [dite_eq_left ij.property]
    rw [hc, Analysis.jet_linForm]
    split_ifs
    · exact abs_apply_le_norm _ 0
    · exact abs_apply_le_norm _ 1
    · rw [abs_zero]; exact norm_nonneg _
  · rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec]
    exact Evolution.Tower.initial_partialRun_aux_seed B M hM

end Tower
end BoussinesqBlowup
