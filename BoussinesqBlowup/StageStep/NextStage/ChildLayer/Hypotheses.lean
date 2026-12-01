/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.Evolution.TowerTimeSmooth

public import BoussinesqBlowup.StageStep.NextStage.DriveWindow
import BoussinesqBlowup.StageStep.NextStage.LeverBudget
import CAS.CEGA
import BoussinesqBlowup.StageStep.NextStage.StageHyps

/-!
# The well formed base and the stage hypotheses of a layer

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `chain_pde_layer_gauge_aux_pow3`: `3^x ≤ L^x` for `L ≥ 3` and `x ≥ 0`.
* `chain_pde_layer_gauge_aux_logb`: `a = 3^(log_3 a)` with `log_3 a ≥ 0` for `a ≥ 1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- `3^x ≤ L^x` for `L ≥ 3` and `x ≥ 0`. -/
theorem chain_pde_layer_gauge_aux_pow3 (L x : ℝ) (hL : 3 ≤ L) (hx : 0 ≤ x) : (3 : ℝ) ^ x ≤ L ^ x :=
  Real.rpow_le_rpow (by norm_num) hL hx

/-- `a = 3^(log_3 a)` with `log_3 a ≥ 0` for `a ≥ 1`. -/
theorem chain_pde_layer_gauge_aux_logb (a : ℝ) (ha : 1 ≤ a) : a = (3 : ℝ) ^ Real.logb 3 a ∧
    0 ≤ Real.logb 3 a := by
  refine ⟨(Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm, ?_⟩
  exact Real.logb_nonneg (by norm_num) ha

end Tower
end BoussinesqBlowup
