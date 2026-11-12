/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.Layer.Regularity.RecipeRegPieces
import PDE.Analysis.Normed.PiLp.CompareExp

public import BoussinesqBlowup.Evolution.Tower.Layers

/-!
# The tower as one Volterra equation

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `tower_field_aux_vec`: A vector of the plane in coordinates, with `‖u‖ ≤ |u_0| + |u_1|`.
* `tower_field_aux_clm_cont`: A matrix family with continuous entries is continuous.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer PDE
variable (κ : ℝ) (Pr : Profiles)

/-- A vector of the plane in coordinates, with `‖u‖ ≤ |u_0| + |u_1|`. -/
theorem tower_field_aux_vec (u : R2) : u = u 0 • e 0 + u 1 • e 1 ∧ ‖u‖ ≤ |u 0| + |u 1| := by
  constructor
  · ext k; fin_cases k <;> simp [e]
  · exact (PiLp.norm_le_sum_norm u).trans_eq (Fin.sum_univ_two _)

/-- A matrix in coordinates, with its norm at most the sum of its entries. -/
private theorem tower_field_aux_clm (A : R2 →L[ℝ] R2) :
    (∀ v : R2, A v = v 0 • A (e 0) + v 1 • A (e 1)) ∧ ‖A‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      |A (e j) i| := by
  have hv : ∀ v : R2, A v = v 0 • A (e 0) + v 1 • A (e 1) := fun v ↦ by
    conv_lhs => rw [(tower_field_aux_vec v).1]
    rw [map_add, map_smul, map_smul]
  exact ⟨hv, (tower_layers_lip_aux_opNorm2 A).trans_eq Finset.sum_comm⟩

/-- A matrix family with continuous entries is continuous. -/
theorem tower_field_aux_clm_cont {S : Set ℝ} {A : ℝ → (R2 →L[ℝ] R2)}
    (h : ∀ i j : Fin 2, ContinuousOn (fun t ↦ A t (e j) i) S) : ContinuousOn A S := by
  rw [continuousOn_clm_apply]
  intro v
  have e1 : (fun t ↦ A t v) = fun t ↦ v 0 • ((A t (e 0) 0) • e 0 + (A t (e 0) 1) • e 1)
      + v 1 • ((A t (e 1) 0) • e 0 + (A t (e 1) 1) • e 1) := by
    funext t
    rw [(tower_field_aux_clm (A t)).1 v, ← (tower_field_aux_vec (A t (e 0))).1,
      ← (tower_field_aux_vec (A t (e 1))).1]
  rw [e1]
  have c0 : ContinuousOn (fun _ : ℝ ↦ e 0) S := continuousOn_const
  have c1 : ContinuousOn (fun _ : ℝ ↦ e 1) S := continuousOn_const
  exact ((((h 0 0).smul c0).add ((h 1 0).smul c1)).const_smul (v 0)).add
    ((((h 0 1).smul c0).add ((h 1 1).smul c1)).const_smul (v 1))

end Tower
end Evolution
end BoussinesqBlowup
