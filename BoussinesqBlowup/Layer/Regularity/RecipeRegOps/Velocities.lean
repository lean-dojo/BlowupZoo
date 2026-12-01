/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv.Regularity

public import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.ModelSize

/-!
# Lipschitz bound of the model velocity

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `reg_uMpres_lip_aux_requad_sub`: `requad q` is additive in its two inputs.
* `reg_uMpres_lip_aux_out_pair`: The slot sum `∑_q requad q (pk1 q) (pk2 q) s` of smooth functions
  bounded by `E` is smooth and bounded by `2E`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
open Layer

/-- `requad q` is additive in its two inputs. -/
theorem reg_uMpres_lip_aux_requad_sub (q s : Fin 2) (a b a' b' : ℝ) :
    requad q (a - a') (b - b') s = requad q a b s - requad q a' b' s := by
  unfold requad
  split_ifs <;> ring

/-- The slot sum `∑_q requad q (pk1 q) (pk2 q) s` of smooth functions bounded by `E` is smooth and
bounded by `2E`. -/
theorem reg_uMpres_lip_aux_out_pair {S : Set R2} (hS : IsOpen S) {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (pk1 pk2 : Fin 2 → R2 → ℝ)
    (h : ∀ q : Fin 2, (ContDiffOn ℝ ∞ (pk1 q) S ∧ Analysis.cnormOn S n (pk1 q) ≤ ENNReal.ofReal E) ∧
      (ContDiffOn ℝ ∞ (pk2 q) S ∧ Analysis.cnormOn S n (pk2 q) ≤ ENNReal.ofReal E)) (s : Fin 2) :
    ContDiffOn ℝ ∞ (fun x ↦ ∑ q : Fin 2, requad q (pk1 q x) (pk2 q x) s) S ∧
      Analysis.cnormOn S n (fun x ↦ ∑ q : Fin 2, requad q (pk1 q x) (pk2 q x) s) ≤
        ENNReal.ofReal (E + E) := by
  have hterm := fun q ↦ reg_uFrPres_size_aux_requad (h q).1 (h q).2 q s
  refine ⟨ContDiffOn.sum fun q _ ↦ (hterm q).1, ?_⟩
  have := cnormOn_sum_le hS Finset.univ (fun q x ↦ requad q (pk1 q x) (pk2 q x) s)
      (fun q _ ↦ (hterm q).1)
    (fun _ ↦ E) (fun _ _ ↦ hE) (fun q _ ↦ (hterm q).2)
  have h2 : (∑ _q : Fin 2, E) = E + E := by rw [Fin.sum_univ_two]
  rw [h2] at this
  exact this

end Evolution
end BoussinesqBlowup
