/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Endpoint.Regularity
import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-! # Terminal amplitudes for endpoint maps

A linear endpoint map that satisfies a mixed-word estimate for unit terminal data satisfies the same
estimate, scaled by `A`, for terminal data of amplitude at most `A`. The coefficient and radius
guards are the same for every nonnegative amplitude, including zero.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open ContinuousLinearMap Euler.LiftedGradientSpace Euler.ParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K U V ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Embedding terminal data as a constant time path has block norm at most one. -/
theorem constantPath_block_le (directions : ι → LiftTangent) (q : ℕ)
    (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a Y))
    (n : ℕ) (a : LiftTangent) :
    block directions q (fun b : LiftTangent ↦ pathTranslate P b (ContinuousMap.const K Y)) n a ≤
      block directions q (fun b : LiftTangent ↦ translate P b Y) n a := by
  have hn : ‖(ContinuousLinearMap.const ℝ K : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P U))‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg u)).2 (fun _ ↦ le_rfl)
  exact block_comp_clm_le_of_norm_le_one directions q
    (ContinuousLinearMap.const ℝ K : CylinderL2 P U →L[ℝ] C(K,CylinderL2 P U)) hn
    (fun b : LiftTangent ↦ translate P b Y) hY n a

end Euler.LpCylinderTranslation
