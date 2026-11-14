/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Time.Regularity

/-!
# Changes of time variable

Precomposition of a path with a continuous map of time preserves smooth orbits, is a contraction,
does not increase mixed-word bounds and commutes with taking continuous representatives.

## Main results

* `timeComp_orbit_contDiff`: precomposition in time preserves smooth orbits
* `timeComp_norm`: precomposition in time is a contraction
* `pointField_timeComp`: the point field of a reparametrized path is the reparametrized point field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.ParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K L : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]

section Paths

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Precomposition in time preserves smooth orbits. -/
theorem timeComp_orbit_contDiff (p : C(K, CylinderL2 P V))
    (hp : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a p)) (φ : C(L, K)) :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (p.comp φ)) :=
  (ContinuousMap.compCLM ℝ (CylinderL2 P V) φ).contDiff.comp hp

/-- Precomposition in time is a contraction. -/
private theorem timeComp_norm (φ : C(L, K)) :
    ‖ContinuousMap.compCLM ℝ (CylinderL2 P V) φ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg p)).2
  intro t
  exact p.norm_coe_le_norm (φ t)

/-- Precomposition in time does not increase mixed-word bounds. -/
theorem timeComp_block_le {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q : ℕ)
    (p : C(K, CylinderL2 P V)) (hp : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a p))
    (φ : C(L, K)) (n : ℕ) (a : LiftTangent) :
    block directions q (fun b ↦ pathTranslate P b (p.comp φ)) n a ≤
      block directions q (fun b ↦ pathTranslate P b p) n a :=
  block_comp_clm_le_of_norm_le_one directions q (ContinuousMap.compCLM ℝ (CylinderL2 P V) φ)
    (timeComp_norm P φ) _ hp n a

end Paths

/-- The point field of a reparametrized path is the reparametrized point field. -/
theorem pointField_timeComp (p : C(K, CylinderL2 P ℝ^3))
    (hp : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a p)) (φ : C(L, K)) (t : L) :
    pointField P (p.comp φ) (timeComp_orbit_contDiff P p hp φ) t = pointField P p hp (φ t) := by rfl

end Euler.LpCylinderTranslation
