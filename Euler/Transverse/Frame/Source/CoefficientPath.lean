/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Transverse.Frame.Source.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity.Finset

/-!
# Coefficient paths for the transverse inverse

Evaluating a uniformly smooth coefficient field at a point gives a time path of coefficients.
Restriction to the reference plane, `A ↦ A R⊥`, is a linear contraction.

## Main definitions

* `pathEvaluation`: evaluation at a point, uniformly along the time path.
* `referenceRestriction`: the linear map `A ↦ A R⊥`.

## Main results

* `norm_referenceEmbedding_le`: `‖R⊥‖ ≤ 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

open scoped BoundedContinuousFunction

namespace Euler.TransverseSourceCoefficientPath

open Set ContinuousLinearMap Euler.TransverseFrameCoordinates Euler.TransverseSourceFrame

section Evaluation

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V) := inferInstance

/-- Spatial evaluation, performed uniformly along the time path. -/
@[expose] def pathEvaluation (x : ℝ^3) : C(K, ℝ^3 →ᵇ V) →L[ℝ] C(K, V) :=
  (BoundedContinuousFunction.evalCLM ℝ x).compLeftContinuous ℝ K

end Evaluation

section Frame

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private local instance : NormedAddCommGroup (U →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] ℝ^3) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,U →L[ℝ] ℝ^3) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,U →L[ℝ] ℝ^3) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, ℝ^3 →L[ℝ] ℝ^3) :=
    inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable (m₀ : ℝ^3) (Rperp : U ≃ₗᵢ[ℝ] referencePlane m₀)

/-- The reference embedding `R⊥` has norm at most one. -/
theorem norm_referenceEmbedding_le : ‖referenceEmbedding m₀ Rperp‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  change ‖Rperp v‖ ≤ 1*‖v‖
  rw [one_mul, Rperp.norm_map]

/-- Restriction of a coefficient operator to the reference plane, `A ↦ A R⊥`. -/
@[expose] def referenceRestriction : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] (U →L[ℝ] ℝ^3) :=
  (compL ℝ U ℝ^3 ℝ^3).flip (referenceEmbedding m₀ Rperp)

end Frame

end Euler.TransverseSourceCoefficientPath
