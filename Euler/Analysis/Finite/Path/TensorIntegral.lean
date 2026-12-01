/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Finite.Path.Tensor
public import Euler.Analysis.Continuous.Time.Integral

/-!
# Tensor paths commute with constants and time integrals

The tensor-path map sends a constant path of tensors to the constant tensor path, and commutes with
the Bochner time integral over `[0,T]`. These identities let a path-space integral equation be
differentiated in space at every order.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section


namespace Euler.FinitePathTensor

open Set Euler.ContinuousTimeIntegral Euler.VolterraConvolution

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The tensor path of a constant tensor of paths is the constant path. -/
theorem tensorPath_const {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (n : ℕ) (A : E [×n]→L[ℝ] V) :
    tensorPathMap n ((ContinuousLinearMap.const ℝ K).compContinuousMultilinearMap A) =
      (ContinuousLinearMap.const ℝ K) A := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorPathMap_apply]
  rfl

/-- The tensor path of the time integral is the time integral of the tensor path. -/
theorem tensorPath_integral (T : ℝ) (hT : 0 ≤ T) (n : ℕ)
    (A : E [×n]→L[ℝ] C(Icc (0 : ℝ) T, V)) :
    tensorPathMap n ((integral T hT).compContinuousMultilinearMap A) =
      integral T hT (tensorPathMap n A) := by
  apply ContinuousMap.ext
  intro t
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorPathMap_apply]
  let ev : (E [×n]→L[ℝ] V) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear v
  change (∫ s in (0 : ℝ)..(t : ℝ), extendPath T hT (A v) s) =
    ev (∫ s in (0 : ℝ)..(t : ℝ), extendPath T hT (tensorPathMap n A) s)
  have he : extendPath T hT (A v) =
      fun s ↦ ev (extendPath T hT (tensorPathMap n A) s) := by
    funext s
    change A v (projIcc 0 T hT s) = tensorPathMap n A (projIcc 0 T hT s) v
    rw [tensorPathMap_apply]
  rw [he]
  exact ev.intervalIntegral_comp_comm
    ((extendPath_continuous T hT (tensorPathMap n A)).intervalIntegrable 0 t)

end Euler.FinitePathTensor
