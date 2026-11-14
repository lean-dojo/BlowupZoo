/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Sobolev.BoundedField
public import Euler.Analysis.Lp.Smooth.JetField
public import Euler.Analysis.Smooth.Paths.Coefficient.Map
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# Bounded smooth coefficient paths from smooth L² jets

Finite-dimensional Sobolev evaluation supplies the uniform norm at every
spatial order. The resulting coefficient path contains the original field
and its derivative tensors; no bounded-derivative hypothesis is added.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerMeanSobolevBoundedField

open MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped BoundedContinuousFunction ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The `n`-linear maps from `ℝ³` to `V` form a finite-dimensional space. -/
local instance tensorFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (ℝ^3 [×n]→L[ℝ] V) := by
  let J : (ℝ^3 [×n]→L[ℝ] V) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n ↦ ℝ^3) V :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective J ContinuousMultilinearMap.toMultilinearMap_injective

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The raw L² family as a uniformly smooth bounded coefficient path. -/
@[expose] def coefficientPath (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) : SmoothTimeField K ℝ^3 V where
  field := ⟨fun t ↦ finiteField (A t), continuous_finiteField A hA⟩
  smooth t := by
    change ContDiff ℝ ∞ (fun x ↦ finiteField (A t) x)
    simpa only [finiteField_apply] using (A t).smooth
  jet n := ⟨fun t ↦ finiteField (jetField n (A t)),
    continuous_finiteField (fun t ↦ jetField n (A t)) (continuous_jetField_jet A hA n)⟩
  jet_eq n t x := by
    change finiteField (jetField n (A t)) x =
      iteratedFDeriv ℝ n (fun y ↦ finiteField (A t) y) x
    simp only [finiteField_apply, jetField_field]

/-- The coefficient path evaluates to the field. -/
@[simp] theorem coefficientPath_apply (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (t : K) (x : ℝ^3) :
    (coefficientPath A hA).field t x = (A t).field x := finiteField_apply _ _

end EulerMeanSobolevBoundedField
