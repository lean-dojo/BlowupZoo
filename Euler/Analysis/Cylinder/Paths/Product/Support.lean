/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Lp.Paths
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Support of cylinder products

Products `L(p) q` are supported where the multiplying factor `q` is supported.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (S : Set ℝ^3) (hS : MeasurableSet S)

/-- A continuous path with values in a supported space, as a path in that space. -/
@[expose] def supportedPath (p : C(K, LiftL2 P)) (h : ∀ t, p t ∈ Supported P ℝ^3 S hS) :
    C(K,Supported P ℝ^3 S hS) :=
  ⟨fun t ↦ ⟨p t,h t⟩, p.continuous.subtype_mk h⟩

omit [CompactSpace K] in
/-- Including the supported path gives back the original path. -/
@[simp] theorem include_supportedPath (p : C(K, LiftL2 P))
    (h : ∀ t, p t ∈ Supported P ℝ^3 S hS) :
    includePath P S hS (supportedPath P S hS p h) = p := by rfl

variable (p q : C(K, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a q))

end Euler.CylinderPathProduct
