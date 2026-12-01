/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Function.Jacobian
import PDE.Analysis.Matrix.Determinant.Derivative

/-!
# Jacobi's formula and volume preservation

Along the deformation equation `Ḟ = M F` in three dimensions, `det F` satisfies Jacobi's formula
`(det F)' = tr M · det F`. A bijective differentiable map with unit Jacobian determinant preserves
Haar measure. Together these give incompressibility of the particle map of §3.8 from `div b = 0`.
The derivative of the determinant is LeanPDE's `PDE.Analysis.Matrix.hasFDerivAt_det`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section

section

namespace Euler.DeformationVolume

open Matrix Set MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- Jacobi's formula along the three-dimensional deformation equation, including
singular matrices; no inverse determinant is used. -/
theorem determinant_hasDerivAt (F M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) ((M t * F t) i j) t) :
    HasDerivAt (fun s ↦ (F s).det) ((M t).trace * (F t).det) t := by
  refine ((PDE.Analysis.Matrix.hasFDerivAt_det (F t)).comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (hF i))).congr_deriv ?_
  refine (PDE.Analysis.Matrix.detDerivative_apply (F t) (M t * F t)).trans ?_
  calc
    _ = ((M t * F t) * (F t).adjugate).trace := by
      simp only [trace, diag, Matrix.mul_apply, mul_comm]
    _ = (M t).trace * (F t).det := by
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul]
      exact mul_comm _ _

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bijective differentiable map with unit Jacobian preserves Lebesgue measure. -/
theorem measurePreserving_of_det_one (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → E) (F : E → E →L[ℝ] E)
    (hf : ∀ x, HasFDerivAt f (F x) x) (hbij : Function.Bijective f)
    (hdet : ∀ x, (F x).det = 1) : MeasurePreserving f μ μ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x ↦ (hf x).continuousAt)
  refine ⟨hc.measurable, ?_⟩
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar μ
    (s := (univ : Set E)) (f' := F) MeasurableSet.univ.nullMeasurableSet
    (fun x _ ↦ (hf x).hasFDerivWithinAt) hbij.1.injOn
  simp only [hdet, abs_one, ENNReal.ofReal_one, Measure.restrict_univ,
    image_univ, hbij.2.range_eq] at hm
  change Measure.map f (μ.withDensity 1) = μ at hm
  rwa [withDensity_one] at hm

end ChangeOfVariables

end Euler.DeformationVolume

end

end
