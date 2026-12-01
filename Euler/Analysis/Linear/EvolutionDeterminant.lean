/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Linear.Fundamental.Path
import PDE.Analysis.Matrix.Determinant.Derivative
public import Mathlib.LinearAlgebra.Trace

/-!
# Jacobi's formula and determinant preservation

For a matrix path with `F' = M·F`, the determinant satisfies `(det F)' = tr M·det F`, in every
finite dimension and without an invertibility assumption. The operator version follows by
passing to coordinates, where composition, determinant and trace are preserved. For the
linear evolution `F' = B·F` with trace-free `B`, the determinant is therefore constant, and
the constructed evolution starting at the identity has determinant one. This is the
identity `det F = 1` of (3.6) in §3.2 for the deformation gradient `F` with `Fₜ = MF`.
The derivative of the determinant comes from LeanPDE's `PDE.Analysis.Matrix.hasFDerivAt_det`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.LinearEvolutionDeterminant

open Set Matrix Euler.VolterraConvolution Euler.LinearDuhamel
open scoped Matrix.Norms.Elementwise

/-- Jacobi's formula `(det F)' = tr M·det F` for matrix paths with `F' = M·F`. -/
private theorem matrixJacobi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F M : ℝ → Matrix ι ι ℝ) (S : Set ℝ) (t : ℝ)
    (hF : HasDerivWithinAt F (M t * F t) S t) :
    HasDerivWithinAt (fun s ↦ (F s).det) ((M t).trace * (F t).det) S t := by
  refine ((PDE.Analysis.Matrix.hasFDerivAt_det (F t)).comp_hasDerivWithinAt t hF).congr_deriv ?_
  refine (PDE.Analysis.Matrix.detDerivative_apply (F t) (M t * F t)).trans ?_
  calc
    _ = ((M t * F t) * (F t).adjugate).trace := by
      simp only [trace, diag, Matrix.mul_apply, mul_comm]
    _ = (M t).trace * (F t).det := by
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul]
      exact mul_comm _ _

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous linear maps of `E` as matrices in a fixed basis. -/
private def operatorCoordinates :
    (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  ((LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E)).toLinearMap.comp
    (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap

/-- Coordinates turn composition into matrix multiplication. -/
private theorem operatorCoordinates_comp (A B : E →L[ℝ] E) :
    operatorCoordinates (A.comp B) = operatorCoordinates A * operatorCoordinates B := by
  exact LinearMap.toMatrix_comp (Module.finBasis ℝ E) (Module.finBasis ℝ E)
    (Module.finBasis ℝ E) A.toLinearMap B.toLinearMap

/-- Coordinates preserve the determinant. -/
private theorem operatorCoordinates_det (A : E →L[ℝ] E) :
    (operatorCoordinates A).det = A.det :=
  LinearMap.det_toMatrix (Module.finBasis ℝ E) A.toLinearMap

/-- Coordinates preserve the trace. -/
private theorem operatorCoordinates_trace (A : E →L[ℝ] E) :
    (operatorCoordinates A).trace = LinearMap.trace ℝ E A.toLinearMap :=
  (LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E) A.toLinearMap).symm

/-- The finite-dimensional Jacobi formula does not assume invertibility. -/
private theorem operatorJacobi (F M : ℝ → (E →L[ℝ] E)) (S : Set ℝ) (t : ℝ)
    (hF : HasDerivWithinAt F ((M t).comp (F t)) S t) :
    HasDerivWithinAt (fun s ↦ (F s).det)
      (LinearMap.trace ℝ E (M t).toLinearMap * (F t).det) S t := by
  have hc := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := E →L[ℝ] E)
    (F := Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (x := F t) (operatorCoordinates (E := E))
  have hm := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
    (F := E →L[ℝ] E)
    (E := Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) t hc hF
  have hm' := hm.congr_deriv (operatorCoordinates_comp (M t) (F t))
  have h := matrixJacobi (fun s ↦ operatorCoordinates (F s))
    (fun s ↦ operatorCoordinates (M s)) S t hm'
  simpa only [operatorCoordinates_det, operatorCoordinates_trace] using h

end Operators

end Euler.LinearEvolutionDeterminant

namespace Euler.LinearDuhamel.Evolution

open Set Euler.VolterraConvolution Euler.LinearEvolutionDeterminant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {hT : 0 ≤ T} {B : C(Icc (0 : ℝ) T, E →L[ℝ] E)}

/-- With trace-free coefficient, the determinant of the forward evolution is constant. -/
private theorem det_forward_eq_initial (U : Evolution T hT B)
    (htrace : ∀ t, LinearMap.trace ℝ E (B t).toLinearMap = 0)
    (t : Icc (0 : ℝ) T) : (U.forward t).det = (U.forward ⟨0, le_rfl, hT⟩).det := by
  have hd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ (extendPath T hT U.forward r).det) 0 (Icc 0 T) s := by
    intro s hs
    have hF := U.derivative ⟨s, hs⟩
    have h := operatorJacobi (extendPath T hT U.forward) (extendPath T hT B)
      (Icc 0 T) s (by
        simpa only [extendPath, projIcc_of_mem hT hs] using hF)
    simpa only [extendPath, projIcc_of_mem hT hs, htrace, zero_mul] using h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s _ ↦ by simp) (convex_Icc (0 : ℝ) T)
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) t.property
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, extendPath,
    projIcc_of_mem hT t.property, projIcc_of_mem hT ⟨le_rfl, hT⟩] using h

end Euler.LinearDuhamel.Evolution

namespace Euler.LinearDuhamel

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- With trace-free coefficient, the constructed evolution has determinant one. -/
theorem constructedEvolution_det_one (T : ℝ) (hT : 0 ≤ T)
    (B : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (htrace : ∀ t, LinearMap.trace ℝ E (B t).toLinearMap = 0)
    (t : Icc (0 : ℝ) T) : ((constructedEvolution T hT B).forward t).det = 1 := by
  rw [(constructedEvolution T hT B).det_forward_eq_initial htrace t,
    constructedEvolution_initial]
  exact LinearMap.det_id

end Euler.LinearDuhamel
