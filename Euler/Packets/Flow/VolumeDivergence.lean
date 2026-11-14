/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import Euler.Analysis.Smooth.Flow.Deformation.Volume
public import Euler.Packets.Potential.Piola.Algebra
import Euler.Analysis.Transport.Flow.Lagrangian

/-!
# Divergence under a volume-preserving pushforward

If `X` has determinant one near `x`, pushing a field `v` forward by `X`
does not change its divergence. The derivative of `DX` has a term with the
second derivative of `X`, and two facts remove it. Jacobi's formula turns
determinant one into a trace-free logarithmic derivative, and the symmetry
of the second derivative lets that trace act on `v`. This is the Piola
identity behind the divergence-free packet fields.

## Main results

* `determinant_derivative_trace_zero`: Jacobi's formula for a determinant-one field.
* `divergence_of_pullback`: `div w (X x) = div v x` when `w ∘ X = (DX) v`.
* `divergence_pushforward`: the pushforward by a determinant-one map keeps the divergence.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketVolumeDivergence

open Set Filter ContinuousLinearMap EulerSmoothLimit Euler.PacketPiola
open scoped Topology ContDiff


/-- The coordinate trace of an operator is the trace of its matrix. -/
private theorem coordinateTrace_eq_matrix (A : ℝ^3 →L[ℝ] ℝ^3) :
    coordinateTrace A = (operatorMatrix A).trace := by rfl

/-- The determinant of the operator matrix is the determinant of the
operator. -/
theorem operatorMatrix_det (A : ℝ^3 →L[ℝ] ℝ^3) :
    (operatorMatrix A).det = A.det := by
  change (operatorMatrix A).det = LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The coordinate trace is invariant under swapping the factors of a
composition. -/
private theorem coordinateTrace_comp_comm (A B : ℝ^3 →L[ℝ] ℝ^3) :
    coordinateTrace (A.comp B) = coordinateTrace (B.comp A) := by
  rw [coordinateTrace_eq_matrix, coordinateTrace_eq_matrix,
    operatorMatrix_comp, operatorMatrix_comp]
  exact Matrix.trace_mul_comm _ _

/-- The coordinate trace is invariant under conjugation. -/
private theorem coordinateTrace_conjugate (A : ℝ^3 ≃L[ℝ] ℝ^3) (B : ℝ^3 →L[ℝ] ℝ^3) :
    coordinateTrace ((A.toContinuousLinearMap.comp B).comp A.symm.toContinuousLinearMap) =
      coordinateTrace B := by
  rw [coordinateTrace_comp_comm]
  congr 1
  ext v
  simp

/-- If the determinant is one near `x`, the logarithmic derivative
`(∂_v F) F⁻¹` has zero trace in every direction `v` (Jacobi's formula). -/
private theorem determinant_derivative_trace_zero (F : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (x v : ℝ^3) (A : ℝ^3 ≃L[ℝ] ℝ^3)
    (hA : F x = A.toContinuousLinearMap) (hF : DifferentiableAt ℝ F x)
    (hdet : (fun y ↦ (operatorMatrix (F y)).det) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) :
    coordinateTrace ((fderiv ℝ F x v).comp A.symm.toContinuousLinearMap) = 0 := by
  let L : ℝ → Mat3 := fun s ↦ operatorMatrix (F (x+s•v))
  let M : Mat3 := operatorMatrix ((fderiv ℝ F x v).comp A.symm.toContinuousLinearMap)
  have hline : HasDerivAt (fun s : ℝ ↦ F (x+s•v)) (fderiv ℝ F x v) 0 := by
    have hF' : HasFDerivAt F (fderiv ℝ F x) (x+(0 : ℝ)•v) := by
      simpa only [zero_smul, add_zero] using hF.hasFDerivAt
    have h := hF'.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v))
    simpa only [Function.comp_def, Pi.add_apply, Pi.smul_apply, id_eq,
      zero_smul, add_zero, one_smul, zero_add] using h
  have hmat : M*L 0 = operatorMatrix (fderiv ℝ F x v) := by
    dsimp only [M, L]
    rw [zero_smul, add_zero, ← operatorMatrix_comp]
    congr 1
    ext u
    simp only [comp_apply, hA, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hentry (i j : Fin 3) :
      HasDerivAt (fun s ↦ L s i j) ((M*L 0) i j) 0 := by
    rw [hmat]
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0
      ((ContinuousLinearMap.apply ℝ ℝ^3 (EuclideanSpace.single j 1)).hasFDerivAt.comp_hasDerivAt 0
        hline)
  have hd := Euler.DeformationVolume.determinant_hasDerivAt L (fun _ ↦ M) 0 hentry
  have hlim : Tendsto (fun s : ℝ ↦ x+s•v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ ↦ x+s•v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using
      hc.tendsto (0 : ℝ)
  have he : (fun s ↦ (L s).det) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := hdet.comp_tendsto hlim
  have hzero := hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq he)
  have hval : (L 0).det = 1 := he.eq_of_nhds
  rw [hval, mul_one] at hzero
  rw [coordinateTrace_eq_matrix]
  exact hzero

/-- If `w ∘ X = (DX) v` near `x` and `X` is `C²` with determinant one near
`x`, then `div w (X x) = div v x`. -/
private theorem divergence_of_pullback (X v w : ℝ^3 → ℝ^3) (x : ℝ^3)
    (A : ℝ^3 ≃L[ℝ] ℝ^3) (hX : ContDiffAt ℝ 2 X x)
    (hA : fderiv ℝ X x = A.toContinuousLinearMap)
    (hdet : (fun y ↦ (operatorMatrix (fderiv ℝ X y)).det) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w (X x))
    (hpull : (w ∘ X) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ X y (v y)) :
    divergence w (X x) = divergence v x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs : (fderiv ℝ (fderiv ℝ X) x).flip (v x) = fderiv ℝ (fderiv ℝ X) x (v x) := by
    apply ContinuousLinearMap.ext
    intro a
    exact (hX.isSymmSndFDerivAt (by simp)).eq a (v x)
  have hXA : HasFDerivAt X A.toContinuousLinearMap x := by
    rw [← hA]
    exact (hX.differentiableAt two_ne_zero).hasFDerivAt
  have hd := Euler.Lagrangian.derivative_pullback_inverse w X A x hXA hw
  rw [hpull.fderiv_eq (𝕜 := ℝ), (hD.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv,
    hA, hs] at hd
  have hz := determinant_derivative_trace_zero (fderiv ℝ X) x (v x) A hA hD hdet
  rw [divergence_eq_trace, ← coordinateTrace_eq_linearTrace, hd, add_comp, map_add,
    coordinateTrace_conjugate, hz, add_zero, coordinateTrace_eq_linearTrace]
  rfl

/-- The divergence of the pushforward `(DX v) ∘ Y` by a determinant-one map
`X` with left inverse `Y` equals the divergence of `v`. -/
theorem divergence_pushforward (X Y v : ℝ^3 → ℝ^3) (x : ℝ^3)
    (A : ℝ^3 ≃L[ℝ] ℝ^3) (hX : ContDiffAt ℝ 2 X x)
    (hA : fderiv ℝ X x = A.toContinuousLinearMap)
    (hdet : (fun y ↦ (operatorMatrix (fderiv ℝ X y)).det) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ))
    (hleft : ∀ y, Y (X y) = y)
    (hY : DifferentiableAt ℝ Y (X x)) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y ↦ fderiv ℝ X (Y y) (v (Y y))) (X x) = divergence v x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X (Y y) (v (Y y))) (X x) := by
    have hg : DifferentiableAt ℝ (fun y ↦ fderiv ℝ X y (v y)) (Y (X x)) := by
      rw [hleft]
      exact hD.clm_apply hv
    exact hg.comp (X x) hY
  apply divergence_of_pullback X v _ x A hX hA hdet hv hw
  exact Filter.Eventually.of_forall (fun y ↦ by simp only [Function.comp_apply, hleft])

end Euler.PacketVolumeDivergence
