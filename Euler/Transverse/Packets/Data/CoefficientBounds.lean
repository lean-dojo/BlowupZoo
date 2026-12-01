/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Corrector.Basic

/-!
# Coefficient budgets for the potential and slow curl

The potential `Q_A` and curl `C_A` of Lemma 3.2(b) are built from `m / Dm` and its derivatives.
These coefficients have explicit polynomial radius and amplitude budgets.

## Main definitions

* `correctorCoefficientRadius`, `correctorCoefficientAmplitude`: the radius and amplitude of the
  corrector coefficients.

## Main results

* `corrector_coefficient_bounds`: factorial bounds for `F⁻¹`, its time derivative, the potential
  multiplier and its time derivative, from the bounds on `F⁻¹` and `M`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Data

open Set Euler.MeanCoefficients Euler.Gevrey Euler.OperatorGevreyCalculus
  Euler.SourceNormalCoefficient Euler.SourcePotentialCoefficient Euler.TransverseBoundedFrame
  Euler.TimeLpGramGevrey
open scoped ContDiff BoundedContinuousFunction

/-- The coefficient radius for the corrector, as a function of the source radius and the inverse
radius. -/
@[expose] def correctorCoefficientRadius (R Ri : ℝ) : ℝ := R+4*Ri+1

/-- The coefficient amplitude for the corrector, as a function of the source amplitude and the
inverse radius. -/
@[expose] def correctorCoefficientAmplitude (C Ri : ℝ) : ℝ :=
  1+C+3*C^2+3*Ri*C+27*(3*Ri*C)^2*(3*C^2)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup PotentialField := inferInstance
private local instance : NormedSpace ℝ PotentialField := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup NormalField := inferInstance
private local instance : NormedSpace ℝ NormalField := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,NormalField) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,NormalField) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ ℝ^3) := inferInstance
private local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ ℝ^3) := inferInstance

/-- The four coefficients of `C_A` and its time derivative are bounded in terms of the bounds on
`F⁻¹` and `M`. -/
theorem corrector_coefficient_bounds (R C Ri : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hRi : 0 ≤ Ri)
    (hInv : 2 * gramCost D.normalLower C 1 * (R + 1) ≤ Ri)
    (hI : ∀ n t x, ‖iteratedFDeriv ℝ n (D.FInv.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      C * majorant R 0 n)
    (hM : ∀ n t x, ‖iteratedFDeriv ℝ n (D.M.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      C * majorant R 0 n) :
    0 ≤ correctorCoefficientRadius R Ri ∧ 0 ≤ correctorCoefficientAmplitude C Ri ∧
    ∀ n a,
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n := by
  let Rc := correctorCoefficientRadius R Ri
  let Cc := correctorCoefficientAmplitude C Ri
  have hRc : 0 ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; positivity
  have hRR : R ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; linarith
  have hIR : 4*Ri ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; linarith
  have hN : 0 ≤ 3*Ri*C := by positivity
  have hD : 0 ≤ 3*C^2 := by positivity
  have hDt : 0 ≤ 27*(3*Ri*C)^2*(3*C^2) := by positivity
  have hCc : 0 ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; positivity
  have hC0 : C ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; nlinarith
  have hC1 : 3*C^2 ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; nlinarith
  have hCN : 3*Ri*C ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; nlinarith
  have hCT : 27*(3*Ri*C)^2*(3*C^2) ≤ Cc := by
    dsimp [Cc,correctorCoefficientAmplitude]
    nlinarith
  have hIb (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ C*majorant Rc 0 n :=
    (D.FInv.norm_iteratedFDeriv_translation_le n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hI n) a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rc hR hRR 0 n) hC)
  have hMb (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ C*majorant Rc 0 n :=
    (D.M.norm_iteratedFDeriv_translation_le n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hM n) a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rc hR hRR 0 n) hC)
  have hnormal (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
      ‖iteratedFDeriv ℝ n (D.normal.field t : ℝ^3 → ℝ^3) x‖ ≤ C*majorant R 0 n :=
    normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n (C*majorant R 0 n) (hI n) t x
  have hNb (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath
        (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower)) a‖ ≤
          (3*Ri*C)*majorant Rc 0 n :=
    (normalFunctional_translation_bound D.normal D.normalLower D.normalLower_pos D.normal_lower
      R C Ri hR hC hInv hnormal n a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) Rc (by positivity) hIR 0 n) hN)
  have hKb (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        (3*Ri*C)*majorant Rc 0 n :=
    (potentialCoefficient_translation_bound D.normal D.normalLower D.normalLower_pos D.normal_lower
      R C Ri hR hC hInv hnormal n a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) Rc (by positivity) hIR 0 n) hN)
  have hIt (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤ (3 * C ^ 2) *
          majorant Rc 0 n := by
    simpa only [pow_two, mul_assoc] using D.inverseDerivative_bound Rc C C hRc hC hC hIb hMb n a
  have hmt (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.normalDerivative) a‖ ≤ (3 * C ^ 2) *
          majorant Rc 0 n := by
    simpa only [pow_two, mul_assoc] using D.normalDerivative_bound Rc C C hRc hC hC hIb hMb n a
  have hKt (n : ℕ) (a : ℝ^3) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        (27*(3*Ri*C)^2*(3*C^2))*majorant Rc 0 n :=
    potentialTimePath_bound D.normal D.normalDerivative D.normalLower
        D.normalLower_pos D.normal_lower
      D.normalDerivative_orbit Rc (3*Ri*C) (3*C^2) hRc hN hD hNb hmt n a
  refine ⟨hRc,hCc,fun n a ↦ ?_⟩
  have hmj := majorant_nonneg Rc hRc 0 n
  exact ⟨(hIb n a).trans (mul_le_mul_of_nonneg_right hC0 hmj),
    (hIt n a).trans (mul_le_mul_of_nonneg_right hC1 hmj),
    (hKb n a).trans (mul_le_mul_of_nonneg_right hCN hmj),
    (hKt n a).trans (mul_le_mul_of_nonneg_right hCT hmj)⟩

end Euler.TransversePacketProvider.Data
