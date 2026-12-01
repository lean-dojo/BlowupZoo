/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.CoefficientBounds

public import Euler.Packets.Source.Coefficients.Correction
import Euler.Packets.Coefficients.Gevrey

/-!
# Gevrey bounds for the correction coefficients

The correction equation (3.51) needs Gevrey derivative bounds of the form (3.1) on its coefficients.
Such bounds for `F`, `Fₜ` and `F⁻¹` with a common radius `R` give them for the pressure metric, the
linear coefficient and the three quadratic coefficients. Each derived bound has radius `4R` and an
amplitude that is an explicit product of the input amplitudes. None of these constants depends on
the correction order, the cutoff or the frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.PacketCylinderField Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (R C0 C1 CI : ℝ) (hR : 0 ≤ R) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCI : 0 ≤ CI)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C0 *
    majorant R 0 n)
  (hF1 : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C1 *
    majorant R 0 n)
  (hFI : ∀ n t x, ‖iteratedFDeriv ℝ n (D.FInv.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CI *
    majorant R 0 n)

include hR hC0 hF in
/-- The translated deformation path inherits the Gevrey bound of `F`. -/
theorem frameCoefficient_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (frameCoefficient D).path) a‖ ≤
        C0*majorant R 0 n :=
  D.F.norm_iteratedFDeriv_translation_le n (C0*majorant R 0 n)
    (mul_nonneg hC0 (majorant_nonneg R hR 0 n)) (hF n) a

include hR hC1 hF1 in
/-- The translated path of `Fₜ` inherits the Gevrey bound of `Fₜ`. -/
private theorem frameTimeCoefficient_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (frameTimeCoefficient D).path) a‖ ≤
        C1*majorant R 0 n :=
  D.F₁.norm_iteratedFDeriv_translation_le n (C1*majorant R 0 n)
    (mul_nonneg hC1 (majorant_nonneg R hR 0 n)) (hF1 n) a

include hR hCI hFI in
/-- The translated inverse deformation path inherits the Gevrey bound of `F⁻¹`. -/
private theorem inverseCoefficient_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (inverseCoefficient D).path) a‖ ≤
        CI*majorant R 0 n :=
  D.FInv.norm_iteratedFDeriv_translation_le n (CI*majorant R 0 n)
    (mul_nonneg hCI (majorant_nonneg R hR 0 n)) (hFI n) a

include hR hCI hFI in
/-- The pressure metric `G` satisfies a Gevrey bound with amplitude `3·CI²` and radius `4R`. -/
theorem metricCoefficient_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (metricCoefficient D).path) a‖ ≤
      (3*CI*CI)*majorant (4*R) 0 n := by
  have hi := inverseCoefficient_bound D R CI hR hCI hFI
  exact Coefficient.bound_mono_radius (metricCoefficient D) R (4*R) (3*CI*CI)
    hR (by linarith) (by positivity)
    (Coefficient.comp_bound (inverseCoefficient D) (inverseCoefficient D).adjoint
      R CI CI hR hCI hCI hi ((inverseCoefficient D).adjoint_bound R CI hi)) n a

include hR hC1 hCI hF1 hFI in
/-- The linear coefficient `2F⁻¹Fₜ` satisfies a Gevrey bound with amplitude `6·CI·C1` and radius
`4R`. -/
theorem linearCoefficient_bound (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (linearCoefficient D).path) a‖ ≤
      (6*CI*C1)*majorant (4*R) 0 n := by
  have hi := inverseCoefficient_bound D R CI hR hCI hFI
  have h1 := frameTimeCoefficient_bound D R C1 hR hC1 hF1
  have hp := Coefficient.comp_bound (inverseCoefficient D) (frameTimeCoefficient D)
    R CI C1 hR hCI hC1 hi h1
  have hs := Coefficient.smul_bound ((inverseCoefficient D).comp (frameTimeCoefficient D))
    2 R (3*CI*C1) hp
  apply Coefficient.bound_mono_radius (linearCoefficient D) R (4*R) (6*CI*C1)
    hR (by linarith) (by positivity) _ n a
  intro k x
  simpa only [linearCoefficient, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
    (hs k x).trans_eq (show (|2| * (3*CI*C1))*majorant R 0 k =
      (6*CI*C1)*majorant R 0 k by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring)

include hR hC0 hCI hF hFI in
/-- For `|κ| ≤ 1`, the quadratic coefficient `κF⁻¹∂ᵢF` satisfies a Gevrey bound with amplitude
`3·CI·C0·R` and radius `4R`. -/
theorem quadraticCoefficient_bound (κ : ℝ) (hκ : |κ| ≤ 1) (i : Fin 3) (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (quadraticCoefficient D κ i).path) a‖ ≤
      (3*CI*(C0*R))*majorant (4*R) 0 n := by
  have hi := Coefficient.bound_mono_radius (inverseCoefficient D) R (4*R) CI
    hR (by linarith) hCI (inverseCoefficient_bound D R CI hR hCI hFI)
  have hunit : ‖(EuclideanSpace.single i 1 : ℝ^3)‖ ≤ 1 := by simp
  have hd := Coefficient.spatialDerivative_bound (frameCoefficient D)
    (EuclideanSpace.single i 1) hunit R C0 hR hC0 (frameCoefficient_bound D R C0 hR hC0 hF)
  have hp := Coefficient.comp_bound (inverseCoefficient D)
    ((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1))
    (4*R) CI (C0*R) (by positivity) hCI (by positivity) hi hd
  have hs := Coefficient.smul_bound
    ((inverseCoefficient D).comp
      ((frameCoefficient D).spatialDerivative (EuclideanSpace.single i 1)))
    κ (4*R) (3*CI*(C0*R)) hp n a
  exact hs.trans (by
    have hnon : 0 ≤ (3*CI*(C0*R))*majorant (4*R) 0 n :=
      mul_nonneg (by positivity) (majorant_nonneg (4*R) (by positivity) 0 n)
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hκ hnon)

end Euler.PacketCorrectionCoefficients
