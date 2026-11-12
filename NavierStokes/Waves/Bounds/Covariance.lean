/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Bounds.Interaction
import NavierStokes.Torus.Harmonics.Residual.Basic

/-!
# Covariance of finite real harmonic fields

Proposition 6.6 uses, for (6.31), the angular covariance of two wave fields with a common label. The
real part of a field is the field of its conjugate-pair coefficients `(c_m + conj c_{-m}) / 2`, so
the angular mean of a product of real parts is the real part of the angular mean of the product of
the real-projected fields (`realAngularProduct_eq`). Since the angular frequency is a nonzero
integer, only the pairs of harmonics `m` and `-m` survive that mean.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 6.6, Step 2: the angular average of a product of two waves with one
  label.
-/

noncomputable section

namespace NavierStokes.HarmonicCovariance

open Set Filter MeasureTheory CorrectionState
open scoped BigOperators ContDiff Topology
open HarmonicFields WeightedClasses

/-- The angular mean of a product of real parts is the real part of the angular mean of the product
of the real-projected fields. -/
theorem realAngularProduct_eq {D : Type} (a b : Coefficients D) (k : ℝ) (Φ : D → ℝ)
    {kp : ℤ} (hkp : kp ≠ 0) (x : D) :
    HarmonicResidual.realAngularMean (fun θ ↦
      (field a k Φ kp (x, θ)).re * (field b k Φ kp (x, θ)).re) =
      (HarmonicFields.angularMean (fun θ ↦
        field (HarmonicResidual.realCoefficients a) k Φ kp (x, θ) *
        field (HarmonicResidual.realCoefficients b) k Φ kp (x, θ))).re := by
  have hc := HarmonicFields.angularMean_field
    (HarmonicResidual.realCoefficients a * HarmonicResidual.realCoefficients b) k Φ hkp x
  simp only [HarmonicFields.field_mul] at hc
  rw [hc]
  simpa only [HarmonicFields.field_mul, HarmonicResidual.field_realCoefficients,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
    HarmonicResidual.realAngularMean_field
      (HarmonicResidual.realCoefficients a * HarmonicResidual.realCoefficients b) k Φ hkp x

end NavierStokes.HarmonicCovariance
