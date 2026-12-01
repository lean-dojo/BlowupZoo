/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.StrainIntegrability

/-!
# Strain pairings of functions below the envelope of the energy

## Motivation

Is the strain pairing of a function finite, and how large is it, when the function is only known
to be bounded in the weighted sup norms of the energy? This module answers with one envelope and
one constant (step 4 of the outline, the bootstrap; the bounds are used by the transport of the
strain pairings and by the comparison for 3D Euler; question `bb-steps`).

## The idea

The weights of `E₄` grow at least like `|y|⁻²` at the origin and like `|y|^{1/16}` at infinity,
so every function bounded in the weighted sup norms of a component of `E₄` is at most a multiple
of the envelope `e(y) = min(|y|², |y|^{-1/16})`. Against the strain kernel, `|f_*| ≤ |y|⁻²`, the
envelope is integrable on the quadrant, so the strain pairings of such functions are bounded by
the same multiple (Chen and Hou, Part I, (4.65) and Section 5.6).

## Main results

* `strainEnvelope`: the envelope `e` (definition).
* `integrableOn_strainEnvelope`: `|y|⁻² e(y)` is integrable on the quadrant, with integral
  `strainEnvelopeIntegral` (definition of the constant; it is not computed).
* `abs_strainPairing_le_of_abs_le`: `|⟨f, q f_*⟩| ≤ I M` for `|q| ≤ 1` and `|f| ≤ M e`; no
  measurability is needed, a non-integrable pairing being zero (all such `q` and `f`).
* `integrableOn_strainPairing_of_abs_le`: the pairing integrand is integrable when `q` and `f`
  are measurable on the quadrant (all such `q` and `f`).

## Relations

The pairing is `strainPairing` (`Stability/StrainPairing.lean`). The bound `|f_*| ≤ |y|⁻²` is
`abs_strainKernel_le` (`Analysis/EnergyContinuity.lean`), and the integrability of the majorant
is `integrableOn_strainMajorant` (`Analysis/StrainBound.lean`).

`Stability/StrainPairingTransport.lean` uses the envelope and its integral. For 3D Euler,
`EulerBlowup/Boundary/Stability/StrainForcingComparison.lean` uses the two bounds and
`EulerBlowup/Boundary/Stability/ComponentEnvelope.lean` uses the envelope.

## What stays open

The value of the integral `strainEnvelopeIntegral` is not computed. That a function is below the
envelope is a hypothesis.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter

set_option linter.missingDocs true

/-- The envelope `e(y) = min(|y|², |y|^{-1/16})` of the functions controlled by the weighted sup
norms of `E₄`. -/
def strainEnvelope (y : ℝ^2) : ℝ :=
  min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(1 / 16) : ℝ))

/-- The envelope `e` is nonnegative. -/
theorem strainEnvelope_nonneg (y : ℝ^2) : 0 ≤ strainEnvelope y :=
  le_min (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- `|y|⁻² e(y)` is integrable on the quadrant. -/
theorem integrableOn_strainEnvelope :
    IntegrableOn (fun y : ℝ^2 ↦ (‖y‖ ^ 2)⁻¹ * strainEnvelope y) quadrant :=
  integrableOn_strainMajorant (a := 2) (b := 1 / 16) (by norm_num) (by norm_num)

/-- The integral `I = ∫_{ℝ²₊₊} |y|⁻² e(y)` of the strain kernel against the envelope. -/
def strainEnvelopeIntegral : ℝ :=
  ∫ y in quadrant, (‖y‖ ^ 2)⁻¹ * strainEnvelope y

/-- The integral `I` of `|y|⁻² e(y)` over the quadrant is nonnegative. -/
theorem strainEnvelopeIntegral_nonneg : 0 ≤ strainEnvelopeIntegral :=
  setIntegral_nonneg isOpen_quadrant.measurableSet fun y _ ↦
    mul_nonneg (inv_nonneg.2 (by positivity)) (strainEnvelope_nonneg y)

/-- The pointwise bound of a pairing integrand: `|q f_* f| ≤ M |y|⁻² e` on the quadrant. -/
theorem abs_mul_strainKernel_mul_le {q f : ℝ^2 → ℝ} {M : ℝ} (hq : ∀ y, |q y| ≤ 1) {y : ℝ^2}
    (hy : y ∈ quadrant) (hf : |f y| ≤ M * strainEnvelope y) :
    |q y * strainKernel y * f y| ≤ M * ((‖y‖ ^ 2)⁻¹ * strainEnvelope y) := by
  rw [abs_mul, abs_mul]
  calc |q y| * |strainKernel y| * |f y| ≤ 1 * (‖y‖ ^ 2)⁻¹ * (M * strainEnvelope y) :=
        mul_le_mul (mul_le_mul (hq y) (abs_strainKernel_le hy) (abs_nonneg _) zero_le_one) hf
          (abs_nonneg _) (by positivity)
    _ = M * ((‖y‖ ^ 2)⁻¹ * strainEnvelope y) := by ring

/-- **The strain pairing of a function below the envelope**: `|⟨f, q f_*⟩| ≤ I M` for `|q| ≤ 1`
and `|f| ≤ M e` on the quadrant. A non-integrable pairing is zero, so no measurability is
needed. Proof: the integrand is at most `M |y|⁻² e(y)` in absolute value, and the integral of
the majorant is `I M`. -/
theorem abs_strainPairing_le_of_abs_le {q f : ℝ^2 → ℝ} {M : ℝ} (hq : ∀ y, |q y| ≤ 1)
    (hf : ∀ y ∈ quadrant, |f y| ≤ M * strainEnvelope y) :
    |strainPairing q f| ≤ strainEnvelopeIntegral * M := by
  have h := norm_integral_le_of_norm_le (integrableOn_strainEnvelope.const_mul M)
    ((ae_restrict_iff' isOpen_quadrant.measurableSet).2 (Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_strainKernel_mul_le hq hy (hf y hy)))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  unfold strainPairing
  rw [strainEnvelopeIntegral, mul_comm]
  exact h

/-- **The pairing integrand of a function below the envelope is integrable** when the weight
and the function are measurable on the quadrant. -/
theorem integrableOn_strainPairing_of_abs_le {q f : ℝ^2 → ℝ} {M : ℝ} (hq : ∀ y, |q y| ≤ 1)
    (hqm : AEStronglyMeasurable q (volume.restrict quadrant))
    (hfm : AEStronglyMeasurable f (volume.restrict quadrant))
    (hf : ∀ y ∈ quadrant, |f y| ≤ M * strainEnvelope y) :
    IntegrableOn (fun y ↦ q y * strainKernel y * f y) quadrant :=
  (integrableOn_strainEnvelope.const_mul M).mono'
    ((hqm.mul (continuousOn_strainKernel.aestronglyMeasurable
      isOpen_quadrant.measurableSet)).mul hfm)
    ((ae_restrict_iff' isOpen_quadrant.measurableSet).2 (Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_strainKernel_mul_le hq hy (hf y hy)))

end Boussinesq.BoundaryBlowup
