/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Coefficients.Time

/-!
# Frame identities for the mean coefficients

The mean equation (3.24) involves the frame `F`, its adjoint `Fᵀ` and the Gram field `FᵀF`, all
acting on L² by pointwise multiplication. Pointwise matrix identities along a continuous time path
give identities between the corresponding operator paths: adjoints, compositions, the identity, the
initial value and the norm bound.

## Main definitions

* `adjointField`: the pointwise adjoint `x ↦ A(x)ᵀ` of a matrix field.

## Main results

* `multiplier_adjointField`: multiplication by the pointwise adjoint is the Hilbert adjoint.
* `operatorPath_comp`: pointwise matrix identities give operator identities along the time path.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open MeasureTheory InnerProductSpace Set EulerMeanSolenoidal Euler.LiftedPressure
open scoped BoundedContinuousFunction NNReal

private local instance : NormedAddCommGroup Field := inferInstance
private local instance : NormedSpace ℝ Field := inferInstance

/-- The pointwise adjoint of a bounded matrix field, `x ↦ A(x)ᵀ`. -/
@[expose] def adjointField (A : Field) : Field :=
  (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3)).compLeftContinuousBounded ℝ^3 A

/-- Evaluation of the pointwise adjoint field. -/
@[simp] theorem adjointField_apply (A : Field) (x : ℝ^3) :
    adjointField A x = (A x).adjoint := by rfl

/-- Multiplication by the pointwise adjoint is the Hilbert adjoint of multiplication by `A`. -/
theorem multiplier_adjointField (A : Field) :
    multiplier (adjointField A) = (multiplier A).adjoint :=
  multiplier_adjoint A (adjointField A) (fun _ ↦ rfl)

/-- A pointwise identity `A B = C` along the time path gives the operator identity at every
time. -/
theorem operatorPath_comp (T : ℝ) (A B C : C(Icc (0 : ℝ) T, Field))
    (hABC : ∀ t x v, C t x v = A t x (B t x v)) :
    ∀ t (u : L2), operatorPath T C t u = operatorPath T A t (operatorPath T B t u) := by
  intro t u
  apply Lp.ext
  filter_upwards [multiplier_ae (C t) u, multiplier_ae (A t) (multiplier (B t) u),
    multiplier_ae (B t) u] with x hc ha hb
  change (multiplier (C t) u) x = (multiplier (A t) (multiplier (B t) u)) x
  rw [hc, ha, hb, hABC]

/-- A pointwise identity `A B = -C` along the time path gives the operator identity at every
time. -/
theorem operatorPath_neg_comp (T : ℝ) (A B C : C(Icc (0 : ℝ) T, Field))
    (hABC : ∀ t x v, C t x v = -(A t x (B t x v))) :
    ∀ t (u : L2), operatorPath T C t u = -(operatorPath T A t (operatorPath T B t u)) := by
  intro t u
  apply Lp.ext
  filter_upwards [multiplier_ae (C t) u, multiplier_ae (A t) (multiplier (B t) u),
    multiplier_ae (B t) u, Lp.coeFn_neg (multiplier (A t) (multiplier (B t) u))]
    with x hc ha hb hn
  change (multiplier (C t) u) x = (-(multiplier (A t) (multiplier (B t) u))) x
  rw [hc, hn]
  simp only [Pi.neg_apply]
  rw [ha, hb, hABC]

/-- If `A(t)` is the identity matrix field at a time `t`, its multiplier is the identity
operator there. -/
theorem operatorPath_identity_at (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) (t : Icc (0 : ℝ) T)
    (hA : ∀ x v, A t x v = v) : operatorPath T A t = ContinuousLinearMap.id ℝ L2 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [multiplier_ae (A t) u] with x hx
  exact hx.trans (hA x (u x))

/-- If the path starts at the field `M`, its operator at time zero is `coefficientOperator M`. -/
theorem operatorPath_initial_coefficient (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, Field)) (M : Field)
    (hAM : ∀ x, A ⟨0, le_rfl, hT⟩ x = M x) (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C) :
    operatorPath T A ⟨0, le_rfl, hT⟩ =
      coefficientOperator M M.continuous.aestronglyMeasurable C hC := by
  have he : A ⟨0, le_rfl, hT⟩ = M := BoundedContinuousFunction.ext hAM
  change multiplier (A ⟨0, le_rfl, hT⟩) = _
  rw [he]
  exact multiplier_eq_coefficientOperator M C hC

/-- The operator path is bounded in sup norm by the coefficient path. -/
theorem operatorPath_norm_le (T : ℝ) (A : C(Icc (0 : ℝ) T, Field)) :
    letI : NormedAddCommGroup Field := inferInstance
    letI : NormedSpace ℝ Field := inferInstance
    ‖operatorPath T A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le (operatorPath T A) (norm_nonneg A)).2
  intro t
  exact (multiplier_norm_le (A t)).trans (A.norm_coe_le_norm t)

end Euler.MeanCoefficients
