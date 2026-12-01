/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.Metric.Basic
import Euler.Analysis.Cylinder.Lp.FullTime

/-!
# Time derivative of the inverse metric

The inverse metric `K = FᵀF` has time derivative `F_tᵀF + FᵀF_t`. It is built first as a bounded
matrix field and then as a multiplier on the cylinder `L²` space. Its norm bounds the operator
norm of the multiplier.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Set ContinuousLinearMap Euler.PacketPointJets Euler.PacketCylinderField
  Euler.LpCylinderRectangular Euler.LiftedGradientSpace Euler.VolterraConvolution
  Euler.TransverseGramPath
open scoped BoundedContinuousFunction

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)

/-- The pointwise time derivative `F_tᵀF + FᵀF_t`. -/
@[expose] def rawInverseMetricTime (z : Domain) : ℝ^3 →L[ℝ] ℝ^3 :=
  (rawFrameTime D z).adjoint.comp (rawFrame D z) +
    (rawFrame D z).adjoint.comp (rawFrameTime D z)

/-- The time derivative of the inverse metric as a coefficient path. -/
@[expose] def inverseMetricTimeCoefficient : Coefficient D.T (rawInverseMetricTime D) :=
  ((frameTimeCoefficient D).adjoint.comp (frameCoefficient D)).add
    ((frameCoefficient D).adjoint.comp (frameTimeCoefficient D))

/-- Pointwise formula for the time derivative coefficient. -/
@[simp] theorem inverseMetricTimeCoefficient_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (inverseMetricTimeCoefficient D).path t x =
      (D.F₁.field t x).adjoint.comp (D.F.field t x) +
        (D.F.field t x).adjoint.comp (D.F₁.field t x) := by rfl

/-- The inverse metric field has the time derivative `F_tᵀF + FᵀF_t`. -/
private theorem inverseMetric_field_hasDerivWithinAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T)
    (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ extendPath D.T D.T_pos.le (inverseMetricCoefficient D).path s x)
      (extendPath D.T D.T_pos.le (inverseMetricTimeCoefficient D).path t x)
      (Icc (0 : ℝ) D.T) t := by
  have h := hasDerivWithinAt_gram
    (fun s ↦ extendPath D.T D.T_pos.le D.F.field s x)
    (extendPath D.T D.T_pos.le D.F₁.field t x)
    (Icc (0 : ℝ) D.T) t (D.frame_time t ht x)
  have hvalue : (fun s ↦ extendPath D.T D.T_pos.le (inverseMetricCoefficient D).path s x) =
      fun s ↦ (extendPath D.T D.T_pos.le D.F.field s x).adjoint.comp
        (extendPath D.T D.T_pos.le D.F.field s x) := by rfl
  have hderivative : extendPath D.T D.T_pos.le (inverseMetricTimeCoefficient D).path t x =
      (extendPath D.T D.T_pos.le D.F₁.field t x).adjoint.comp
          (extendPath D.T D.T_pos.le D.F.field t x) +
        (extendPath D.T D.T_pos.le D.F.field t x).adjoint.comp
          (extendPath D.T D.T_pos.le D.F₁.field t x) :=
    inverseMetricTimeCoefficient_apply D (projIcc 0 D.T D.T_pos.le t) x
  rw [hvalue, hderivative]
  exact h

variable (P : ℝ) [Fact (0 < P)]

/-- The time derivative of the inverse metric as an `L²` multiplier path. -/
@[expose] def inverseMetricDerivativePath : C(Icc (0 : ℝ) D.T, LiftL2 P →L[ℝ] LiftL2 P) :=
  fullPathMap P (inverseMetricTimeCoefficient D).path

/-- The inverse metric operator has the multiplier path as time derivative. -/
theorem inverseMetric_operator_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) :
    HasDerivWithinAt (extendPath D.T D.T_pos.le
      (fullPathMap P (inverseMetricCoefficient D).path))
      (inverseMetricDerivativePath D P t) (Icc (0 : ℝ) D.T) t :=
  fullPath_hasDerivWithinAt P D.T D.T_pos.le (inverseMetricCoefficient D).path
    (inverseMetricTimeCoefficient D).path (inverseMetric_field_hasDerivWithinAt D) t

/-- The multiplier norm is at most the coefficient sup norm. -/
theorem inverseMetricDerivativePath_norm (t : Icc (0 : ℝ) D.T) :
    ‖inverseMetricDerivativePath D P t‖ ≤ ‖(inverseMetricTimeCoefficient D).path‖ := by
  exact ((fullOperatorMap (E := ℝ^3) (F := ℝ^3) P).le_of_opNorm_le
    (fullOperatorMap_norm (E := ℝ^3) (F := ℝ^3) P)
      ((inverseMetricTimeCoefficient D).path t)).trans
    (by simpa only [one_mul] using (inverseMetricTimeCoefficient D).path.norm_coe_le_norm t)

end Euler.PacketCorrectionCoefficients
