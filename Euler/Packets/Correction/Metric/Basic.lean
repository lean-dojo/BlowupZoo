/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Coefficients.Correction

/-!
# The pressure metrics

The correction uses the metric `G = F⁻¹F^{-T}` and its inverse `K = FᵀF` of (3.46). Both are
coercive, with constants from the normal and frame lower bounds of the data. `K` is the
two-sided inverse of `G`. These facts follow from the deformation and its inverse.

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

open Set ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace

/-- If `BA = id` and `‖B‖ ≤ b`, then `‖Av‖² ≥ ‖v‖²/b²`. -/
private theorem norm_sq_lower_of_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (b : ℝ) (hb : 0 < b)
    (hBA : ∀ v, B (A v) = v) (hB : ‖B‖ ≤ b) (v : E) :
    b⁻¹^2*‖v‖^2 ≤ ‖A v‖^2 := by
  have hn : ‖v‖ ≤ b*‖A v‖ := by simpa only [hBA] using B.le_of_opNorm_le hB (A v)
  rw [← mul_pow]
  gcongr
  rwa [inv_mul_le_iff₀ hb]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)

/-- `Fᵀ F^{-T} = id`. -/
private theorem frame_adjoint_inverse (t : Icc (0 : ℝ) D.T) (x v : ℝ^3) :
    (D.F.field t x).adjoint ((D.FInv.field t x).adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left, adjoint_inner_left, D.inverse_left]

/-- The metric as an inner product of inverse frames. -/
private theorem metric_inner (t : Icc (0 : ℝ) D.T) (x v w : ℝ^3) :
    ⟪(metricCoefficient D).path t x v, w⟫_ℝ =
      ⟪(D.FInv.field t x).adjoint v, (D.FInv.field t x).adjoint w⟫_ℝ := by
  change ⟪D.FInv.field t x ((D.FInv.field t x).adjoint v), w⟫_ℝ = _
  rw [← adjoint_inner_right]

/-- The inverse metric as an inner product of frames. -/
private theorem inverseMetric_inner (t : Icc (0 : ℝ) D.T) (x v w : ℝ^3) :
    ⟪(inverseMetricCoefficient D).path t x v, w⟫_ℝ =
      ⟪D.F.field t x v, D.F.field t x w⟫_ℝ := by
  change ⟪(D.F.field t x).adjoint (D.F.field t x v), w⟫_ℝ = _
  rw [adjoint_inner_left]

/-- The metric is coercive with constant `normalLower`. -/
private theorem metric_coercive (t : Icc (0 : ℝ) D.T) (x v : ℝ^3) :
    D.normalLower*‖v‖^2 ≤ ⟪(metricCoefficient D).path t x v, v⟫_ℝ := by
  rw [metric_inner, real_inner_self_eq_norm_sq]
  exact norm_sq_lower_of_inverse (D.FInv.field t x).adjoint (D.F.field t x).adjoint
    D.frameBound D.frameBound_pos (frame_adjoint_inverse D t x)
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using D.frame_norm t x) v

/-- The inverse metric is coercive with constant `frameLower`. -/
theorem inverseMetric_coercive (t : Icc (0 : ℝ) D.T) (x v : ℝ^3) :
    D.frameLower*‖v‖^2 ≤ ⟪(inverseMetricCoefficient D).path t x v, v⟫_ℝ := by
  rw [inverseMetric_inner, real_inner_self_eq_norm_sq]
  exact norm_sq_lower_of_inverse (D.F.field t x) (D.FInv.field t x)
    D.inverseBound D.inverseBound_pos (D.inverse_left t x) (D.inverse_norm t x) v

/-- The inverse metric inverts the metric. -/
private theorem inverseMetric_inverse (t : Icc (0 : ℝ) D.T) (x v : ℝ^3) :
    (inverseMetricCoefficient D).path t x ((metricCoefficient D).path t x v) = v := by
  change (D.F.field t x).adjoint
    (D.F.field t x (D.FInv.field t x ((D.FInv.field t x).adjoint v))) = v
  rw [D.inverse_right, frame_adjoint_inverse]

/-- The inverse metric is symmetric. -/
theorem inverseMetric_symmetric (t : Icc (0 : ℝ) D.T) (x v w : ℝ^3) :
    ⟪(inverseMetricCoefficient D).path t x v, w⟫_ℝ =
      ⟪v, (inverseMetricCoefficient D).path t x w⟫_ℝ := by
  calc
    _ = ⟪D.F.field t x v, D.F.field t x w⟫_ℝ := inverseMetric_inner D t x v w
    _ = ⟪D.F.field t x w, D.F.field t x v⟫_ℝ := real_inner_comm _ _
    _ = ⟪(inverseMetricCoefficient D).path t x w, v⟫_ℝ :=
      (inverseMetric_inner D t x w v).symm
    _ = _ := real_inner_comm _ _

variable (P : ℝ) [Fact (0 < P)]

/-- The metric coefficient on the lifted domain is coercive. -/
theorem metricTower_coercive (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) (v : ℝ^3) :
    D.normalLower*‖v‖^2 ≤ ⟪((metricTower D P).coefficient t).coefficient x v, v⟫_ℝ :=
  metric_coercive D t x.1 v

/-- The inverse metric coefficient on the lifted domain inverts the metric coefficient. -/
theorem inverseMetricTower_inverse (t : Icc (0 : ℝ) D.T)
    (x : LiftDomain P) (v : ℝ^3) :
    ((inverseMetricTower D P).coefficient t).coefficient x
      (((metricTower D P).coefficient t).coefficient x v) = v :=
  inverseMetric_inverse D t x.1 v

end Euler.PacketCorrectionCoefficients
