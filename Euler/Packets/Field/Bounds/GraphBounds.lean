/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Sobolev.Basic
public import Euler.Analysis.Fields.Tower.PointwiseGevrey
public import Euler.Analysis.Cylinder.Jets.PhysicalTensor.Basic
public import Euler.Packets.Cylinder.Field.Bounds

/-!
# Pointwise bounds on the physical graph of a packet field

A packet field `raw (t, x, θ)` is evaluated on the physical graph `θ = k ⟨m, x⟩`. Through the
Sobolev tower and the embedding `H³ ⊂ C⁰` of the lifted cylinder, word bounds on the cylinder
path become pointwise bounds on every derivative of the graph. Each spatial derivative costs the
frequency factor of the phase `k ⟨m, x⟩`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolev Euler.CylinderSmoothOrbit
  Euler.PacketProfileRecursion Euler.CylinderPhysicalTensor Euler.Gevrey Euler.MetricTransport
  Euler.CylinderSobolevSpace
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

/-- The continuous representative of the tower is the raw field. -/
theorem toFieldTower_pointField_raw (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    G.toFieldTower.pointField t (x, (θ : AddCircle P)) = raw (t, (x, θ)) := by
  have he := G.toFieldTower.pointField_unique t (pointField P G.path G.orbit t)
    (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
    (pointField_ae P G.path G.orbit t)
  exact (congrFun he (x, (θ : AddCircle P))).trans (G.raw_eq t x θ).symm

/-- The physical graph of the raw field is the physical field of the tower representative. -/
theorem raw_graph_eq_pointField (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) :
    (fun x : ℝ^3 ↦ raw (t, (x, k*inner ℝ m x))) =
      physicalField P k m (G.toFieldTower.pointField t) := by
  funext x
  exact (G.toFieldTower_pointField_raw t x (k*inner ℝ m x)).symm

include G in
/-- The physical graph of the raw field is smooth. -/
theorem raw_graph_contDiff (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) :
    ContDiff ℝ ∞ (fun x : ℝ^3 ↦ raw (t, (x, k*inner ℝ m x))) := by
  rw [G.raw_graph_eq_pointField]
  exact physicalField_contDiff P k m _ (G.toFieldTower.pointField_smooth t)

variable {G} {q d : ℕ} {R A : ℝ}

/-- Pointwise bound on the sum of all order `n` word derivatives of the representative. -/
theorem WordBound.pointField_wordSum_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (n : ℕ) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (G.toFieldTower.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*A*majorant R d n := by
  have h := G.toFieldTower.pointField_wordSum_le_block (n+q) q n hq le_rfl t x
  exact (h.trans (mul_le_mul_of_nonneg_left
    ((G.toFieldTower_blockNorm_le (n+q) q n le_rfl t).trans (hG n))
    (sobolevEmbeddingConstant_nonneg P 3))).trans_eq (by ring)

/-- Pointwise bound on the `n`-th derivative of the physical graph. -/
private theorem WordBound.raw_graph_tensor_le (hG : G.WordBound q R A d) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ^3 ↦ raw (t, (y, k*inner ℝ m y))) x‖ ≤
      frequencyFactor k m^n*(sobolevEmbeddingConstant P 3*A*majorant R d n) := by
  rw [G.raw_graph_eq_pointField]
  exact (physicalTensor_norm_le P k m _ (G.toFieldTower.pointField_smooth t) n x).trans
    (mul_le_mul_of_nonneg_left (hG.pointField_wordSum_le hq t n _)
      (pow_nonneg (frequencyFactor_nonneg k m) n))

/-- Sup bound on the physical graph. -/
theorem WordBound.raw_graph_norm_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) (x : ℝ^3) :
    ‖raw (t, (x, k*inner ℝ m x))‖ ≤ sobolevEmbeddingConstant P 3*A := by
  simpa [majorant] using hG.raw_graph_tensor_le hq t k m 0 x

/-- Sup bound on the first derivative of the physical graph. -/
private theorem WordBound.raw_graph_fderiv_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) (x : ℝ^3) :
    ‖fderiv ℝ (fun y : ℝ^3 ↦ raw (t, (y, k*inner ℝ m y))) x‖ ≤
      frequencyFactor k m*(sobolevEmbeddingConstant P 3*A*R) := by
  simpa [majorant] using hG.raw_graph_tensor_le hq t k m 1 x

/-- Composing the real graph field with a differentiable inverse map
preserves the amplitude and contributes its derivative norm. -/
theorem WordBound.raw_physical_fderiv_le (hG : G.WordBound q R A 0) (hq : 3 ≤ q)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) (Y : ℝ^3 → ℝ^3)
    (x : ℝ^3) (hY : DifferentiableAt ℝ Y x) :
    ‖fderiv ℝ (fun y : ℝ^3 ↦ raw (t, (Y y, k*inner ℝ m (Y y)))) x‖ ≤
      (frequencyFactor k m*(sobolevEmbeddingConstant P 3*A*R))*‖fderiv ℝ Y x‖ := by
  have hg := (G.raw_graph_contDiff t k m).differentiable (by simp) (Y x)
  change ‖fderiv ℝ ((fun y : ℝ^3 ↦ raw (t, (y, k*inner ℝ m y))) ∘ Y) x‖ ≤ _
  rw [fderiv_comp x hg hY]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hG.raw_graph_fderiv_le hq t k m (Y x)) (norm_nonneg _))

end Euler.PacketCylinderField.Field
