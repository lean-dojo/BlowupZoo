/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Jets.Lp.Algebra

public import Euler.Packets.Lifted.CoefficientBounds

/-!
# Bounds for the lifted time coefficient

The flow bootstrap of §3.8 also needs bounds for the time derivative `b_t` of the transport
coefficient. The lifted derivative coefficient is built from the time derivatives of the
approximation and of the correction. It is periodic, square integrable jet by jet, and satisfies
a cylinder `L²` bound with amplitude `2·liftedInputConstant·(C_h+C_e)` and radius
`liftedInputRadius R ρ`, as in the velocity bound of `Euler.Packets.Lifted.CoefficientBounds`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6 and 11.
-/

public section

noncomputable section


namespace Euler.AllOrderDriftCorrection

open Set MeasureTheory Euler.AllOrderCorrectionData Euler.LiftedGradientSpace
  Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.CylinderSmoothOrbit
  Euler.LiftedTransportTrace Euler.MetricTransport Euler.SobolevGevreyOperators Euler.CylinderJetLp
  Euler.CylinderCoverDescent
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A) {raw_t : VectorField}

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] LiftTangent) :=
    inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) :=
    inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

/-- The lifted derivative coefficient is periodic in the angle. -/
theorem Budget.liftedPacketDerivativeCoefficient_periodic (H : Field P T raw_t)
    (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    (B.liftedPacketDerivativeCoefficient P H).field t (x.1, (c : ℝ)+x.2) =
      (B.liftedPacketDerivativeCoefficient P H).field t x := by
  have hc : coveringMap P (x.1, (c : ℝ)+x.2) = coveringMap P x :=
    Euler.CylinderMeasureDescent.coveringMap_deck P c x
  change transportDirection A.κ A.direction
    (Euler.CylinderSmoothOrbit.pointField P H.path H.orbit t (coveringMap P (x.1, (c : ℝ)+x.2)) +
      (B.timeDerivativeTower P).pointField t (coveringMap P (x.1, (c : ℝ)+x.2))) = _
  rw [hc]
  rfl

/-- The jet series of the lifted derivative coefficient is the tensor jet of the transported time
derivative. -/
private theorem Budget.liftedPacketDerivativeCoefficient_jetSeries (H : Field P T raw_t)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    (fun q ↦ jetSeries P
      ((B.liftedPacketDerivativeCoefficient P H).field t : LiftTangent → LiftTangent) q n) =
      tensor P (fun q ↦ transportDirection A.κ A.direction
        (H.toFieldTower.pointField t q + (B.timeDerivativeTower P).pointField t q)) n := by rfl

/-- Each jet of the lifted derivative coefficient is square integrable. -/
theorem Budget.liftedPacketDerivativeCoefficient_memLp (H : Field P T raw_t)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp (fun q ↦ jetSeries P
      ((B.liftedPacketDerivativeCoefficient P H).field t : LiftTangent → LiftTangent) q n)
      2 (liftMeasure P) := by
  rw [B.liftedPacketDerivativeCoefficient_jetSeries P H]
  exact tensor_map_memLp P (transportLinear A.κ A.direction)
    (fun q ↦ H.toFieldTower.pointField t q + (B.timeDerivativeTower P).pointField t q)
    (fun q ↦ (H.toFieldTower.pointField_smooth t q).add
      ((B.timeDerivativeTower P).pointField_smooth t q)) n
    (tensor_add_memLp P _ _ (H.toFieldTower.pointField_smooth t)
      ((B.timeDerivativeTower P).pointField_smooth t) n
      (H.toFieldTower.coverTensor_memLp n t) ((B.timeDerivativeTower P).coverTensor_memLp n t))

/-- Cylinder `L²` bound on the jets of the lifted derivative coefficient. -/
theorem Budget.liftedPacketDerivativeCoefficient_L2_bound (H : Field P T raw_t)
    (R ρ Ch Ce : ℝ) (hκ : |A.κ| ≤ 1) (hm : ‖A.direction‖ ≤ 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hCh : 0 ≤ Ch) (hCe : 0 ≤ Ce)
    (hH : H.WordBound 6 R Ch 0)
    (hE : ∀ n (t : Icc (0 : ℝ) T),
      weightedNorm P 6 n ρ ((B.timeDerivativeTower P).realization (n + 6) t) ≤ Ce)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    (eLpNorm (fun q ↦ jetSeries P
      ((B.liftedPacketDerivativeCoefficient P H).field t : LiftTangent → LiftTangent) q n)
      2 (liftMeasure P)).toReal ≤
      (2*liftedInputConstant P*(Ch+Ce)) * (liftedInputRadius R ρ)^n * (n.factorial : ℝ)^2 := by
  have hh := (hH.coverTensor_bound n t).trans
    (Euler.Gevrey.jet_envelope_mono hCh (mul_nonneg (norm_nonneg _) hR) le_rfl
      (liftedInputRadius_packet R ρ hρ) n)
  have he := ((B.timeDerivativeTower P).coverTensor_weighted n ρ Ce hρ t (hE n t)).trans
    (Euler.Gevrey.jet_envelope_mono hCe (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hρ.le)) le_rfl
      (liftedInputRadius_error R ρ hR) n)
  let f := H.toFieldTower.pointField t
  let g := (B.timeDerivativeTower P).pointField t
  have hf := H.toFieldTower.pointField_smooth t
  have hg := (B.timeDerivativeTower P).pointField_smooth t
  have hF := H.toFieldTower.coverTensor_memLp n t
  have hG := (B.timeDerivativeTower P).coverTensor_memLp n t
  have hs := (tensor_add_norm_le P f g hf hg n hF hG).trans (add_le_add hh he)
  have hb := tensor_transport_norm_le_full P A.κ A.direction (fun q ↦ f q+g q)
    (fun q ↦ (hf q).add (hg q)) n (tensor_add_memLp P f g hf hg n hF hG)
  rw [B.liftedPacketDerivativeCoefficient_jetSeries P H]
  apply hb.trans
  calc
    _ ≤ 2*(eLpNorm (tensor P (fun q ↦ f q+g q) n) 2 (liftMeasure P)).toReal :=
      mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ ≤ 2*(Ch*(liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2 +
        Ce*(liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (2*(Ch+Ce))*(liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by nlinarith [liftedInputConstant_one_le P] : 2*(Ch+Ce) ≤ 2*liftedInputConstant P*(Ch+Ce))
        (pow_nonneg (liftedInputRadius_pos R ρ hR hρ).le n)) (sq_nonneg _)

end Euler.AllOrderDriftCorrection
