/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Field.Bounds.GraphBounds

public import Euler.Correction.AllOrder.Drift.FieldDecomposition
public import Euler.Packets.Physical.Regularity.Gevrey

/-!
# Shear error of the exact packet

The exact corrected packet has the same primary shear `(α/δ) v nᵀ` as the
finite packet. Its only gradient errors are the finite tail derivative and
the gradient of the correction term. This is the gradient error (3.13) of
the paper at a single point.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.CylinderPhysicalTensor Euler.GraphPressurePotential Euler.AllOrderDriftCorrection
  Euler.PacketCoordinates Euler.PacketCorrectionCoefficients Euler.PacketPhysicalGevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver P D) (A : Solution P D 0)
  (Ag : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget P D.T_pos (sourceCorrectionData M hTime S A Ag N hN k hk))

/-- The physical velocity of the exact source packet: `k⁻¹ F` applied to the packet velocity on
the cylinder graph over the label `Y x`. -/
@[expose] def sourceExactPhysicalVelocity (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  k⁻¹ • D.F.field t (Y x)
    ((sourceExactPacket M hTime S A Ag N hN k hk Q).velocity.pointField t
      (cylinderGraph P k D.m₀ (Y x)))

/-- The exact physical velocity splits as the finite source velocity plus `k⁻¹ F` applied to the
correction, both read at the label `Y x`. -/
theorem sourceExactPhysicalVelocity_eq (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3) :
    sourceExactPhysicalVelocity M hTime S A Ag N hN k hk Q t Y x =
      sourceVelocity M S A N k⁻¹ (t, (Y x, k*inner ℝ D.m₀ (Y x))) +
      k⁻¹ • D.F.field t (Y x) (Q.pointField P t (cylinderGraph P k D.m₀ (Y x))) := by
  have hk0 : k ≠ 0 := by linarith
  have ha : (sourceCorrectionData M hTime S A Ag N hN k hk).approximation =
      (coordinateField D (sourceVelocityField M hTime S A N k⁻¹) k).toFieldTower :=
    sourceNormalizedField_tower_eq M hTime S A N k
  change k⁻¹ • D.F.field t (Y x)
    ((exactPacketOfResidual P Q
      (sourceApproximationResidual M hTime S A Ag N hN k hk)).velocity.pointField
        t (cylinderGraph P k D.m₀ (Y x))) = _
  rw [exactPacketOfResidual_velocity_pointField, ha, map_add, smul_add]
  congr 1
  have he :=
    (coordinateField D (sourceVelocityField M hTime S A N k⁻¹) k).toFieldTower_pointField_raw
      t (Y x) (k*inner ℝ D.m₀ (Y x))
  rw [show cylinderGraph P k D.m₀ (Y x) =
      (Y x, ((k*inner ℝ D.m₀ (Y x) : ℝ) : AddCircle P)) from rfl, he]
  simp only [coordinate, rawInverse, Data.clamp_coe, map_smul, D.inverse_right,
    smul_smul, inv_mul_cancel₀ hk0, one_smul]

/-- The gradient of the exact physical velocity is the gradient of the finite part plus the
gradient of the correction part. -/
private theorem sourceExactPhysicalVelocity_fderiv (t : Icc (0 : ℝ) D.T)
    (Y : ℝ^3 → ℝ^3) (x : ℝ^3) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ (sourceExactPhysicalVelocity M hTime S A Ag N hN k hk Q t Y) x =
      fderiv ℝ (fun y ↦ sourceVelocity M S A N k⁻¹ (t, (Y y, k*inner ℝ D.m₀ (Y y)))) x +
      fderiv ℝ (fun y ↦ k⁻¹ • D.F.field t (Y y)
        (Q.pointField P t (cylinderGraph P k D.m₀ (Y y)))) x := by
  have hw : DifferentiableAt ℝ
      (fun y ↦ sourceVelocity M S A N k⁻¹ (t, (Y y, k*inner ℝ D.m₀ (Y y)))) x := by
    simpa only [Function.comp_def] using
      (((sourceVelocityField M hTime S A N k⁻¹).raw_graph_contDiff
        t k D.m₀).differentiable (by simp) (Y x)).comp x hY
  have he : DifferentiableAt ℝ (fun y ↦ k⁻¹ • D.F.field t (Y y)
      (Q.pointField P t (cylinderGraph P k D.m₀ (Y y)))) x := by
    simpa only [Function.comp_def, graphReconstruction, physicalField] using
      ((graphReconstruction_contDiff D P k⁻¹ k (Q.pointField P)
        (Q.pointField_smooth P) t).differentiable (by simp) (Y x)).comp x hY
  rw [funext (sourceExactPhysicalVelocity_eq M hTime S A Ag N hN k hk Q t Y)]
  exact fderiv_fun_add hw he

/-- If the gradient of the finite source velocity is within `C` of `Rv`, the gradient of the
exact physical velocity is within `C` plus the gradient of the correction term. -/
theorem sourceExactPhysicalVelocity_gradient_error (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3)
    (x : ℝ^3) (hY : DifferentiableAt ℝ Y x) (Rv : ℝ^3 →L[ℝ] ℝ^3) (C : ℝ)
    (hfinite :
      ‖fderiv ℝ (fun y ↦ sourceVelocity M S A N k⁻¹ (t, (Y y, k * inner ℝ D.m₀ (Y y)))) x - Rv‖ ≤
        C) :
    ‖fderiv ℝ (sourceExactPhysicalVelocity M hTime S A Ag N hN k hk Q t Y) x - Rv‖ ≤
      C + ‖fderiv ℝ (fun y ↦ k⁻¹ • D.F.field t (Y y)
        (Q.pointField P t (cylinderGraph P k D.m₀ (Y y)))) x‖ := by
  rw [sourceExactPhysicalVelocity_fderiv M hTime S A Ag N hN k hk Q t Y x hY]
  have ha : ∀ A E R : ℝ^3 →L[ℝ] ℝ^3, A+E-R=(A-R)+E := by intros; abel
  rw [ha]
  exact norm_add_le_of_le hfinite le_rfl

end Euler.PacketCylinderField

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.GraphPressurePotential Euler.AllOrderDriftCorrection

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period D.T_pos
    (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk))

/-- The physical velocity of the exact initialized packet: `k⁻¹ F` applied
to the packet velocity on the cylinder graph over the label `Y x`. -/
@[expose] def initializedExactPhysicalVelocity (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3)
    (x : ℝ^3) : ℝ^3 :=
  sourceExactPhysicalVelocity M hTime _ _ Cagree N hN k hk Q t Y x

/-- The exact physical velocity splits as the finite initialized velocity
plus `k⁻¹ F` applied to the correction, both read at the label `Y x`. -/
theorem initializedExactPhysicalVelocity_eq (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3) :
    initializedExactPhysicalVelocity M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk Q t Y x =
      initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹
        (t, (Y x, k*inner ℝ D.m₀ (Y x))) +
      k⁻¹ • D.F.field t (Y x) (Q.pointField period t (cylinderGraph period k D.m₀ (Y x))) :=
  sourceExactPhysicalVelocity_eq M hTime _ _ Cagree N hN k hk Q t Y x

end Euler.PacketTerminalDatum
