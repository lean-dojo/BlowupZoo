/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Transport.Flow.Lagrangian
import Euler.Packets.Field.Bounds.GraphBounds
import PDE.Analysis.Calculus.Gradient

import Euler.Analysis.Gevrey.PeriodicProfile
import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Initialized.Physical.HessianError
import Euler.Correction.AllOrder.Drift.FieldDecomposition
public import Euler.Analysis.Cylinder.Lifted.Exact.GraphPressure
public import Euler.Packets.Physical.Fields.CorrectionPotential

/-!
# The pressure Hessian of the exact packet

The physical pressure of the exact packet is its graph potential composed
with the inverse flow. Its Hessian is the Hessian of the finite pressure
plus the Hessian of the correction potential, whatever normalization the
scalar potential carries. With the finite Hessian bound this gives the
pressure Hessian error of (3.14): the leading rank-one term `c f'(kφ) n nᵀ`
is matched up to the finite cost over `k` plus the correction Hessian.

## Main definitions

* `Euler.PacketCylinderField.sourceExactPhysicalPressure`: the physical pressure of the exact
  source packet.
* `initializedExactPhysicalPressure`: the physical pressure of the exact initialized packet.

## Main results

* `Euler.PacketCylinderField.sourceExactPhysicalPressure_hessian`,
  `initializedExactPhysicalPressure_hessian`: its Hessian is the finite Hessian plus the correction
  Hessian.
* `initializedExactPhysicalPressure_hessian_error`: the pressure Hessian error of (3.14).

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

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider Euler.PacketPressure
  Euler.GraphPullback Euler.PacketInverseFlowGevrey Euler.AllOrderDriftCorrection
  Euler.PacketCoordinates Euler.GraphPressurePotential
open scoped ContDiff Gradient

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver P D) (A : Solution P D 0)
  (Ag : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget P D.T_pos (sourceCorrectionData M hTime S A Ag N hN k hk))

/-- The physical pressure of the exact source packet at time `t`: its graph potential composed
with the inverse flow `Y`. -/
@[expose] def sourceExactPhysicalPressure (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) : ℝ^3 → ℝ :=
  (sourceExactPacket M hTime S A Ag N hN k hk Q).graphPotential k t ∘ Y

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))

include hX hXY hY in
/-- The gradient of the exact physical pressure is the gradient of the finite source pressure
plus the gradient of the correction potential. -/
private theorem sourceExactPhysicalPressure_gradient (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ∇ (sourceExactPhysicalPressure M hTime S A Ag N hN k hk Q t (Y t)) x =
      ∇ (fun y ↦ sourcePressure M S A N k⁻¹ (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ))) x +
      ∇ (Q.physicalPotential D P k Y t) x := by
  have hk0 : k ≠ 0 := by linarith
  have hkk : k*(sourceCorrectionData M hTime S A Ag N hN k hk).κ=1 := mul_inv_cancel₀ hk0
  let E := sourceExactPacket M hTime S A Ag N hN k hk Q
  let R := sourceApproximationResidual M hTime S A Ag N hN k hk
  have hpressure : E.pressure.pointField t (cylinderGraph P k D.m₀ (Y t x)) =
      R.pressure.pointField t (cylinderGraph P k D.m₀ (Y t x)) +
        Q.pointPressure P t (cylinderGraph P k D.m₀ (Y t x)) :=
    exactPacketOfResidual_pressure_pointField P Q R t _
  have hactual : R.pressure.pointField t (cylinderGraph P k D.m₀ (Y t x)) =
      coordinatePressure D k (sourcePressure M S A N k⁻¹) (t, (Y t x, k*⟪D.m₀, Y t x⟫_ℝ)) :=
    (sourceCoordinatePressureField M hTime S A N k hk0).toFieldTower_pointField_raw
      t (Y t x) (k*⟪D.m₀, Y t x⟫_ℝ)
  have hp : ContDiff ℝ ∞ (fun y ↦ sourcePressure M S A N k⁻¹ ((t : ℝ), y)) :=
    ((sourcePressureWitness M hTime S A k⁻¹ D.m₀ N k⁻¹).changeTime hTime).smooth t
  change ∇ (E.graphPotential k t ∘ Y t) x = _
  rw [Euler.Lagrangian.gradient_pullback _ _ _ _
    (continuousInverse_hasFDerivAt D X Y hX hXY hY t x)
    ((E.graphPotential_smooth k hkk t).differentiable (by simp) (Y t x)),
    E.graphPotential_gradient k hkk t (Y t x), map_smul]
  change k⁻¹ • (D.FInv.field t (Y t x)).adjoint
    (E.pressure.pointField t (cylinderGraph P k D.m₀ (Y t x))) = _
  rw [hpressure, hactual, map_add, smul_add,
    Q.physicalPotential_gradient D P X Y hX hXY hY k hkk t x,
    gradient_physical_covector k D.m₀ _ t (Y t) _ x
      (continuousInverse_hasFDerivAt D X Y hX hXY hY t x) (hp.differentiable (by simp) _)]
  congr 1
  simp only [coordinatePressure, covector, angularPressure, Pi.add_apply, Pi.smul_apply,
    map_add, map_smul, smul_add, smul_smul]
  match_scalars <;> field_simp

include hX hXY hY in
/-- The Hessian of the exact physical pressure is the Hessian of the finite source pressure plus
the Hessian of the correction potential. -/
theorem sourceExactPhysicalPressure_hessian (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    fderiv ℝ (∇ (sourceExactPhysicalPressure M hTime S A Ag N hN k hk Q t (Y t))) x =
      fderiv ℝ (∇ (fun y ↦ sourcePressure M S A N k⁻¹
        (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ)))) x +
      fderiv ℝ (∇ (Q.physicalPotential D P k Y t)) x := by
  have hk0 : k ≠ 0 := by linarith
  have hkk : k*(sourceCorrectionData M hTime S A Ag N hN k hk).κ=1 := mul_inv_cancel₀ hk0
  have hp : ContDiff ℝ ∞ (fun y ↦ sourcePressure M S A N k⁻¹ ((t : ℝ), y)) :=
    ((sourcePressureWitness M hTime S A k⁻¹ D.m₀ N k⁻¹).changeTime hTime).smooth t
  have hYc := continuousInverse_contDiff D X Y hX hXY hY t
  have hfinite : ContDiff ℝ ∞ (fun y ↦ sourcePressure M S A N k⁻¹
      (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ))) := hp.comp ((graphMap k D.m₀).contDiff.comp hYc)
  have hc := Q.physicalPotential_smooth D P X Y hX hXY hY k hkk t
  rw [funext (sourceExactPhysicalPressure_gradient M hTime S A Ag N hN k hk Q X Y hX hXY hY t)]
  exact fderiv_fun_add
    ((PDE.Analysis.contDiff_top_gradient hfinite).differentiable (by simp) x)
    ((PDE.Analysis.contDiff_top_gradient hc).differentiable (by simp) x)

end Euler.PacketCylinderField

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketTimeProfile Euler.PacketCoarseMajorant Euler.PacketPressure
  Euler.GraphPullback Euler.PeriodicProfile Euler.PacketInverseFlowGevrey
  Euler.AllOrderDriftCorrection Euler.PacketCoordinates Euler.GraphPressurePotential
open scoped ContDiff Gradient

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period D.T_pos
    (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk))

/-- The physical pressure of the exact packet at time `t`: its graph
potential composed with the inverse flow `Y`. -/
@[expose] def initializedExactPhysicalPressure (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) : ℝ^3 → ℝ :=
  sourceExactPhysicalPressure M hTime _ _ Cagree N hN k hk Q t Y

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))

include hX hXY hY in
/-- The Hessian of the exact physical pressure is the Hessian of the finite
pressure plus the Hessian of the correction potential. -/
private theorem initializedExactPhysicalPressure_hessian
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    fderiv ℝ (∇ (initializedExactPhysicalPressure M D hTime τ hτ hτT B δ hδ ξ hs α
      Cagree N hN k hk Q t (Y t))) x =
      fderiv ℝ (∇ (fun y ↦ initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹
        (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ)))) x +
      fderiv ℝ (∇ (Q.physicalPotential D period k Y t)) x :=
  sourceExactPhysicalPressure_hessian M hTime _ _ Cagree N hN k hk Q X Y hX hXY hY t x

variable (P : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α)

include hX hXY hY in
/-- The Hessian of the exact physical pressure differs from the leading
rank-one term by at most the finite Hessian cost over `k` plus the Hessian
of the correction potential. -/
theorem initializedExactPhysicalPressure_hessian_error
    (hbase : tailBase P.joined.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖fderiv ℝ (∇ (initializedExactPhysicalPressure M D hTime τ hτ hτT B δ hδ ξ hs α
      Cagree N hN k hk Q t (Y t))) x -
      (Euler.PacketPrimaryPressure.coefficient τ hτ hτT B ξ hs α t (Y t x) *
        deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
      rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤
        initializedPressureHessianCost P.normal P.joined.R P.scales.H0 P.joined.Rc P.joined.C₀/k +
          ‖fderiv ℝ (∇ (Q.physicalPotential D period k Y t)) x‖ := by
  rw [initializedExactPhysicalPressure_hessian M D hTime τ hτ hτT B δ hδ ξ hs α
    Cagree N hN k hk Q X Y hX hXY hY t x]
  have he : ∀ A E R : ℝ^3 →L[ℝ] ℝ^3, A+E-R=(A-R)+E := by intros; abel
  rw [he]
  exact norm_add_le_of_le
    (initializedPressure_hessian_bound M D hTime τ hτ hτT B δ hδ ξ hs α P N hN k hk hbase
      X Y hX hXY hY hdet t x) le_rfl

end Euler.PacketTerminalDatum
