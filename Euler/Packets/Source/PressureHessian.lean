/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Field.Bounds.GraphBounds
import Euler.Packets.Flow.ContinuousInverse

public import Euler.Packets.Physical.Bounds.SourceCosts
public import Euler.Packets.Source.PressureRemainder

/-!
# Pressure Hessian of the source packet

The finite pressure Hessian is its primary normal tensor plus an error of size `1/k`, as in
(3.14), whenever the second angular derivative of the angular pressure is a coefficient times
`f_δ'`. The error comes from the fast Hessian remainder of the angular pressure and the physical
covector remainder, with no derivative or remainder estimate assumed for a solved field.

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
  Euler.PacketProfileRecursion Euler.PacketPointJets Euler.PacketTimeProfile
  Euler.PacketCoarseMajorant Euler.PacketGraphHessian Euler.GraphPullback Euler.PeriodicProfile
  Euler.PacketInverseFlowGevrey Euler.Gevrey Euler.LiftedGradientSpace Euler.PacketTerminalDatum
open scoped ContDiff Gradient

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver period D) (A : Solution period D 0)

/-- The angular pressure is smooth. -/
private theorem sourceAngularPressure_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun z ↦ sourceAngularPressure A (t, z)) := by
  simp only [sourceAngularPressure, pressureJet_angle]
  exact angularDerivative_contDiff (A.scalar_smooth t)

variable {K : Scales (Icc (0 : ℝ) M.T)} {R : ℝ}
  (PB : ∀ p, PressureBudget period M.T M.T_pos.le D.m₀ (sourceProfiles M S A p) K R p)

include PB in
/-- The pressure Hessian is the primary normal tensor up to an error of size `1/k`, when the second
angular derivative of the angular pressure is `c f_δ'`. -/
theorem sourcePressure_hessian_bound
    (hG : ∀ i, 1 ≤ i → ProfileBudget (sourceProfileWitness M hTime S A i) K R i) (hR : 1 ≤ R)
    (NB : Euler.TransversePacketJoin.NormalBudget D 6 R)
    {O : Operators} {C : CoefficientData period M.T O} (BC : CoefficientBudget C)
    (Rc C₀ : ℝ) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀)
    (hframe : ∀ n t x,
      ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C₀ * majorant Rc 0 n)
    (δ : ℝ) (c : Icc (0 : ℝ) D.T → ℝ^3 → ℝ)
    (hsecond : ∀ (t : Icc (0 : ℝ) D.T) (z : LiftTangent),
      angularDerivative (fun w ↦ sourceAngularPressure A (t, w)) z = c t z.1 * deriv (profile δ)
        z.2)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ))
    (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
    (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
    (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖fderiv ℝ (∇ (fun y ↦ sourcePressure M S A N k⁻¹
        (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ)))) x -
      (c t (Y t x) * deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
      rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤
        initializedPressureHessianCost NB R K.H0 Rc C₀/k := by
  have hk0 : 0 < k := by linarith
  have hr0 : 0 ≤ R := zero_le_one.trans hR
  let AF := sourceAngularPressureField M hTime S A PB
  let RF := sourceCovectorRemainderField M hTime S A PB N hN k⁻¹
  let a : LiftTangent → ℝ := fun z ↦ sourceAngularPressure A (t, z)
  let J : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3 := fun y ↦ D.FInv.field t (Y t y)
  have hYd := continuousInverse_differentiable D X Y hX hXY hY
  have hYder := continuousInverse_hasFDerivAt D X Y hX hXY hY
  have hJ : DifferentiableAt ℝ J x :=
    ((D.FInv.smooth t).differentiable (by simp) (Y t x)).comp x (hYd t x)
  have ha : ContDiff ℝ ∞ a := sourceAngularPressure_smooth A t
  have hf := fastForce_hasFDerivAt a k hk0.ne' D.m₀ (Y t) J x (hYder t x) hJ
    (ha.differentiable (by simp) _)
  have hn : transportedNormal D.m₀ J x = D.normal.field t (Y t x) := rfl
  have hs : angularDerivative a (graphMap k D.m₀ (Y t x)) =
      c t (Y t x) * deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ) := hsecond t _
  rw [hs, hn] at hf
  have hfast := fastHessianRemainder_bound NB (sourceAngularPressure A) AF (4*R)
    (fixedVelocityGradeCost R K.H0 1) (by positivity) (fixedVelocityGradeCost_nonneg R K.H0 hr0 1)
    (sourceAngularPressure_bound M hTime S A PB hR) k hk0 t (Y t) x (hYder t x)
    (ha.differentiable (by simp) _)
  have htail := physicalCovector_error_bound D RF (4*R) (fixedVelocityGradeCost R K.H0 2+2)
    (by positivity) (by have h := fixedVelocityGradeCost_nonneg R K.H0 hr0 2; linarith)
    k (by linarith) (sourceCovectorRemainder_bound M hTime S A PB hG hR BC N hN k hk hbase)
    Rc C₀ hRc hC₀ hdet hframe X Y hX hYd hXY t x
  have htaild : DifferentiableAt ℝ (physicalCovector D RF k Y t) x :=
    (adjoint.differentiableAt.comp x hJ).clm_apply
      (((RF.raw_graph_contDiff t k D.m₀).differentiable (by simp) (Y t x)).comp x (hYd t x))
  have he : ∇ (fun y ↦ sourcePressure M S A N k⁻¹ (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ))) =
      fastForce a k D.m₀ (Y t) J + physicalCovector D RF k Y t := by
    funext y
    exact sourcePressure_gradient_decomposition M hTime S A N k hk0.ne' t (Y t) y (hYder t y)
  calc
    _ = ‖fastHessianRemainder a k D.m₀ (Y t) J x +
        fderiv ℝ (physicalCovector D RF k Y t) x‖ := by
      rw [he, fderiv_add hf.differentiableAt htaild, hf.fderiv]
      congr 1
      abel
    _ ≤ _ := (norm_add_le_of_le hfast htail).trans_eq (by
      unfold initializedPressureHessianCost
      ring)

end Euler.PacketCylinderField
