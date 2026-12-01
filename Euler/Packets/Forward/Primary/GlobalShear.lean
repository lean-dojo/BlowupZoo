/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Forward.ForcedBounds

import Euler.Analysis.Gevrey.PeriodicProfile
public import Euler.Packets.Forward.Primary.Shear
public import Euler.Packets.Forward.ExactFields
import Euler.Packets.Exact.Global.Shear

/-!
# Global shear of the zero-history packet

The finite and exact packets have the source shear (3.13) at every physical point. The slow
derivative of the primary and the finite tail add a fixed source constant divided by the
frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 10.7, 10.8 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketTimeProfile Euler.PacketCoarseMajorant
  Euler.PacketForwardFactorization Euler.PacketForwardPrimary Euler.GraphPressurePotential
  Euler.AllOrderDriftCorrection Euler.PeriodicProfile Euler.Gevrey
open scoped ContDiff

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (P : ForwardPacketBudget M hTime δ ξ α)


/-- Word bound for the zero-history primary. -/
private theorem forwardInitializedPrimary_global_bound :
    ((forcing D).vectorField (initialData D δ hδ (α • ξ) hs)).WordBound
      6 (4*P.forward.R) (fixedVelocityGradeCost P.forward.R P.scales.H0 1) 0 :=
  sourcePrimary_global_bound M hTime _ _ P.forward.radius_one
    (P.forward.forward_gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (forwardInitialized_primary_budget M D hTime δ hδ ξ hs α P)
    _ (fun _ _ _ ↦ rfl)

/-- The gradient of the finite velocity is the primary shear up to an error of size `1/k`. -/
private theorem forwardInitializedVelocity_global_gradient_error (N : ℕ) (hN : 1 ≤ N)
    (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase P.forward.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y (D.FInv.field t (Y x)) x) :
    ‖fderiv ℝ (fun y ↦ forwardInitializedVelocity M D δ hδ ξ hs α N k⁻¹
      (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) x -
      (α*deriv (profile δ) (k*⟪D.m₀, Y x⟫_ℝ)) •
        rankOne ℝ (canonicalVelocity D ξ t (Y x)) (D.normal.field t (Y x))‖ ≤
      initializedGlobalShearCost P.forward.R P.scales.H0 P.normal.C/k := by
  have hk0 : 0 < k := by linarith
  have hinv : ‖D.FInv.field t (Y x)‖ ≤ P.normal.C := by
    simpa [majorant] using P.normal.inverse_bound 0 t (Y x)
  have hr0 : 0 ≤ P.forward.R := zero_le_one.trans P.forward.radius_one
  have hc0 := fixedVelocityGradeCost_nonneg P.forward.R P.scales.H0 hr0 1
  exact (sourceVelocity_global_gradient_error M hTime _ _ P.forward.radius_one
    (P.forward.forward_gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (forwardInitialized_primary_budget M D hTime δ hδ ξ hs α P)
    P.normal N hN k hk hbase t Y x hY _ _
    (Euler.PacketForwardShear.global_gradient_bound D δ hδ ξ hs α k hk0
      (4*P.forward.R) (fixedVelocityGradeCost P.forward.R P.scales.H0 1) P.normal.C
      (by positivity) hc0 (forwardInitializedPrimary_global_bound M D hTime δ hδ ξ hs α P)
      t Y x hY hinv)).trans_eq
    (by unfold initializedGlobalShearCost; ring)

/-- The gradient of the exact physical velocity is the primary shear up to an error of size
`1/k`. -/
theorem forwardInitializedExactPhysicalVelocity_global_gradient_error
    (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (Q : Budget period D.T_pos
      (forwardInitializedCorrectionData M D hTime δ hδ ξ hs α Cagree N hN k hk))
    (hbase : tailBase P.forward.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y (D.FInv.field t (Y x)) x) :
    ‖fderiv ℝ (forwardInitializedExactPhysicalVelocity M D hTime δ hδ ξ hs α
      Cagree N hN k hk Q t Y) x -
      (α*deriv (profile δ) (k*⟪D.m₀, Y x⟫_ℝ)) •
        rankOne ℝ (canonicalVelocity D ξ t (Y x)) (D.normal.field t (Y x))‖ ≤
      initializedGlobalShearCost P.forward.R P.scales.H0 P.normal.C/k +
        ‖fderiv ℝ (fun y ↦ k⁻¹ • D.F.field t (Y y)
          (Q.pointField period t (cylinderGraph period k D.m₀ (Y y)))) x‖ :=
  sourceExactPhysicalVelocity_gradient_error M hTime _ _ Cagree N hN k hk Q t Y x
    hY.differentiableAt _ _
    (forwardInitializedVelocity_global_gradient_error M D hTime δ hδ ξ hs α
      P N hN k hk hbase t Y x hY)

end Euler.PacketTerminalDatum
