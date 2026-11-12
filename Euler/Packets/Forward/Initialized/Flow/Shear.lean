/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.PeriodicProfile
import Euler.Analysis.Cutoffs.Spatial
import Euler.Packets.Forward.Pressure.HessianError
import Euler.Packets.Forward.ExactFields
public import Euler.Packets.Forward.Primary.GlobalShear

/-!
# Pressure Hessian and shear of the exact forward packet

The canonical pressure Hessian of the exact forward packet differs from the primary normal
tensor by the finite tail and the Hessian of the correction, as in (3.14).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketTimeProfile Euler.PacketCoarseMajorant Euler.PeriodicProfile
  Euler.AllOrderDriftCorrection
open scoped ContDiff Gradient

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period D.T_pos
    (forwardInitializedCorrectionData M D hTime δ hδ ξ hs α Cagree N hN k hk))

variable (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))

variable (P : ForwardPacketBudget M hTime δ ξ α)

include hX hXY hY in
/-- The pressure Hessian of the exact packet is the primary normal tensor up to a small error. -/
theorem forwardInitializedExactPhysicalPressure_hessian_error
    (hbase : tailBase P.forward.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖fderiv ℝ (∇ (forwardInitializedExactPhysicalPressure M D hTime δ hδ ξ hs α
      Cagree N hN k hk Q t (Y t))) x -
      (Euler.PacketForwardShear.pressureCoefficient D ξ α t (Y t x) *
        deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
      rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤
        initializedPressureHessianCost P.normal P.forward.R P.scales.H0 P.forward.Rc
          P.forward.C₀/k + ‖fderiv ℝ (∇ (Q.physicalPotential D period k Y t)) x‖ := by
  rw [forwardInitializedExactPhysicalPressure_hessian M D hTime δ hδ ξ hs α
    Cagree N hN k hk Q X Y hX hXY hY t x]
  have he : ∀ A E R : ℝ^3 →L[ℝ] ℝ^3, A+E-R=(A-R)+E := by intros; abel
  rw [he]
  exact norm_add_le_of_le
    (forwardInitializedPressure_hessian_bound M D hTime δ hδ ξ hs α P N hN k hk hbase
      X Y hX hXY hY hdet t x) le_rfl

end Euler.PacketTerminalDatum

end

end
