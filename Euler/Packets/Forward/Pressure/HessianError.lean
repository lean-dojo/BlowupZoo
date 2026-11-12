/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.PressureHessian
public import Euler.Packets.Forward.Pressure.Remainder
public import Euler.Packets.Forward.Primary.Shear

/-!
# Pressure Hessian of the zero-history packet

The finite pressure Hessian is its primary normal tensor plus an error of size `1/k`, as in
(3.14). The second angular derivative of the angular pressure is the pressure coefficient times
`f_δ'`, and `Euler.PacketCylinderField.sourcePressure_hessian_bound` gives the error.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketPointJets Euler.PacketTimeProfile Euler.PacketCoarseMajorant
  Euler.PacketGraphHessian Euler.PeriodicProfile Euler.LiftedGradientSpace
open scoped Gradient

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

variable (M : Euler.MeanPacketProvider.Data) (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The second angular derivative of the angular pressure is the pressure coefficient times
`f_δ'`. -/
private theorem forwardInitializedAngularPressure_second (t : Icc (0 : ℝ) D.T) (z : LiftTangent) :
    angularDerivative (fun w ↦ forwardInitializedAngularPressure D δ hδ ξ hs α (t, w)) z =
      Euler.PacketForwardShear.pressureCoefficient D ξ α t z.1 * deriv (profile δ) z.2 := by
  simp only [sourceAngularPressure, pressureJet_angle]
  change angularDerivative (angularDerivative (fun w ↦
    (forwardInitializedPrimary D δ hδ ξ hs α).scalar (t, w))) z = _
  rw [angularSecond_eq_deriv ((forwardInitializedPrimary D δ hδ ξ hs α).scalar_smooth t)]
  exact Euler.PacketForwardShear.scalar_second_deriv D δ hδ ξ hs α t z.1 z.2

variable (P : ForwardPacketBudget M hTime δ ξ α)


/-- The pressure Hessian is the primary normal tensor up to an error of size `1/k`. -/
theorem forwardInitializedPressure_hessian_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase P.forward.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
    (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
    (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    ‖fderiv ℝ (∇ (fun y ↦ forwardInitializedPressure M D δ hδ ξ hs α N k⁻¹
        (t, (Y t y, k*⟪D.m₀, Y t y⟫_ℝ)))) x -
      (Euler.PacketForwardShear.pressureCoefficient D ξ α t (Y t x) *
        deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
      rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤
        initializedPressureHessianCost P.normal P.forward.R P.scales.H0 P.forward.Rc
          P.forward.C₀/k :=
  sourcePressure_hessian_bound M hTime (.forward (InitialData.zero period D))
    (forwardInitializedPrimary D δ hδ ξ hs α)
    (forwardInitializedPressureBudget M D hTime δ hδ ξ hs α P)
    (fun i hi ↦ forwardInitialized_profile_budgets M D hTime δ hδ ξ hs α P i hi)
    P.forward.radius_one P.normal P.coefficients P.forward.Rc P.forward.C₀ P.forward.Rc_nonneg
      P.forward.C₀_nonneg P.forward.frame_bound δ _
    (forwardInitializedAngularPressure_second D δ hδ ξ hs α) N hN k hk hbase X Y hX hXY hY
    hdet t x

end Euler.PacketTerminalDatum
