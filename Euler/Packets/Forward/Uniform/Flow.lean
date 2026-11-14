/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.PeriodicProfile
import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Forward.Budgets.Uniform
public import Euler.Packets.Forward.Primary.GlobalShear
import Euler.Packets.Forward.Initialized.Flow.Shear
public import Euler.Packets.Initialized.Uniform.Flow
public import Euler.Packets.Forward.Initialized.Bounds.TimeBounds

/-!
# Uniform flow and shear bounds of the forward branch

A single polynomial comparison gives the canonical zero-history correction, the physical shear
and pressure errors of (3.13) and (3.14), and the three flow fields. The only other guards are
the displayed numerical margins on the frequency.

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

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketCorrectionScalar Euler.PacketSourceFrequency
  Euler.AllOrderDriftCorrection Euler.GraphInvariantFlow Euler.PhysicalGraphFlowBounds
  Euler.PacketForwardFactorization Euler.Gevrey Euler.PeriodicProfile Euler.SobolevGevreyOperators
  EulerLpTranslation.SmoothL2Field
open scoped ContDiff Gradient

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : Euler.TransversePacketForward.Budget D (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (Cagree : SourceCoefficientAgreement M D)
  (W : ℝ)
  (hW : Euler.PacketForwardRadius.RadiusPrimitives L LM NB
    (sourceCoefficientBudget M (.forward (InitialData.zero period D)) hTime NB) δ ξ W)
  (hprofile : ∀ t, α * L.g t ≤ W)
  (k : ℝ) (hk : 4 ≤ k) (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
  (hfrequency : Euler.PacketInitializedOutputCost.uniformConstant *
    W ^ Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower k)
  (hdelta : delta (expansion k) ≤ k ^ (-(3 : ℝ)))
  (hroot : 16 ≤ k ^ (1 / 4 : ℝ))
  (htrace : max 71 (Real.sqrt (2 / period + 2 * period)) ≤ k ^ (1 / 24 : ℝ))
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hXs : ∀ t, ContDiff ℝ ∞ (X t))
  (hF : ∀ t x, fderiv ℝ (X t) x = D.F.field t x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
  (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)

include hδ1 hα L NB LM hW hprofile hX hlog hfrequency hdelta hroot htrace hXs hF hXY hY hdet

/-- The canonical zero-history correction exists with its weighted bounds. Its shear and pressure
errors are at most `k ^ (-1/4)`, and its displacement, velocity and acceleration fields satisfy
jet bounds at scale `ell⁻¹ * k ^ (5/4)`. -/
theorem forward_uniform_flow_and_shear :
    ∃ (hn : 1 ≤ truncation k)
      (Q : Euler.AllOrderDriftCorrection.Budget period D.T_pos
        (forwardInitializedCorrectionData M D hTime δ hδ ξ hs α Cagree
          (truncation k) hn k hk))
      (G : Euler.PhysicalGraphFlowBounds.Data period D.T),
      Q.delta=delta (expansion k) ∧
      Q.initialRadius=initialRadius
        (forwardInitializedRadius LM L NB
          (sourceCoefficientBudget M (.forward (InitialData.zero period D)) hTime NB) δ ξ)
        (L.correctionCoefficients NB period).M (L.correctionCoefficients NB period).Rc ∧
      G.A = Q.liftedPacketCoefficient period
        (forwardInitializedNormalizedField M D hTime δ hδ ξ hs α (truncation k) k) ∧
      G.A₁ = Q.liftedPacketDerivativeCoefficient period
        (forwardInitializedNormalizedDerivativeField M D hTime δ hδ ξ hs α (truncation k) k) ∧
      (∀ t z, graphConstraint k D.m₀ (G.A.field t z)=0) ∧
      (∀ (s n : ℕ), n+6 ≤ s → ∀ t : Icc (0 : ℝ) D.T,
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.fieldTower period).realization s t) ≤
          Euler.PacketInitializedCost.weightSize W*delta (expansion k) ∧
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.pressureTower period).realization s t) ≤
          Euler.PacketInitializedCost.weightSize W*delta (expansion k) ∧
        weightedNorm period 6 n (Q.initialRadius/4)
            ((Q.timeDerivativeTower period).realization s t) ≤
          Euler.PacketInitializedCost.weightSize W*delta (expansion k)) ∧
      (∀ (t : Icc (0 : ℝ) D.T) (x : ℝ^3),
        ‖fderiv ℝ (forwardInitializedExactPhysicalVelocity M D hTime δ hδ ξ hs α
          Cagree (truncation k) hn k hk Q t (Y t)) x -
          (α*deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
            rankOne ℝ (canonicalVelocity D ξ t (Y t x)) (D.normal.field t (Y t x))‖ ≤
          k^(-(1/4 : ℝ)) ∧
        ‖fderiv ℝ (∇ (forwardInitializedExactPhysicalPressure M D hTime δ hδ ξ hs α
          Cagree (truncation k) hn k hk Q t (Y t))) x -
          (Euler.PacketForwardShear.pressureCoefficient D ξ α t (Y t x) *
            deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
          rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤ k^(-(1/4 : ℝ))) ∧
      (∀ (ell : ℝ) (hell : 0 < ell), ell ≤ 1 → ∀ t : Icc (0 : ℝ) D.T,
        (G.displacementField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.velocityField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.accelerationFieldL2 k D.m₀ ell hell t).HasJetBound
          (k^(1/4 : ℝ)) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.displacementField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.velocityField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ))) := by
  let P := forwardCanonicalBudget M D hTime δ hδ1 ξ α hα L NB LM
  have hXd : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x := fun t x ↦ by
    rw [← hF t x]
    exact ((hXs t).differentiable (by simp) x).hasFDerivAt
  let Bu := forwardUniformSource M D hTime δ hδ hδ1 ξ hs α hα L NB LM W hW hprofile
  obtain ⟨G, hA, hA1, hgraph, herr, hfields⟩ := Bu.flow_and_shear Cagree k hk hX hlog hfrequency
    hdelta hroot htrace X Y hXs hF hXY hY hdet _ _
    (fun hbase t x hYd ↦ forwardInitializedExactPhysicalVelocity_global_gradient_error M D hTime δ
      hδ ξ hs α P Cagree (truncation k) _ k hk _ hbase t (Y t) x hYd)
    (fun hbase t x ↦ forwardInitializedExactPhysicalPressure_hessian_error M D hTime δ hδ ξ hs α
      Cagree (truncation k) _ k hk _ X Y hXd hXY hY P hbase hdet t x)
  exact ⟨_, _, G, rfl, rfl, hA, hA1, hgraph, Bu.budget_weighted Cagree k hk hX hlog _ X hXs hF hdet,
    herr, hfields⟩

end Euler.PacketTerminalDatum
