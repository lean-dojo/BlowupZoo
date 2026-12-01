/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Bounds.InitialCostPolynomial

/-!
# Initial bounds for the uniform packet

The initial increment of the uniformly selected packet splits as `u_high,0 + u_mean,0` and
satisfies (3.17). Its `H^s` norms are bounded with polynomial costs of fixed order, which feed the
smooth convergence of the initial data in §6.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 18.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketTimeProfile Euler.PacketSourceFrequency
open scoped ContDiff

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (W : ℝ)
  (hW : Euler.PacketRadiusPolynomial.RadiusPrimitives LM L NB
    (sourceCoefficientBudget M (Solver.joined (P := period) τ hτ hτT B) hTime NB) δ ξ W)
  (hprofile : ∀ t, α * L.fullProfile t ≤ W)
  (k : ℝ) (hk : 4 ≤ k)
  (hfrequency : Euler.PacketInitializedCost.uniformConstant *
    W ^ Euler.PacketInitializedCost.uniformPower ≤
    smallPower k)

open Euler.PhysicalL2Scaling Euler.PacketPhysicalCost Euler.CylinderCoordinates

include hδ1 hα L NB LM hW hprofile hk hfrequency

/-- The initial increments of the uniform packet satisfy (3.17) at order `s`. -/
theorem initialized_uniform_initial_bounds (s : ℕ) :
    derivativeSum s (initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α (truncation k) k) ≤
      (M.ℓ⁻¹)^s*k^s*α*Euler.PacketInitialCost.envelope s (Euler.PacketInitializedCost.envelope W) ∧
    derivativeSum s (initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α (truncation k) k) ≤
      (M.ℓ⁻¹)^s/k^2*Euler.PacketInitialCost.envelope s
          (Euler.PacketInitializedCost.envelope W) := by
  let P := initializedCanonicalBudget M D hTime τ hτ hτT B δ hδ1 ξ α hα L NB LM
  let Bu := initializedUniformSource M D hTime τ hτ hτT B δ hδ hδ1 ξ hs α hα L NB LM W hW hprofile
  have hbase : Euler.PacketCoarseMajorant.tailBase P.joined.R P.scales.H0 P.coefficients.termCost
      (truncation k) ≤ k^(1/100 : ℝ) :=
    tailBase_frequency P.joined.R P.scales.H0 P.coefficients.termCost k
      P.coefficients.termCost_nonneg (by linarith) (Bu.five_costs_bound.1.trans hfrequency)
  have hn := (truncation_bounds k (by linarith)).1
  have hh := initializedInitialHigh_Hm M D hTime τ hτ hτT B δ hδ ξ hs α P (truncation k) hn k hk
    hbase s
  have hm := initializedInitialMean_Hm M D hTime τ hτ hτT B δ hδ ξ hs α P (truncation k) hn k hk
    hbase s
  have hb := Bu.parameters
  have hp := Euler.PacketInitialCost.costs_le_envelope s P.joined.R P.scales.H0
    (Euler.PacketInitializedCost.envelope W) (zero_le_one.trans P.joined.radius_bounds.1)
    P.scales.H0_pos.le hb.2.1 hb.2.2.1
  have hhigh : Euler.PacketInitial.highCost P.joined.R P.scales.H0*
      physicalDerivativeCost period (4*P.joined.R)
        (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖D.m₀‖)) s ≤
      Euler.PacketInitialCost.envelope s (Euler.PacketInitializedCost.envelope W) := by
    simpa only [D.m₀_unit, show (1 : ℝ)+1=2 by norm_num, coordinateCost] using hp.1
  have hell : 0 ≤ M.ℓ⁻¹ := (inv_pos.mpr M.ℓ_pos).le
  exact ⟨hh.trans (mul_le_mul_of_nonneg_left hhigh (by positivity)),
    hm.trans (mul_le_mul_of_nonneg_left hp.2 (by positivity))⟩

end Euler.PacketTerminalDatum
