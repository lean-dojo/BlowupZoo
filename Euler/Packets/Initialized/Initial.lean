/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.ResidualEquation
import Euler.Packets.Source.Remainder
public import Euler.Packets.Initial.Data.Physical
import Euler.Packets.Initial.Data.Support
import Euler.Packets.Source.Fields.Constraints.InitialMean

/-!
# Initial increments of the initialized packet

The initial value of the initialized packet splits into a high-frequency part `u_high,0` and a
mean part `u_mean,0`, the two increments (3.60) of the proof of Claim 3 of Proposition 3.1
(§3.9). The high part is supported in the ball of radius `ℓ/2` and the mean part in the ball of
radius 2, so both lie in the ball of radius 2. At each Sobolev order `s` the high part costs
`ℓ^{-s} k^s α` and the mean part `ℓ^{-s} k^{-2}`, as in (3.17), with constants independent of
the truncation and the frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9 and Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12, 13.1 and 13.2.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set

/-- Changing the time interval of a profile keeps its value at time zero. -/
private theorem timeProfileChange_initial {T T' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (g : C(Icc (0 : ℝ) T, ℝ)) (h : T = T') :
    timeProfileChange g h ⟨0, le_rfl, hT'⟩ = g ⟨0, le_rfl, hT⟩ := by
  subst T'
  rfl

end Euler.PacketCylinderField

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.PacketCoarseMajorant
  Euler.PhysicalL2Scaling Euler.CylinderCoordinates

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The high-frequency part of the initial value. -/
@[expose] def initializedInitialHigh (N : ℕ) (k : ℝ) : ℝ^3 → ℝ^3 :=
  scale M.ℓ (fun x ↦ Euler.PacketInitial.high N k⁻¹ 0
    (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α) (0, (x, k*inner ℝ D.m₀ x)))

/-- The mean part of the initial value. -/
@[expose] def initializedInitialMean (N : ℕ) (k : ℝ) : ℝ^3 → ℝ^3 :=
  scale M.ℓ (fun x ↦ Euler.PacketInitial.mean N k⁻¹ 0
    (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α) (0, (x, k*inner ℝ D.m₀ x)))

include hTime in
/-- The high part is supported in the ball of radius `ℓ/2`. -/
theorem initializedInitialHigh_support
    (hS : D.support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) (N : ℕ) (k : ℝ) :
    tsupport (initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k) ⊆
      Metric.closedBall 0 (M.ℓ/2) := by
  have h := Euler.PacketInitial.high_scaled_support
    (fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i)
    ⟨0, le_rfl, M.T_pos.le⟩ k⁻¹ k D.m₀ M.ℓ M.ℓ_pos (1/2) hS
  simpa only [initializedInitialHigh, div_eq_mul_inv, one_mul] using h

include hTime in
/-- The mean part is supported in the ball of radius 2. -/
theorem initializedInitialMean_support (N : ℕ) (k : ℝ) :
    tsupport (initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k) ⊆
      Metric.closedBall 0 2 := by
  apply Euler.PacketInitial.mean_scaled_support k⁻¹ k D.m₀ M.ℓ M.ℓ_pos
  intro i _ θ
  exact source_mean_initial_support M hTime (Solver.joined (P := period) τ hτ hτT B)
    (initializedPrimary D τ hτ hτT B δ hδ ξ hs α) i θ

include hTime in
/-- Both parts are supported in the ball of radius 2. -/
theorem initializedInitial_common_support
    (hS : D.support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) (N : ℕ) (k : ℝ) :
    tsupport (initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k) ⊆ Metric.closedBall 0 2 ∧
      tsupport (initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k) ⊆ Metric.closedBall 0 2 := by
  refine ⟨(initializedInitialHigh_support M D hTime τ hτ hτT B δ hδ ξ hs α hS N k).trans ?_,
    initializedInitialMean_support M D hTime τ hτ hτT B δ hδ ξ hs α N k⟩
  exact Metric.closedBall_subset_closedBall (by have := M.ℓ_le_one; linarith)

variable (P : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α)

/-- The growth factor at time zero is `α`. -/
private theorem initialized_growth_initial : P.scales.growth ⟨0, le_rfl, M.T_pos.le⟩=α := by
  have he := congrArg (fun g : C(Icc (0 : ℝ) D.T, ℝ) ↦ g ⟨0, le_rfl, D.T_pos.le⟩) P.growth
  rw [timeProfileChange_initial M.T_pos.le D.T_pos.le] at he
  have hp : P.joined.fullProfile ⟨0, le_rfl, D.T_pos.le⟩=1 :=
    Euler.ElapsedTimePathGluing.profile_left D.T τ hτ.le hτT.le P.joined.g P.joined.initial_one
      ⟨0, le_rfl, hτ.le⟩
  simpa only [ContinuousMap.smul_apply, smul_eq_mul, hp, mul_one] using he

/-- Sobolev bound of order `s` on the high part. -/
theorem initializedInitialHigh_Hm (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase P.joined.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (s : ℕ) :
    derivativeSum s (initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k) ≤
      (M.ℓ⁻¹)^s*k^s*α*(Euler.PacketInitial.highCost P.joined.R P.scales.H0*
        physicalDerivativeCost period (4*P.joined.R)
          (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖D.m₀‖)) s) := by
  let G := fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) P.scales P.joined.R i :=
    fun i _ hi ↦ initialized_profile_budgets M D hTime τ hτ hτT B δ hδ ξ hs α P i hi
  have h := Euler.PacketInitial.high_physical_bound G P.scales P.joined.R hG
    P.joined.radius_bounds.1 (profiles_zero _ _) ⟨0, le_rfl, M.T_pos.le⟩ hN
    P.coefficients.termCost k P.coefficients.one_le_termCost hk hbase M.ℓ M.ℓ_pos M.ℓ_le_one D.m₀ s
  simpa only [initializedInitialHigh,
      initialized_growth_initial M D hTime τ hτ hτT B δ ξ α P] using h

/-- Sobolev bound of order `s` on the mean part, of size `k^{-2}`. -/
theorem initializedInitialMean_Hm (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase P.joined.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (s : ℕ) :
    derivativeSum s (initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k) ≤
      (M.ℓ⁻¹)^s/k^2*(Euler.PacketInitial.meanCost P.joined.R P.scales.H0*
        physicalDerivativeCost period (4*P.joined.R)
          ‖coordinateEquiv.symm.toContinuousLinearMap‖ s) := by
  let G := fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) P.scales P.joined.R i :=
    fun i _ hi ↦ initialized_profile_budgets M D hTime τ hτ hτT B δ hδ ξ hs α P i hi
  exact Euler.PacketInitial.mean_physical_bound G P.scales P.joined.R hG P.joined.radius_bounds.1
    (profiles_zero _ _) ⟨0, le_rfl, M.T_pos.le⟩
    hN P.coefficients.termCost k P.coefficients.one_le_termCost hk hbase
    (sourceProfiles_one_mean M _ _)
    M.ℓ M.ℓ_pos M.ℓ_le_one D.m₀ s

end Euler.PacketTerminalDatum
