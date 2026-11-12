/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Forward.ExactFields
public import Euler.Packets.Initial.Data.Support
import Euler.Packets.Source.Fields.Constraints.InitialMean

/-!
# Support of the forward initial increment

With `t₀ = 0` and `L = 0` the mean part of the initial increment vanishes (Claim 3 of
Proposition 3.1, proved in §3.9), so the whole forward initial increment lies in the ball of
radius `ℓ/2` of the high part. The exact correction of Lemma 3.3 starts from zero and adds
nothing at time zero.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9; Proposition 3.1 and Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10, 12, 13.1 and 13.2.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketProfileRecursion Euler.PhysicalL2Scaling Euler.AllOrderDriftCorrection

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The high-frequency part of the initial value. -/
@[expose] def forwardInitializedInitialHigh (N : ℕ) (k : ℝ) : ℝ^3 → ℝ^3 :=
  scale M.ℓ (fun x ↦ Euler.PacketInitial.high N k⁻¹ 0
    (forwardInitializedProfiles M D δ hδ ξ hs α) (0, (x, k*inner ℝ D.m₀ x)))

/-- The mean part of the initial value. -/
@[expose] def forwardInitializedInitialMean (N : ℕ) (k : ℝ) : ℝ^3 → ℝ^3 :=
  scale M.ℓ (fun x ↦ Euler.PacketInitial.mean N k⁻¹ 0
    (forwardInitializedProfiles M D δ hδ ξ hs α) (0, (x, k*inner ℝ D.m₀ x)))

include hTime in
/-- The high part is supported in the ball of radius `ℓ/2`. -/
theorem forwardInitializedInitialHigh_support
    (hS : D.support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) (N : ℕ) (k : ℝ) :
    tsupport (forwardInitializedInitialHigh M D δ hδ ξ hs α N k) ⊆
      Metric.closedBall 0 (M.ℓ/2) := by
  have h := Euler.PacketInitial.high_scaled_support
    (fun i (_ : i ≤ N) ↦ forwardInitializedProfileWitness M D hTime δ hδ ξ hs α i)
    ⟨0, le_rfl, M.T_pos.le⟩ k⁻¹ k D.m₀ M.ℓ M.ℓ_pos (1/2) hS
  simpa only [forwardInitializedInitialHigh, div_eq_mul_inv, one_mul] using h

include hTime in
/-- With `L = 0` the mean part vanishes. -/
private theorem forwardInitializedInitialMean_zero (hL : M.L = 0) (N : ℕ) (k : ℝ) :
    forwardInitializedInitialMean M D δ hδ ξ hs α N k = 0 := by
  funext x
  change M.ℓ • Euler.PacketInitial.mean N k⁻¹ 0
    (forwardInitializedProfiles M D δ hδ ξ hs α)
    (0, (M.ℓ⁻¹ • x, k*inner ℝ D.m₀ (M.ℓ⁻¹ • x))) = 0
  rw [Euler.PacketInitial.mean_eq]
  simp only [Euler.PacketPointJets.fieldSum, Euler.FiniteGrades.evaluate,
      Euler.PacketInitial.timeSlice]
  have hz (i : ℕ) := source_mean_initial_zero M hTime (.forward (InitialData.zero period D))
    (forwardInitializedPrimary D δ hδ ξ hs α) hL i (M.ℓ⁻¹ • x) (k*inner ℝ D.m₀ (M.ℓ⁻¹ • x))
  simp only [show ∀ i, (forwardInitializedProfiles M D δ hδ ξ hs α i).mean
      (0, (M.ℓ⁻¹ • x, k*inner ℝ D.m₀ (M.ℓ⁻¹ • x))) = 0 from hz,
    smul_zero, Finset.sum_const_zero]

/-- The initial velocity is the sum of the high and mean parts. -/
private theorem forwardInitializedInitial_split (N : ℕ) (k : ℝ) :
    scale M.ℓ (fun x ↦ forwardInitializedVelocity M D δ hδ ξ hs α N k⁻¹
      (0, (x, k*inner ℝ D.m₀ x))) =
      forwardInitializedInitialHigh M D δ hδ ξ hs α N k +
      forwardInitializedInitialMean M D δ hδ ξ hs α N k := by
  funext x
  have h := congrFun (Euler.PacketInitial.packet_split N k⁻¹ 0
    (forwardInitializedProfiles M D δ hδ ξ hs α))
    (0, (M.ℓ⁻¹ • x, k*inner ℝ D.m₀ (M.ℓ⁻¹ • x)))
  simp only [Euler.PacketInitial.timeSlice, Pi.add_apply] at h
  simpa only [forwardInitializedInitialHigh, forwardInitializedInitialMean, scale, Pi.add_apply,
    smul_add, forwardInitializedVelocity, sourceVelocity, forwardInitializedProfiles] using congrArg
      (fun v : ℝ^3 ↦ M.ℓ • v) h

variable (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period D.T_pos
    (forwardInitializedCorrectionData M D hTime δ hδ ξ hs α Cagree N hN k hk))

/-- The exact physical velocity at time zero is the finite velocity. -/
private theorem forwardInitializedExactPhysicalVelocity_initial (x : ℝ^3) :
    forwardInitializedExactPhysicalVelocity M D hTime δ hδ ξ hs α Cagree N hN k hk Q
      ⟨0, le_rfl, D.T_pos.le⟩ id x =
      forwardInitializedVelocity M D δ hδ ξ hs α N k⁻¹ (0, (x, k*inner ℝ D.m₀ x)) := by
  rw [forwardInitializedExactPhysicalVelocity_eq, Q.pointField_initial, map_zero, smul_zero,
      add_zero]
  rfl

/-- The exact physical velocity at time zero is the sum of the high and mean parts. -/
theorem forwardInitializedExactPhysicalVelocity_initial_split :
    scale M.ℓ (forwardInitializedExactPhysicalVelocity M D hTime δ hδ ξ hs α
      Cagree N hN k hk Q ⟨0, le_rfl, D.T_pos.le⟩ id) =
      forwardInitializedInitialHigh M D δ hδ ξ hs α N k +
      forwardInitializedInitialMean M D δ hδ ξ hs α N k := by
  rw [funext (forwardInitializedExactPhysicalVelocity_initial M D hTime δ hδ ξ hs α
    Cagree N hN k hk Q)]
  exact forwardInitializedInitial_split M D δ hδ ξ hs α N k

/-- With `L = 0` the exact initial velocity is supported in the ball of radius `ℓ/2`. -/
theorem forwardInitializedExactPhysicalVelocity_initial_support (hL : M.L = 0)
    (hS : D.support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) :
    tsupport (scale M.ℓ (forwardInitializedExactPhysicalVelocity M D hTime δ hδ ξ hs α
      Cagree N hN k hk Q ⟨0, le_rfl, D.T_pos.le⟩ id)) ⊆ Metric.closedBall 0 (M.ℓ/2) := by
  rw [forwardInitializedExactPhysicalVelocity_initial_split,
    forwardInitializedInitialMean_zero M D hTime δ hδ ξ hs α hL N k, add_zero]
  exact forwardInitializedInitialHigh_support M D hTime δ hδ ξ hs α hS N k

end Euler.PacketTerminalDatum
